if Code.ensure_loaded?(Ecto.ParameterizedType) do
  defmodule Probably.Ecto.Type do
    # What the columns of all sketches have in common. A module that uses it must
    # define `init/1`, and two functions about size:
    #
    #   * `fits?/2` - whether a sketch has the size that the second argument has.
    #     That is either what `init/1` returned or another sketch, so use the same
    #     keys as the sketch does
    #   * `misfit/1` - the error for a sketch that does not fit
    #
    # `merge: false` is for sketches that cannot be merged. `init/1` should call
    # `warn_unknown/2` with the options it takes.
    @moduledoc false

    # Ecto gives `init/1` every option of `field/3`, its own too, and checks none of
    # them for a parameterized type. These are its own as of Ecto 3.15, and `:field`
    # and `:schema`, which it adds. One that a later Ecto adds only gets a warning.
    @ecto_options [
      :default,
      :source,
      :autogenerate,
      :read_after_writes,
      :virtual,
      :primary_key,
      :load_in_query,
      :redact,
      :foreign_key,
      :on_replace,
      :defaults,
      :type,
      :where,
      :references,
      :skip_default_validation,
      :writable,
      :on_writable_violation,
      :field,
      :schema
    ]

    @doc false
    @spec warn_unknown(keyword(), [atom(), ...], module()) :: :ok
    def warn_unknown(opts, known, type) do
      case for({key, _value} <- opts, key not in known and key not in @ecto_options, do: key) do
        [] ->
          :ok

        unknown ->
          where =
            if opts[:field] && opts[:schema],
              do: " for field #{inspect(opts[:field])} of #{inspect(opts[:schema])}"

          # From the schema on, so that the warning points at the field.
          {:current_stacktrace, stack} = Process.info(self(), :current_stacktrace)

          IO.warn(
            "unknown #{if match?([_], unknown), do: "option", else: "options"} #{listed(unknown)}" <>
              "#{where}. #{inspect(type)} takes #{listed(known)}, besides those of Ecto",
            Enum.drop_while(stack, &inside?/1)
          )
      end
    end

    defp inside?({module, _function, _arity, _location}),
      do: module == Process or String.starts_with?(inspect(module), ["Probably.", "Ecto."])

    defp listed([key]), do: inspect(key)

    defp listed(keys) do
      {keys, [last]} = Enum.split(keys, -1)
      Enum.map_join(keys, ", ", &inspect/1) <> " and " <> inspect(last)
    end

    defmacro __using__(opts) do
      module = Keyword.fetch!(opts, :sketch)
      merge = if Keyword.get(opts, :merge, true), do: merge(module)

      quote do
        use Ecto.ParameterizedType

        @impl true
        def type(_params), do: :binary

        defp warn_unknown(opts, known),
          do: unquote(__MODULE__).warn_unknown(opts, known, __MODULE__)

        # Only sketches, never bytes: what is cast comes from outside, so accepting
        # an encoded sketch would let a form submission forge one.
        @impl true
        def cast(nil, _params), do: {:ok, nil}

        def cast(%unquote(module){} = sketch, params) do
          cond do
            not fits?(sketch, params) -> {:error, misfit(params)}
            unquote(module).valid?(sketch) -> {:ok, sketch}
            true -> :error
          end
        end

        def cast(_, _params), do: :error

        @impl true
        def load(nil, _loader, _params), do: {:ok, nil}

        def load(column, _loader, _params) do
          case Probably.Codec.decode(column) do
            {:ok, %unquote(module){} = sketch} -> {:ok, sketch}
            # Damaged, or a sketch of another kind.
            _ -> :error
          end
        end

        # Any size, so that sketches from before a change of options can be saved.
        @impl true
        def dump(nil, _dumper, _params), do: {:ok, nil}

        def dump(%unquote(module){} = sketch, _dumper, _params),
          do: {:ok, Probably.Codec.encode(sketch)}

        def dump(_, _dumper, _params), do: :error

        # Ecto compares with `==` by default, which would take a KLL sketch of `1` to
        # be the same as one of `1.0`, and not save the change.
        @impl true
        def equal?(left, right, _params), do: left === right

        unquote(merge)
      end
    end

    # Merges a sketch into what the column holds, for `Probably.Ecto.merge/5`.
    # The first sketch decides which ones can be merged later, so it must fit. Later
    # ones must be valid too, or the merge would save a row that no longer loads.
    defp merge(module) do
      quote do
        @doc false
        def merge(nil, sketch, params), do: cast(sketch, params)

        def merge(stored, sketch, _params) do
          if fits?(sketch, stored) and unquote(module).valid?(sketch),
            do: {:ok, unquote(module).merge(stored, sketch)},
            else: :error
        end
      end
    end
  end
end
