defmodule Probably.MixProject do
  use Mix.Project

  # Compiling Lynx needs Lean, and takes minutes the first time. LAWS=0 leaves it
  # out, and with it the laws, for running only the tests in test/probably.
  @laws System.get_env("LAWS") != "0"
  @source_url "https://github.com/akoutmos/probably"

  def project do
    [
      app: :probably,
      version: project_version(),
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      # Compiled apps know their dependencies, so the two cannot share a folder.
      build_path: if(@laws, do: "_build", else: "_build/without_laws"),
      name: "Probably",
      description: "Probabilistic data structures in pure Elixir, with proofs",
      source_url: @source_url,
      homepage_url: "https://hex.pm/packages/probably",
      deps: deps(),
      # The laws need Lynx to compile, so without it they are left out. Elixir 1.18
      # ignores these, and needs `LAWS=0 mix test test/probably`.
      test_load_filters: [&test_file?/1],
      test_ignore_filters: [&String.starts_with?(&1, "test/laws/")],
      test_coverage: [tool: ExCoveralls],
      package: package(),
      docs: docs(),
      dialyzer: dialyzer()
    ]
  end

  def application, do: [extra_applications: [:logger]]

  def cli do
    [
      preferred_envs: [
        coveralls: :test,
        "coveralls.detail": :test,
        "coveralls.html": :test,
        "coveralls.github": :test
      ]
    ]
  end

  defp test_file?(path),
    do:
      String.ends_with?(path, "_test.exs") and
        (@laws or not String.starts_with?(path, "test/laws/"))

  defp package do
    [
      # hex.pm shows the README from the package, so the images and the guide it references
      # are packaged too
      files: ~w(lib images guides mix.exs .formatter.exs README.md LICENSE CHANGELOG.md VERSION),
      licenses: ["MIT"],
      maintainers: ["Alex Koutmos"],
      links: %{
        "GitHub" => @source_url,
        "Changelog" => @source_url <> "/blob/master/CHANGELOG.md",
        "Sponsor" => "https://github.com/sponsors/akoutmos"
      }
    ]
  end

  defp docs do
    [
      main: "readme",
      # Releases are tagged with their version, such as 0.1.0
      source_ref: project_version(),
      # The README references its images as images/..., which works on GitHub, hex.pm and in the docs
      assets: %{"images" => "images"},
      # The README starts with a banner instead of a heading, which would be its title
      extras: [
        {"README.md", title: "Probably"},
        "guides/proofs.md",
        "CHANGELOG.md",
        "LICENSE"
      ],
      groups_for_modules: [
        Sketches: [
          Probably.HLL,
          Probably.Bloom,
          Probably.BinaryFuse,
          Probably.CountMin,
          Probably.MinHash,
          Probably.MisraGries,
          Probably.KLL,
          Probably.Reservoir,
          Probably.IBLT
        ],
        Ecto: [
          Probably.Ecto,
          Probably.HLL.Ecto,
          Probably.Bloom.Ecto,
          Probably.BinaryFuse.Ecto,
          Probably.CountMin.Ecto,
          Probably.MinHash.Ecto,
          Probably.MisraGries.Ecto,
          Probably.KLL.Ecto,
          Probably.Reservoir.Ecto,
          Probably.IBLT.Ecto
        ],
        "Storage and hashing": [Probably.Codec, Probably.Hash]
      ]
    ]
  end

  defp dialyzer do
    [
      plt_add_apps: [:ecto],
      plt_file: {:no_warn, "priv/plts/dialyzer.plt"}
    ]
  end

  defp project_version do
    "VERSION"
    |> File.read!()
    |> String.trim()
  end

  defp elixirc_paths(:test), do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp deps do
    [
      # Only needed for Probably.Ecto. transact/2 arrived in 3.13.
      {:ecto, "~> 3.13", optional: true},

      # In dev too, because .formatter.exs imports its rules.
      {:ecto_sql, "~> 3.13", only: [:dev, :test]},
      {:postgrex, "~> 0.20", only: :test},
      {:excoveralls, "~> 0.18", only: :test, runtime: false},
      {:ex_doc, "~> 0.40", only: :dev, runtime: false},
      {:doctor, "~> 0.23", only: :dev, runtime: false},
      {:credo, "~> 1.7", only: :dev, runtime: false},
      {:dialyxir, "~> 1.4", only: :dev, runtime: false}
    ] ++ lynx()
  end

  # Lynx makes breaking changes between minor versions, so pin the minor.
  defp lynx, do: if(@laws, do: [{:lynx, "~> 0.4.0", only: :test}], else: [])
end
