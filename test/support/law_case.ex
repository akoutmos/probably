defmodule Probably.LawCase do
  @moduledoc false

  # Lean keeps every core busy while it verifies a group of laws, so groups run one
  # at a time, as Lynx advises. All ten at once started 55 Lean processes, and every
  # group took over a minute on a machine with 4 cores. One at a time and without
  # the cache, the slowest group takes 20 seconds with 4 cores of a laptop, so the
  # limit leaves room for slower machines.
  use ExUnit.CaseTemplate

  using do
    quote do
      use Lynx.Case
      @moduletag timeout: :timer.minutes(10)
    end
  end
end
