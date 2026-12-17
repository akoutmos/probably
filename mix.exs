defmodule Probably.MixProject do
  use Mix.Project

  # Compiling Lynx needs Lean, and takes minutes the first time. LAWS=0 leaves it
  # out, for running only the tests in test/probably.
  @laws System.get_env("LAWS") != "0"

  def project do
    [
      app: :probably,
      version: "0.1.0-dev",
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      # Compiled apps know their dependencies, so the two cannot share a folder.
      build_path: if(@laws, do: "_build", else: "_build/without_laws"),
      deps: deps(),
      description: "Probabilistic data structures in pure Elixir, with proofs",
      package: [licenses: ["MIT"]]
    ]
  end

  def application, do: [extra_applications: [:logger]]

  defp elixirc_paths(:test), do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp deps do
    [
      # Only needed for Probably.Ecto. transact/2 arrived in 3.13.
      {:ecto, "~> 3.13", optional: true},

      # In dev too, because .formatter.exs imports its rules.
      {:ecto_sql, "~> 3.13", only: [:dev, :test]},
      {:postgrex, "~> 0.20", only: :test}
    ] ++ lynx()
  end

  # Lynx makes breaking changes between minor versions, so pin the minor.
  defp lynx, do: if(@laws, do: [{:lynx, "~> 0.4.0", only: :test}], else: [])
end
