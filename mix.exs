defmodule Probably.MixProject do
  use Mix.Project

  def project do
    [
      app: :probably,
      version: "0.1.0-dev",
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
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

      # Lynx makes breaking changes between minor versions, so pin the minor.
      {:lynx, "~> 0.4.0", only: :test},
      # In dev too, because .formatter.exs imports its rules.
      {:ecto_sql, "~> 3.13", only: [:dev, :test]},
      {:postgrex, "~> 0.20", only: :test}
    ]
  end
end
