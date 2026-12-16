defmodule Probably.TestRepo do
  use Ecto.Repo, otp_app: :probably, adapter: Ecto.Adapters.Postgres
end

defmodule Probably.DailyStats do
  use Ecto.Schema

  schema "daily_stats" do
    field :day, :date
    field :visitors, Probably.Ecto, sketch: Probably.HLL, precision: 12
    timestamps(type: :utc_datetime_usec)
  end
end

defmodule Probably.CreateDailyStats do
  use Ecto.Migration

  def change do
    create table(:daily_stats) do
      add :day, :date, null: false
      add :visitors, :binary
      timestamps(type: :utc_datetime_usec)
    end

    create unique_index(:daily_stats, [:day])
  end
end
