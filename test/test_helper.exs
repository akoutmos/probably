# Tests tagged :postgres run when DATABASE_URL is set, such as
# DATABASE_URL=ecto://postgres:postgres@localhost/probably_test mix test
case System.fetch_env("DATABASE_URL") do
  {:ok, url} ->
    alias Probably.TestRepo
    config = [url: url, pool_size: 20, log: false]
    Application.put_env(:probably, TestRepo, config)
    _ = Ecto.Adapters.Postgres.storage_up(TestRepo.config())
    {:ok, _} = TestRepo.start_link()
    Ecto.Migrator.up(TestRepo, 1, Probably.CreateDailyStats, log: false)
    Ecto.Migrator.up(TestRepo, 2, Probably.AddSeenEvents, log: false)
    Ecto.Migrator.up(TestRepo, 3, Probably.AddPageViews, log: false)
    Ecto.Migrator.up(TestRepo, 4, Probably.AddBuyers, log: false)
    Ecto.Migrator.up(TestRepo, 5, Probably.AddTopPages, log: false)
    Ecto.Migrator.up(TestRepo, 6, Probably.AddSampledVisits, log: false)
    Ecto.Migrator.up(TestRepo, 7, Probably.AddResponseTimes, log: false)
    Ecto.Migrator.up(TestRepo, 8, Probably.AddCustomerIds, log: false)
    Ecto.Migrator.up(TestRepo, 9, Probably.AddBlockedAddresses, log: false)
    ExUnit.start()

  :error ->
    ExUnit.start(exclude: [:postgres])
end
