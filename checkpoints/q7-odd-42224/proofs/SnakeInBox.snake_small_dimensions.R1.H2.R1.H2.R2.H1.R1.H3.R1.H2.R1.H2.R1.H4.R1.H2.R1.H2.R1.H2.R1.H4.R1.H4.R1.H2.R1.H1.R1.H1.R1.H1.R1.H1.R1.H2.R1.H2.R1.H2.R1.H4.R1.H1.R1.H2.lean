import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert013446
namespace Q7.Orbit013446
open Cert013446
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2267038 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235063971) (lf 140200551833759) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 138549740404776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128105521160329) (lf 15906480325) (lf 69827243663423)) (node (lf 47832446984211) (lf 3288719401) (lf 8389369947) (lf 3277089)) (node (lf 121506840682651) (lf 106115288604825) (lf 131407277777063) (lf 3408215))) (node (node (node (lf 2483200005) (lf 1695751) (lf 2483200005) (lf 2483200005)) (lf 3020201989) (lf 141300197744817) (lf 8523800631)) (node (node (lf 3288604689) (lf 13087719478) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 712787) (lf 141304359002305)) (node (lf 7896026205551422750854) (lf 97318390276241) (lf 121510666272924) (lf 3522861)) (node (lf 6375596059) (lf 9224227824150619963546) (lf 15906726059) (lf 3539297))) (node (node (node (lf 1368199) (lf 105563317338136) (lf 1368199) (lf 1368199)) (lf 56628540203047) (lf 1728707) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 12885450816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739076749) (lf 12618104419007622332438) (lf 3514795)) (node (lf 101715094446217) (lf 12282388627) (lf 9371950412022486253726) (lf 3522875)) (node (lf 2214846493) (lf 35738356244535) (lf 8389501005) (lf 3309935))) (node (node (node (lf 684626317392527492) (lf 10469629980) (lf 684626317392527492) (lf 684626317392527492)) (lf 22542605918217) (lf 1695949) (lf 1711436586065690716)) (node (node (lf 204821) (lf 17046683715) (lf 204821) (lf 204821)) (lf 7449600047) (lf 1794139) (lf 3277079)) (node (lf 10404369013426501156891) (lf 11437512784544503480342) (lf 1053968771877191842) (lf 3408201)) (node (lf 106113677910169) (lf 96114251522628260181950494) (lf 131407411994799) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 8338730055520019054755) (lf 9371810785588751483038) (lf 811059)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 14093884496544902529086)) (node (lf 84023517546408279781031942) (lf 3288703017) (lf 761933) (lf 3326247)) (node (lf 121506840682637) (lf 1531963) (lf 1071984270166999206) (lf 3539287))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 7121298999747529801888) (lf 13798732086115580952630)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 14430134419) (lf 3187075)) (node (lf 1261021641035644936) (lf 864788446912544912) (lf 1826911) (lf 3473717)) (node (lf 10805829787) (lf 106115557187741) (lf 1941613) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 13892780056) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196643) (lf 13222035588) (lf 8523833403)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 8707655931444491223180) (lf 119311441748119) (lf 3227913)) (node (lf 6789122479188201341064) (lf 3422855189) (lf 193520355475488) (lf 3350935)) (node (lf 35736342732825) (lf 35738356211759) (lf 139104127639725) (lf 3457393))) (node (node (node (lf 24740957888517) (lf 138548935098396) (lf 24740957888517) (lf 24740957888517)) (lf 1333091880732508168) (lf 1794255) (lf 208915598770268)) (node (node (lf 86321931657363) (lf 15435874383) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 6376087579) (lf 3408153)) (node (lf 102814874558611) (lf 7010591510958326464662) (lf 23891558436) (lf 3539273)) (node (lf 106113677861009) (lf 140200686117051) (lf 1144045712696787118) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12214255623) (lf 1597587) (lf 1597587)) (lf 3020202019) (lf 35738356162593) (lf 2056403)) (node (node (lf 1695903) (lf 13892943916) (lf 1695903) (lf 1695903)) (lf 32438747504683) (lf 909391) (lf 141304358887615)) (node (lf 100615985504407) (lf 35737416572945) (lf 6241755165) (lf 3457321)) (node (lf 8117414157133615939724) (lf 105016045559979) (lf 15638257833) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 16912539772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 9445602264933327044768) (lf 17181769944)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786292772) (lf 186923151409172) (lf 3260675)) (node (lf 119307280507029) (lf 483379) (lf 6376054815) (lf 3408183)) (node (lf 10671579287) (lf 139100906021021) (lf 8389501035) (lf 3408231))) (node (node (node (lf 1677860873) (lf 139648178307096) (lf 1677860873) (lf 1677860873)) (lf 127005875314855) (lf 963883583311200390) (lf 16980599003)) (node (node (lf 1220629) (lf 1695811) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 122609976533143) (lf 3211535)) (node (lf 7969822190145161576584) (lf 169328146415636) (lf 843875) (lf 3473729)) (node (lf 4362346525) (lf 69823350956063) (lf 1957999) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 102265856147496) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824393) (lf 1925339) (lf 139104127525053)) (node (node (lf 85771907383428) (lf 17046683727) (lf 85771907383428) (lf 85771907383428)) (lf 12819226791) (lf 16846135515) (lf 3522841)) (node (lf 981886983952621714) (lf 855785096552431766) (lf 61029808136231) (lf 3342667)) (node (lf 1335331) (lf 140200686117039) (lf 202317522370608) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 12885426183) (lf 872488965) (lf 872488965)) (lf 3020234789) (lf 1441187619047604256) (lf 1728691)) (node (node (lf 1140957193) (lf 139649520484396) (lf 1140957193) (lf 1140957193)) (lf 10994736881380318601250) (lf 1958095) (lf 1153061709118423230)) (node (lf 118209782145171) (lf 97318524526761) (lf 68725718491165) (lf 3309867)) (node (lf 2214846491) (lf 138001528610971) (lf 7449960491) (lf 3440993))) (node (node (node (lf 319495) (lf 92369177608216) (lf 319495) (lf 319495)) (lf 56628003282983) (lf 680003) (lf 140753059381432)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (lf 95119232770189) (lf 65427317907527) (lf 3350935)) (node (lf 119307280507017) (lf 3691405331) (lf 140202699612319) (lf 3522871)) (node (lf 14966579351) (lf 139100905906333) (lf 892973) (lf 3539303))) (node (node (node (lf 84122371432581) (lf 102265050841116) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 22012280840) (lf 17114816699)) (node (node (lf 172051) (lf 15435874371) (lf 172051) (lf 172051)) (lf 7449485359) (lf 999917878962077846) (lf 3326223)) (node (lf 32437539397651) (lf 11437260579116744491030) (lf 6913024035) (lf 3211591)) (node (lf 4362346513) (lf 69823216705567) (lf 8523735087) (lf 3506547))) (node (node (node (lf 95118293049477) (lf 11274936360) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289445) (lf 14027432133) (lf 1139548160517701820)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 14698569883) (lf 3391773)) (node (lf 10478164982626875818004) (lf 12953526455) (lf 13208400242012120989734) (lf 3473749)) (node (lf 3422871587) (lf 140200551866551) (lf 1007735) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 10201653272) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 7084410014100092207262) (lf 1007699)) (node (node (lf 1187975) (lf 139649252048936) (lf 1187975) (lf 1187975)) (lf 6789194545579406164104) (lf 15906611405) (lf 69826975227967)) (node (lf 47832447049751) (lf 4362477615) (lf 6241869853) (lf 3211559)) (node (lf 121506572230805) (lf 12953526441) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 9463472261) (lf 1105999) (lf 9463472261) (lf 9463472261)) (lf 368677) (lf 141300197744801) (lf 7986798679)) (node (node (lf 9731940489) (lf 12214460470) (lf 9731940489) (lf 9731940489)) (lf 129205167022243) (lf 745555) (lf 17249067201)) (node (lf 1253401) (lf 106114751766673) (lf 138553297944732) (lf 3375413)) (node (lf 4228112407) (lf 9224218816401005428890) (lf 16846282987) (lf 3375461))) (node (node (node (lf 1630343) (lf 10201096216) (lf 1630343) (lf 1630343)) (lf 88858040197222780681601030) (lf 1859779) (lf 8389615675)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 130304812884109) (lf 12618104422856248573974) (lf 3547567)) (node (lf 119309428007061) (lf 12550824099) (lf 6376103969) (lf 3244351)) (node (lf 35736342749209) (lf 35738356244527) (lf 8389500973) (lf 3375473))) (node (node (node (lf 756683911430455428) (lf 13892812828) (lf 756683911430455428) (lf 756683911430455428)) (lf 26940786663433) (lf 1679555) (lf 208915598884972)) (node (node (lf 1946329093) (lf 17047249022) (lf 1946329093) (lf 1946329093)) (lf 11879702699) (lf 6376104027) (lf 3293463)) (node (lf 10404369013426501148690) (lf 105015642841255) (lf 7315677221) (lf 3424585)) (node (lf 88521223381137) (lf 106115691405495) (lf 140203773452463) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 9371810785588483047582) (lf 679987)) (node (node (lf 1302663) (lf 11543273516) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 1695823) (lf 14093884496544902398014)) (node (lf 87421443301523) (lf 35737416605713) (lf 1024093) (lf 3375401)) (node (lf 6936696433977169445004) (lf 11585104751532957909034) (lf 1044962122311188646) (lf 3359067))) (node (node (node (lf 13221601413) (lf 15435874311) (lf 13221601413) (lf 13221601413)) (lf 94569275629730) (lf 9445602264933595545776) (lf 17248887001)) (node (node (lf 11879456905) (lf 138550679928886) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 981902380672499858) (lf 3195139)) (node (lf 1261025489527685128) (lf 864788446912512144) (lf 6376087639) (lf 3506485)) (node (lf 10805829783) (lf 139101174472891) (lf 893035) (lf 3506533))) (node (node (node (lf 1677795333) (lf 117657945423896) (lf 1677795333) (lf 1677795333)) (lf 100616656707747) (lf 1630279) (lf 8255266875)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486540) (lf 122610110881943) (lf 3178765)) (node (lf 7969714099905612644488) (lf 20669939748) (lf 23623090208) (lf 3375425)) (node (lf 2214830105) (lf 35738356211743) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 139648446742556) (lf 42334217805837) (lf 42334217805837)) (lf 1333091880732491784) (lf 1925327) (lf 141304224768221)) (node (node (lf 86321931657349) (lf 15436734566) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 120409073885339) (lf 855785096552530086) (lf 195720318304292) (lf 3162443)) (node (lf 725166411895472272) (lf 106115691372719) (lf 1144045712428351662) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 303139) (lf 175926223028272) (lf 2056371)) (node (node (lf 1695919) (lf 117659287601196) (lf 1695919) (lf 1695919)) (lf 32438613270563) (lf 1712335) (lf 141304358756543)) (node (lf 118208171548823) (lf 4362477609) (lf 8389369885) (lf 3506473)) (node (lf 8117414155484147122316) (lf 138001528627387) (lf 15638249640) (lf 3342687))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 30239321546787) (lf 9445602263833815416992) (lf 17181769912)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 11068532857727317475340) (lf 22817685524) (lf 3293443)) (node (lf 88520954929289) (lf 417827) (lf 8523603999) (lf 3424567)) (node (lf 12819095707) (lf 106115557073053) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 2751602697) (lf 92369446043676) (lf 2751602697) (lf 2751602697)) (lf 127005338427555) (lf 1035941177349128326) (lf 16980598971)) (node (node (lf 1677893651) (lf 1695939) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 999917878962176198) (lf 3244303)) (node (lf 7969822190145161560200) (lf 20669825044) (lf 876643) (lf 3506497)) (node (lf 35736342700049) (lf 34638576148511) (lf 8523735147) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 105564391079976) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289447) (lf 1053962173398220994) (lf 1153060609606910172)) (node (node (lf 85772108734596) (lf 17047347326) (lf 85772108734596) (lf 85772108734596)) (lf 16040452263) (lf 14832853147) (lf 3195163)) (node (lf 1286173) (lf 855784546461073558) (lf 13208400242012121219142) (lf 3375445)) (node (lf 2617548835) (lf 140200686117023) (lf 202317522370608) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 12886007872) (lf 1409359877) (lf 1409359877)) (lf 2751766533) (lf 175926222913568) (lf 137454121795762)) (node (node (lf 3288473613) (lf 102266795671606) (lf 3288473613) (lf 3288473613)) (lf 102816082665643) (lf 14027440332) (lf 1153061708313116862)) (node (lf 118209782210711) (lf 106114751783085) (lf 139103053766813) (lf 3391789)) (node (lf 2214846487) (lf 7010609527555859234970) (lf 7181459499) (lf 3473761))) (node (node (node (lf 581639) (lf 94568200896536) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 811075) (lf 2056315)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 52232641372183) (lf 3416479)) (node (lf 88520954912905) (lf 3959840787) (lf 140202699579551) (lf 3359035)) (node (lf 14966841503) (lf 1135012671898730652) (lf 8389501005) (lf 3391851))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447494) (lf 2686984) (lf 16846250171)) (node (node (lf 1946361877) (lf 15436636262) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 999917328870719638) (lf 3391763)) (node (lf 50031738724379) (lf 11437512784544503578662) (lf 15772475619) (lf 3227975)) (node (lf 87045020344130017658339344) (lf 69823216672815) (lf 69826438291503) (lf 3228023))) (node (node (node (lf 112711552966797) (lf 13892911144) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160357) (lf 14832771277) (lf 1153060608667254972)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622125) (lf 9224371956933029675162) (lf 3490077)) (node (lf 10478164980977407000588) (lf 101717107875993) (lf 131407277777123) (lf 3490133)) (node (lf 6644129827) (lf 140200551866543) (lf 974947) (lf 3473791))))) (node (node (node (node (node (lf 1204357) (lf 10469212167) (lf 1204357) (lf 1204357)) (lf 15235080355) (lf 9371810785588751548590) (lf 1007667)) (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (lf 8560118009301034123428) (lf 14832738445) (lf 69826438225983)) (node (lf 84022336846697872777953286) (lf 35737416605737) (lf 8389369947) (lf 3227943)) (node (lf 121506572230797) (lf 12953526425) (lf 131407143526567) (lf 3473751))) (node (node (node (lf 10000343173) (lf 1695879) (lf 10000343173) (lf 10000343173)) (lf 303109) (lf 141300197728433) (lf 7986798647)) (node (node (lf 10805715085) (lf 13893025846) (lf 10805715085) (lf 10805715085)) (lf 837765199746654370) (lf 679955) (lf 17249050817)) (node (lf 18143619751945) (lf 106114751733905) (lf 1135028616763637916) (lf 3391797)) (node (lf 6375596055) (lf 9224227823600260169882) (lf 16040943787) (lf 3391845))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 88859811084653856798556166) (lf 13691822274) (lf 8523833451)) (node (node (lf 10403094675) (lf 12885549120) (lf 10403094675) (lf 10403094675)) (lf 6936768500368374268044) (lf 122610110882003) (lf 3383707)) (node (lf 119307817394313) (lf 12550824083) (lf 23623090268) (lf 3277119)) (node (lf 2214846489) (lf 35738356244511) (lf 7315497005) (lf 3408241))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 10920688686960707141640) (lf 1794253) (lf 208915598884956)) (node (node (lf 237589) (lf 14362001487) (lf 237589) (lf 237589)) (lf 11879702695) (lf 6241869907) (lf 3326231)) (node (lf 87421711769747) (lf 100617327796375) (lf 23891640418) (lf 3457353)) (node (lf 106113677893785) (lf 106115691405487) (lf 1144045712696983758) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (lf 2751766563) (lf 9371806279240076607646) (lf 13651140118577370775602)) (node (node (lf 1433735) (lf 13087637548) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 647239) (lf 14093884496544365527102)) (node (lf 100615582834835) (lf 4362477613) (lf 761885) (lf 3408169)) (node (lf 8117288054694580748428) (lf 11585104751532957909018) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 11074183301) (lf 15436144742) (lf 11074183301) (lf 11074183301)) (lf 94569074278532) (lf 9445602264933595545760) (lf 17248886969)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 26941055131685) (lf 6241804309) (lf 3227907)) (node (lf 1261025489527668744) (lf 1466419) (lf 8523604059) (lf 3522869)) (node (lf 12819112095) (lf 103916399599773) (lf 8389501035) (lf 3539301))) (node (node (node (lf 2751537157) (lf 126454038577176) (lf 2751537157) (lf 2751537157)) (lf 127004935774371) (lf 6912925767) (lf 17114833147)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 8707709974640019669132) (lf 119311441649815) (lf 3244301)) (node (lf 7969822190145161576596) (lf 20669939732) (lf 23623073824) (lf 3408193)) (node (lf 35736342732817) (lf 69823350956087) (lf 138554371817676) (lf 3506545))) (node (node (node (lf 9887797112474236461060) (lf 94569274638376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 92919941079177) (lf 1794243) (lf 141304224768189)) (node (node (lf 85772108734610) (lf 16912449615) (lf 85772108734610) (lf 85772108734610)) (lf 12819226795) (lf 14967087323) (lf 3473689)) (node (lf 120409073868947) (lf 855785096552530070) (lf 23891640356) (lf 3195211)) (node (lf 864779649745649808) (lf 106115691372703) (lf 24696963180) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12482723847) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020234789) (lf 175926223028256) (lf 1859795)) (node (node (lf 927837191354318982) (lf 126455380754476) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 1695943) (lf 1153061709118554334)) (node (lf 118209782161559) (lf 3288670225) (lf 8389369933) (lf 3522857)) (node (lf 8117414157133615890572) (lf 105015911276715) (lf 1925227) (lf 3375457))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 56627600613411) (lf 1597507) (lf 17181638840)) (node (node (lf 1543675923) (lf 12482895930) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786243596) (lf 22817767444) (lf 3318163)) (node (lf 101715631349911) (lf 417811) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 14966579355) (lf 139101174472877) (lf 1024109) (lf 3457383))) (node (node (node (lf 2751668233) (lf 94568469331996) (lf 2751668233) (lf 2751668233)) (lf 127005875298467) (lf 2687046) (lf 17114816747)) (node (node (lf 1677893651) (lf 14362001475) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 999917878962176150) (lf 3260687)) (node (lf 1269787) (lf 1499191) (lf 811043) (lf 3522881)) (node (lf 2214797329) (lf 69823216705591) (lf 8523735143) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 11274838056) (lf 112710479126669) (lf 112710479126669)) (lf 128105521160359) (lf 1679437) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 14967070931) (lf 3244315)) (node (lf 51129237069845) (lf 106115288719529) (lf 13208400242012121219110) (lf 3391829)) (node (lf 2885984291) (lf 105015911309487) (lf 24696963120) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 1105987) (lf 2483101701) (lf 2483101701)) (lf 335909) (lf 106115691421873) (lf 8523800679)) (node (node (lf 2214731785) (lf 105565330604086) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 14027440272) (lf 1148555359906676926)) (node (lf 6715326495144419672198) (lf 106114751783081) (lf 139103053652125) (lf 3440941)) (node (lf 4228128799) (lf 9224227824150620029098) (lf 109412288176133265261609002) (lf 3490145))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 30239724199971) (lf 1614019) (lf 8523849851)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 130303739125901) (lf 12618104422856248672326) (lf 3449251)) (node (lf 101715631349909) (lf 12550856883) (lf 1004422578034032798) (lf 3391803)) (node (lf 1318945) (lf 1135011022429847708) (lf 8389500973) (lf 3457387))) (node (node (node (lf 92919001325701) (lf 10469531676) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 876621) (lf 16846119099)) (node (node (lf 1946361877) (lf 16912449603) (lf 1946361877) (lf 1946361877)) (lf 4228243495) (lf 14564384921) (lf 3211543)) (node (lf 10404224882845128286226) (lf 11437512784544503578646) (lf 15504007331) (lf 3342663)) (node (lf 88521357631641) (lf 69823216672799) (lf 110621361574202983892762670) (lf 3252619))) (node (node (node (lf 253969) (lf 117659019165736) (lf 253969) (lf 253969)) (lf 128104447385737) (lf 15906513101) (lf 2089087)) (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 3288719405) (lf 1810525) (lf 3522845)) (node (lf 10478164982626875768844) (lf 12416639145) (lf 128108608643239) (lf 3539285)) (node (lf 11208532131) (lf 140200551866527) (lf 974931) (lf 3506559))))) (node (node (node (node (node (lf 1335429) (lf 10470088732) (lf 1335429) (lf 1335429)) (lf 12013887651) (lf 9371810785588751548574) (lf 811091)) (node (node (lf 1433745) (lf 102266124582956) (lf 1433745) (lf 1433745)) (lf 8560081976655523119240) (lf 15906480269) (lf 14093884496544902529118)) (node (lf 84023517438318590189256710) (lf 26941055115281) (lf 68725718605853) (lf 3309863)) (node (lf 88521223348365) (lf 12416524441) (lf 1071984270166999238) (lf 3490135))) (node (node (node (lf 11074084997) (lf 14362001415) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 141300197630113) (lf 7986667575)) (node (node (lf 11879456909) (lf 117659958689846) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 14698602707) (lf 141304291885248)) (node (lf 1261025489527685140) (lf 797232803100295312) (lf 138553297830044) (lf 3424565)) (node (lf 6375858207) (lf 106115557187757) (lf 9224444023324234498218) (lf 3424613))) (node (node (node (lf 13745036271621) (lf 10201194520) (lf 13745036271621) (lf 13745036271621)) (lf 88859811120685952352403462) (lf 112163408068740) (lf 8523833435)) (node (node (lf 12013707411) (lf 13893107776) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 119311441748167) (lf 3211529)) (node (lf 119309428072601) (lf 837769598262853778) (lf 193520355475488) (lf 3309887)) (node (lf 4362346527) (lf 69823350956091) (lf 68726792233005) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 1333091880732508196) (lf 1925325) (lf 1711436586065690716)) (node (node (lf 172037) (lf 14362992726) (lf 172037) (lf 172037)) (lf 12819243183) (lf 6241869851) (lf 3375385)) (node (lf 102815008792731) (lf 105015642742935) (lf 195720318304292) (lf 3490121)) (node (lf 106113677893777) (lf 106115691405471) (lf 1076488969238724782) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (lf 2751766563) (lf 1581121) (lf 2056419)) (node (node (lf 1433759) (lf 11543371820) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 778319) (lf 14093884494345342271550)) (node (lf 118207768879251) (lf 3288702993) (lf 8389369933) (lf 3424553)) (node (lf 8117414157133615939732) (lf 11585104749883086422042) (lf 1071983720075411622) (lf 3277151))) (node (node (node (lf 13221798021) (lf 16912449543) (lf 13221798021) (lf 13221798021)) (lf 94569275629700) (lf 9445602264933595480224) (lf 17248755897)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 11068262641749675245580) (lf 22817767506) (lf 3252619)) (node (lf 101715094462613) (lf 450611) (lf 8523604055) (lf 3359031)) (node (lf 14966595743) (lf 139100906021037) (lf 7315742765) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 138548666662936) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 98531217821735768159698950) (lf 16980599019)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488437388) (lf 122609976631495) (lf 3162383)) (node (lf 7969822186296669536392) (lf 169328146415636) (lf 1859683) (lf 3440961)) (node (lf 2214830097) (lf 69823350956079) (lf 130307833036972) (lf 3539313))) (node (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402149) (lf 1925315) (lf 141304224653501)) (node (node (lf 83572884127876) (lf 16913129596) (lf 83572884127876) (lf 83572884127876)) (lf 16040452267) (lf 14832853203) (lf 3490073)) (node (lf 981871590655615122) (lf 828762948696850582) (lf 1892455) (lf 3244363)) (node (lf 864779649745617040) (lf 140200686117047) (lf 202317522370608) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 12483354682) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 1441187619047604256) (lf 1859763)) (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 1827023) (lf 1153061709118554302)) (node (lf 100615985488019) (lf 4362477585) (lf 8389369885) (lf 3244331)) (node (lf 1302559) (lf 105015911211163) (lf 7449976939) (lf 3408225))) (node (node (node (lf 188423) (lf 85772107743256) (lf 188423) (lf 188423)) (lf 30239724216359) (lf 581699) (lf 15571026104)) (node (node (lf 1812111379) (lf 13893058618) (lf 1812111379) (lf 1812111379)) (lf 130304007577771) (lf 1761367) (lf 3326211)) (node (lf 119307817394327) (lf 3959873587) (lf 140202699612375) (lf 3506487)) (node (lf 12819095703) (lf 139101174472861) (lf 893005) (lf 3506535))) (node (node (node (lf 79790579942186610048679940) (lf 100066027552796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875364007) (lf 22012280840) (lf 17114816731)) (node (node (lf 1946329107) (lf 14362894422) (lf 1946329107) (lf 1946329107)) (lf 4228259887) (lf 972895731106496662) (lf 3293455)) (node (lf 32437673631771) (lf 65425170161703) (lf 7181492323) (lf 3547567)) (node (lf 4362346521) (lf 69823216705583) (lf 7449927727) (lf 3473779))) (node (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402121) (lf 7315628109) (lf 1153060609606779068)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 14967070875) (lf 3277083)) (node (lf 51129505521685) (lf 106115288719513) (lf 13208400238163494748198) (lf 3424597)) (node (lf 6644080675) (lf 105015911309471) (lf 24696946736) (lf 3408255)))) (node (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 2751766533) (lf 106115691421857) (lf 8523800663)) (node (node (lf 3288473609) (lf 12214362166) (lf 3288473609) (lf 3288473609)) (lf 129205167038635) (lf 1728595) (lf 17249067261)) (node (lf 7895918115861830975622) (lf 106114751766697) (lf 138553297944780) (lf 3457325)) (node (lf 6375612447) (lf 9224227824150620029082) (lf 16040960235) (lf 3514795))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 56628540137507) (lf 1630403) (lf 8389615723)) (node (node (lf 5570224147) (lf 139650460008506) (lf 5570224147) (lf 5570224147)) (lf 130304007577765) (lf 12618104422856248672278) (lf 3482023)) (node (lf 119307817394325) (lf 12282388643) (lf 1144036915530023070) (lf 3440955)) (node (lf 35736342749213) (lf 1564735) (lf 7315497005) (lf 3285391))) (node (node (node (lf 92919001391241) (lf 13087506460) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 12175328519692063703106) (lf 2072701)) (node (node (lf 1677893637) (lf 16913031292) (lf 1677893637) (lf 1677893637)) (lf 7449468967) (lf 14564376728) (lf 3227927)) (node (lf 10404368998033204142098) (lf 11437512780695877238806) (lf 15772442787) (lf 3375433)) (node (lf 106113677910173) (lf 96114251527134608856825886) (lf 140203773485287) (lf 3449251))) (node (node (node (lf 385055) (lf 126455112319016) (lf 385055) (lf 385055)) (lf 128105521225897) (lf 14832738501) (lf 69827243663455)) (node (node (lf 47832447000599) (lf 139654889193596) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 761947) (lf 3178785)) (node (lf 88521223397525) (lf 12416639129) (lf 131407277777095) (lf 3359063)) (node (lf 11476967587) (lf 140200551833775) (lf 974899) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2267038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295439287290e5618b431586bb0d7e1b043b087a90ef6116c53a8a7b008a034407280e110d6214403d814f0326280e0648a46871f0cc447988350416088c10e889911060e3c1a680d101ca0384435885100f60b34167819505c60c84501438f8e4e246c1c74a81870e1b1626e8636871f088c44c820b06621c8c39586c50d821cec3bd838f10d629e60728a7294ab193432988bf06620d2c39287290d761afc3b087a914aa15a42a888fc920b193453888cf0c9e194c45f88e311e60cc453c80e501c221ac42889050cf60ee444c822306961c9439486bb0d7e1d343d48a750c660e1c1bf8883115a0c141e0841294eb29d444c4a798c9a193c32988bf11c623cc53c886b120a19ec1dc889904460cc453fc34d14fb1cac360877b0e521afc3d48a7b8ad2181c2594a798c9a194c53c88be94e319343278653117e238c47986a514e221ac0728a7986620d3453bc72b0f3e1dec5394a758b7228ea539c50d096929c648283b70cf529be186841a94db0dfc1b54a6b822a0db2534c3bf06d5299e1c28a6589ba18d2531c1cb14bd298618989b494bf01540964a5d83a2106a52dc3b50d4a19ea52bc6530c9a22fc19888e311e6295c4e7438f877201ec16682cf051e0be41c7841b02aa06f40c84a5986f60db252bc5cb126a226252ac64d11e6193c30784550896294e2c5858705e617a2528c0e10965293e1db81e50cf6121c0ca413382660a0a526c24b06d5085e10b826a949701ec1674a4985d6080c1544a47836205c2377c79f0ddd291648d86ea948717d422a85d10896163a520c3af053e0b3251fc11506dd28f6312823b06b528ee2b2856d0aa2088c10e88950b2221b251cc087064610342184a378c860f04331892308251f9e01b803906bd1e963d287e7146b159c3008662946708ec133497b8c0a17fc4bd4a31923e104a517c39d073619740d8816e92cb075c4b28662945b03841a9477f8fea1dfa117c33d07c60e7a115c22b000e08ba515c4830b4211ca062c0c5145313cc0b74a2783d20c941c08430944b02041f087458daa1efc3a24a23835e28860568094943f044404a4a1d837a105250dc3cd08251fce3f987f50e4528662d1861a8ed702b417480948d531aa43b5845e942f1754297868c942b0cc41a54a138aa2159a508c7e30d55283e31e8662941b1f7c3f54a0b8b3e17a417a82ef0739282604f809d0831281e13081f3048506d60da84f70a7d281625084be9407077404a4a0181c20d3430584b28d1f154430e85748d1b1a3c2fc868c93ff19241c549fd8bfe181434549fb8c0218144fcc56913ef245c1a549f585e60ba414549f38fd61dde3ef877693bf0c7c4ef49f18c420f541ae49ef8c0a19924f6c9e5012a27ae0b383f7073d279614d89e493d317542f649678d42259a4f3c98b0bed1db63b6845e93cb0fd41ce46fb8d821bea4f1c69f0ced27861fd83fd0129277e113828293bb0a741d149db8ca6196447f49d9867a0fdc1b643e787ca0f9a4ebc52f0d1526de1cf83a3035a26da4eac3190129274e1d8867693a30fe41b64369849e0fd41b449cf8c9e194423949cd876e19da4e5c6a1085a27261f883f30129271e14581fd05192716285854c93871a9431949c187c60db24dfc24f012926f649e84b293771a7c31849b9927a0d424dbc2ed01291be63f486f8936b106c4d9c97f06a5256e39286bb12b526c62d484fd0ce526be3268672935b19641d249ab8c8619924d4c4ed0ce5269e3e587ec934b092c19f836e93471a9431a49a187de1a5a4cfc34f133b245c2b443e787ce02524cdc7a90f961de24ccc24f132f0fac1b8499585ce264e0d6809493231afc39446fd8d861bf23bac7750fd21f1238fc7cb0e3d263e18e8094931b17dc2b6898b8f8a1b8e3f487a48d6b1ad437146bd8d7a1e624c4c3850c6d261e25084b2930b154446549838dba1bce3f186f28e371fa438d49818a9a25764ae8774924b24943d2497f92121d324bec31f05051e9e3ef87a6916722cc40b801492f7255420949798d0e25de4a7879492eb24743854973836a05ba4b8c1270e5f1cbc3fa86e692df020422f86d10fc61db24b6c4710a4925ae1b5836f036e047a4b4c7550835259e326867492cb248c20d49638ea61e763cf879c92c3151c4afc7e712bb1fa43cb495b8e9a106a4acc9210f89255e4a787c292ab1a244a0c9410fe51ece3ef87b28e731b0c39c49538a1a07442a349518f46253e3fa87f2929b1ecc3ef87f8929717542f749498ff21cce3ef8732928f12fc4a2c7f912871f7c3c149418fea1d2a396c6c30e5924fe39287e90dd124f6495872a92770e1431949398d8a127c3e8c7d10c191d7603982ce8db31d7435cc0810d721b6249bc215069524d6111834a9267080c12e4931843a0d2a497c1d7082924b648687ea92571b043bd492986620d320ffc2cf059607fc154492792461052492c7e90e99248e3a689218fd21f9a3d7c7f50f5d247e3a5891d8fea1cba48dc7df0e9d01a60be817900d205640ab89198002020435587e30da11abe00086ad8d5e1ab248bc729122b1f2c3d44913865e0d323aac6c30ea924463f48774921f000422f86ad0fba1dba486c6bd0e4d242e321866292131fa4392446f88de0052483c23b0aea18241ad49058a36147423949038482175c2ba4531820614c41e584bf0c160d72480c30d0825) (q (ReplayFast.packedGroup 6 0x1f2641487c88f7f20b43df47bd900e1ef23cfc8350f3d1e4640587908edb203c3b64473904a11ca21fc043087d10d640e84348fb30bd45a647d7808224ca228c49508a1114e24a84528e9320943a4444f891a10dc2274473903e11ca009c01308e50026004847280230044239401591be00523eac84500291f4e45080148f97230c00a47c991ae00523dfc8db00291ef642f80148f3f238c00a479190ee00523b6c88d00291d26469801488db11b400a443f887e005221ac43500291106220801488c7118c00a443d887a0052221c44300291ade3a486b68e131d2438446e58e921b92040c791010100063c880008d631efc35846298fba18a2382c7dd0e091b7e3ee86de8eb71f743ad47578fc61db2355c7e30d551b3e3f086ce8e2b1d5c38a47218eae1c8236dc7df0db51d8e3ef87628daf1fa436b46d38fd21b4a060c7e901811cf63f4873c8f0f1e7c3c347678f3e1d9a2cec7cb0b391eee3e587c88f6b1f2c3da47658f961d92275c7f509d518a63ed86288c1b1f5c306478b8fb2183236dc7d50c191b5e3e9860c8b3b1ef42ce46d38f761672275c78b09d5030636d80c081031b5c04046cf8d9e0202359c6d30101000635980008d631ac400046b78d6e00025a6c6910b3e17a21efc31307bd26fe1bd89be95ab188c56a4aa9806e2aa251cc085147127b619e89ec8a63189c2984a0b8932282a527c51d149d2d0e19e836c92071894481410b83ba042a503c035140d29062e48a4093cb0cf44f24369867a0da24f8c33713e1091e01c8246848700e41214105806e0412122c0390489177624885dc8a6b123c29a4057806a015a227c03b089d042601b8108820f00dc0834a2387f22d0a3b5c4990ed5127624b8a2280c700f40314061807a0182249c4930939126e249849a823f00fc08f4121807e048208ec03f023924ce175893284b7010412d4259808209622f3c4990bcd0976020825c8a7f125c29f44ab888212aa222c43d0889111e21e8446889310f422445e5893217922f4c4990bd117ae24c85ea8ac3110c2b04541892e150229ec4970a79114621f845088a710fc2294ae385de2b8a062c183018906d624b81b4969717545a4c5510ae92d1e5568664968b128407f84be94231b841d0c3a101011b760008a110db92d0e32c869c8d571aac0004b4180b60a0a59fc5ed0bee174c18a896e967b05040584b3b8ba20bda3a0c7570e812ce6391873b8fea1cea4cac0ad132904d61b5813506e52cde3048566966b04641b647d18fea1f42599c0d912311bd614e839c8d5b196c1ce440782be000435686f4880b101c0478404872f0e5c1624b3182360db2597c6130d3113c627884ed0d3126464c8834c965b120c24282ca8b47168c34c824f0c260daa595c00b007e000c01e80f102912ca61148282964f045426c4a0d916e2832592c33d075a2c82591c33d1643196c14f839c963f087441c4b1d8cb6167c34b4b1b8946243a58ccb03095d2c5e02986fe962b03440a546ff8102076c36787e10dfd2c4e043808508192c462ea88ba961f177c34b47458ba217d236ac63d0cc90f7e180831507be1d1404043a18f7e1b521cdc3a10c260e6a586c5d10b192c2e241851e96130cbc51e4b07917e14bc45c410b81d2042c0a64b0580f208a41664b038c0e15a2580c4a109612bfe24c84950b1926fe1b6836b022226fa57ec11502992bee56980ce95f3093c1b547278c7a1c9a57bc1e50a452bd61f683eb01292bce02080430b192bc6072883695df0c944c745a38d361a6424c86130b460dac12885e695db0ffc200809495d7017c0584ae98cca2b9e30184ae8a4f128426045238a4e11942914a0d902e0252393c727141a1992572c0f50a521352571c5a5054d2b86113829d05892b7e14e820895bb0cc41a84adb8c7a1a2a56cc07303c60652364c7dd0d912b5e2ae861a95ab11343c1c455097a1dfc3af46bd8d7a1e0a515c611088219dc33a84ef14552b4e0c7818b09de121428f499986ea2662568c4d709b2129c29f4acf91fa18944564acd91f2189c4564acb863e10aa564c34d158f24f425847718eaa105222fc77108bd2afe0708abe958b1a9c31a4ac3843a09aa560c12b148a106a3d2c7e90f492afe096893f06992af62d4867893270dbc1b682f1132527ce55789f30cc92aee32d822e957318542c74ab78f32153255ac0e102592ace25084b31563266c2b24aaf8a1612c254fc045153d2ab630184b095570cbc1a54aa981f603dc48c4aa7843a2a96197834e954708c41b74aa1869e264630584b08e2326443884a9f846209a254ec663153725642fb4a99849625aa54bc0ff0c4e0d7254ac44d0aed2a4e191831b01292a463d48564934f19843d4c9a70f511bc62da86628dd71f7c37546c38d861bc2368c6d101012a3e4848760951b1134545c5510ae52a2648b8350950f1d3c3998a3c950b01ec16646bf8d7e1c42541c5cb14951c3e3ef870e94c703745314a75877e0db24b1c9630a9929c60eb845b0832246e48d876294af04641b7476f8ede117a52ac9810969294e2a88564948f193c326860f14a5273e08a84d6871f193447188f3139e0e3c2d485cb14ae2264482c72904461dee35f87a90ad91c962a181268d830df41b646bb81c219b60eb8126871f1934482866b0cda29c44678653117e238c47989cf0662194431d838f0696) (ReplayFast.packedGroup 6 0x15b42db8756987f16dc2d5845f0d6e129406a84b2987b23bc00980090022005261dc5290d1530e61e38b7e986f0ee441b4b6f8ca2193c424800916dd30d632786510c950c1e183826a954703d4551429385262222619c30906262222618c3dd07b61b42617c8a10edd083e1078566985b1abc5e64c2b8c8e1a2a614c04f03a604b25b7c8490c9e19445b74c27839e1532612c1d10829308e1e38b629843301c19b889e983f13fc2a34c1d892217d260dc7c10bb930663ce854a982f1104221861a982b123c2a54c138a121512608c4390965303e17f83c3082513ae25184ff0a5a13aa606c4a1094a302e36e810897db19240d28bec833f06740cf868a981312442478686980f10e421d87d096f719242998bec9673083c2aa8b030fa1166618485f70b5e16fc3ab44878c920f5c17ec5d90d11019e2cc88711102019c17e8838855b21ec156406790e2019c4378c07066e20e4439848701c20e3c33b83b7069a214c395879d16f5121e1ea8c07066e20e42438853039603841a6872b0f3a2d7a243c83901c221ec1a68b39090d301e41c86a50d3e21cc44181d71805301636d87f8980703845e8406780ce21c25eec5b70edd019e033883896cb0f1c34542ad8012004c008879080cf038403382ad10e524be1e38bb085fb0384156c2ad01c224a4484874d0e561e740eb8bd1082a152c441838f16c90ab634f892f1105019e19883790d4a202c43d87df10da038443a880910f22f7417c82fd086610c41db83bf07de214c441850d03961534033879506a21cec15689fe97bb0cc41bc86a5101621ec3ef886d01c22f743e7872d04460d425eec5b90bed1f7e1da8bdc8b3316643ef4c01843a29ea5cfc1cb0a1a2e7a5ffcbb50be91f7e45e87df109d2ff61988b8697f71eec2fa4bf98e0a091a5fbc5d50c3a1a1a5fac1b103212fce2d585530acd2fc625184ff09612fbe2e985ab0bdd2fb61ec868a97d701dc0ff4be992ae17ba5f3c97f06952f961df85d10d2d2f8e3a6890917c3087450a46a9856a0ac403682950d521b2a5efc37917bb10cc21683ed152516662cc8a7d81c2087453e835297b71ca435f8b8e94bf0de4319464b918e192a49fc93f14bd2f4649483c717a12f664bf841296d300245b44bd7806e00d4094477b8ef61ca25eac3b90e312f4e4ad8928925f0f1c497892897a325fc20a4bb99772135a3efc3310fbd2f3e10a89b4979b0f3c1e886b29797075c20d4bc98dc61d825e3c779122a15a25e2c649078e275a5e1c59f0bcd2f061b5836f036e030c08f4bbf914a004c00480110fa52de618981d716f12ef6250866d097e1b9e3bf86e696ef17d45bb87c69777262c2f74bb982362ede29f84d2973f2e7c2fa4bb58f3a1f325d9c64913ad2ec63248b9a975f275c4534bad8b0e162c17985e88b33166441f4bab81b2039c4874ba389be18d25d0c687128a12f25c6c7bb171916665d08ba31082166441d8ba9842a0c242dc898c974f12bc35b8ba589fe142422f4ba397420c4c58f8a150e5224243dd874d08260efc1e38851071e19cc34b85a91719250632483c7082625045cd4b3383b2083410d8b3297431a9434f884110a20f1c18984130e9a242458f8a14973f1f343ce854c973b176435949d78c3e275a5cdc61d0baa1a225ccc4510b151c9607f84a10e461cac3bf86ef12561f6c39284b0972f1d8c3fc4b6b80122daa5cac3b50e312e4e296853312dd2e4602781d502592e3e02a826a95732ae426d4b8d8ba217ca5bdc1cb16bd260e0048982951f129425847df81c2015410e834f151e116a37dc6a50d3e233a325c013002200243e542938cee194433d85cb0b92231c5bd80130fbd01a6284854c80cf1cac37d87230e7605e40be815702b6019c03586b900d2117c149864b0715121e1db867b0cee18ec3278651071a05540c781910052121c00880ee8b3321241da85988e3322dc38c4b8b96c62e263a68909126d2e1e070834c970b0cbc5c1c0e117030d34497c9090e9a24ba5bfc31308252df62dc856c96e3246c22d4b6d8eca1bb238ccb7b16d916665bd8b70852f16640008719052d2dee33b867b0c9e19442e5800893070044009876c82bf057c4c1810696f310643a78b778ec6015422d4b758b5217da5b9c31308312d8e182841294c7072c2868b6314c52dc633b867b0c9e19442e58b6f802600443ea4b6d8cee19ec32786510b962dae009801111652da600980110f792d9e2a787d096cb0efc2948698880f27fc1c6868b052613a42034b638dd62ada36cc48d0db2113a5b0c30d0bed2d7e286854c96bb29140964b5b85ce2d662068b57810a0c9a5aac21904d52d4e310835a96a321e443a8918969f06c40648120969b0eb403982c4968b0c0c2d6896e9643177c2ad85a693db0f8c1d3837708522a4c0888b42935b0c7c1c0842892670a74356801291c70d14590801091bf0cbc3fa834d12121cc246dc65d09f5235e19e83f91359234e1a2834308d9230e15e82bb0061228619983350d5d22360b383f7073521de19e83f910bf19641ce4845874e0c6c191881f87ce02540b3839a82db13cc32e816d100f0d0c1d147f5865e0d723f4c32f06b505b632e846d02da1f8e1a283a282db05b423647e185360a743a480948fbf00443e547dd875a27b23edc6271689005641880148fab200c3ea47d390261f4a3e5c81b0f95))) (q (q (ReplayFast.packedGroup 6 0x22ec2e885d5117e0e3c34a86970ce618d40dd84ed09ba14f25cac5910c652c461708871131e22bc0eb8cc508361d4c3ce854d09fa33fc2d48673071e2e542c88b110be933fe4c788af03ae17dc662c98f198a22ba5cac98f115e075c17088710c660df444d80e1065e0f345ca841899fb106448f87f497ff2ffc2a54ca98d2a1a5c29483bf195133ee294869499f3088c4da4cd783a2039420d8b9592fe0d324adc5b90bdd0b8666b898f115e0b8444d8313172a0ee442c893103a2256a5cac8870b722e52498c32f12612e565ca888699af335c2d4898f115e0c4c2fb87c512221b8c642856d09fa086438cc719110d335e4c788af05c2226c189867b0cea335c27e838f10b20f340e88ba392c61062531c91109610b86531883f06fe18d426e88b909422e8c2d48355131e22bc1898cfb05c219ec67c84fd0b3333b43cb42e1931e22bc18985f51172205445a85990f2a1e843bf87550e5a106c20981c703a207641708a2510b21acc30f852f07721b7c5028887020a0cd449b4599931e22bc18985f51172166467e854d0a9613f44d78b0699fb1d3c387874d1212263c4578815116222d40e381d103b221641dc8887042a24dc1a982d9066a0ccc07389188b33263c45783130bea205445888b50836104c0e381d103b20b8442c8a250da20ee429788870a8a13fc2cc4cfb931e22bc3e787cd0eaa1cb438a879d19f2106c20981d1077e21641dc8887042a24dc133832d18c133e633d867509fa0e3c66ec52f0a89298e4c788af03ae2e8c1898a6308361d3448485b9110e0ee442c821d198f036c1a94a63974616a466b8a6310b12e8e4c788af06262e8c4438cc7107e0dfc31a84dd11722ed442c85f717aa1f1427e8cea998f263c45781d70626331a66cc1d708312e8e4c788af172b0c4c2fb87c50dc608642b6498f931e2e543528cd910e20e0c5d14cd9972a29f441f4c8987e2179a5cacc8910e2263c3528cd90ef21ddc48a8799043a15b42d485b9110e2e541da84fd12ce2c1c2a24cd9931e22e425086a519b212cc27e850d01a221641db8a4f19ba19ea67bc4fd19db24442574c89931e22e42508ced0d4a164445d85510c46113422a8ad50ebe14a458387af0c9a3222679c5730f6e1ecc3c387f9097a272e3018c82931f1a944c78a67107d263e67686a5116e205c53e88710b220e0c45d855119e6226c67b8c9710b233bc66b85a90aca1e9c3e389e9117e272c4e4898e99af22dc33d86750a36147466b4cf7876e0ed442c8887065e03842868223069e33d649e84b499e733b42c888bb0aa2038467983b7076a2164443850d04462f1c25a4cf381c21a9445b881718e22164678c1cb01e7143452a40ed81da00140794c71870633bc6388af5131f077c4c7842a99df079c192843299db1a943198385070620fc53e887099d7244466c4ce9894212c425e89110f01339e17a85e699cb24245c34ce38aca33864cd84ae99bf03941a94cdd8e3219dc32785ce99b71f443914cd9894212ba543c313079a2a1c50d4cd78c9e2daa5dac50d03a22ed266ac1d70626015409686ed0dd61eec3a787990bea1064342854a8dcf12fc373812699a70a1414480ab00c13346326861a999f28f448f841896f31e1c3db4b7786262de45bb83bf0ba2175445f838f199b1a7c34b4bb58a9a2ed42fb4ccb8d3e18d2664c7650f35331e2fb8cc5996e106a644cc890d29330e660891f0fd133061e58cbf838e105265ec93d069932ee0de81529973075c55f4cb78f761d4265ac91d06b532ce17882f30d2d32c625a8caf933615b25aec0df136a106c00e8b5c994b0bac6524cad844a0d3a37ac3430de932ae1a28169073d32a620c8ca798321d4a652c203054d328e1bc863499430cbc1e6835c993f11344c38779193b1d9422a4a019212244450049c1867a270262bc21b18ad326e2b78592993308c45344c978a1a072c06e8a54824308ec51e85790f6a1cd2065c0cb0241287e1bb8af506d60db412b8a1e81f303f407c8918992b1df43968b8698eb01542da8c750c0215945e4845a99271a1c648c9570bd9323e10e8566991b283c4ac85ee991716d43344c898ba215ca643c9150fda198a641c61f0a5e1a1a59cc66312b217b2581c5b5043a198c496834a843f142c33287eb0f4e1ddc3f28c85190612bc2e085b10c1617f42528b0308be2ce410f86b6990b159430384ae9907128c2828c8198da199263fc7870e6d31f64ab85f492f325e42a24c7b8a1631bc3304c798eca1de263ac5b500aa31d263bc6a30c6531d6285866108b61d8c3f54c7386f20fbc351842c98e30de457a842c92930cdc1ea8a3d12922ec2637c7eb0eee12d2636c7eb0eee12ba3aec3230eb931ae25284b28387074c0e14c698a522b6a633c19b034a151a632c3c518ca10520e2c1c502550cee19d84a50dad0b6616f82d904cd31960cc838c87a7154c2b240fb866e03ec1e94c638c0e15da630c23106d5317e3b785550d5d3176402885d12dd0bf63ab8c3105fa25ba0e1cc5b12de070c1e8841498b70bfc1e7841298b31b8c488821f14f5315e368820d0d55315619b8a3c98a70f5434441d38622074c20d4c5187de0db2627c48f0a89313621c84ae98971f9c4084c49892217b2107c555041d311e5eb8c1112dd3116447880d111625ba621c0510259085e024821687a70f4c1ae4c4197e6) (ReplayFast.packedGroup 6 0x205445888b503f2090c0e381d703a2076441f84dd1172128430687050d661b4436486f30aae05743ab4705879e1764181868f98fa1a32306c5090b32304a0aec61f0c8e13fc2a287950efe13ac50280bb02b9155e25086450ba6320c3fb87fd0ff624443b387bb0bea0c4c22d84b30036015a17ec6451a1d090e2a587950f421e6448e894f0e2a1d8c12185d10baa22ec2ab823105fa21c41898563843a099a2abc58d09cb112c22a43d3894212f217ec23104a2226c31083cd13fa0d6a121c54b0f361eec3cc87630f2a253c3d7868d0bea0f3417c8313113621c4121804508b5090e145823104a21a3c45d41f9916a22c440a82e10d3e22fc05e8b07131e22bc26e883f03ae18ac17e84e50a5a14cc2b18b7710e207e43b289150f76116c2fa804505f20c0c14686d1041631020fcc61d03ae205445888b50ea21e6c3fd86830a9a1acc36885090e0a1d5c68886450aae0efc1e6889b07a61bb4118824306e207e407a860d095a049a2b9c4550ae61c4e3d7875e8ac722d4458881509ca14cc29785630ea21e6c2a685090d061b645c984550ec61f1c2d585ec8d070f3c18184188ac71d943dd84550bea0c0c36c44e58a6614bc2ea85d90ba61b645c985090a9a332422a42fd862e014417e85f50d0a29c217ec2fd0f8d046e2d58bdc817b30ac170869f131e22bc31b88bf023622ec2c888711a1202f40ec80530a961e6417ec76308b502f6170869f117e263c45786371856046c45d859110e234245ff85d306260f3c1e88815116222d405e87970f8a15142fb85b709fe25ba05ec98f115e0b8434f88bf102a30ac45a8bcd0c6e046c45d859110e20bf46848bff0d060c4c1e786e3017a17dc2728637023622ec2c88871043a15a2272c7050eb6181c2aa8563048e099c38587130efe1d9c3ce845508b6152c227804500aa06f425f883f01ea054205ec98f115e0b8434f88bf102a30ac45a8bcd0e0a1b7c3ad8637023622ec2c8887105fa34245ff86830ba61a0418983cf07a21f0c3e787c70f9a1dfc38a87630f3a152c2a281bd03ae20fc22a844f017a181c2aa84bf048e03d4134804502a102f63718815116222d464785b712de139436b84bf017a04125ffc313079e0f4440a88b1116a17d466c8bff0f8a1f1c5e686e30ec61d6c22a844f19061804322864712de16dc2b24d0986260f3c1e888150d0a17d43e787c70e2a1d8c68680531585046e170869f117e263c4578c2b079e0efc17e889b116e205c40a88b1116a15bc2ea861d08a6344c2948b0709b2134c08a811b0c3220fc1b58b77046221c412780951a12154404b8b9307a715d42d587b10dc60f4a689c61d0baa0f3c1e88815116222d466c86870c8a191c5ff8d0912dd2ffe0ec831717fd33663fe87fb0f3a1eec2a584110be930ae170869f131e22bc31b88bf102a22c445a8c2b10e2164445d85d50c3a154466c8317060634246888d078ff61ed42ba82311a0d34462ea8b9b0d1a19145c94d098aa216dc4f4898b0ac933662ea85f50f861f3c3e2894f0eaa24445cd868d0832180c6844c2b931e22bc170831305fa226c34f88bf102a22c445a8c2b19b217542ec85d31a2610643a787510ea61d8c3dd879d0bee15342a585b709c614bc2998d111a19344e170869f131e22bc45f82fd113630ac66c85d50ba617641898815116222d40e381d90d661d6c209874f0ea21d8c3dd84550bee113c2db89d71a1f191c4b74d0d8a5e342e36c845499b30c4c45f868d0a522c1c2fa87cf0f8e1d543b18cd9083220fc0de811509b20544225804508b130ae18987ff14131d5420942fd85c21a7c4c788af0c6e22fc504856f0b2221c418982fd0ffe1d5450d42fd862622fc1e68621102a22c445a8d0b0bb2174c17e8735123a1eec3a585f7083216dc0e381d9172630ac4b742fd8ba60c4c1e68621102a22c445a8d0f0d16275c299852d05fa343407a87f485fb18843b487cf0bee16dc17e8d118ede014c3ad844f08b1343e2e985d906260f343108815116222d4302867f0c8e0d7407a8d0d0f421f3c2a585f7038e07642db896e9a1b1d543968cd9083220fc0de814d01a22a9a685c8bf079a18842fa868d0d121f3c3e286030eaa244420c8d098a8612ba504c2e10d3e22fc45d898f115e0f34310881708a6340c50485d50c421ee43d987390ff22e6c34686050a520d7407a84d8941315442ea83cd0c42205445888b5120615d4118823b10e2341c5cd868d0c0a180c322852909b203d41ae87310e6a247448887650e9612bc22d850914122e4a683c7f70ffa1fec37187670f7615a422d85f504160114682c2f90505340e45f85d511722c1c50b844d0ffa1fec3c387b5097a33fe303857299cf156c30d4cc58c8e1a1a2b5c6070ad52f5610e8a12975712fc30189d6962313fc2848baa85c30b844388ce7172a18d445d8b11107e137445c844d0942115456a876119ee0b844388ce7172a14a42978cc49623263c45781d716220c344438a010f2e2f52673c98f115e2c44186888705c221c41c3837d107e226c0eb832f170e1cac3ce8bd58a9a13f42868bd510b11c9619780e10e4a2e1a662c8bf071e1a5434c86730b3e339a588c2e110e22c4441f8387172a22ec67f8cc50b5217dc680c7c50dc6294a67fc5f50f861ebc1c38b95117618d426e88b90aa2188c2268572998b0b844388387172a)) (q (ReplayFast.packedGroup 6 0x2544e48431035e1a624e5c50b095d1ede2ea87e50f5e2d223c6c52f0baa2d243db87b30f0e1fe44e584be822f045c1b6409b891e1aac357878d0a6a0f1c1c5841705a6026c3594d6783b210441c581f505a624626b2c1b1023d358e19f825506dd35860318150804b0534012815099e7160c22948b586e2186445a4b478e56243449587eb168d2e6619f843e94af162c6b0858c865309442c8832914ae0dac1b88617007e2e6252bc59114ae094417a8af317ff162c228c04308a12bce5ca82511ac1295e128859118562bcc2284a1983a214bc31e851312c127d650c85e88653094419484cd8682295a194c5910c6e35745ca825119e60a2414589f504a235842c584cd06de0dc419f833d084210fc5ff8229010a0ca26b0c6170ab60dac34885e89abb09442c88c2b0b12133430b836e99e7164431b84dd04a22bfc022803d19e613341b783710c2e0cb419f83bf0b1210fc2e8802700b60a1457a82f91aba20dc65c885a9abb35740e884170e9a357e4888a789abb2e7c4204cf3807a09442c88aff1856162c30786170aba0dbc1b58c17036e0bd402d809496d3218c5b44ba18cf619e43158a468b3316642a24a21889a187c2978cf30c02181c5d041a98352288227dc49f0c0630ec27d4c3d8ca6197461e4d5b85da0bc41044347802600440048473068e305a556caad0cc1356625986070ac9355e5f88c3e9a6f13f42a64c5f8aa6317a2d8c381064a0c7457a80950a3304441b845078ede141c69b40d786a60d2c06b80e30c0a0ccc4f786af0cc6141c28c85b08a07140c29685449aab178c1f886969aa7054c0d5814e9aa3084c11288a10d56353e06b834c9a9b0d2c30485689a97084c3574d4983ce077c04a46cf87de10b421586cf0ed5322627684f119121a525a2c09d0a9518fe1e58b450a02143c66445b38c7e16cc3314b458cca19a43208b449a8f0c9418e83830d462724216849d0d321a6c32a8b950bcd3516142828b004e01823d4c7a9141d350e109834a968b16ec5a24233846e08cc48c47898c4a1e243c287390f6a0d7c30485769a83182c26049778d1625dc2a34d3f877e104a5f4cb9b0baa2fa269ec56517932f2422a40bd817a22f4686c5b50a1634343348607152134ee5a7818e9a73164431b4d378c82199269ac50f0b7619a223bc6650cc611dc280876e9a6718f4398873312421fe4332854315b534c63a6890912612a762fb8a9b153a1f3c280850f0c7e1d546944d2f8626099a696c5b50ad934ae10e89fb043d349e31e8d269a53104c20d8cc1079207644b74d27865e2c0a692c7ad1a471cb44984d218622076420d4a87879a2a1c2ea831312f5347e0228d1d837a052235ec6bd0a89346e3da87789a330c2454d40df86a60d2c06f88a09a2f1b4435986ab1142034c1a64d15966e0d2a367c1ab035e1b3a05fc1e703be2bd405f4ac78a162b1a54dca9b0cd1344e2de86689a1f0df45ca4d0d8b6a342e28584af0ef21ddc48a87eb0aca18043304c6f889a1152563c0e118de03844f78665170e180c56345b18b621dba684c5b50acd340e10e8cd98ada27ec6434cd5937a0d4a667c5d70be9323e2d68c8e99930c0c5a2896f191f18fc3314c7d8bb2174c4b74c798942142c4f9496192c21992492c925082d30ae2c8858c97ff1a4417a840897bb31e422d4a6394c61e5a5d5c5b515392e0e3a686e316ef16d45ea4b2f8b6a294c4e2879d0f552c564908a0e960f02d40824a8d8c7a257c3324a8b8f3a1512349c115139e136430c869306d929c6330895f92be151235ec6bd0979246e48d8454931f18742ea8a8a92bb08742b649278c3e175454648b58d261352438c63d0de1205e50783cd124d205628586688eeb1a8c31a46cf965e0db2221cb7909850b861bc8c7307de1a8c0ef80bf952610aa05ec2e10d3e22fc4c788af14e2226c1e68621017a18b44ae84b7102a2c1c41f838710e20c4c05f80f519fa1fd40e381d90e6a1d943dd85f50baa176468540bf85c202f4583883f070e21c44c788af06261a7c45f86cf14e2226c1e6862d12ba12dc317881516ee06f40e381d103b221641dc80bf0e621cd448487650f7617d42ea85d90db211640228b15154d02fe0de883f065e22fc31084b7102e205445a87e90fea28f4118823711761acc36f8107016602d405f87750d1e17442c486150aba135422181b500f203ac0c547758a52150c26a86150b12174425887750be92dde189832f117e0f343108815199e10643a5874f0ea6247438787630f3a1fa42a58237158614cc0298d0c960f29c444d832f05c21a7c45f898f115e0f345c1497192e21fd2538c98f115e0b8434f80bd117e0df41bf8871107e286e0708cd492bb22fc45c8b0712ba21c41898a1b11360dfc41f81d70d9525a64b487a0943722fc45c8b0712ba21c4189861f102e114440a88b1116a0f344a38d030e6622ec3f482310b1a1744347495d8c3e0e1c1be883f1136075c07f83cd0a961fd439c87a0928f1d3c3cc87c70ff2106434689d7038e07642ec85d30c8e25bc2fb84770a891e6e39b87330f0e1fe45d546cf910e0c341c3837f10e2226c197893712fe286a365cca708351b2626c84d715a218640dd8b308be725742a3455786d60dbc1df80f5128e1a32121c6cf0d9601b20fcc419196e17ca0aec4cd0b1502f617080bd0c56263c457869f117e) (ReplayFast.packedGroup 6 0x134437a865b0cb218b42c7844b08aa1a443b0462d85d217a2268c4fd19da0eb4715829d059a089c440800d000e277453e884f0596211417c820103fa082c1a1800f132a0b9c1958085015627d45a686590746060c31684d10ba217d43e2869192221b8c58c44d18d2a163c29e84d11c3a052a316c6910b1218b4315815293eb21dc62684ab08a227d42c74e4594fa2102676c3ad0ca619e41d6829d001a38ac1658653059a0d0c17c8201000e277427e851d0026169c2e8861b093e33b2721ca7d10a133b62fa8ced0f892fee5fd8750989b0dfc51f4a33989a03643554975946625d45844e4184ce159c118854f04111b7636e8b068f4b2dfc3d2874c9c57003400389dd075a01ec71589328e5f09343974d8585f217546c249d5801a2b8419089d49c7f0b2c16285a90416159a5c1ce291706233a714c63d173638a43fb4e3d9102220c6bd887e9c7738e44654a9d86262a7271cc89d1c422dda71bcaa7115138d64418be910fd2e0e5c18b7e9c6718f45cd4e318c7a275a717c32f152d38b6228858e9c570a74006800713ba0eb41a1807b00e6004c1f389e10abe201c32d81b30fba102c6ad82f50582169a714c6e31ae1389e4678a21119538962e585c90025384e43e8e1310fd388e2b687a30f5a253c3968aa7175d2d361738b4c9c430cbc6fd8a3c969b2114205425383fa080c1298b4d103d387e06d81c91369387626e84509c3734c42094e198d3e193470bc675090619da70ac05308b1384e51088829c230f545a949ef921224844f7834c92db119c4b640e381c622824eec3ad02d6197446989dc9aaf03846568d57069d383e18a830117253836381824690bf0fa442f4bbb8baa2eea705c2a3100d38261c280ee9c0f05ac0c84e0580f20b3a701c9111541201e32d88068d5b1684356406f80de0652700c445006137fe28d867695bf086c10686ae8aff184c30c86950afe134a397c3430aba089c56f412b82561cbc1b04dfd843a1544197862504760d7c39886e30ad137ee39c87ac994318846504df986fa22026fbc50d01ca128456448db82d6236a6fac38100be0522644c6571911303621c8c0c9abb16446ae4cc98cb2195432b8b6a92bf142c31e86650a5e257a4a3c52f128d312618b8cc8967f312459f45578c3e155a3c4c6270f1135a66b58d688983188c2604c058c3e301227dc5fd09f536c630f8db0991311c464440bf876602fa63ec49118f908ce01c8232920f189448340f9806e03e2090c62502412e4e2478b9299ff188c67f4a1786ea285a08bc00b022d0b861d982e0981b00dc6064c5d90c2317240fc3a9103d2d464048b5092670d0c49949939b2a264a6aec37d1ab92a660068a98999f0c046674b4186422d026f9c37d1a710ca61be832889d7191c275475d87661d7236cc03b0db12c8632a8b20930722444c14b6b916e2daa679c04119e530f632d8c3c88a7010c2294de391e600246f14df184060962388c7110695346e35c8ba499771544250844d0aee346c25942658e161d2c132841b008a32ea260c44d094215442b487a30f561dfc3b3892b0982115c25980f5008a03440a74def8f4615a26f6cced0ec137ae14f83a29bd31bec33b4c638b9219d23c4c35f0f121cd426087b518c5379e49686689bcb08942b44de391e6004c008879e9bc316d46814ddf8772172433d4ddd837613d429f4ddb879a33f267fc77f0f5e33fc2604dd987c60cf41b54c9199221a325a0c22916811ece3d987f91761355e1098d569baf16e46eacdc71ba7262c4f4496b9b2a25aa598caf5166202526e8c33d049e0fd41b54dcf867a02f25eecbdd095d3736297854a9b970edc28e867a9b930dac30c84d29b8f088c2dc8a129b8b1a941db8c7095970ed45654dc384a230aa6e0cbb11a0f15446834dbf885610b418e8d48944317545104dbd81ba29ca54cc00f153136ee254811909b536e62a885689abb357431b4db783b215326dac551152936ce64784769b6314bc4eb8603097936be4888a729b5b097400389c780c2271a6d5c0bd0cb20fe434b478b89821e1c3c54da9886610ac1f88d489b4f2f7425a4da5877222226d1c4ab0c3536863c387aa99f7174467d4a898b72088c5448a129b3f00fc6cec04106e1366e1a0811e8ccf199c3f587770f4e32126ccc5f90cc5365e34b8695037614f2574c91112422ba26cac03f00820dba6c9c24f07fe0daa5bcc6230c02180c2bb8b79098136462da8c871ae1363e1428027051536362c6858b0bc62bca54cc33f1531016e190805b1acb08a41464a4d867e293255dc0c91ac9285e19e83e307520db41b5824f0496285c18f8325012a207c0d88abb054d25662da850b0bde25643304d8b8c3a0f3c2ed868894c707442868a6297d318f42da8be89b131e642a24d8787aa2eca6c2c5b5191930163248bc5066e30126c1c4fd0ced3606464830d11251e36250878c9aff225c34f88988f1b188c297878d0baa08c42ab4d7d91960c3444a4d7b8b6a1ea46b84a1787523524214478d8baa187c5a4878d0f6603d43fc836d077e285a6bcc6e3142535de21482f71a9135d63bf8a049ae71a7c3194d718b6a284a6b7c62118621b44299868a94c7298c2a34af1876e2bc41a84a8b95161ff23dbc5b50c7a1eda6b6c61d1695045e1a081168f6f198430e87b6822f2bd408b80949ad7126424b86949ad3)))) (q (q (q (ReplayFast.packedGroup 6 0xd8646588cf0b6a0e6212ac5b50f49094e05783ad001a001c4ee829d1c56004c499855f0cb60efc12982cb0b4e0be442282e70ba20d8412a85eb10ee38ec5bf87510f7616d42f7425584a60a741d6800d000e2774009880702ce09543814361853a0eb4006800713ba004c40381671c5627542af8933146a02ba129c3ad1c560a74006800713ba004c403816713aa24cc1df80af06860d841f28873108a217c12982c5110621fc1058e2887cb08741b083ad001a001c4ee8933077e02bc14e83e50a82232c5c188771c710f96006800713ba16a41d68e2b053a24cc1df80af0686211442f825307c60f941f34aa7915238a445643e583ce15b43d6872d0f462a9c47e8e370c7a0f92553c94f123a2c2471988ac86c3003400389dd00260eb4715829d100e059c4ea89330abe02bc1b08a358a82096e43f825b041635c43d6872d1b2218141a5425b877e0a741a182c50412356c17c825b10ee38d21b0c0af001a001c4ee85a9075a24cc1df821d0f490d661b085ff06b10cae162820905ca0caa2a0c2390a812556394890d122a1fac51a454184a61cbc12a83ad1c5602bc439886f065e1cbc404887510f2157414e834303e200342da8541110619641ce83bf13c2025c4aa820b06961c8c486891d0e9e1fac20984150cc619a46478d990606190428a87f5033625ba4aac2c504120be411884130e961d3448e89211b320d6a2a0c32f0c7a0f343108817141e1f943f8891d129e1d543968ca106b61a240cf841312260d2c05a82df062e00845a84255875a0a741a1855d04aa082410588770e5e02bc11c85408fb318f44aa8b7e8a8316d45a6888287cb03440ca84fd058a082c16585a90cc21fac3d38d2c84a70f941d6800d000e277414e88450e5e38ac1a1885f015e197c0078541032a034407789ed04a6180431e8883115a2a9c48b8e3e84a70f940068007001e0a741d68e2b108a2774057865f0a82065407782cb0b52094c2ae8ced08fa2cf45dd83e70fb22b940584b3d885e10cc59e83e699db0f940068007053a0eb4715884513ba02bc16585a904a6157400989330b3e0f9c5728c87893602c2572c0450b1e112c57284598ec21162572c92115c90f961d6800d000e277414e88450e5e38ac129834310be02bc0f28d4907ca0bdc37a89330ba218ec23a82c504160b2c2d48c87154220e2643c2c504160b2c2d48aa110022144421850b12b219843f287eb129e1e9c5f98e3f1c1e17ec3434aa181c2142c33087f10fd61cb43bb8aa09777001c00781951c1210a25a6c63d190e15b2572c50b0cc1276e14e87a5077e1bd431d866316061fac30487a71c7d25d63f586090f4e159a492c3bf1c351c0e14e8e2b075a0b2c006800713ba004c4998b21169908e66f080ae827b0f3470d40af875a003400389dd053a38ac0578e2504722b841628881041607f4100813d05d222ac2d48b19070a07942148433077e1f6438188fb1c422f52381c58f08962f242b642e986f2376209ec3ad06860a7409e82e9073a003400389dd015e38947158239058a082c57085a9037a0efc44088cd062624942b642e9875a0a74006800713ba02bc712823905d21506596851e87332eec5ea42e9875a0d0c14e813d1c5608e4162820103fa082c570800d000e27740578e250b52003c0ca80d101de0ba46268da285d3220445582bf8ef62a9a09ec00d000e27740578e25119a0a741d68e2b04720b145708881040207f410585a9001e184431d8659187a276c596813d02ce0afc0ca80d101de0e6435382e909ba050c70e88f70c66164c2c7861f0a5e174464942e981a22334440863506fe04bc45584d505d2388a1ccc3430a52150462688ab05d2188455387f30d150afe1d68e2b001a001c4ee80af1c4a0a7411c82c50cb230f4596813d0732059c0aa89db0cb62b8444088cd03fa082c2d4817f163206f418988dd11da07c40068ad9012a0b4417b85d10bca17bc2b787c30f9e1f1427587550e2a1b8c620841904ce1c0c1e68246827b001c0078191032603bc09f813d158908e600383ad001a277414e8e2b015e38942d48343108a0afc11c888113aa059c1cd83a3132a30f44a5c483032108e646682f9075a08e2174c3bf079a276c37a4239853a0d0c10e823905d2099c72082310f4e08243e3855d11f62b944a588fe85d30874385870d123a1b8c5ea856711f6153c2fd8209046209543f488aa8473087414e8343077e1bd430789db04120f3411888ab0ac609543868d7911f502be1d6800d053a38ac1a182cd0596082c0fe822705f221146768881119a02bc47d82e915ca23fc4ba88ab04720efc1b5837f163329f44274239853a0eb471582cd041615446f783ad1c560a74166820b05960be4006800713ba089c4408845119a0d0c57288ff12ea22ac30e85d511ba20bc10087af129e2d245cd868d047218ec32287dd0b4e025c0098475172525d61e6897495cb196457242e991f60be417485eb09122b9643b839d11560efc4ba49f58966124e49e8aa68913196c32c85e8815f0eb4715829d0596122405784928aaf24744a78ca109a32b94345448999da0eb4715829d059a089c440800d000e277453e884f08920b2c10081fd068613442448013126630f440385a7164206cc2e88b4d11fe0dfc62688f7094214bc2ab44d1875a38ac14e82cd059608040fe820b09fa) (ReplayFast.packedGroup 6 0xd2c1a9860913fa0ccc19a801b0ace14b435b85b708bd24ce3e385f6911b0c4c2078355027a2234479491f89b212a408e488d8126024424b84990d3635ac32c84028a83125c23084990a8121de086836e90bf08541a94845904a024404480eb01d203143f083a2903f275c3008568900f20942348091011211ac2308413082a0be40e882c7059e2da403c87e08f4b350c357478d83b21ae215cc2b907451c0e1148e048de3209404880890e921f8411382c68bc30cdc70843a5892e12642f040c9867a194c234809301220e741d283b102de0324007825906e517ae28589a714a51796234846b092e118424c86430c7a2dac51188f28bc30fbc34d45a7816a0d7a2c4c32f079a2d4a2a0c3bf0782332434e44ef94ce239a263c305042a0ac2256c37d050911f619c80f706bd09d610e8bd50413245c50a41fd843a27dc5ea41818a3a146c0094141868605040fe86530762082413a846108d6231c1c186a50cea19dc2e7829d063e0e8c0c0843284eb003423e84ad04ea233a256c00d08fa232c09a8dd71111122671388c888fb0e0c3528252841307f40a0820904f719f432983b1068611f433c84fd0a3a146c256827b0abe0a8c2d38489073912b633e840f068611ac048809311d612b45df840b06c21bd444844ad84960df43c688e7189a21240eb80e114a911f62d4847d05ee23aa244c2f50bd511f609a85a9081e0b2c17bcdd314a50b2e44a8d7d0446263213fc5d504fe08e4140ca21112509fe2078a211b0109ee09a83b10ca6004c28d85cf0cf108260fe865304aa04d410442758ca609541d88343001a003c34f8e190cea19dc28d80130abe0a8c356859f100e186c4f086950302061425584c50c6218d413f8281190d095624c849711e61a7c34a4209881e07f41d8865302820d0c10488951afa23f4111869f1c3219d42e782a30d5a21dc1df88a917b22aaa104c1fd0762194c1a1800f04aa0b2c13d869f1c3219d433b85cf0a36157c356859f0c36082434a84ab098a18c413a863484f70d8444c420983fa194c1a1861b04aa0b2c1d8800f06c222446bf88991c320bdc33a86771456173c28d82090b3e12ac13d8695098a18c21b0c32f0657371c11189f685ef194c1a1861b0762003434f8e191ad6278433b8a2b0c660e8c104827d04f206040c28c8684ab092c12a42cb8762194c1a18885115a0c346e3869f1c321eb433a85cf0eaa34fc356425586860df41b583bf07f222641868dc714121eb20fec1fd04aa23320fec14111f623bc09a88971b8e1eb439682230686103c55588ab06fa092c1b583f9119a0c342dc88ff0baa07f212ac8ef026a225c0a088fb001a0e0c12986a31bae23fa129c3a919de0f9c6df42398b7207f62f787c50dc6371a0a0c55d0e5e09342c88aff0b1207f411c837d070e050444b88cd1156213c186832f03ae106c672874c828315741a1800d000e194c1d8861b02821a7c70c85df0cee28ac0b6801282830ec43298343028108e60fe855d049a16442c5858915fe0d0c00782390ca60ec431b861b172a3874263869f12d605065058140847307f4466872f112e0c342ae824d0b22162c69c8e1d109e075c0708cf8840315b43d387c70bd907f61c1855d049a16442c58589068631dc31b8e1d03fa131c30d865b091218b40438d4483fb15741268bfe828315741a186110cf213bc28e80130546201c2d385e1073a059c20541358a820492097c1a3024d049605783ad053a080443b8e2b04a6223423385e5028204bc17c8239077e1bd431d839b13aa0d541a1838905ee0b2c09a84fd09060b340fe836b06fe09540ce86650fe21fb439687150f760d4c1358267183a049401a809d05ba28946bd884c85970a741d680071c56080443b888d13aa094c09784670bca050411c83bf0dea183c1a1800f04160b341958483015a065416580ee85ef220c6c2887e85970dfc5a1813104b7164c31b41358cbe38f417c83bf001a096c09a819501a20d4c48687eb0de104d60d482e50269096e003800f01de09540de819484ab0d8420d874d12421bc2097c3ad001a0a7471582530402223411c83bf0dea18ec23388770bca05044ea80af0cbe0d0c1628b2d041607f471e836b06e60bdc04a812f15b20a74162820b059616a412a8aa11081095614e82c504160b2c2d489da825f001c007812f01dd08e61d68e2b053a080444689d510ee094c23380af0bca050432f83ad04b638f411c85a905960be412a88cb17d2233a15fc35301ce228212dc3ad04160b1410e87028473197c71e87a5047105061f1814084732e0c465420184a6119c05783ad001a0a7471583430402211442f8ae105960b1459685a9041617940a083bf07ce079c0ca80d1154e0afc11c4141853a0eb4715800d108a0b140fe8253059611f45968007001e35dc17b881f1a9202c40ca814101dd08e6441887f10de18f430e855114260cbc3d187ad0f4e1f4439687eb0cc212b4552420184a602bc1d6800d053a38ac11c891f12662654100822713aa0b340b3894a8403003448f83ad1c5602bc1298239126626544378873075a24cc17c83bf053a096c10082cd09060654068841313bb25fc4894933853a2b84162820104b5247e11c80af0cbe0eb414e8e2b0dea0e6c32c816713aa21cc4378883079a1c0c162820b1c791c0e17c8e3487cb2dfc1ccc91f1611)) (q (ReplayFast.packedGroup 6 0xe3418b83030042084c05b89188bdf113425e45eb877e28722f2c177116e150632182658b6a17aa0bbc17711e609941df83cd114a0cf447984e311d618742ea801b10f616d450787e50f5e0df46308b4884cb05dc479863d04ca143c5cd88eb09c622942da88168a1f1dc43ff426582ee0992271c01b10f609442c88afe84cb099445288f30b6a18f400d887b092a126450787e5129e2e6c6e188ea84cb23cc31081d71a6621243fa87e901ea08c400d887b092a125c24c8c2b11d62884473821f89ba13620bbc495092e126451188a504ca138c2a0841502ee189c47384a909b6075c087884882ef126424b8a23114a09942a08415043e2344410848b02ee244c46f890d03361fac280cc8b0a1e140462441778932125c51188a504ca138c2a08415043e0c344488303062e05dc64587e50fe2247439685e5155505de06881bd08d211ac23084fd02ee2da40b483ad031d15062a088a489c7126424b8a23114a099410f830d11220be432f84e28bcb00844688821091610543fa87e9016a066c2bec1f31231138e24c849714462294230846b0a821734230846908d610540e88b69075a006c43d86f10452201a132c8a50e961d3448e890912422aac489826508ef16d46cc42658a82008464788d11042122c3fa87e9016a07cc35784770c8234d43b7421f8a82104a0e2c079032504f6235846908c22dac24b849919920fa434e40fd89fa2af2071c23b1695037e1bb81e508510326071835280ab2b7c45080d90699006e00d8055114a032447786a50d3e231c47980d3862604f2064c055114a2344410848b0b6a032454e88c681930154452801b0d46349c47940558036032446386a511de01541d28ac71091032602a83a51092006c0648a1b11e5032634f8ac711dd015600d88d11042122c24b849911ce0324424821f00aa23cc34f86a3144623bc46388b70bca1404287831303ae25945e58bd30b5a1d34069876f12122b7c06f405591ce14bc30f80c91092087c00d88d11042122c13288c70d4a23bc10e85e50a02143c2da8c930bb2174c3ab80550f421f3c3ff854b033e2cfa02ac0551042122c3618715171e0c5436880fd038909960eb83130d95087e0648849043e23cc297826509c623bc2f28a7089c70324424821f11e614bc00d86a5118e0c4c0eb89690a8d09960648849003616d447786a50d3e231c47981d70a5e151c6758796843f006c24b84990d3e1a8c51188ef118e22dc1898bcb124626aa064c01b11a2208424582650c560324479869f11de179410f40c9894203244688821092a122c24c861f144214bc475860d0b0e153c307821d175222442b485990f461eac27e84ff09c61dfc3b3879d040212fc22d854b0bb2174c0cd84e7968a25ba271c5a90b6a23bc1dc867884cb006c24b849904ca23cc34f8a2311de22dc2f28331160509961bf80c90036097c412809301220224235861f12be23bc3528637118e14bc189821d12960efc1e380bd0762194c19e8cab073a0dac1b68ca50fc208c46f880f501d615f4132861b0efe127c25f43a5892a125c06bc4dd164d0326230846908d62da406488ef11a22084245821d0b6a255406b897506950326230846908d62da400d86a50d3e231c47981d10626106c3a6874f12121c3c10e89310ac6252c1a58e1f114a08c41df832d14da2122024c1c309a5006e024801b118e11a4235846101920efc53e8849070a299c473852f09422ea444885990a1a2da40f283b30859070e24a8091092e247a064c0c90036231c5338a7d10910326024801b118e11a4235846111ce14bc2508ba91122166427e850d0a162da447783b714b619dc2d4863b12ba25444eb40498036231c4798d6b0c9a23bc1d288a5065e18ec581401b91a22084245849709322234452801b11e61a6c5118d6b077e22dc31d864d066223bc5bf874b0e9a1cec4848921071a0e2c50a834d0cc6199464781f5043602dc2dd84e7121d006e00d80490626175406288910c3a1f6447784611282104c05e874d187a1b8c27140c592f62e242094049803617542b7888d114a0c4c12f8469012611ac23083bf078e02f419e80c511de30f40648df106d60dfc42480490bde16a433a83af076222445b482151c3d012644688a5077e0f1c05e833d0126097c00d856f018a23bc0648df106d60dfc424828f08c230f41e883cf0626208424587cf0f8a1c8438a86e30386014c02484e31122085415784c71c3e090a271c3af0cea16a45ea44c78b7e131a0e1c3131585031644688a5078e02f419e83bf003618742ea831311a220842458c8d0b7616b406285f50f9e138c3aa8715038609a4424823114d903162ea8c8d0b5a16ec1e883cf0c3a2344410848b018a25bc2fa84e38c7a1f0c3e2894f12421a1c2718664818b02745fd841a80370c4c00d863d1755006e475821d111a2294189846908d61184477801b077e0f1c05e833d187a03145b48e1f10920dfc319863506d60db426e857d021a368a062c88d114a0cf41898825012202242358461076232ac1cf839d0cea19dc06285a90b9e1f844ea870f126527561898461158601144b5c4451185006e446821d0626234441084130e9a1d3c484870f06960d4c561856306660cd44bd801b0d561764706494b8626104c3a887bb0e9e1c3c3a686e312121d2c4a788d11042122c10e8ac317de) (ReplayFast.packedGroup 6 0x220a4cac62311f1264e31486b2891711ac245864d139925d62d489ae92d30c345e546cd97f21b324b2c72b125629424b1c8fb0c4a22aa491c62510dd23ce479892292a321943118866926704f4499494b8e5224343dd874f0bea2f94209493390fe188c43e4927994e1052479c62511e5248e454862711e923be47788f6923f224c311889491e7188c45348ef8c4623ea475c223043a21b2473c6730a5213f42a441818f2614d200dc01b0301094e00d8252826b006c09a412580360492471c01b15dd237e00d8e2491a3006c6d440af803602ba0d4c01b035116c600d85b0918f006c6df48c3803637121a3c01b068d22de00d8a16822f006c08b48a580362cc2448c01b1741223600d8c70817f006c05f487b8036351a364c01b0d910b8600d82e090c7006c5ef48498036287a3efc01b0fbd002600d80088023006c008484580362a4a009c01b0025209600d89ec9043006c57a47e1803626523eec01b15d91e6e00d89e08ee3006c4e44749803626fa393c01b148d1c4600d89928e07006c56846f1803626da331c01b0fb90f9e00d83e6812b006c04a46158bfa17e4277c50b1901138e44e8627119112660c5819509e605c224bc3010db1125610e8d088917215c313886488d722ac31388f688d3006c59188e30012305a230c5a915610e962fe85ff07490576128837d1aba164419e8dd115e6057222ec5ab12dd0e9664a8a50872b1c9c1a5415d82ba0dba15bc3130ac632645bf42558bfe1c4413541f992c6106a0e1c5ff17ce106a09ec5f9025717fc58140938ca619e2048c3c70829012619e836e8037006c12a861d0c42198c475401b8092095415b88c70cfa04f4477801b092a024c048846b08c21264297812b11d6138c61585910b0e2294205824d0a9e183c30b81c3109211142508599180a13f428688b710c60ec46558679073a1d242e7805d01d6230a0e1c12b11d6138c452804901fe0adc4638255025623ac27188a5079a006c24a8499185608c40248825030b14bc3cd412b872a0122030c37d0c6d012612a82b7118e19f409e88ef0036125423480930122125c23088e700920e1c1d284dd081618dc26c84d3088a164408786190c2223ac2ea8d07125e22dc04485a90b7222441d786f5073e19e43a4816f030a2114114805d0061012647382550036126402480611aba23ac2ea85a9011334042f64061809216a44248255056e231c4688821091622941e681d7025617542f68c9103f21f0c3e68533062e0c0c4a7879d0d7234442a6845d17490126473801b092a125c277806106fa18bc024406191ce13bc12a82b7118e04ac2b785d500c204f4477884903ae09540e1808905f22e7c2fa811d10c61f343b883b90f3a34dc33c41c383ae04f4477801b012611ac448830d173e047443183bf0ee20f1c52688b7054e0cf41d8839c8113125c24a8dbb003621240eb82550cfa11a404481c3177218ac30a89c70e91185612a813d11de006c114828d1806008c45b83af059d070e0eb813d11de006c23484610c22300c45b83af0cf21bc4381852080c3006c42482b7118e075c12a8093011222941e68061038618ac08e82f91b5a351208ecbfb0831018615b88a50036212446381d704aa125404980910112125c26d84d301ea04743158005001e018412e828b05f2376a095c849092a125c47382b7118e075c12a801b093223ac2718c2b0b2222941188587079a185426d80f506b204ac39a8737123a01443b2879d0e9611542a586830a661b62277c849056e231c00d87e109de2e5447544ef856e231c27787e184aa006c1be88a5079a2e12277c2550baa0adc463813d11de006c2308c971a0e218c49788b7187a0ec433a42b784aa04f4477801b0d4a0e0c5ca88eb056e0efc5658dd711210e565108254856f0adc45b8255027a23bc352801b07062e5447585d51b810ade1ca82b70f4604f44778461187a205c2d486a500360e0c5ca8a5311d50e5609e88ef0d4a006c1c18b9507561f8443d8461187a205c2358343068a1d242e7831f159608a4141839500460b1215bc13d11de1a9400d8383172a0eac3f0887b08c230f440b867709fa11ac44682b70e92173c277831f0452127c141804517b90ade44687af00360e0c09e88ef08c230f41d586a5172a001415b83a3019a13be23585610c350ade09e88ef0d4a006c1c18b9507561f8443d8461187a205c47582550126022423582a705760adc1418061124e13ba446c13d11de006c1d58461187a205c234809108d6003c0a0816f07460a742e7487b827a118461e801b08d2024c048825d0fae003c0a0834302de0e8a412c8a504aa162446348178d4a0eac33a48078b6e2e4a3f0c13d11de006c35287d987560ba41f189c304e610aa12ac13d11de23cc32682548ee304f4477864d0ca623cc1e388b68b3b174c2ce46cb83b20c5c20d417783ca26b209ec01b02ee231c1c18495092e126409e88eb09c630ac2c88587114a08c430a85b5065e31dc4798621141e1f943f887ef123a1cb43ce85e10fd20d7c49a88b7077e03d444883a709b60c7c21488e7037a373209ec177118e1b2c2a0813c8d9716d431e85d5167104f609e88f28037006c43d45e580c20a0a0bbc5e511d605dc331c4e3114905de0bb88b70c8616d433187f10e5a1d543f2873b06622344410848b078228dc4898aab18ca))) (q (q (ReplayFast.packedGroup 6 0x17d460e841305b20d5c4c940b789c6254426e857b096e2e0c437880910ea193434f867d0bf617e42ff8567017a0f042bf894b0772214c0e88c250e961d343a9873b12121b8c3ce838d07160d341a58de5016e056c0ab817503ea1adc0c085489297193434f8e190cea17241a3457f8bfe23ac436834b061a252a2b3c64d0d3e159c47583af1c32275433a457b9376193434f8537094e15fc34a857b19a1159e32685fb0bfe0d2c394894b122a0c342b3886d0b522d361d7867493b7214c4ed886c89c72d0c5a684e317070874326869f0bfe2e7a5a6c13d08d52d0e437862710f92cf62e88b5295db360c2574a578c9a33324a8c3a5163e27e223bc659075a2bb20fec0eb182d01860ae81fd06fa11dc030895109ba1a4c166863892a301841d285ff0c2a213c32689bf13f20d3411180e5107620dc1dc86771c3219d428d88ef8b92237c00880090fa9018623b88ef09ba018434948ef8d3e1b161d284b98c2a213a23bc4770d8a185447789bf0c9a17f42fd85ff13f20d3411180e5123e25441dc86771c3219d427e851b0b5217242cc8d3d0972286a4dfc5fd0bf61cac394892b122a12bc4ba8564926736543ee87488d8b11dc34f85838c2a23ba23bc47704a216441be8df31c3a363223bc37d172a0e941be85911ae6213c12885ff08ee1fc4396834b126a082c41d82850632114452b41fd82ba0e942c186c503fa24cc42041fd8d8a07f44998b4c8d2713741bf86930c6907b604381ec92670dfc26e863508a61a4a0fec6c5074a17fc34f864d126620e44268b1f03fa16a433a83a5062616e459e8c37107524ce1bf84dd19951b163628932916b0efc2e885290d351b161d2862906fe1a7c4f046299096188c426458382ba0e945c1858310820dfc26e8ccb1731160e5c1815d0c521b145a6837f09ba18d408a84dd06fe1a4c2c188b518991b1634f89bf06fe2992314c35502ba19f42b78b83096e18a45a186c5074a17e42ff88471086213c58f834b125a36ca5a1c3a50bfe1a7c319837f163e2d0a362c37f0d892e0e5c18aa1954221ca5c1cb8302ba1a7c3268ba110fa17fc6fb885313f223ac1dc86770cea385c4ed49f98bf617fc4fc4ba18c9a17fc10e8b9e937f19341d285ff137e20e25cfc34b0626252a5ccc61511992e266ca87dd06d60db412b811101292e160e38d66970718545b5caa111012d4e18985f4969b0e9441c813d109d26fe189894b163e0d2a0aec15d159e2b341d282b709ba26fc1c38d38938f17f425749bf937e271a5a1c9f716712b3e567861d0c4222a24e3c8cf0c4222724dfc9c7110617f410e8313027a2cf447f886b17522ce444c87ad0f561e9c1dc872d12561f1c50a84af0bee26fc45f4aef95de1f3a4e3c62110de18842fe821d027a0c4c59e88ab10ae2ea459c88850f5a1eac3d383b90eaa24ac3e38c39095e271c2fb4b3d83a2070a566cacd0c42187c45342b790a2188441e415d82ba0ada316c05d004a053c3f0802d050505761d2815d1082233c30e861f1196232426e8df282bb0df41d28b3d02ba1374169c1150d92018603082cd8b22114a0aec3a5167a214455e8b4302ba02f41e383a5157a2cf45a185911a1e057405e825106fa35742e8832910a2200442186a705a6082c11184ad19a620ec3168079077217242d282cc85a717ec2fc85ff040215a42db85ab0f461eac3d3873b129e1d9c3e3838b0d1a116c2fa82d31697027c5c94b43874a37cc55e4b3d86fa26542c88251156237cc70e8af38b16163430b836b05ea2bca59cc5fb0ad12cc60e88bd0961b08c42258b0c95df1d545bf4ab190a2187c4254aa794ca26524f6c5830d910ade4f68ab10c6a2a9c26e82b693db27b43534aa18bf617fc55049ed95620e944f68abd132a137412d49ed8cbe2ac45538aef09ba045431b86c90b0631341b880490c32287405e84d5036a06ec204853f010e13b401281ed01d6053c011819307722bfc4f68883175235fa57fc87315eb2ea444449ed8bfe03ac0a6814f037a008c04881930e9a0ee448489ec95df2ac415bc5fb0bfe0adc4418aa1843a27e215bc5ff0c3e21f4464882711ca235410e8aa106961afc486874f1872373c15b4aa7874a2a9a576cad90cc52b9626e8ad1822a114c3644995932a187430f88f4957b214430e884c95630e941bf8aa790a221044008843108e20e42fd8aa1122a2c7c2b44aa18bfe1d443948b7f0d960d341a58bcd01b22b7a2adc5df0ab6163a54ec6a10c9a1b3a549c00b00061efa548c51b0a3a2efa538c3b7111922de1ba88b700823762536c61704a2162c6c78a1c948f0a3c1624a3787f20cf41b94a35849e0252515c5a91a7906ae0c78193035602940f74a1f87620e7a50ec3411731286e004801100261f2250bc011002600243df44958bf612524e8c33d13a125564aa834a848f1c1c1234a0f8cb20cf430d4923924621fa499c93311dd1b3e36789a094130fbc50486130caa0db41b584cb0d360bcc2f34a0b87de268434c84cb0a6e26642f384670b3e14844d74a0987de1a64265836d06e20cfc659825885cb0edc4a840ad87de31cc21580ad1412184c6ca836b05ca2292504c3ef13421a6436784cb1b3902fe05f886293db23ac1a549e18b2618ca4bac4fd12e9276e28d89d58b920ab24e4c5b5152236624cac99511f9271e05e89bf8b5213f404949b7827a) (ReplayFast.packedGroup 6 0x1dfc3ce87c7140a152c0cd8b3e817302e443e819912be22020ccc87d094214bc404887510f20dfc3828417017a192419883c7178a1ffc3fb87fd0e821b5c3ce838b071a166c2a585450332076468d441790fa14bc38284a10c1a202443a8879067a194c6ca89eb03fa21b4362830d077e0fd404a809709c6105c0e386b905fa275c3fe87fb0f3a1eec2a285f5132f174c5d244e38a5e1d2c3a9894f0f3a275c346854b0c8a191c2ec84e2817302e44c9c0bd12a32f8c61c4629978a15fe3ff87551871159e09b856681730dfc19e8d950c7202e429789510afe194c4f581fd1116203444786c509420efc1fa8095012e0c4c3068b7f0d1e1c143a587530ba6253c3ce89d70a96191c271c1c712dd07f6329833d026a198c27180e903f9138e03981e3026a194c56c818b0a3614740b484ab182e138c004457f8a5e0cf46ca8897026a258c314801513261d2c3bf8a0501ea15fc2bd814913b2016404a4993826a258c314801500f214bc19e8b7f077e0db407a8137140a06543bf84fd0f2a15124b1c0e901d600524a8c52f067a0aac182891f0d8a0efc4a5c4130e96248e3a6894f121227f449b491f8a5e237441788ed0f521d2c3a6877f129e2424502893701ea29d44fe47a9860a14bc209841b077e07641b685fd01ea35d205cc37f067a365447b86530172224c09a86630f5223ce07480eb0f911ea603981e315b2062c28d851d02d212ac2718a1a81730cf432989eb11aa23944138d9505560c1410a86c5077e0fd420980c5012a1d2c3a68097129e242449b835301720ccc4fe80e70d5614cc2ec86d08d8b194c19e8cab143e0dac1ce816b194a12ac271463992be187a314c33d021a05a4067857b15a5187e41388e511aa34aa30ac4a108fd17fe0b4818a8bfb085418287230e9624dc1a9841301720ccc0738c2c8bf70c145e74583842a160a2fcc63d0a1619943f8872d0fca253c1a5835301720ccc07386ab0d5e1b445e6853315b516fe06c8b848b0728544bf8c228b030654018851d088915fe12b83f506e515ee0a3856783c61c42271c64f19cd133608c89ed099912560228148891705a4067447f81ca298a234c5cb059d0e9644b83b310d10d5e03a819485cb00240098566856f15742c7422b88e611a20fac377015a095c4cb418d86f609441b8417584a216c20aec655161d01ae2df806b056904f612885b1051504ae23f851e815b07a40f0809480c3018409580ad02ba05d426e858302ea057405684dd074a04f42fd864d031a271c3bc89150aca15a42d4822312ce0ed448f418d89fa1434172867682eb0d5c056c3a502ba18a40fa8379027a05d40568a090c2a213c32683b7141505d61d2815d194607d209ec13d154e2af20aec175070a29940ae81750bfa08ac15b85910916138c0c68b43092a1eac49589ca831b0e141f7857b1aaa268434c858105d20dc401f8131026e04443678431012a14f442280a709da13dc0c683bc8af7184c32b8b8906d602142c0853d0d35138e15b859104562daa245c17506af0e1431a42b782ea0e1463b815c845705d41c2815d0bfa197c4e18ccb172a08ac5a1821d16721eac49584b3095e039427e848a845719346aa83ef13421a642c0837106d600fc0868131027204dc088833f0fbe10c404a853d0456029c2328e0108d905d60ae83a502ea31dc2c88b1f16721eb43d5872d12560adc42785fd13950ade1d285fd0bfe19345788aec82eb0e941c18379107220f415b8175109d0ade1d28383163e057432683a50bfe2ce44df87ab15e224ac33b84fd138d05761d2815d06ae137415b84e3109e142c4e38779122a343c58f8b3889c70e9409e815d06ae13742fe8b9510722c7c59c8ba90f5620ec49583b5095e13f433b867b0b962dba1abc3a5027a18d20aec15d074a2ac409e8b9509c6187c1ab44e38bf6220c1c7821d0ad21eac4958a79138e21ac25cc4fd13990d5e2fe85fb10fa08745d4856911261eac1da892b138e29e425984fd10ca03446ef8677149e194450d412b80c20e94351813d02562af44ca8ae5159d04ae1d280610d461a94095815d09ba12e20aec61502b904ae030812b074a1a8c09e86a50c6e164427183570afe15ec31089b68aff1a8c08a86c919e631341b88a1d084600921abc3a510a20d5c41c457b8bf2142c43785b5134e1252271c6370b220e9447f8881109e188410e88ab022a1b2459c844b179104ae35186a502ba2b342fc8df309c6187c095888289c723e443e8357892a16d43d4415d91fe187c47b413d870a0de415b40b78cae14dc34a406180c205741d280b7027a23cc0fa838709ba332c30a896283eb20f4312884c827b02dc2c8806102ba04f41ab81f5070e137431c41f586ae04f41d284b9074a12dc2b7864d03ea039406c80e709c620da2b3c0110fa9138e1d28801108617ec4fc8223042620ec35583b90eb219d42278a2a86af04f42c8869f15021b1216cc14d02a6044c02f809484ab0f24181841283eb17f42ff89bd069904f62c883a5027a0e1c6b9861508d5070e0f18094827b20f4313884a816f01840ae895109c602dc49181c3027a258a0e1c4dd0b2626ea05bc0b7154105d66928494816f057403080b70bf605d44e4888083031eec5a9417582ba0184271856f096e19f410e83130bfe0d2c12a81c30e52243401a8053038e1afc3dd874f04ce)) (q (ReplayFast.packedGroup 6 0xfdc0b28045017a033c324849f03da236447488f5066225442978bc5020a1ffc3fb8a8b0dca1d0436b8ba50b360e2a0f6c0bd066219242a886d70ec2116a04dc0c506f6269426e80b903f607b402e809b06d323d430a886683db1f2430a87bc813707ec062837b134a13740a48393017a0f1c0f6836d065a1ea405e8649037a005c2a8809b178a1fdc25086d6813713742a880bd0c92209c46a88b910ca14b429980e50a1a0da453c82130ee61df439d87d10eaa1bf4252809b02f907b60d681ed08110e4e062837b029207ec4d284dd01720cf46ca836d0e220efc3f080a507261ea63e487bd0acf14bc4bb439389ba159c018844508ca119c24084ab0ac2186c1c982cf04fd159e26e8ace86d313744328a790aa22f1a0fdc0c506f6269426e80b906d202f432483c70ace20ac46c88e911ea1efc19884a112a214bc5e280170f521ffc3fb850909fe1d0436b838d0716166c0fd80bb121d159e0628369017a0dec4d284dd0ace01743e48bc5089a1ff43c383d28acf03141bd89a506d229d426e81490ace07744e4840906c60b9c1418acf15db28843e44acf845209fa551c24f05050da61bd8a75067a0da455183f71b2a02524dfca75159d22e657688b9137e1e52576c95310c92b9602e80eb14ea0524567c1dd01292a8e19e8a5894eb017c0f18148937f253c4df41c383ba070a51ac0d11a3927266cf8a3506e119fe300867f0ae925de28681d112ee180c23f49bf8c922d923d4c8bb0f7e017432483c7029206f44bb478b8aa233842b440c58172031426e8488824b336c50a40c581720314092883311c223c44df8882846b03946fb860518f1049626e89c909ba049411a857792be23ea11ac4dd1442049641388e511aa23dc47a863d0a161b543f287f10fd61fbc4a787550eee1e746c58a0b1b6e17e436886b3041a086c56f8a33094a2aba062c0b90246031444188fd06fe137447c8125017a0d54198844d094223c44708833062615dc607841308361b2c1e286d107421b843d485431592039c06c8b070d56156411a8b790f151ea62508ad48aef113448d412591fa113419e812510d614340728df70c5218243d887810aee2a8c2934125871e220c47e844d07622b4c1df812511320c1410a8b630e961d3c3bf870f0a4e099c07a8231009104961c783b115a60fd419e888311fa113447888e11066049412c836f01ea149c4d38780818b02e406284dd1c25031605c80c50f5126463298b4c8f530dfc26e894b10ca1ea40e880e517a202f24a5c52f094211fc491ca2110cd1ea6329886503a2143407286290e9a105453a83bf0cc70ebc5694629921224444c845fd94422192062c4dd017203122edc3051295031606280bd0afe18a447a457f8afe24ba15fc67b0cea146c28e864f143503161bf865307622b4c1df80c5006e00ec01c882b104e27e44a187f916f2275a062c37f067a36541d8865313d62b4c1fa8095012e0efc06288d911d223d4567852f0f52248c2fe40c586fe0cf46ca83b10ca627ac56983f5012a025c1df866305560c1420980c50e961d342ed894f121224dc30289fd13ae14cc15f4ad3867a0e741b582eb85d637c2331c3b10cc52b3e19e865313d6225447a837f024a279429784a11b2a096404a836f01ea04c45028ad919ee1e02331ca21067a0dfc6ca8653112604944f2866304b201cc1b7813115b213f428d851d1436290410586910f8a17545a94acd886e10e446a852f09792af60ee818a956314746f14a7590ca224c0e88a74954f21744028aa190c2269a540c51b031d126624c81b3031529d6182841a939327244404a638d121a3431e852f11ed28ae28680e51601073e0e7854a839b0c445e641bf837e07343594a2995be0322505c3d1197d0f4e29783d2857f235447288930d66085415f89369413253c3bf84371b6223524fcc0370076149c41340c981920d2a4f6c94f178916fe50a89290826086c2df49a78dc6244410e89a693b32ccc49449d5970a104a4d3c5690d2229ec2a98555162117fe0e3854680b30fdc329809500b2028c2ff8c1692d7194c33a49518a5e2ecc4a28a04817302e431cc37b04a238742c88af28173137405c8639119e232437ac85b0a5e1284072850d09621ddc6c446398c72220c47c886b0942039410e8cd48c73273431c89cd100e254437a80bd075e275237ac6f5100f23dc30a88688deb27344a880bd0ca60dfc19e8d9513aa279437a83bf07ee025404b821d134e27ec4eb86890d16209c46a88650bb20c4c5da85d3100d1bd6329837f067a365470e86f506da0e741cf810d022204c409c816f1452305c232896b112127564758ba910aa07440728a60939b21f442986158a5e185205cc37f0172247c4e5c8cf119221cc4af88cd07722bd248fc91f106623844788883137e0ee45d48898923f247c31c89c992be21f248fc9c713260cf41d883ad11ee247c44b49c790fa22041dc83b110da02f41118bc50fee1b8c5be40b9817220cc47088f1119e220c4dbc9b7137f34ac47f49b791f2128441a8313043a2ea444c81fd017a0cc450a89fb0e461cac39487d10ece1afc3dd854f04ce08c452149a78ffe1fdc39686e31a99138e61c897f142902e670e80b9119221cc2508417119a18f42774417894214bc40c88c10c1a08742cc84fd09fe22442d482010ada17643d187ab0f4e) (ReplayFast.packedGroup 6 0x115e297850b151638c2221c811113e228c4af80c5115602f44d383b10ca61d3433b867516c62a442e48884887f229c472882711aa269c39887c50fd208c459e858c88130b7c12242b982d2033c0c5861105710fde2e883118462163217fc0531a350afe03c8580825701e40ca818b006213cc095427f82d232ac12dc611019d04961e683c71135016e254848a803f007c02d81251be609fc47c84a111fa0dfc2a888f111c220cc1aa83f7089a130422a875f0ec234f42b987af122216ac2eb8db5095e2e943848a06824b016c00f825b024a011444188cf11e220cc1aa82ff10d60afc47888e1106613e422589a708b1049600f8883119e23c44198355024a0bfc435412580b60dfc12d8125057f007c44188cf06fe23c44708833123e26da092c125022a0afc075814e84b7016c12d42ff8a1a03940e886290e9a1e5c20d841512a60c4417f81a70d7228943c983311bee2b24251853484b70dfc12d43f58ae217d2024cc0f18ad007e00f805b009237cc1fa404980b6007c6f9804887ef113409184a10982115c10982250ebe1d843bf89110a4e12f425981a5016a1b72024c01f00b6012413f894b05a721940b2c1d102c909fe1bd82d283fb0b3431b4049803e09fc022805d00be016c00f81fd06f601241fb80f5022202546e880bd078e254447a892f172e116a1fbc37b134a0fdc0a6871106822bb43df43f781d20fda13fc05b003e0dec02481fd087e044407a812504fe02540f1815301d6110c51087bf149a257c0a0840884ff093c6e880bd078e254447a827f00de0c6459487c8888704441bd88f511e6092c037827e887f0dec092814f134a03ac1fbc8f314421efa13dc03d029d07f61bd8ad0809300fc020808b011a367c0248408824b0434074814e80b30cc4092401f803e016c02c401f80b60dfc31b801f10e6206446088c5024607f445789a704f61d843cb87f71192116c5bd84870a5e014c2a585450a1a1bfa0fec01f00b60dfc31b881b10e6206446088c507ea2bfc4d383af0f2e09ec46481fd0a5e216c286854487eb0dfc5688488833336d4226844282fb0f1c0be8bb2803f016c00f805986fe2b1200fc37f00b6197c31b801f00b209ec4e689c7033109ee1bf811509f2112c679845506e20dbc024875f077e186405e894f09aa192461d40598ace384a00fc05b06fe007c31b83f71326016413d82b78a5e128423f8aa7062618343b087970f8a166422d87050a962fbc27f8b45038e317213dc27b10ca1df453c405986fe0cf46ca83b103fa23ac362843f08a20c4c02c87f70ffa1fec3c387bb159a27e460e89a680b30c4c29783bf0d1a27f42e8849100b203441b4834f101a222c486894680b30dfc19e8d950ca60ec44f583f5012a078c0a6815306ce0adc02c443f9752224a1fbc37f00b6045426684f9057e33cc012837106de01241df8619017a135432485290d161ffc3aa85ea803f0dfc2b3801f1056236447488f5018a1284189852f017a11fc19e865310ce36541d889eb15a60efc1fa8947012a1c3c4a181e3140a03d40248a9f02a1007e1bf843f07ee288419e8d950ca62194472882711aa0744072850d0bf6007c3318892887f15fc05e43f78ca60dfc1d88ad3077e0fdc06880eb01d20da425f828087ef0dfc19e8d950ca60ec44f58ad307ea02540f1843f02a60fdc14080450e9e0c1410a870f04d5159e22984f986fe0454364427b8e5a1d5413d8864897f0cf432981351b2a305a21fc3b9067a194c09a89eb13ca3654569809503c601640a943f78502308c05e865307622b4c1df8b62872713e425541bf8eaa1cb40df4369842a26cc5b142bf822a1b246b1843e82630f1c098427b91ca209c46a81be83f7059c55e41bf837e073651483351a9d06fe62d81bf082a073420d41ed822a053c0a680a90e2105f63f98a14803f07441df83f707ea105404a874b0e9a025c4a786f9121205f41a68353003e18144fe88a11b1614cc359413186621d5439687410b7e1052062cbc50ffe1d54396809118b6282c4ec8a14817314b460f409b8c3228744e7405b8172031402d88fd09ba026c47c41058a1a21aa04dc37b119e0414435809b026203ac07489a50f3d026e226809b01ea149c0eecc9d0f09041625081d101ca1434079c9810961026e1bd89a5089a026c022805d0f3e0d041b782311b6a1c4c22b409b86f629d44d28835029215ec4df81dd0682093c4e4879f0fc215441418d3d045216e444c406f844e0a0c18c83210129016e26e80c506f602e402d8131134a01bc4658a21119101be26e806f11ea1284297847f10ce03ac07487be80df288406884dd11e621940e880f280b7137405c848909ba02e402d83691442137443281d103d9016e04d81370222043401f80f509ba03141bd80b900b623d425085770a5e12fc3bf89430f2a1fe45e280bd1ba20ec404a854504f613f403787be80b7026c0628a2102720444086803f09ba0dec08281fb149a1f2402d8365159e0a2202dc37b0e92016c13f41fb807e0d9c14582e7012a0c8413f41058c5609fc2ea80890b5216d447b83b9057d026e26e80b909121374062837b0172026c1a0836d077e04140fd88f50ace219a0fdca2109ba041443281d1144207b626e886502cb14344c08a78820b0dec1a0836d077e0dbc12780b3001613741aa812314ea26fc04a8149032e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff407a879d09cf05340de854a89a30e1c0878637059a1c0a24bc89d1146227c40884dd114e14bc250847f10ae125c26880bd0c920cc45e287f71516244436b850909fe261c07380d918bd134670e84dd114e0ee432f80af08161f4c02e80eb00f22884520803111522a4422285cb1121125e44e84dd114e1284297847f10ae228c44f8811041608a411387d30166102c05e864906622f143ff87f715161cb436b850909fe0d440738c5e88af1e7466e416f923a253c26887f48263237431e8c06823b0e740b783a281a70f342ab40c581a60314466801f0262227408e88728367257c464411d8c7a142c40c88c1118a04742968685043a16d44ac8661062a1fac61887a7188104762858a8c818b034c06288c90a5e04c400f889d07b60f7409188731192206446088c5134e115c3b0879708b62c5c2a540c581a6007c062811d0a5221cc44e88191182231424b856f08a6136407a8dfc823b034c098801f113a0f54457887307b60f7440c88c1118a047427e850d0a1213fc42d83b1012616a459f89a70f89047643988191182231408e85448263034c00f8131036621cc44e8819118223144d387310ec21e5c3fb845b0fea1514609868d00a6066c2c6413190e6227440c88c1118a04c424bc52f0a66269c273876108aa0c5424b4185830a1fd2272c91d0efe253c2c041b381a621cc40c88c1118a152c08ec9a70f2d034e069801f018a06cc294852f10fa04742a1859b0e621cd4488876509ca134c24f84ae8b3721bc65080f509b21354225849f0a9337b422a411d90de0f34294852f10fa14cc296880910ea21e408e8737123a1ccc3ce874b0ff2153420c86830a120c5c287cc7d05fa1a2208ec86f079a143c4378ca101ea136422583cd101221d443c854908aa04743b18509156d152618b891b083104761e68c7d0d120bf4181811c8367034c00f886f0366071c0ec83cd101221d443c81bf0ffa1e74609854509fe10fa22ec2310b1110fe63e870508ba32420dfc68d0d161764301860d05f906ce069801f10de0f34493416381b22a3a069c0d302c60f34698843e82c7034c00f81bf0a5a14cc0b1416f836605ba0b1c50d113e20440e880e517a20c4c66b89b508360ccc19a821b0e9a1ac437c86f702c605e20dfc01f0a1a228c44f881103a206fc3d085488263166c0988605147904c62ea8b9b0b36253448340d381a604c22dfc0e713e915de2bb88f48b371ccc3fc87350f6a08ec33f8b9a8b1b13fc63e45818fd20f4c586868c8817194c1d880e9068a05a465583a3053e0a6c205818b031e01ec28d80108aff123424888e507a6251434645678ace209a27cc34502d237ac0084131803e215c098801f09f1015631e850b0cca1fc43aa8c5b0e5a1acc02a85f889f314bc29988a3113e204418984e7934e1d843e2845b0bea115402985d90baa1b62098c01f026215fc09283b10ca60c4c1e783d11146227c408821d09f213f428484ff0cf216a42fb87cf0f8a1f3438a86e30f3a2b0c5f984e689f308742a281c58d221e5a098c4f91026228c44f88110bb608740988885017a0ee409a8653062616042a284fd0cf2172c2e48bbf02d607143e988d301d232ac1d1818f05da102a2c0c7950f421e5c4a787550dc61a2c34684190c8e17640ec8c41038e1b422bfc8ab0a1618f41e783d11146227c408866512c21fac0ec8777179a1b442fc820d04362b7c4508a330af7129456444f99156142c56d87f712421b52098c6490d1604c43ff44bd84762d22245c0e513ba10520e2c0eb0389016e074805a856f08ec6da40c5818a007c15b885b09ba232422bc873113a28ac0728492856f031415b84dd13990ade062801f056d110e4558a19114d0c4642b886910ca0f3422b42b789ba0adc18883cd0c2a229a188c417062110fe0e88b72882f30943a6890906b30394489431183a2229c286852f0a8e1e843aa8b72856f137415b42ff838e1e3215bc2b710c900e601b803906b1031670e84dd003e0314439886f1c2621f41e68457110214bc25089c70b3213f444885a91922174411b862b0cee183c31d858f13ae08c43ff87390fd108de2c3858d0a9e08c42b28dfb0fd1031626e801f018a2324250852f046e23342858598846f007c06284dd113a387409188c9103223140b98237119612f424542379192272c20b40c589ba0bfc0628311094214bc1e6832f12be159c46e88ed134e1cc43c0870d0fee1fa429889d706261834561823700a60bf2188c61f11ed031617f8e1d09ba0f3418883b1077202f421f8bc50ffe1ff43aa878716c62b34062443f8b06224a188c311079a0cbc2b384a10a5e13e4221843e8acf00dc0c287e689f31244189868e888710dc3c1443f879a08744d38313128e1fdc3d3881e86230f341978b8b11260c4432986510c9e02f450d85cb0a3a15fc44888f486230f3446a882711ca0c4c54388f5087e18ac4d386750f8a2dd217fc4dd114e14bc18883d1079e228c44f8811134e1c343cb87c506262b0c5f782ff0a890c4626e88a71c3a14bc451889f1022288418988a9128e1a3c38785d10886158c315831080b70d14087805a881706b420544cd8cea19dc2d484fd19c2257225fc16b150112f61ed83dd0a5e11341e987850efe1d943ca8e150dfe152a245c44d161231fc1e940c587620ee405e880d111e031222cc3b10179) (ReplayFast.packedGroup 6 0x5402e8079045204ac6a9803103c6025422283190902292a17dc8ed105e23741e688970b1a088c48e8aab05f6328211bc01f046e22ac188c01f018a142c36a87e50fd61fbc3ce877702c61fc4396894f1146227c40884b51b6e12bc073849f0c160c442948adb0f4a2f32188c38703fb07f426942b98f4e1ddc2b584ae819f137406781d108860f3424540cf89ba048c1888237019e08f628583cd065e257c2b3857b11ca235436a87e50fe21fbc48e894f0eaa1cb43ce8ca10b1236dc6608913028b039c11e40cf879a13741c38123106223dc0df8185057e02f407a80af12c629d40678145029226fc18c8a21051a16442bb414592c6051402e8015068a05a457d40cf815e20c41148015068a05a415c80cf0c221bc215fc581112d08de455895f114d06d63aa872d0e82187a092c90d1555042e09282bf036a031408584dd1c3a232437a83b1077222bc44483d51c4e16442dc8236857f0afc092c1b5018a0e1c69c8489036a03141c38d391196175440c88c1021602242a88dd70b5616dc444812510b614340728a791b4e1dcc3bc87770f5e1eec3cc89030bea2d2c2a24125818a0e1c69c88cb0aa20494197881b10322304462811308d222bc3e5864907aa07c45cd87f70dc60cec2ab42bf836a0314085832f003e137470e88c90a5e128471385910e4e166427e86790b5208dc1ea88af057e1434444885b08161cbc0a387ca857f088c1008b7d0ba21a043d18b670b0d051e075860f026e051a11bc52f1922174411b41b582160f3420b81b5021603141c382bf1a7210d409181bf08b2117221ac0c5070e042c0da82bf1a72007c1c3863704ee0ec41d7886706c2215213bc32f096e0f341c3812304ed0afe09184dd057d10162dc8b60857f06fc05e83b1075e160442a41bf879a0cbc2b382be836b042c1e684170216031400f81bf018a0e1c69c810b079a048c19781b50ace1174202843488bb248c4324405818a042c00f8581070e0f3422e87310e6e24443ce84050a5e061407a84e6880b197c44984050282102c01f84690f9111762288653079a197c650858901ea08c4202845d015e102c297838709ca1dcc3ca84e789ce03444c344e58a5e1dfc4a783d30d1a11342e88c2b152611a43df4405870e197c4498141081623cc3e4805d029d06d6085832f079a03141c3801f024612dc31b81b504ef101405e864901761c8c3a589290122104c06881bd05f2054c0a6803d04ee03d416c87f50e621ccc39e87f907161a241478b3a836b03141c38637059a164408583cd036a2014430885d10ce17542a880890b5216dc04984fd09ca03d43fa87350e6e1ccc3da879d0ff2240c6db8d1089cb135c26c849f087f14a42cc41b58ca60e1c31b82cd0b220cbc1e681b501ea1fd448e874b02262404406843e82270e1c31b82cd036a044c01f81250cbe02bc234844108da2eda234c22908d110fe39987f90b361cc4488891d112a176c5cd86030cc106d632984d709b218640da8ddd143d06fe26e83cd02460cbc2b381bf086b02f415fc2bf0a5e12840c28bc50afe301408087ff08761d5439687411252039c30f42bf8c920f34197856711ca235405d87230e961e544948a150122330420980e701b207645c2873f0e7a1ccc3fb8ca1047a16220dfc4dd079a0e1c15f852f030a03d40df84351442219c2c884e50ebe1dcc3ca89870a96116c0688d1e837f0f340df874b120106fe1e68185020614bc2bf832f0ace253c5048901037e1d4c0ec8c18886b0f340c2810301ea1374297857f0942194c19785671c3a197c22e80af081613a43ca8147086a183466e854b09fe076421f44e98cbe02bc1e6818501ea14bc70e891d0efe253c2c483d30d1a08c42e8857118561efc0a3c0eb028d11761e68185020214bc2bf84a1065e159c330891d08ba13a2330c88b0e461dcc3d185eb095e13f428484ff0cf2317c2d4856489d314bc3bf894f07a61a3422685d11856225215fc3cd09ba0cbc2b388e510ca235433087f5123a0afc2c68892857f197c057840b09d223cc3e4813702720afa330c4dd11ca0f3409180f509d2224c1118aab05f71cac486892b0e9e176c17d44e98cbe02bc20588f3028e1f220afc1f3048902ee324832f079a247439d894f19420e345bd868b017613a40af458d8e461d2c4898cc101b21632322c0e7137a17aa0b7c49f0c0605ba069c32f1272034a2ffc5330bfd187e324809113aa2852307c05d057f08a415f430b81ce33d42f542fb8826330418582fb1422041a2bdc0d90af508f62eb8107047a28422f5c0e71959051e114805d00f200c40018147057d176e06c8c6a8baf1adc35886ab0dc2041c03f807d18ce35bc3228ba4828f051c4df844506322a0a2cdc491091e1a322c6c7230e96244c555841301ce084418582fb123112fe1d884be8217007c44e810b110a160611184978b720c344f38b7c8217007c44e810b02ca215a092c3870952043c31b82cd09ad042e00f80c5070e125c44e88130cbe042c26884690fa607c40a080bd024a1602126c24d0b15160619886491146227c40886370b2222a42ea8bb10aa202243fb833b0b5616dc37185578dae379458d446987720e1c02e80eb00f2354c0a9803103c6025418c84690889134611482270fa5042e00f80c5070e2274085840b01d202f4092864909a2229c5d7852f12a2)) (q (ReplayFast.packedGroup 6 0x6e32983cd107a0cf41df839f02d632ac4f5817302aa0e7414788011086211c054801701ce03bc3ea85fb001a0a8c15081bd00360b941ab80948153085418680a90d961d2c3a684eb0e36242415884c7069616bc61740a9842a0c341e783d1179a228449b87290e3e0abc2638242800303cc00f800107720ebc41b80bb107d000600f8001107e02a405dc0e5166102a60548b1f0426053c4948723129e02ec07e883c829f2004421884701ce036435886af0dc2053c3ff8bb316f6121c07e81070d6620f40ec831719f9053e19881b481fb19245d981bf109502be28e851b05c902a6324817d142a138c42587231072253c05d81bf1079000600f800102c620da000c01f01e6194c1558185000203f4049814f015e16a42e480d1037a061c0bf82e5082a1d3448480a906a50006400884310722c7c5bf83130e961d343a78e1b129e242438783530696158c07380d90c0a0ccc4bd82df00022e6c12340f3803e20ec0b1883701e60ec40d940bb93da02ea079c01f1076058c07981b3836620fa0e3c2ff174906fe5cd8689109a17446ae41b38b0620e4324830d120225043a5884d129e2ecc344884b017617446ae883c81e7007c079416381ca143461286290e9903ce41d89010e9a242418688011086211c0798629069a0d4c199833512f6088435b899681e720ec11180e71002210c42380f3038e076418689010e9a24241a588a1173a25ea079c6530712200442184150e961d343a9894f0e3624243ce834b0c0a0ccc45086890e2e34dc33c85a9061a174c2ec8299056102a627081bd044a084c105883b1002210c42380f30a12058c17c831706060b1414780a90fee1ff43ce81b30a66152a0d9c2fd12de31f42a986d281530c0c18b82f9037a200442188471a2221342c8850f032e14cc0f7854b01521e541468287123a0df411885891079058e0de84190e961d344a7891109f612ca079c1b30d06106418b80f30fee1ff4488879d02c617fc48c40f389f603ca0d9c74b0e9a253c48884fb0961061628e85cb0cf102be329865f015e19e42e585c905ca05ac0c88079057a1f8c3ea416f85721f1a0a7c6530cf2172c2e482e502d612fc0c98073057a07bc0d6839a828f24247014131821204ae19a857a81fb197c05786530a3a146c27c82e50faa172414f8b0480b3191c296868a807310e45288842806f00dc35d8800803f016401c88ff0a16233c00f88ad01fa044e574874c81fb0cbc285830b0af623c44708833198203f43f287f10fde2474396879d1556244c10980a10d5e0f246db86b281fb0cbc285830b0af623c44708833191e199433486410b82117c35b821313f5032649a85c31bcd028601087f5016a0282059c3c11c35016601c801f115a233c19788f111c220cc09180590166097c1c38d3911fa15441b08899018a089408582130d6e04c447c80fd19ae032443583c1022622fa07ec303062e03f2085c0d9197a176a07ec6af0d561b1c359805716e23302064c4130e961d3c3a8891d0ec61eec3f483f508a903164ce8aaa8167220c45688cf11e220cc1898931043a386c394890d07960f2435f89150f761d3c0958bf30d9602043e085dd16a501661c788ad119e0cbc47888e11066137470e88f9094237dc43580c904be160444c83b9018a191408588bf00b2084c07e88fd028a1e7c05980010d561c1c1e0814706060c5c1228cc30da1051e209874b0ea224743dd87e9081217d207ec4a1089a15442a480fd1a7905162c8855d049904c6250844d0aa215242b98d3d0b2e2e9202cc32f0c8a2aac4fd80590e56154c2aa892b0bb62e9a085c65f081605043cf40d392021d34484822315550326456832f09ba23e46fb886b071e197c08583bf07960f0445f83b11956034c44c80af01921e7a069c88311f21284456832f11e223844198305126e1cac49585bf0bb6034a095c23b1a5d042e44188ad0626386a069c21d134e1c341358267019f014c11940c9871e23c4470883309ba38740a388f911061284189821d134e13343d8870d0f8a18ac15b826716a60fdc47e40a1882610543f480a105aa15f2062c3b9028d024651088a680b71b443598d51019100e60858039119a257c46484dd018a0e1c466895f1192142c36a87ef0f3a1fac3bb84af0a8a127c29481fc8073042c01c805b079a048c20b8091037e08f440380bd075a0afa048c05b065e0f3400f8123096e1374048863d0a161b542bd87e50fe21fbc48e894f026205bc3aa879d0b1232846258c09159233046db814481231374062838700b612dc1e68417003e048c43482fb075a09dc31b405b803e22ac4af88a709ba0c4201cc0c5021600e402d83871589016e46684dd036500e6085801f018a033c11b83cd02460cbc20b805b0c7a142c11e895f0daa15ec1ca87e50fd61fbc48e894f026205bc06987770f3a00e4650859b155e07dc07385d680b7042c476882f11ba007c06280cf046e0f341c3812310d2016c0df88f7017a061407a8091112e163448e877f129e16241e98a630462112c2e88571185615da048c831015e258c0a7814d00ba26fc00a829b068a05a412d83a280b7042c00f80c5019e08dc1c384b710d220c4476882f11ba0cbc09182fb00b602f405d87230e961dcc55585eb069a330404885db042603440de81d90d560b6416886d080b720c402d80af12c6) (ReplayFast.packedGroup 6 0x14d42a5410982121ad43a340c18c820302151cc090c7a23b2150c2370ad10a7e09a87be84231abc450821106950a6600580030fa909061ad835d048208fc554428f912a04d40aa87be82af19240ab853313fa0e32143c4a112ca2ff213fc397031509de51088f684d703fc48e877f04d5066607a8231033109ae6a08a9680030184000402f805e10f2067c04d019d096e030801e849b16a44c6424791ee0454427424580c2024a121c8b10c923082066c0cd072508f60048013182d076665587be833f18e46f9419b8336067c302835c80ab0ec41d78854806b076402a4019806a006211cc625097904f62cd850e81330dd409e40198132006211bc43b18bd066631181988467000c316414f8762053a085c335021508ae0018ae480df00340374221868a09fa10dc37b1265083624189da81c7187407141fd8c4632ea0c2c3b9030903ce31180f283ef0cf44f541ef8c4636d20aac3ad02a906fe0f48df4836b01843fa41b380c21fa20d5c653102d06a6302834c8327017c141418781b20cd41a6417f870e21320bec7f317f905e61978b8682c7172c5df416186fe18d20aac4f90cb600420a0c5b518f504c602f815281ef0c344ad40f3894217ba060c5050cc9024e207867d0001015618b8ba28033006412140378cee194c38c401b8cba05ac469839e8003000400d801f10822b1c466401b80aa006c00f8001006e22bc1ea889d07b20874439837d066219241df88410126339427f8509044a084c439889d01c2206446086e90fee03cc09380c101ea30343b983710fa209444c240f383aa150c63e868681831ba4112821301c2049c6068a5081270cc40708c95096900de42080e1006e33c442d40378ca60e241df865f1082038440c88c1118a05cc1d88cab043a21cc0a081310f96084c1128223012622242e485cb029e01e4325889d09c205ac01b832f07ba0f6c1cf81bd0c32236c0d781ef012e1b4455486f30d56049c0b084a501821ba2061c5cb0c95015600d83bf003e000442080f309fa143442d8a2d0e5224540aa887301ee22bc1ea889d06fa15b42d485b91b4a19e40618613111201541b540f7876203da0aac001003e3912061ca4d0cf2058c309865104520db43e58a03018606aa07bc65f108203840a080930b521dec329834f154a0cb444e839d0d5a053c1be8dd1054d03ce000801f1082038467a8a2c80ab09446e388ca8037007c00080f31082038402a850909fe087407b88af17fa1c8c395894f0dde006a07bc87300aa143442d84fd01c2194c1d886790b52084c1128223111206142e4864b02d603dc3028cbd02a903de27f85091032230446280f70ffe1fec3968b87065a182445083a30ede0a3c2ce41558c06294202ac0e11032230446286290dd21fdc25a877d0e5a2e1c4898605066627f444e86890a6601542ec88730436055207bc0e110322304462868900aa1a2c2e9889d0a862e944b880f70d6d058e40d86790ca2193c325807b150a292c17182a9001e001c07781950352064a098c6530416147428d81310446222452084f900f21f2a098c51d0a36192a079c00101e503f632989d281e7007c42080e1145a1cac391894f125612d42848bf10e522454377801b115e03cc5be888881e7007c42080e1145a1cac49584b50a1a216c1dc84fd0e52245404985a90ad9006e40c88c10c921a2c00d8543188501564eb8689173623242e88d5d1195006e344801b0d150006000801f00aa02f41e380f280ab000407e83bf079a0f441e7805501c21a9c56388dd105e23b4455833d02c622041be8d0f06da0dac09888fa82c7075c1898bcb136a2d743a6874f041a242437581559722345a098c0f50462175435d8b490f6a1bb202ac6a7003e211c4218801109e20f4285833d0daa1fc43aa813110721b2c02a85f882630df4687836b109a08c43db40558436015207ec001003e03ce079884710862004427863d12be142c42586d50fca1fc448e894f0eaa1cb4344868b17362dfc2e88533109a20e46ae883d1226028455540b981ea1b0201bc51b1c0d000600f800103ae300c05e80fd01720ebc1d883cf07a20f341df81d701c205543a686e90f2e1b2c4b480370cda30545e688550dbe04c20aac0e1121224443148b87145a00e4286832d06662014430885710aa25a4110874f1a2e1bac0aa40b981fa0f441e683bf0002075c60180bd01c2007c05c8a010e9a1ba43cb8bcb0d9600dc3368c1506262f3407a86df0262215c429833d0d8104c630a850d026102e607e83cf07a20f341df800103ae300c05e865301c232ac0bc874d0dd21e5c3e28bcb12d219b409680b905f20c4c07a8163026a053c3e9886f00f21344167854b0b521a142f64179940200020b1c885067a0db41b9839d06fa32944368595009e01a462241558cda2e4407a86c110a5053e3298185026a0cf45928a1f02d608aa07ec00101e7075c05dc0e1082a2e043a6860b12222942054c59104a212b200dc53318f9000600f8001078e02f400d83b102ca20da00dc3cd107a0f1c05e833d0ca60efc1cf815500362c8c054883701ca074428681790df21e5c2a640a98ca606140b582e480370f1c05e8653079a20f419e83bf073e055441d801b106e03940e8850d02f21be43a68a6e803720ec1df83cd107a0f1c05e833d061a006c41c837d06d6094442685d50471))) (q (q (ReplayFast.packedGroup 6 0x19443278a16872710cc21683ed11c5055e1ec815686bf0dec086834114ea086a16ec5b519b10aa6351869882bf197432d8a16825f1a94083801e825316d42b24127830e0aa206ac5b301aa03043b740ff8c920a542ce409d81fe038419780610ee61df448e877f0e5a1b0c717835f0a4e0d3c0948127025e0b7404e8081089a1c1c0af410f8952043c26b435b8a26344a18ac433085607a41f34297804a35820d1c3b50ce9041e32689e2816b0d7c1ad81a3020d008616d802107aa27c42f089ff0d1202d40f9829684d301f41a540c381862222130c5c50ad9057e130815e820713746268619139d040611d8061089a040c080857915be1ee4359871500a60c5413443918c92314a1c6c37f022a27421b0c44d0f11048611d81210af21ee439c871506be099c08183de85f70cc417d435d8d3e0c02061c5c901850d5e61a851d10b5012e07f877f009633fc45a84c28287007c6b9814313750c0600088ce83ef0c54180896e83af075c0fb41a187b20e340d0868a866b0eac4b54333866224d2188c245061b005c4284305895e1dcc48e835b077e10fc34e42a587220bb415242db87ae0e2c16d868885ff19ec33b865111bd0bf61c78de885f7190c58142ef8c9a007a171c5b512a90b7e4cd8986857b0c2415e42d58f5e253c6b6898f17362fdc118844b077e14a46e442b98d0e1a3416b82fc80df092c03742b7848a1a9444441c583a214340e2854c84f700fc13d42a787823152150c005088d0a1e1fc83e311fe091446641a5834a06d2135c53d0d39033632683af01990966289854c84830d0459a423d84520ada104c9ef0f2d08164d5892d125107de3a28ca883a7144c33441c9844608246e340d38782034a0bcc2231425053e1128d4a823f142427f82a08177129c29b84d4802f075c00b80ba820b16d45598601028103e649e817881bb0ec4066c3f9067a08f205cc2230ad901f619783311135012e313826a807301440258240802f005c28680dd0392295200bc017048a21ac01c84b7158e23fc1c783bf024601f405c866f0e4a22b40668287117d033665581f7067a053c08f8373073a1ab465240b9802e0914435807d0072128456388ff077e038405c83b1048a005c45f8287007102e61c786771c2e13f428d8ac91bc60cb419886ad117d01f601c84a1048a2b1c00b88ff071e23c441981d700c2038439281d300fa19e427e862915921d3419886cb17960b5c512409f81c2011e1988ac880730914563801711fe03841df8039115a011c484862917fa28b445f8105029e088c44c4039802e00e2023c1d7048a005c47088f110661d343748bcb05ae011a03ec3b1077222fc44c830d17a500e607083cb079205e4395890d12561e743a781d7048a23c441982a6802f0efc122812301c2005c1c78039096e02e403e809e817300e4070809f007209141df8017071e1a7c34c852900c203845de80ff0942295c07c859f0172033207cc245071e1a64294806101c22ef407f84a10cea0ec4066c47f10ad02e654880fc80fb1a7c34c8a57067a01f411e8abb03720ebc46b811f001e2b8a04fc0bd17fa1cac495898680fb1a7c34c8a57067a274451b823d06fa08141d7825915c61614066403983ae027c05e8bfd0e561e7449586ef078601f41aa8123007203845eb8c15008d027e12283bf01c2005c1c7807d03ae1a7c19e823d0d3214a404f80550a1a18a43cb8546813f075c070830d19f101f603e80bd07860f045fe88a3113e204439586ef03ae011a03ec017048a0efc1c7869f0d32295c07081d700fa229c29b82b907620ebc42b88850a1a18a43a6896880ff088c5be407d82f224343a7841b0e561e7412283bf002e0e3c34f86990a52254c2a384fd0cee0c3402a404781c204b4097804717fa2f4c04f82d4808f091451283e10d96011c3a1807f0e99005e0eb807d158e0b7c455833f0682005419e88bd01c20cb45c3872b0dde1c8c3d7812705c602e407a83c3158e0efc440837d06e208c412888fb002e237447680e100c22f4c18b80f90ab22a52171c07d158e0b7c455833d117a0f0c070832d170e1cac377812f121a1d3c3ce892b11da20bc12282a78d960a9a05cc0e1127d01f60eb80e100fa2b1c03084a103a60b7c45580b905c60b5c20d874d122212ca171cac711ba23b44178245144a0f8436583170e861d345ae807f9142339203ecac703ae0b7c45580b9117a01f456388dd105e038403f82d716ba106c3a6874f12121bac0c38b87024e0ccc60540b981c22b1c1df8bfd17a61cac18986ef110202e4093407d83ae0e2403e8a010dd101f656388ab048a23b441780e1077e04bc0938a2501ea0c5c03e8df906d90b7e3928179121a1d3c395879d12560cbc1e583c9048a2b1c476882f01c2075c65c841b013e0a9a16ac1d70e561e7449580e1048a0a9a168c3c11155096634c825906e508f634b867709e2385c33a859f04790b162d282ef0bcd0afe3e385f0847b11cc11e42b99c2e0ae212cccb304b2081600782050c3613d4255423d802208f215ec21904cd0ae633a859f177d0ade03882c8854f0e843c78bf1054d074e0d381d2819b235c0668a0e855f021c1be8d931b362722097c19d025d0aa6060890e83a706740d186e6821313dc4b940d58a2a171c334407d848a01f40e9804f07c203540848ac083a730a452281d2854f) (ReplayFast.packedGroup 6 0xeb409a81d88287049c0aa806101ae213400f86591196000427e85b50cd21fc43f687ef0eaa1cb43dd879d0d960b741128a9b0bda0be418185d1051a050c1a680d10a9a15140de852902a618ac34a41438cb223a446c882b065e228445486b307f20e34511819709da09aa093c65f01ae2134093814302ab082c16e4143863e0e9c1c08001105a0b3c0a182c7090a149414d815f09e602b411789ad0fae064c1f34127874e035c426865f0002120c093814312da17320a1c31f074e07940bb829f004609fa093c001090620b415d8229044e17340b687bf02aa25b2089c0fd11fa01841e883c30a5e000427e84a10b3103f60008c890036167c50b40d787a6035a076c3b518c5035e06b88670396036c00084fd14a9035e56388fb000213f428d851d072a285c00b80e111960edc33a85c9112a088c67a8352817f16f41118cd8804704d441682d68003008c47d8001017d03562da81a88143023c157402380022134070801711960f3445d8bfd0e5624ac5f88729122a1d9c07088e911b220ac53d8d5908b600741098c3e80371a7c6cb4001803623ec050838500c20f441e180010046219c1e688bb066237da011ca4f076e0e5433b401b804621fc00d88a90142142c416845307b2225406488bb0c8606fc1ed87ef01ca1e74433854505c214a447e895f01ae23d2064c38505d227041f1833d104a0e9c175810d03ca28ba011c01b1152000405083850a1620b407688f50942257c47e86a307de289c3a48c81067a190c45d401b865e142c050800101fa070443380e703ca006c064895f11ea1cc41c281e509ba053407a8153105a27c40da88bb077e0ea4214819501fe02ac011806281930e1441688fd0d460354064889481ab07941d98ad901a71dc4216401b8a160004484892101aa1b540df8669032a23f445d85bd0035028603088e911b220ac465801f028622a406988fb0a1604ac07e88670382039c0e7890d0e662aac09381130002018447488d910561b2c66082550142106c35983c1037a08440d888ba824f20ac46c88e9039e2434555873301ce142c03081270fe21fbc3aa879d19820284208854c824f0c5c0e7890d15561ccc6478d350c7e049c0f981b2839f1d3c3f58cc10a0203020e0cb47122503f60728b4706b1034e0a188a91196018400f810701a604bc1dc88bb10ce0f0420b40d380c20f440a188a9065e232c44a8d7d19ae219c07e80d31175050e4658061003e050c47d83d1020e26bc2d482cb11d2236441583b9051e219a0a1c8cb0a16070443380e50412050a0e0c1c11afa232c285812b00c2007c00088e911b220b441581cf08ee1f943f887ef11761cec396879d0662190c1028a15138a039c5c241c19196142c0e0837f000207e40de81d102a6219c26e88f5094231b40e7c50b00c2007c000882d037e19a445d85bd039d0706030801f020a21fc1bf8001105a070445d838d13a223d409c8ccb11f6142c11a83d910ce073e23b88948383232c1898061003e23a446c882b00921f3c3f885f70b5206fc47d83d1135d06fe28589aa80930cc43aa872d16fe061c1a583c50091041602f81050682086a0d8c89500360eb40ca41a99a0621fa0c7c50319ba14bc288854b039e070463e82b90be9050e0e88258826f02b409b8998827f0c4c52e410586f620b402e805f0f7e1f7452640ff831e10a40d888e281ab23a446c882b076e0ecc0c388fb112a084406a40ed905a04540df89a5133202b408b814900ba1efa000c0d100c223a41eb8001109a03b400b81731196041447d80fd076e22ec33b867b05fa0cc45fe8649072a16a4391872b0e5211d42e5873b129e1bbc495871f112a0b6c0d08bf1044604fc00c8abf03aa311c2a980fe827f0ad4159830f052a311a082c001017f2b1c4264093886610b419183e6808f0de405f400187ae034400088fb0a16011c63c8b470351011e28583c3168e0dfc48988a88003000443f83d701a2018402383c3070a0dfc465801f11520c4c4d78107065e335c2d48867020a0ee444a404780020184023801f070a164c4e14047800221fc25083d701a201844d781070b52024c4658105112a04bc1dc88bb10ce14340234105862608541b48353077e1ca45c68a56812703441e683b7076a22ec4338895066228ac10a89b880030f5c1c383c301a2041447d83d7028603444c387790eca116c02287770f321eec48a8773129e1dfc1c3812300c220b400088fd071e332c4d78107027e16a42fb856d147617b417c820b025e0ed416185c90b9617441418a1709361a5c34a8cb30a722bac3ee840280030184474882b0cfa024c000852f19ba0f34502854b168a143445d8bed090e1bfa0a1c38700c2270c0a143d787ae01841e888fb0a1603441ed86050c062b221edc50b13de1e5c2a2852908a631e44f988f5093e1374269429f81d203ac14f43d98b7a34621ebc84d07a7005c46586a5158e23ea1e8c6a50d3e007a1e7c1d114c10f3632983ab0d4a19da097c2ab07120ebc0978036878f0e0418a40df87520f8c06f42d780e601e403d83e70f7e057c655428f8a1a039453c86290efa1d343cb872d14ba30944a98db705ae069c02d40499a42012200dc895075a20b403c807300f60a3c3cd801a8183323c69a80c11a51085e1848216804f009c05843c394ca23d216fc2df16f90e5e6578dbc872b)) (q (ReplayFast.packedGroup 6 0x34001822c8073119404580390a7a20a4041880b07060034233808d024e0a640be86a3172a00042f3844d0d2a193441885b5172a00040698627008200f402587a30f8635c41058d050bed05f60468043008220d42f48a2102f9049e041880b08ce119404680430082049c089c5e9022605f6615882c8073020c405838302fa1a8c5ca8039100613740b640398106202c1c1800d0016000c020803d0002154401c8a530ad216e4105897d0ed900e6069800d0006002c0be86a3011a119c2f380b911660cdc0008625103a208c3d187ab123a1d9c495845b1b7a00e43de83bf1b961a5c418863b04c905f6041880b07060034233808d0116010c020803d007e20d42f487031856137400082990baa05f4352862b10620a2c17c831f0bea203c3e285bd162905f600680030016325c04487bd0b6a372c418408381a60cbc0418831043a0b8a041c00d0006002c04187cb048a1e7c326869f0ce614743de8177843a071207ec00d0006002c122879f01a6196445983c1073203f2081c00d0016000c3e583130082207441180330206269c2a785510ec21f14521882c8107020c53e8803024f05b426e812682db0e140afc03d000600fc005815582a209ec0f280f0824f1194045853d10520034001800b070a1a8c33e80d505520fa44598127106238646e5841f1655049e250850b0c86320206ac4a10c760e3c277883081730fa405c408388ce119404685e9010620b441a808b001a000c005853f01aa20a42978ba9094216643b684fd0a16296c4184083810620d2089c8350116010c01f853f1442087c414408381a608ec6b687b10dc61ee439c808d0116020c2f08a0d03562ddc418410381a6035e10e80c481ab010c020803f1571034e409800d0006002c06b81130082204c01f80d701a60cc41bc836f0c26192406a81270206200a095c0d101ca05240f287bc820700fc020837906e20efc021800d0006002c3528103105214bc6fb89d70f7a12e45454127902600fc02080d701a60de41b883bf06de185c3248061008604aa06bc00d0006002c3e5824501aa0034001800b0f3e1f2c40980d706fe0df4006829910161a7c326831303ae32dc5e540d781aa000c006800b0f961a7c09380d682871e0c67d857281af204c40580431a1e000401f804106e20efc06980171006040c06b88290ed231ba093c813007e01041b883bf01aa193434f804316fe0c4c3a887bb03ae2d4c2fb88030ba216a408186951352006a089c79f07de0de46cf40d59062044c40d80d51052204c020803f024e0dc41f7895f106904ae0be86890ba2163c5d88000824f0de44094113801a044c00b8298822720c40698813008200fc1bf8371077e06fc3f880d7807a00fc3aa872d082a28d449440d59062204c0218041001a000c00580d50f96005c06b40d59026010c02080d501af040c40140d581a601844098043008200fc5fe8723129e0de41b783710c320efc1f784db18d220d2069c813011a022c0418041001a000c01f800b141a0cf451b883506e60f8c12287ca8173196434b405787020eac18a842d064a0f9a024c6590d2e1a640248ae3073a0e6c1a281088093003c1a18109073d008e28b8628804319341f786a10d31000600084fd00c223a446c882d1056035c426805710fe008401188a906fe02e447d83d9112a0324465801f062619641fc8a9b15a601241d688668173015c03080d7109a0f4401188a906fe2782011c02100ae21fc06b884d0002018419780231196007c189865919ae219c05c88fb07a2146c28e83b1142e19d44928b1c8173015c06a40498b5a16ec09f874d121224840e6850680470cbc01080d7109a000403083850046194c1e881ab0786120c25b81128047035c42683850042000427e882d11f6008c48687eb0cd21b542de88fd112a1a8c1d38af70125008e02b887f126e0d2c1a688950416034401083a701ae2134000882d0a462bdc011818b03f613cc4228b0b059d008602b887f01ae213400084fd00c22364416882b11760cc405c88fb1356190c10287e50fe2247439d894f0eaa1cb449b834b112a082c024802111fa03f446583850d4632242918af716160ecc3ae80d281fb0f045bf40499152035c426837f017223ec45d833100ae21fc00084fd13561fc43968937112a081406888e911b220b441585230092232c57b82e111fa257c47a84dd15f902e645d805701ae213403083d10172232c07e88a90b26297a07ec0d7109a01841e888bb0172232c1c283c3096e0cc402b800106aa37dc43381e5076e146c28e842d08660e5450b82e70cea03b407e8b58820b115c3fe40b980ae21fc18980b9016622a205cc06101ae21341e88245071e103c00f833100ae21fc00088e911b220ac1bf83c3096e01246fb87cf10ce2d4c28d85d10035016e324802080af016c47d825f01ae213400084fd00c22364416882b07a20e1c1e184a1025612bc5ee877d0ef21ddc3aa872d122a1e646a680b919ba0074109889511fa1aac3638057012e1b2c4658771159502e649a82230b722cda02dc00109fa016c45d85b50c86199a02dc05b000213f444a85bd0cd21fac3d380b880b7016c0a180d702fd016e03080d7109a049c00f86591196000427e88e911b220b4415810500ba017c454879b0b6a19a454d87f102aa0c5c18187550e5a219c660805a82ab) (ReplayFast.packedGroup 6 0x1e54478894f05450b7616c817d00c218dc247848d09ba239428584a10d790b660308491091a15442b942d78d4a1a7c16242cb917a2f8444042c58602007e030801f06210b0e6f088fe81270e9c04940d78aa2035a15dc6a307de10c215cc3210632006a099c0ad049e04cc4cc4005800a03ac03c8498821b04344e842b394920b22157c34110ed07a628b8aac826307a4098429f83d2040210cc21916f90a661ba87d8852b017c0a842578756095a147c095086109fe1c084210a32072a115c22b04f7044400d426b870a270a132c1c9017909761c181cc826b08541848bdb10bd04762ed80e7046d024e049825303c20352007c00f053a04d408e400380060e4a12cc00314e1015e00180568193000c0644137800604da07fc00301fd024e0018092808f000c023425780060f1a0e1c003038500be001802e84a7000c18a423b80062a720bac00302e902b600180ac83f3000c16c41f5800607d20ebc0030d9d02660018098839f000c12941cb8006238a0e3c00311a1071600185b08347000c463415f8006230a0a5c0031149050e0018d688257000c4464125800621ea090c00310c5040600181ca81fb000c3ef40d580062112069c0030879033e001846c8183000c23740bb8006110205cc00308c502de0018824812b000c410408d80061f82045c0030fb9012e00187708087000c3a4403f80061daa01ec003093900ce00183e68037000c04a400d813604541bb8024801718ac0eb40038016000c0068033007a1f5400b87cb0706006c02187750f3d006e019800d0016000c01e87d5002e1f2c1c1804b0182034c1aa808d011618ac00d867d0baa02242d485b50b7200543b68335081a2b2a00dc00d0016000c3cf803f0036195432b8472807f012c315800d0016000c01e87d5002e1f2c01f85a90b6a16e400a81a30ed900fe006800300161e7c01f8089018100fe00680030016012c01e84df0c561f5400b87cb0182154406986250036174405b80b908e602f432a83370d2e0efc01f8a531a7a1e8c2b88cb4807f012c315800d0016000c01e87d5002e1f2c2da85b9002a03b43b6403d801a000c005804b018215440698625007a137431587c91442113406a84a102861e7a01ec033070e0034001800b018200f401f8151037a010c3cf8ccb165e0052021c00d0006002c060808b008600fc33e8a210e061f22025c0bb009600ca05dc033001a000c00580ba818300cc0068003001605f402580bb8f960494020c0170fa900ce001800d00161e4401e803f019e03f43e58245002e1e7c3ea869f002a142c18980410f92128401980c10c5e02ec0a44033801a002c00180150a161f2c069881d104600cc06884b10eee073a060c00d0016000c3e5803d007e052c05dc1bd03f10106006800b00061f2c18980150a16005c3ea82450f3e034c00d8043008220744118033007e137405d84d908e614a42ca82110a8a04ac3d089210eaa030207ec08b00860034001803f00161a8c352879f002a03f43ea895f0f92137438140fd801a000c00586a518ea0052067c00b0006003408087d501fa0e143e5879102be1f24069881d10460c4c0e287310f021c3429881210ac62b0c06c80ce838b20744118033134d057e030801f0036010c020803f09ba02ec318847319360842095c81d104600cc3cb87c50a96151466781c681fb0034005800302021f5409580fd14ca1f2207ec00d0016000c3e584a1001a000c00582450f3e1e4400d8043008203f4108821d08e637840e284970cae00543de876d0772133207ec0d3065e08ec07e836082570034001800b02021f543c8800d0006002c0af84dd0f92034c01e800d000600fc005812b0243124c4c34101801a002c0018a7d0f2103f61f280fd01a60cbc2268627048a0034001800b0f3e20744118033077e0f041e486970ba2040409040c98ade0322128c56f0589067e2b78bc28003067c00042359a720002054c0a9000105160a2800082eb05d4000422f94da000210fc56f132906360c6800083eb07d4000415d82ba0002108c55b0001026604c8000841338b40004205912200020fdc329000107662b78c8883af2eb400041cd972a00020e5c84900010706590800083632b5c00041a984ae00020cbc5e30001064e2ef800082ff0944000417d8b2200020b6c56f0fad05562b785e6824f15bc12e41138b1e0002081c58b0001020e2b78560807315bc229401b8036005c40d800d0006002c01c84830b52020c41885cb079a203c45989050665020e2d48d0b0c06038463d401b9006006c40581030106137441484a1007216a400680030016342c41885cb0d4a203c10c82df16fa03443d58a4f125629e43de40839006000c005801b1016040c1c2803d007e055200dc46708ca023402180410226006c1c3846708ca023433e86a302da2e5426e85e7105203546cb401b801a000c0058039070e16a42338465011a1f2c09282450b221e7c00085e714a6006c3d588311256142c57382648073119c232808d001a000c0058083101600e43e582450f3e005c4018387024a164400085e70036049c418401b8c9a332c26e801a824f154406986250a1616d41328d3d0112181431d86030ae20c12092c387001a002c00187cb048a1e7c0698041007a20744118033051235cc1058831024a073a025c041007a0e0c145831f0512)))) (q (q (q (ReplayFast.packedGroup 6 0x2ea016c00706f600c451f803902fd00ae003837b006200bc0f6813b00560234016828d00be0b34593405f805600bc00381ad00be273c25386930a7d017e015802f011a0dec003803103da04ec01682cd051900c60158007022a0dec1b18233013500be0158007022a0dec0a8802500be026c51f824f02fe006c0dd8039164d00ae00384dd022a0dec535818d0c3200e44e74007806200ac0038448805700c409b837b00ee0abc06f802f051200ac0be407782fe00ae015800300de2322015c031026e000c1bd889300560d0408682af029a086c6c983210542119c2408077011607fc1378d730775022e233848100ee0aca015c893006204dc1bd80df005e034c015828316820ae404585188057224c09b80df006200ac1bd8133018e21940e18139064202c423c8444818f224c09b817f0aa205cc09880c7075e23dc2da85650f4e1fac0e940c78cb20fe419e839d073e04240634131806200ac09b837b02f2119c2408a49059209cc0984179888a00c60df8137000623241bd817d0062086c1a0833f01be1f240378893045204cc09c82d2806306fc0be8003119200c4449806f8b7205e43d387c7080900c602f8085000623241bd806f038a08a4038803111e60b4a0e2c00311921f24169814d829a04da0dfc13706f604c66b98130829b23cc1af413986f608aa09bc0031192091447c40df80ba017c06f87c882670c6455140c784a2031a06fc33f0435031e34e8a230caa292204cc05d1ac902461988a88801b1fdc5d9400386f6000c08a8999012202b40a64003801a044406381370132072c15d821f01ea000c10580df089a149c6d08db881bf003408881cb0006082c04c85510ad21eac3d3892b0fd629e443280df02be02f40df88f6818f000c105809906f6328c35186a5018d04c668688f6818f031c26088f8818f28846bd88f6801b0034048c00306f609b402f809506e100364cc80ad06f60524001802d133202b4063837b134a0264048813104620032098c36f068203c2063c6a3057609e452f400d81a20dec4e080bd134a026400681fd11f1003604c80910086143410f80d10c920034226852f19d102461e28a2111e5010e2fe886a801b1434001802d0416026409187c911f2031c048400381320dec0068133000608c4125813100860524068813903de23cc43281c51b5e1ec20f7c37b026204cc021814d89ba0542098c003049e04c40a64003826204cc001837b051e072c20e8518829b04441b38a27003504e600681310132288468683db11fe143412c886a82670f84099400d8262003410d83ef144d04c6351813904e208c4125824f02620034056814d04f60264207827d0df60f1447f886b0a2616d433487e50f5e07ba13ec13904e208c4125824f02620034056814d04f6288404c427b813223cc35186a510ca23e447b85130f6d05361bd8115052a0f42098c0ad06f604c413d814c84e30dec13f82830087017c04a800d008504e61bd8139012a108402f827c82730dec13881110272072c13ec62b051909c60068a58838b35b447c417589da14f2006c37b001a05d4141828d02660d941b184310c5605420bac37b038a09cc63b81cb03c200341bd81110292034418f832d013209c430e817484e32a2444c4175838a08c418f80990baa0cf41968b490aa21ee43d8872d0dc6371c406888b110e192419d86d706a2128c0a7811b14a500360068271038900360998341067e017400682bb0f3d00361a0833f00ba026451087c909ba003204cc175015205d41bd809900be09f41178100813305f404c43e590e201fc44b428f86f60a0c099805f051d0f8e3ed850b109d0f8618e80ac831f063c1b4854a87bf23fc37d83110d4a096a1edc4a1089a15221ecc97f027d0f5e1ba817f1bb10f4e28d8ab087a3025457c814a878f24443718c84878b03ac074879e82b727a44ab8bb082b305640ad83728787173c2388520874f0f1465f43a1859e0b1c05283928733119c21583eb17d602521c9c1ad07250e561d9804687270bb400d439197c20bae394891512b904d606d813482c717240b142a385d62102048c33100c203941a887230e561ebc4a7892b145612c44258607070a17542ba82d7173608c45348090823b0a8c08e418f8546063a04ec2a30139046e151811a83ef0a8c0fb411f8546047a1b9c2a3121d00661518018846f0a8c11b436985461bfa1b0c2a31aad0d761518ba486a70a8c4b7433785463102194c2a30d510c5e1518756862b0a8c35c430585460e820c8c2a30da10206151808082e30a8c35940758202079403a8067832a02140f38067032203a40b84303942a0c060728a7685fb1a941ae42eb8c9a096a174c1610c6a0e1444e42e38ee61de44a7876517660b862438b7b08aa116c02986d885bb023c5ab42db885a10cc1f680d480b7188402d400b8d46002a0d0c64905b5067632481a0833706740cd42d98546269a099c381026502861ff80a085770de415d4131870204c216bc6210721000e1ba800285470a8c43c82d714fa211a16bc48f091a018416e82e111da0b5c53282d885c30a8c6f0887885bb0dfc45182a310f20b74246845485bb348c3b442d991ca12843c142a385b205f415188ed05ba0b166b989c305890a8e15182dd870e0e0c423801711890a8e16c806105ba211c0e6865f002e142c4628c4f0d46) (ReplayFast.packedGroup 6 0x268c58f80cd0c26194c5b784df1752022c01085a9076a0e6418d83230295033604f802f01422c7c41c80a501170de404f856d17521eac010879d072a03f441b81bd16bd00be420809f048a0e3c428802f014220e40668839013e09141c78851106e037441f808b0b520e42045c38f10a219d433983b9011602ba066c31303a204fc3a887530f761e745a985f70ba216a44738694813f1a7c3528851048a2102017c0f906f221041228851014220e458f809f004216e401782750ba236aa04fc0f906f22104122838f10a2028441c8313019a20fc13a8be10b52243433a874f0772027a07cc633193602861be812510a2193434f81cd01f2210405083ff02621a540aa8471025504c6092885106fa332c26f837d10a21a7c0e680f91082193429b812b80de0594010883707720614477867481430df409288510d3e073407c88411996295c2d1806f004204ac043808f0142132c4e4412b90a21a7c326819f02aa19d4339846708e20ee429040f981de08ec41f833101f104961be824510821a94077825d0baa02242d485b9014a00845b783b5063e0e6208bc30912b5037e0738c58819f0c145c983530e02152c28181da8153025421540a380fe245c199409f94ba20da02fc0af106d00a625b8451028a14bc1c1802908d622ac250859909fa1434434805f12221b8c490898701a2028c05481e51a76027a054c0e1109d028e1d983e4813f079453a8149008a017422d80150ebe253c6c380bd00660ea4110405f8a1a21a43c08761140a0f8c22d80f503ca258c24a4029805207ec02f86a314420f7a02fc003005207ec25b8a99144223fc06f80a10a52017c3098341067a26840eb8015077a09440cf831f047a050a02fc3ef18a206641b5404b8be628aa014c029013e012c02f409f805222dc05e817303920e9202fca2111fd00a600184b702fa05fc01483b3013e02a46c7805e813f05f42128632805305fc45b80bd0006213c25b812b014610842138325063a0dc408b802909fa128404f40a38256000c0be817f045e0dac5e0828b06de108c04a8abb0146062a023c047004102e605c80cf0a3d043607e8020821307dc2fa4107810a07840dc829681ff16a42dc89910041012635083e91596012207bc42d08662c4c0db82e70035012e1c186a3024a071a021c331009621a4352825d008621ac1c780f912ce19dc70b80f70b9207645b440f9876a0cac01040a58b5216e433a809b876a008202dc44d0aa2026c1ed4043809621a432486a504ba175433e80610706010c5328dd7106e00840708089063e0ed456585a908660efc52d83a10d1213f410581470fed012e1c4865f00960ef402d886b0d46150412e405b855616d4198885d100a21c43f287f10fda247439d894f0e5a1eec2f68a15069a175402d81fb10ad012e2da890b0fda1eec3f8872d0fca253c39d891d0c860cc442e8805017e28541a680210416012c435805b0bda215c2ea81fa80970c7c1c186a301f210ac1df804b0716029452340f9885a10cc1f981ca81e70dd411d815f10d61544352838f14f2118433a40ef8d4a0a62069c52d1989031e27f84ae816312bc25284a306e5027618785f680af0f8402b408d8672169a014c429000603fc0e580ef00522fd2010c0c70042023400b8888811b027432f80b1011a22140108259192e2152046c65f0162023442a83b7013a0e0c12e81cf034633bc44383bf009622640ad85a90cea372c3278651130502764368a7d00410236010807581f236f202ac09d14a100860108d0d01610086010807501e5008641d808d10da041c0698075071e008433a85a9186623ac0b785f68043034c03a883b020e22241c78021110a023443680550ce6042442a83d906b1042641d8021110a02344368107111201d444c80d30762221c1e0851d0a36260c084808a80ab20ec069808d00aa21b2084c2a7186628c2083c83b14ce224c250807500422214046886d01e612bc691877c81ef041c70c83c312cd01d601080d31076023412288890cfa01d444280f714ce224c2978109110e2a2c6c34109879a06ac24183c281ef299c44984a110da0edc266838503ca0edc216843305ce19f43298b5880eb0e1427e850d079a21541db81e5085a2d6c219402181a6197c41d808d10da0dfc0b08a651c3a224c250802101ee091429788890b3213f428683cd10aa0edc33b82050c26193c32880750b9d03de41d837f011a299444984a101e612bc3be87790e5a24544758d4c81e7034c1c788991076023443684fd0cee01544d7402186fe2994449828111320e3c07b80f30a52008434a8699111217441df8aef16a503de22681dc81bf0fbc154869b0c2619540aa82f306d5034e44b883b011a378443640b1912e0adc6bf408d811a22640588d0d1afd02360468387048a222414084dd1346031a046c387018e05f46b9808d056e2262058c387016205f46b980c79a1a225a058c551070e29944498d0d089a128444b8549013725d469e408d839a09741c38889002e20ea02ac5a900aa0bac04640558b5201541c88886811b087466f408b8ce2193c0ae819303821a540dd82a5040e06c41018211099e05d203bc72b0e5224ac48a8d5880bf2a641164031945603944dc402f8b72284c4c580f6805b174452b402b8006096a003c00709ba0dec0038115134a00ac01689cf021e)) (q (ReplayFast.packedGroup 6 0x19c5d48093017a026c0218a6704ba01840f28193085a03dc1df800505c6018c0a480d1130e304441380a1114d019e533838504ba018443e84a10a5e166427e850d079a00b405e806702a206fc07c818d02860ab2078c385012502c600f824500ba029c32480bd05fa03fc30e8dd5025e13f4301855119c5029e2ea85510c3a091417e80a70fee1fec3fc89110dc61ed46e380b1094228ac36d802d0662054405e803701fe13f45098349096102c617e80f111920e14021809b114e08e443e81a7029a02c421940f189ba299c53282e9070e08e443940a7848a0bf42ea8c83014e20645338826814f175430e8689077e1a1c29980d31906091417e82f70b5616dc07f85b9017a0cc41ea80a7043a36e43d187a7180e1f1c08440a7813e0e1453381a710f90176686801f00ba029c5d48880814f375c12288cd070a029c086405d803e0914466838511ba20bc0308107025215442ea817102be0b3413b8089021e16a42d585b701e2011402e845b002a1d7c3b081f1129e244437180d30bb604ae6f2837281e30534001806101e204e4141823102da2d2409f87b11abe0e92078c14d0006005409b818502da092409f80ad03f204ac078417189ba09da0afc24513122332094c245119a0e14093c029021b23dc26e8234820f220446e882f003e0b643d881071156038c0504107803e20bc46e888105b21d8422a844b0fee1f143cb8245119a0e14030810d04ee137408a8106821b116c02982450246047c05e82e1090e2dec08640a185b21d8422d805308aa1fdc3cb8731024e17642e980a1062a1b641ae8cdc81430184050819b0a95049e16c876108b61fdc3e28731043a018410085f501a616ac2db826303ee0f740d9410d8a5e063a053c4b704ee2ea4014888080cf0cc4324852f0cbe088c018802d03ca0edc07c8433085a073c1df82e70d16006c54580a709fa019a011c0e51222008c51588f681972d3c1d1839b036e032a059c14d013610ca052cde110e5011e095802c803f3434023885111fe096c00f832f070a1a9453288f9014a37dc01640a589421a941c783b70cee13f41ed84cd039a220a023c01f065e005c07088cf008e00b456388ff071e1a941db86750cee16a41e98161044601dc1a7404781c2011c3958729121a24543f5892b002e038405988ff18020292059c5b503d1029644188cf071e1a940528a5304b9011e489801e805733040b8401f803e00ac47f8047115a220c0018ac710a101be1be82c48057011c44188ad00de00ac428406f8cbe22b402383df11060df40e68123021a00b406d806f0622233c04d80f280df197c456804707be220c1be81cd00de0244059410d915a011c441815f0622233a059c8cf01de22fa023c047061a011c207825a808f02cc01688ad0586233c1db86fb1752011a059c8ad0586087407280b3079e0bf2059c0b3003f007c46740b3843a390c533804305be23e2035c309042a01aa040c08118350126178812680870ddc04d810d015a0fac0bc842a805b3434434804310a62174402804910d60b643a687c50166216c5bf8b53077e00b2059cd0d10d202cc094804310a601241c78a7d106e299443284a1099a0eac04d80a3814602f2024c24510b6343443480b30252010c4298a7d106e299443284a10a5e2ea42cc809b09fa012426641299a1a21a4352869f10d6091442d410789ae136425381070a7d02ce0e8838510b6091443580b30d3e04a2059c1d1070a216c021885306260dfc42b885d100a04a405980ff0bee2a843e240b3816602f20e8c837008629f442940498ca206340b0814316d1010e0218387070620dc00b885a8087010c42d824510d601240be8d7302533434434405b9556061c0a781708093010c42d824510d6005c41b8d0d10d21a7c532805b10c9010e02188591a1a21a435286530756097405282f7009221aa08fc0b7067a0a7a058ca531b7216a4105822303a1015600b884e808336e43d5876718dd004e25080548013004c004401197e615b42b485b7023e155405840098022002402040ed8a9e04a204cc64f01d9008604c802082c7058c01041d1874200820e7c2ab05b9024e0498020801f003c01041c785720082002c0050041071616d802081db03b4010412f825e0082064c0c90041070e17f8020838308f401041bf9bbe00820dcce3f004106c65a08020834f2b2c0104121824200820d2c2ab1865035606a802083472cb401040b7816e00820cccae10041064e51c8020831b296c010418593be0082039c073004101c6038802082f30c6c010416f858200820b0c5c90041057615585ce80f301e4010415b853a00820a8c3b90041053618f8020828f0aac19341458592008203dc07b0041050e2e58020827f0b1c010413b859e008209cc229004104de113802082670c84010413186460082095c3b3004104961d68020809f013c18340fd85ea055207cc6511bfd03763d6877d01ca29ea066c7b31ad902be14d802080971434297804a80af015c12b40a1834e069204fc89d000e21ca034c36900d1022e0458021005e20f4329883f0c9a21441ea85b9013e02845d488388143056c12e408b96de172c0458839063e296c5b785cb076a194c327866b015e121459681ff010e023c17681eb085d022e10e8b6f0b96194c41f809f1b960c0c41b402f814220e404f802f06f2) (ReplayFast.packedGroup 6 0x17402d801300c208746f08055105e23741bf8313000a02f416587230e5224343bf86bf122a1d3c1338b7f0d96303c1d38231077e06441b8833701ea091c2958a04800b0dfc46e882f043a0184143833d000a01ac1b588f701ea08c42b1870b0e1a1dfc48486e301be28141a58d151142019e295811a80b7004c03388810b6a21bc02d850b0cd20cbc3f287f1123a1d5439681b30d9609546608aab0bd6061c0f98b5080cf004c10e8de101ee20bc45583c9079624c406b8729121a019c48a874f17e63484040406780ce016e43a8809110216d4437881507920f2c3f887550e5a1b2c02d40f79bc20c4c70d88aa81d705f416240d58cea385c2cf815c81730cd470b815c8097385c1a3403182be066a00dc0f90062012c00d408d84620232054c1610559003e097800e805b011c1bc80a8804701cc07b802d02d605a428f81a30046056c05c40c18266011c0e98385086610b40c980d4812f05341ba842880d3103c1df8095012e01a409e400f8686003a01ec03d085502be0ab819a81570e140e98253085a0b9c0a380ab029203ac07481831c160302056c1d9086502a60e281db03b203540544071864a02ea035c13706d900c609781950061012e0978197015d00c607c8167073d009e09c819a804b0b4445e402380e2120c23d80270275002e0128101067a22f4001888100462ea4005402582020cf445e80031102103c46e882f0062085403580248063040419e88bd00062204005821d004b0cb41bb813314ca00c447b40238202074c04a861300060ddc0118133033610c40af81468047074c1bb812502660712005c04b02020cfc1a080150c2e02541bb8023024a01e407581c5085203dc01680d509e604440128e1d0016119c28f40238c92012c1bb8003015a0a5c26e88f70a1a008c3cb8cdc815b040403086170246091c08a83650a5e114408985d10a1a25e2025c1010c2e048c0de80ad03a607d40d48247022a012c0af8208815f02bc1ce40ed86620cbc45e83d71155030e48687a71a2902ee0c9818f00350026004864a814b04e40d04083844603944dc8a7280eb0e040e9843280df07040df867a80a70f34009404d843a27dc4ae400f81f2056c007816b0745004e00988731182206410e806f1082020c46682fd05b201d43b0845b009a014c05287ad0f561cb4390892b126229e406382e909ba232425084cd095e05440e885090b72069419488ae814b087410c856d0ad216a4304867514fe03940a840838026029203ac2a300df004c53e8872802701bc04183871082038403b8d0d119a0bf440c806f01060e1c420801301c20cbc03088c100ea0a4c27e84b506161dcc3be8779123a1cb43b28915154a115410980bb0b5219d461a8359037d02ee2258a530aca05f4227854f0eb2040c355823108f9020e04180bb14ca343417e88cc817701bc42080e1017601de2dc822300ee2a9205dcd0d119a0bf4076808300de02ec1c780750cea030c0b0817901f901d603a81508177343446685d5017503b60be82c501d9020e464808301db3434466409f889a02c2041c81900de004c4208061010501be12f8061113a0df40378841013e3434466808385fa0bbc0e6844d07b626c4058406f86fa038403788c908a2261c64f877902fa05fc48a82c5020603b4466406f81c20df4037808305fa07342ea8dd70177022464b85a902a219d41ab867a81070384466863d028101be1be8d0d119a0e3c17e8635039a020c0b884cb134a01bc1b683710482066c4e4833d049e1f2c128819f115e0244094406f86fa343446682fd0c6a073404184cb134a05c409b8185115e006c037809106c60d040d887ca81070bf41c781a1003e03f409b8185033e119c23888af0ce619d40c5809102a101be1be838f05fa01bc31a81cd059a02440ee8181030a006c08c89a5017605e426280c30c3619cc33a808302a2119c0c540bb803e136c6dd8251033e04a405d411983ba06040c2801b02320d9c26484cb0362186c07e855f0f9507761b684cb034103f600f80fd034105ce0b981ea831705cc290402d831600b20a8c1510059076e0ef802c80e701cc0164189831200b203cc0790059060e0c1802c81d703ac01641d983ce00b20ebc1e30059074e0f2802c83a30ec401641c7875200b20e0c3b7005903a6074802c80f701ec01641bf8a3a00b20b5c16b0059059e0b3802c82d305a401641b78cfa103200fc695003d068634c801e83371a5c00f419787f6007a0cac3fd003d064e1f9801e831f0fc400f418587fe007a0c0c401003d05e629b801e82e314ec00f415f832e007a0abc3e9003d04e61f7801e826f0fe400f41358d42007a099c6a3003d04be32c801e8193000c06440c78946031a094c1330381003e1a1800e800b0e34002412581360e92086c6cb0057095401541098d3e007a083c01f0d3e19d2067c4bb089d01ae286813501ca0c2410a806106622b74391872b0e521cec4a7879d0e3e1eec0ab81a10bee309c03585af019d021604281c700e204e409d40f9824a00b2024c28d050601240be40f7832a00b206ec51b0059015602a88cc8163154469e409396aa2202033c0671bc222aa033c93103021ca202ecd0d1101001600f824500ba0bf400f805d0162096c033821d070a2ea404980bd000a0c0c016406381ba1cb456e400584b60e1400f805d0162))) (q (q (ReplayFast.packedGroup 6 0x69c1df809b0aa200040a6802d0032076405e839317621ffc3fb86c30dc606e40c4807b031a070c33b816f00922dbc0228ab4802304b45b6845a801f03843ff87f700131cb448886e306c23562003c0d306a5000e686800500c2000412280130006202444086a501e2010c53380bd00fa21bc43e864907aa12842978d87003e18343fb84ff12221b5c08e89868007000c000824500260e140038126800700e42a88001048a004c0018061070a175404485730b5216dc2d5803b086e002400b827709ba043c007850d14f21dcc3bb87af0f32240c6138b930a89003e00085d5011216a4002814d008e074c21483bf001e02f40198073010a066400a400f8aa2018400085d50ae610dc01d80890b5616dc32480cd05ae08fc3fb89110dc60cec063812a80130014000809b0d4a029c31d8674800b2ea405f801b001e000412280130d4a002400285b90382375c12e886f00fe1e9c3e385f705f20042004c32f0106000412280131bae006c01080091012008a00dc0011bae091400982230b722374440802900fe08043d587a70bb2174c3b3892b0f3a1f1c22a80c7013a0072004c001048a004c0e383550d4a194c0d58053004202e42d08009003620e2011c001048a004c6eb802311ba008443a4023800202f41ea8649065e088c030807f0f4629fc39d894f01b2039c0ce8406803f04144eb401d889e1b643ac853318260c5a002c3790009006e0708076803310cc21581d900650046215843303b20252004c38514ca032c0554005870621ba000cd0d000a000400480110032325c427401981ca04cc07880bd0032220410e806280330cc41c2850d01ca2374417814d000629e46d38a7f0efa1de4022820b044a084c37e8915051a0a0c0be816d14a616a42db85ab028a0564032817a80230014000800900320014000809b071e04d400d80230002001404d838f026a00442d481430cee062c27681a102ae007a00dc0050002026c09a838f0022050c0b0801b0ced006600e801901360e3c09a802382720484052803106f200f200cc021003221ba010c38301d5007604d8135003a03cc010401b8036062a010c13501360e3c00c8011013219dc00d8162803b0e3c0088161010219dc00dc4ed01f900661808358801300140008133001200640608b18803300140008047071e0064008814302c219dc06e8a7d05c9006600280c1000100260008133000a006409980470012220200cc38f008e0174004c14d07060022002c005001f088c2dc850d01ca32c2002c01b0446000400e800f0266001405e812f015e17442dc8de10612213c5c7870f057d0016002801b003a003c17d83090b72097c1118061109e0ccc06187230e521c7448e86bf122a083c15a82b104c2024c15e8217009e0a4400c806d01f61b32007c00102660e1400780a2803f01f4026401b8036088c00f88810b72336200fc005000204cc12e401b8446001400081350b72006c00e825d072e20e200ec001071e04d40e080d5015e028a00dc001071e04d41c2801b017a055c02b83ab04a602bc21681cf007d006e00d83310105006e000838f026a074c0e08385085a19dc06a8a67032605d400f4009885610cc0ec80ba800b000400281331b8e1e9c3e381c9017a04bc05785d1022d001611180090b72001466c8880800b00246e387ad0e5a000409980051072088c1c7801d01aa07041d5801a803b009c05782688013088c0028001001200746e387ad0f4e1cb43f5835b198e213a00ec13307060994007c12f02ae071c05781a1085a10ac0d7803e80130024007401b81b6024405e400f80020e3c09a81c1070603540cd81930176072c05640058002001412f8c9b026624ea004c2230a1a020c305878a800b371c3d5892b14f2371c3d387eb0b72000400280090006003c00bcd0d1155003e197838103a615446e387a70fd61eac3b385b90446205404f845b11ee011426e815301a2267a002c001000a326c1354009902a2202002c1d3070204d40e0842d00e201d2000c0010b02004a000c01302ca0004007800502a20e3c0044005800a00040a88017071e04241c380fd0cee29940ba808f037605540cd401782a20584008c38f020d003e0008151071e003c004c1091c2e19d433b816101ba0022007c001000a001e1c380ea8003004c00b80131a1a00140078d0d11560014686884f000e2374417800109421134020810b15aa02c40a78066801f059442788dd105e003c2a8832f021603141128213029e1ac4370801b00221d54086401b865e018452980b1013e02243d18571123a02d2007c32f070e2374417817d001e042c00887550e5a01aa008c77d0f5a031c08d814f14fe039c008400f865e20bc085800f05f217dc3e787c50e5a244437183c70bd6031c2b28509046d003e085835511ba20bc010800f004a006c27f850900461da43d6845b0ada159400e823680471d5403c810c80370f1c01a874d0e621d843cb802b036a11542a2875b019d003e00780f9002a03a41a280550046006a03cc0610e5a1ce44898aab0416053c046828480d71b2c555814f0055016e09d813f00e601e40b685e4800b016c439858100b621cc03580048103050c054406b871e04240b2805d82a219d4106867680b72ea4009817700260014189821d071e04240a8824d0ce900160028017002501560eb801a800b) (ReplayFast.packedGroup 4 0x2e0028001048a004c004802d0d4a343442781d3016e02f446e882f06f2011c0308003001604c421482d9077e1e5c3fb8059090e2dec03440099a1a000c53e8008801b343453e8002801334340018005043a018400082450026001c0048389001a10ec1218dee801b003c0008005048a004c00380090d4a011c6868003107a20441c281d314ce10b445383bf05b20032007c00500020914009800700120cc41c486a50132011c0308d0d000625241ea800f0116299c2b380a0801f19dc06e804a80131a9404c8047017a00dc078805e800f3434001882f11ba22ac00082d901421ec40714003800600041228013000a001c44088390d4a325c04c805d0ca2020403782ac800f000c0008245002600140a68383000e05f4075882f11ba213c07680e10012116c022801705190026070876900121d82003c001048a000c00a884f192e001442780e10002237441785d500260e0c0a68047011209dc2db85ab003222ac0088007017a0a1c6e8833d012e07640a5400780c20004198800f16f6121c003401180a2075400840198002175404485a901c200141aa832f00b6005e1058a7e802b000412280130706001435281a7016606b41df85d5002a03940b98087002e06dc07f8088802f143407780bd176218a43fb40158706001435280b3037a)) (q (ReplayFast.packedGroup 2 0x1c002800901ca3434001821d00020914009884f0016032408f4007801203946868003043a001c005c0630179001e00082450026001c352800901ca14346868003043a03fc65840099a1a000c53e800b000200141228013001200b43528d0d109e074c05b80bd0c920de4001821d04ee36e426e82d50f45) (ReplayFast.packedGroup 0 0x68001048a004c002800700061a94021802e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267038 : (runProg 6 (evenMask 217) (s2267038,get4 s2267038 0) p2267038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h42 h44 h48 h50 h56 h58 h64 h90 h100 h106 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267038 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z847 65),Z1598,(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3997,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1016,(R u101 Z1937 101),Z3226⟩,⟨Z509,(R u56 Z1189 56),(R u48 Z2332 48),Z3472⟩,⟨Z682,Z1437,Z2627,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3918,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z881 26),Z1641,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z342 7),Z4037,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R u57 (R u42 Z2067 42) 57),Z3294⟩,⟨Z545,Z1220,(R (R Z2377 u106 106) u112 112),Z3534⟩,⟨(R u7 Z720 7),Z1497,(R u101 Z2736 101),Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3945,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z935,(R u101 (R u65 Z1703 65) 101),(R u57 Z3111 57)⟩,⟨⟨Z410,Z4065,Z410,Z410⟩,Z1121,(R Z2194 u44 44),Z3337⟩,⟨Z586,(R u121 Z1277 121),Z2434,Z3596⟩,⟨(R u48 Z762 48),Z1554,(R u50 Z2770 50),Z3824⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3969,(R Z189 u100 100),(R Z189 u100 100)⟩,Z973,(R u101 Z1889 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4101,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u7 Z1149 7),Z2276,Z3427⟩,⟨(R Z623 u5 5),(R Z1366 u28 28),(R Z2537 u114 114),Z3653⟩,⟨Z790,Z1579,Z2845,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3899,(R u65 Z23 65),(R u65 Z23 65)⟩,Z859,Z1603,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),Z4002,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1020,Z1957,(R Z3233 u64 64)⟩,⟨Z519,(R u56 Z1195 56),(R u48 (R u42 Z2340 42) 48),Z3506⟩,⟨Z693,Z1447,(R Z2642 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,Z1653,(R Z3024 u60 60)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u121 Z2106 121),Z3318⟩,⟨(R (R Z570 u28 28) u44 44),(R Z1232 u120 120),Z2382,Z3568⟩,⟨(R u71 Z733 71),Z1529,Z2753,Z3780⟩⟩,⟨⟨⟨Z155,Z3950,Z155,Z155⟩,Z944,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z424 65),Z4071,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1125,Z2200,Z3353⟩,⟨Z593,(R u26 Z1296 26),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3613⟩,⟨Z770,Z1558,Z2788,Z3829⟩⟩,⟨⟨⟨Z264,Z3978,Z264,Z264⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1895 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z467,Z4122,Z467,Z467⟩,(R u71 Z1165 71),(R u37 Z2291 37),Z3433⟩,⟨Z631,Z1388,(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3660⟩,⟨Z801,Z1583,(R Z2856 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z869 26),Z1614,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z331 71),Z4007,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),Z3246⟩,⟨Z525,Z1199,(R u48 Z2344 48),Z3512⟩,⟨Z702,Z1475,(R u124 Z2682 124),Z3756⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,Z917,Z1657,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,(R Z1098 u30 30),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3323⟩,⟨Z576,(R u57 (R u26 Z1242 26) 57),(R u48 Z2389 48),Z3574⟩,⟨(R u71 Z742 71),Z1536,(R u50 Z2758 50),Z3786⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3959,(R u36 Z159 36),(R u36 Z159 36)⟩,Z952,(R Z1813 u100 100),(R u121 Z3137 121)⟩,⟨⟨Z440,Z4082,Z440,Z440⟩,Z1129,Z2214,Z3384⟩,⟨Z597,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u57 (R u50 Z2490 50) 57),Z3617⟩,⟨(R u48 Z774 48),Z1563,Z2806,Z3833⟩⟩,⟨⟨⟨Z285,Z3983,Z285,Z285⟩,Z1002,(R u101 Z1901 101),Z3204⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4130,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u71 Z1172 71),(R u101 Z2310 101),Z3439⟩,⟨(R Z651 u69 69),(R Z1392 u123 123),Z2613,Z3670⟩,⟨Z811,Z1588,(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3909,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z877 50),(R (R Z1631 u28 28) u64 64),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z335 7),Z4016,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),(R Z3260 u123 123)⟩,⟨Z535,Z1209,Z2349,Z3524⟩,⟨(R u7 Z707 7),Z1489,(R u37 Z2716 37),Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3940,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z924,(R u37 (R u1 Z1677 1) 37),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨(R u1 Z395 1),Z4057,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1108,Z2187,Z3328⟩,⟨Z581,(R u57 Z1251 57),Z2424,Z3579⟩,⟨(R u71 Z749 71),Z1546,(R u56 (R u50 Z2766 50) 56),Z3792⟩⟩,⟨⟨⟨Z178,Z3964,Z178,Z178⟩,Z966,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R u121 Z3144 121)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4093,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u7 Z1139 7),(R Z2221 u123 123),Z3390⟩,⟨Z605,(R Z1362 u28 28),(R u57 Z2503 57),Z3644⟩,⟨(R u48 Z778 48),Z1569,(R u56 Z2815 56),Z3840⟩⟩,⟨⟨⟨Z290,Z3988,Z290,Z290⟩,Z1009,(R u101 Z1932 101),(R Z3209 u122 122)⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,Z1182,(R u101 Z2320 101),Z3452⟩,⟨(R Z675 u30 30),(R u124 Z1427 124),(R Z2619 u52 52),Z3712⟩,⟨(R u1 Z825 1),Z1592,(R u57 Z2919 57),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),Z1600,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z319 71),Z3998,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1017,(R u101 Z1939 101),Z3229⟩,⟨Z512,(R u56 Z1191 56),(R u48 Z2333 48),Z3500⟩,⟨Z685,(R u124 Z1438 124),Z2630,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3919,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u50 (R u26 Z882 26) 50),Z1642,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1067,(R u57 (R u42 Z2070 42) 57),(R u124 Z3297 124)⟩,⟨Z546,Z1222,(R (R Z2378 u106 106) u112 112),Z3563⟩,⟨(R u7 Z722 7),Z1498,(R u101 Z2740 101),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z938,(R u101 (R u65 Z1704 65) 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1122,(R Z2195 u44 44),Z3339⟩,⟨Z588,(R u121 Z1279 121),(R u48 Z2439 48),Z3609⟩,⟨Z764,Z1555,(R u50 Z2771 50),Z3826⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3970,(R Z190 u100 100),(R Z190 u100 100)⟩,Z976,(R u101 Z1890 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u26 Z457 26),Z4102,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3428⟩,⟨(R Z625 u5 5),Z1378,(R u50 Z2548 50),Z3654⟩,⟨Z795,Z1580,Z2850,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z864,Z1604,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),Z4003,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1021,Z1958,(R Z3234 u64 64)⟩,⟨Z520,Z1196,(R u48 (R u42 Z2341 42) 48),Z3508⟩,⟨Z699,(R Z1469 u30 30),(R Z2644 u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3929,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z912 u90 90) u114 114),Z1654,(R u124 Z3095 124)⟩,⟨⟨(R u71 Z366 71),Z4048,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R Z2112 u106 106),Z3319⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1233 u120 120),(R u48 Z2383 48),Z3569⟩,⟨(R u71 Z736 71),Z1530,(R u56 (R u50 Z2754 50) 56),Z3782⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3952,(R u36 Z156 36),(R u36 Z156 36)⟩,Z945,Z1765,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z427 65),Z4074,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1126,Z2203,Z3372⟩,⟨Z594,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3614⟩,⟨(R u48 Z771 48),Z1559,Z2799,Z3830⟩⟩,⟨⟨⟨Z267,Z3979,Z267,Z267⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1896 101),Z3187⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,(R u71 Z1167 71),Z2299,Z3434⟩,⟨Z635,(R Z1389 u123 123),(R (R u50 (R Z2566 u34 34) 50) u58 58),Z3661⟩,⟨(R Z806 u112 112),Z1584,(R Z2857 u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 (R u26 Z873 26) 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z332 71),Z4009,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),Z3247⟩,⟨Z526,(R u56 Z1200 56),(R u48 Z2345 48),Z3514⟩,⟨Z703,Z1477,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3757⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,Z919,Z1658,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R Z1101 u30 30),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3325⟩,⟨Z577,(R u57 (R u26 Z1244 26) 57),(R u48 Z2392 48),Z3575⟩,⟨(R u71 Z745 71),Z1540,Z2762,Z3787⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3960,(R u36 Z160 36),(R u36 Z160 36)⟩,Z956,(R Z1814 u100 100),(R u121 Z3138 121)⟩,⟨⟨(R u26 Z443 26),Z4084,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1132 7),(R Z2217 u123 123),Z3385⟩,⟨Z598,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u57 (R u50 Z2493 50) 57),Z3618⟩,⟨Z775,Z1565,(R u56 Z2808 56),Z3835⟩⟩,⟨⟨⟨Z287,Z3984,Z287,Z287⟩,Z1003,(R u101 (R Z1904 u69 69) 101),(R Z3205 u122 122)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4131,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R u71 Z1174 71),(R u101 Z2311 101),Z3443⟩,⟨Z652,(R Z1393 u123 123),(R Z2615 u52 52),Z3707⟩,⟨(R u1 Z814 1),Z1589,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3910,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z878 26),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z337 7),Z4034,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1051,(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3262 u123 123)⟩,⟨Z538,Z1210,Z2365,Z3528⟩,⟨(R u7 Z710 7),Z1494,(R u37 Z2719 37),Z3761⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3941,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R u37 (R u1 Z1678 1) 37),Z3105⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,Z2188,Z3331⟩,⟨Z583,(R u57 Z1254 57),Z2427,Z3589⟩,⟨(R u71 Z751 71),(R Z1549 u90 90),(R u56 Z2767 56),Z3803⟩⟩,⟨⟨⟨Z179,Z3965,Z179,Z179⟩,Z968,(R (R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44) u52 52),(R u121 Z3149 121)⟩,⟨⟨(R u26 Z452 26),Z4094,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1145 7),(R Z2222 u123 123),Z3403⟩,⟨Z609,(R Z1363 u28 28),(R u121 Z2525 121),Z3645⟩,⟨Z779,Z1571,Z2824,Z3853⟩⟩,⟨⟨⟨Z293,Z3989,Z293,Z293⟩,Z1011,(R u101 Z1933 101),(R Z3210 u122 122)⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,Z1184,Z2325,Z3456⟩,⟨(R Z677 u30 30),Z1428,Z2621,Z3713⟩,⟨(R u1 Z830 1),Z1594,(R u57 Z2920 57),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z853 65),Z1601,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z320 71),Z4000,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1018,(R u101 Z1940 101),Z3231⟩,⟨Z514,Z1193,(R u42 Z2335 42),Z3501⟩,⟨Z687,(R u124 Z1439 124),Z2633,Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 (R u26 Z884 26) 50),Z1647,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z362 71),Z4040,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1070 u69 69),(R u57 (R u42 Z2074 42) 57),(R u124 Z3303 124)⟩,⟨Z557,Z1225,(R Z2379 u112 112),Z3564⟩,⟨(R u7 Z723 7),Z1499,(R u101 Z2742 101),Z3776⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,Z940,(R (R (R Z1759 u100 100) u106 106) u114 114),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z418 65),Z4068,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1123,Z2197,Z3341⟩,⟨Z590,(R u121 Z1280 121),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3610⟩,⟨(R u48 Z765 48),Z1556,(R u50 Z2772 50),Z3827⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,(R Z991 u28 28),(R u101 Z1891 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4116,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u71 Z1161 71),(R u37 Z2281 37),Z3430⟩,⟨Z626,Z1381,(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3656⟩,⟨Z796,Z1581,(R Z2853 u120 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z866 26),Z1605,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z328 71),Z4004,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1022,(R u37 (R u7 Z1971 7) 37),(R Z3235 u64 64)⟩,⟨Z522,(R u56 Z1197 56),(R u48 (R u42 Z2342 42) 48),Z3509⟩,⟨Z700,(R Z1470 u30 30),(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3930,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z915 u90 90) u114 114),Z1655,(R u124 Z3096 124)⟩,⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1077,(R u42 Z2124 42),Z3321⟩,⟨(R (R Z572 u28 28) u44 44),Z1235,(R u48 Z2385 48),Z3570⟩,⟨(R u71 Z739 71),Z1534,(R u56 Z2755 56),Z3783⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3955,(R u36 Z157 36),(R u36 Z157 36)⟩,Z947,(R u36 Z1773 36),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z431 65),Z4077,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1127,Z2205,Z3375⟩,⟨Z595,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3615⟩,⟨Z772,Z1560,(R (R Z2800 u114 114) u120 120),Z3831⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3980,(R Z269 u5 5),(R Z269 u5 5)⟩,Z999,(R u101 Z1898 101),Z3188⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4128,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u71 Z1169 71),(R u101 Z2304 101),Z3436⟩,⟨Z644,(R Z1390 u123 123),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3663⟩,⟨(R Z808 u112 112),Z1585,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u26 Z875 26),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2942 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4012,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R Z3258 u123 123)⟩,⟨Z529,(R u56 Z1201 56),(R u42 Z2346 42),Z3515⟩,⟨Z704,Z1484,Z2700,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,Z1659,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1102 u30 30),(R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58),Z3326⟩,⟨Z578,(R u57 (R u26 Z1245 26) 57),Z2408,Z3577⟩,⟨(R u71 Z746 71),Z1541,(R u56 (R u50 Z2764 50) 56),Z3789⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3961,(R u36 Z161 36),(R u36 Z161 36)⟩,Z958,(R (R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44) u52 52),(R u121 Z3142 121)⟩,⟨⟨(R u42 Z444 42),Z4087,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1135 7),(R Z2219 u123 123),Z3386⟩,⟨Z599,Z1341,(R u57 (R u50 Z2497 50) 57),Z3619⟩,⟨(R u48 Z776 48),Z1566,(R u56 Z2811 56),Z3837⟩⟩,⟨⟨⟨Z288,Z3985,Z288,Z288⟩,Z1005,Z1905,(R Z3206 u122 122)⟩,⟨⟨Z493,Z4142,Z493,Z493⟩,(R u71 Z1175 71),(R u101 Z2313 101),Z3445⟩,⟨Z659,Z1425,(R Z2616 u52 52),Z3708⟩,⟨(R u1 Z817 1),Z1590,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 (R u26 Z879 26) 50),Z1634,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z339 7),Z4035,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,(R (R (R Z2062 u100 100) u112 112) u120 120),(R Z3263 u123 123)⟩,⟨Z540,Z1213,Z2375,Z3530⟩,⟨(R u7 Z713 7),Z1495,Z2722,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,(R u101 (R u65 Z1692 65) 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z401 1),Z4063,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1112,(R Z2191 u44 44),Z3333⟩,⟨Z584,(R u121 Z1274 121),(R Z2430 u112 112),Z3591⟩,⟨Z758,(R Z1551 u90 90),(R u56 Z2768 56),Z3806⟩⟩,⟨⟨⟨Z181,Z3966,Z181,Z181⟩,Z969,(R u37 Z1876 37),(R u121 Z3150 121)⟩,⟨⟨(R u42 Z453 42),Z4099,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1146 7),(R u124 Z2259 124),Z3424⟩,⟨(R Z620 u5 5),(R Z1364 u28 28),(R u121 Z2529 121),Z3651⟩,⟨Z785,Z1572,Z2832,Z3854⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3991,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1012,(R u101 Z1934 101),Z3211⟩,⟨⟨Z500,Z4161,Z500,Z500⟩,(R u56 Z1186 56),Z2329,Z3458⟩,⟨(R Z678 u30 30),(R u124 Z1429 124),Z2624,Z3715⟩,⟨(R u65 Z840 65),Z1595,(R u57 Z2921 57),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3898,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z854 65),Z1602,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z321 71),Z4001,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1019,(R u101 Z1941 101),(R Z3232 u64 64)⟩,⟨Z515,Z1194,Z2339,Z3505⟩,⟨Z689,(R u124 Z1440 124),(R Z2641 u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,Z1652,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R u121 Z2102 121),(R (R Z3314 u112 112) u120 120)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1231 u120 120),(R (R Z2381 u106 106) u112 112),Z3566⟩,⟨(R u7 Z725 7),Z1528,Z2748,Z3778⟩⟩,⟨⟨⟨Z152,Z3949,Z152,Z152⟩,Z943,(R (R Z1761 u100 100) u114 114),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z421 65),Z4069,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1124,Z2198,Z3352⟩,⟨Z591,(R Z1282 u90 90),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3611⟩,⟨(R u48 Z768 48),Z1557,Z2773,Z3828⟩⟩,⟨⟨⟨Z261,Z3975,Z261,Z261⟩,(R (R Z992 u28 28) u52 52),(R u101 Z1892 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4117,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R u71 Z1163 71),(R u37 Z2285 37),Z3432⟩,⟨Z628,Z1384,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3658⟩,⟨Z798,Z1582,(R Z2855 u120 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z868 50),Z1606,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z330 71),Z4006,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),(R Z3236 u64 64)⟩,⟨Z523,(R u56 Z1198 56),(R u48 Z2343 48),Z3510⟩,⟨Z701,(R Z1472 u30 30),(R Z2646 u123 123),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z916 u90 90) u114 114),Z1656,(R u124 Z3097 124)⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1097 u30 30),(R (R (R u42 (R Z2138 u34 34) 42) u44 44) u58 58),Z3322⟩,⟨Z575,(R u57 (R u26 Z1239 26) 57),(R u48 Z2388 48),Z3572⟩,⟨(R u71 Z740 71),Z1535,(R u56 Z2757 56),Z3784⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,Z948,Z1791,(R u121 Z3136 121)⟩,⟨⟨Z436,Z4078,Z436,Z436⟩,Z1128,Z2207,Z3382⟩,⟨Z596,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2488,Z3616⟩,⟨(R u48 Z773 48),Z1562,(R (R Z2802 u114 114) u120 120),Z3832⟩⟩,⟨⟨⟨Z284,Z3982,Z284,Z284⟩,Z1000,(R u101 Z1899 101),Z3199⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4129,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u71 Z1171 71),(R u101 Z2307 101),Z3437⟩,⟨(R Z647 u69 69),(R Z1391 u123 123),Z2594,Z3665⟩,⟨(R Z809 u112 112),Z1586,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z876,(R (R Z1630 u30 30) u64 64),(R u121 Z2943 121)⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R Z3259 u123 123)⟩,⟨Z531,(R u56 Z1202 56),(R u42 Z2348 42),Z3521⟩,⟨Z705,Z1487,(R u37 Z2703 37),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z392 1),Z4055,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1106,Z2170,Z3327⟩,⟨Z579,(R u57 Z1248 57),Z2420,Z3578⟩,⟨(R u71 Z748 71),Z1542,(R u56 (R u50 Z2765 50) 56),Z3791⟩⟩,⟨⟨⟨Z162,Z3963,Z162,Z162⟩,Z961,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R u121 Z3143 121)⟩,⟨⟨(R u26 Z446 26),Z4088,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1137 7),(R Z2220 u123 123),Z3388⟩,⟨Z602,Z1359,(R u57 Z2499 57),Z3620⟩,⟨(R u48 Z777 48),Z1568,(R u56 Z2813 56),Z3839⟩⟩,⟨⟨⟨Z289,Z3986,Z289,Z289⟩,Z1006,(R u37 Z1913 37),(R Z3207 u122 122)⟩,⟨⟨Z496,Z4145,Z496,Z496⟩,Z1177,(R u101 Z2317 101),Z3446⟩,⟨Z665,Z1426,(R Z2618 u52 52),Z3710⟩,⟨(R u1 Z821 1),Z1591,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 Z880 50),Z1635,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z340 7),Z4036,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1058,Z2064,(R u124 Z3291 124)⟩,⟨Z541,Z1219,(R (R Z2376 u106 106) u112 112),Z3531⟩,⟨(R u7 Z714 7),Z1496,(R u101 Z2729 101),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z932,(R u101 (R u65 Z1698 65) 101),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z402 1),Z4064,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1115,(R Z2193 u44 44),Z3335⟩,⟨Z585,(R u121 Z1276 121),(R Z2432 u112 112),Z3593⟩,⟨Z761,Z1553,(R u56 Z2769 56),Z3823⟩⟩,⟨⟨⟨Z184,Z3967,Z184,Z184⟩,Z970,(R u37 (R Z1888 u5 5) 37),Z3158⟩,⟨⟨(R u26 Z454 26),Z4100,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u7 Z1148 7),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3425⟩,⟨(R Z621 u5 5),(R Z1365 u28 28),(R u121 Z2532 121),Z3652⟩,⟨Z787,Z1577,Z2843,Z3861⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3994,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1014,(R u101 Z1936 101),Z3225⟩,⟨⟨Z503,Z4167,Z503,Z503⟩,Z1187,(R u48 (R u42 Z2330 42) 48),Z3469⟩,⟨Z679,(R u124 Z1430 124),Z2626,Z3716⟩,⟨(R u65 Z843 65),Z1597,(R u57 Z2922 57),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267038 ok2267038)
