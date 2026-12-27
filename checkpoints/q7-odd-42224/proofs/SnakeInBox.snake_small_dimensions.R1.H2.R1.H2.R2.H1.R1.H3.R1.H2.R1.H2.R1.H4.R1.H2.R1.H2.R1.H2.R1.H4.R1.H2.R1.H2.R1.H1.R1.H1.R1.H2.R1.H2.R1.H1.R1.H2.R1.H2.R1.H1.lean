import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (lf 6912548903) (lf 1728659) (lf 7449976937)) (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (lf 35737416622121) (lf 14832853203) (lf 14020088513050675347516)) (node (node (lf 18143619751945) (lf 116560715481146) (lf 18143619751945) (lf 18143619751945)) (lf 1144019871287591070) (lf 12986944728738600517712) (lf 3293455)) (node (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 128107668906121) (lf 57731273269289) (lf 3506497))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (lf 10920940892388331929608) (lf 121510599237843) (lf 1007735)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 53332555702301) (lf 1720444884832075870)) (node (node (lf 10404368998033204142098) (lf 16644571200) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 581699) (lf 9445746396616225063072) (lf 3473689)) (node (lf 123705863954589) (lf 1925315) (lf 1049465172316979368) (lf 3244363))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 1108007568218308758) (lf 1728691)) (node (node (lf 11879587985) (lf 11274838056) (lf 11879587985) (lf 11879587985)) (lf 1581209) (lf 139103322218701) (lf 141304358772929)) (node (node (lf 51131384602653) (lf 16912449603) (lf 51131384602653) (lf 51131384602653)) (lf 97926681079912863791333380) (lf 64328745918501) (lf 3211559)) (node (lf 2886000675) (lf 13758931085) (lf 1941613) (lf 3162463))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062946280693858444) (lf 16711884953) (lf 141303956185305)) (node (node (lf 46730922074117) (lf 13423181896) (lf 46730922074117) (lf 46730922074117)) (lf 35738222026781) (lf 69825364451359) (lf 3293443)) (node (node (lf 6375596059) (lf 15034081376) (lf 6375596059) (lf 6375596059)) (lf 15503794375) (lf 108203214755541699262988326) (lf 3473719)) (node (lf 125905692565667) (lf 6510223433) (lf 1067481769849749676) (lf 3424613)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506545) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 51132995624981) (lf 7449747505)) (node (node (lf 139271) (lf 10201194520) (lf 139271) (lf 139271)) (lf 4362477609) (lf 999920078253867162) (lf 14020088509751603462204)) (node (node (lf 10330573011789929414664) (lf 16644522042) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 175926223011872) (lf 12986944728738332016672) (lf 3490065)) (node (node (lf 35736342732825) (lf 126459138850916) (lf 35736342732825) (lf 35736342732825)) (lf 8560262142083443769480) (lf 7047028777) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (lf 11879653513) (lf 120960776315090) (lf 1007715)) (node (node (lf 5435957257) (lf 10469629980) (lf 5435957257) (lf 5435957257)) (lf 1466515) (lf 68725718491165) (lf 141304358756543)) (node (node (lf 102814874558611) (lf 13423370312) (lf 102814874558611) (lf 102814874558611)) (lf 1630403) (lf 6778806307) (lf 3244315)) (node (lf 123705863938201) (lf 5436448837) (lf 7449976939) (lf 3178833))) (node (node (node (lf 1630343) (lf 1409159) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 48933972287513) (lf 7852564565)) (node (node (lf 1543675923) (lf 13892911144) (lf 1543675923) (lf 1543675923)) (lf 2039961) (lf 121510330736797) (lf 141303956119745)) (node (node (lf 85837127663781805736230924) (lf 13422420040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 117111478853765) (lf 107598382910851810972958756) (lf 3408169)) (node (lf 11208532131) (lf 663631) (lf 8389501029) (lf 3293535))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468971) (lf 136903762026697) (lf 1153058410315186392)) (node (node (lf 1677910035) (lf 15033794656) (lf 1677910035) (lf 1677910035)) (lf 1423172670715281436) (lf 140202833862875) (lf 3514795)) (node (node (lf 10805829783) (lf 2031823) (lf 10805829783) (lf 10805829783)) (lf 44535120437257) (lf 131407143526599) (lf 3391803)) (node (lf 125905692598437) (lf 101553310987325458780586000) (lf 7449960495) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 51132995510293) (lf 1657385143260282928)) (node (node (lf 647215) (lf 125354526933016) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 53332555816989) (lf 17181941980)) (node (node (lf 14563942553) (lf 13087801408) (lf 14563942553) (lf 14563942553)) (lf 12953575601) (lf 141302345490593) (lf 3195157)) (node (node (lf 35736342700049) (lf 16644882534) (lf 35736342700049) (lf 35736342700049)) (lf 745551) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 58827026554915) (lf 14967054535) (lf 811059)) (node (node (lf 82209907429036952849055752) (lf 125354795368476) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1458340) (lf 139103322218715) (lf 1153061708849987774)) (node (node (lf 120409073868947) (lf 15033172035) (lf 120409073868947) (lf 120409073868947)) (lf 46734412161093) (lf 15772459235) (lf 3490077)) (node (lf 123705863905425) (lf 6241755205) (lf 109412288176133265261609002) (lf 3473749))) (node (node (node (lf 22541666164741) (lf 12886007872) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125925) (lf 14564368585) (lf 974951)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 11585104750433446281258) (lf 8265136760400524181660) (lf 1157563659344150720)) (node (node (lf 120957017759898) (lf 125357748158536) (lf 120957017759898) (lf 120957017759898)) (lf 125908377182341) (lf 1062977070778040516) (lf 3522857)) (node (lf 15235113123) (lf 1712335) (lf 139104127639781) (lf 3408225))) (node (node (node (lf 1207006482650996740) (lf 16912449543) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16040468655) (lf 136903761928345) (lf 8389615675)) (node (node (lf 711652314142883974) (lf 16912842876) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115691405487) (lf 17114587355) (lf 3227913)) (node (node (lf 14966579355) (lf 17047347326) (lf 14966579355) (lf 14966579355)) (lf 99135754527527676485877768) (lf 8781695141208057757862) (lf 3244349)) (node (lf 11611185285) (lf 1008921229322190992) (lf 69826438324327) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 102762974726248130400632852) (lf 1007733)) (node (node (lf 1695889) (lf 139648178307096) (lf 1695889) (lf 1695889)) (lf 1466419) (lf 53332555767885) (lf 69827243663455)) (node (node (lf 32437673631771) (lf 116561118134336) (lf 32437673631771) (lf 32437673631771)) (lf 17248559265) (lf 8302034753247350751392) (lf 3326231)) (node (node (lf 87046200935750735069642768) (lf 17047683198) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1679555) (lf 136904835899561) (lf 3490121))) (node (node (node (lf 882795696314450053) (lf 3539327) (lf 882795696314450053) (lf 882795696314450053)) (lf 1342130966965370923) (lf 999917878626533526) (lf 2023635)) (node (node (lf 14026940557) (lf 139648446742556) (lf 14026940557) (lf 14026940557)) (lf 170432221560854) (lf 139103053766813) (lf 141304359002337)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 55530236715013) (lf 15772442787) (lf 3359011)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 16040943843) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 1105999) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 16711950553) (lf 17114783975)) (node (node (lf 46730922074131) (lf 12483657786) (lf 46730922074131) (lf 46730922074131)) (lf 104466155454618) (lf 9298167940976408625308) (lf 3227907)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3326251)) (node (lf 55528088969221) (lf 1712209) (lf 139104127590573) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 6241869851) (lf 8255266875)) (node (node (lf 48929945346069) (lf 13087752250) (lf 48929945346069) (lf 48929945346069)) (lf 140200686117023) (lf 1843297) (lf 3162383)) (node (node (lf 8191210140627843104918) (lf 16644735060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107132035271) (lf 1908841) (lf 3375425)) (node (lf 8412490009117514285188) (lf 1745107) (lf 140203773485231) (lf 3162479))))) (node (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (lf 3154436131) (lf 14698569875) (lf 7449976913)) (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 14832853147) (lf 14020088513050675216444)) (node (node (lf 48930482233353) (lf 123157785346106) (lf 48930482233353) (lf 48930482233353)) (lf 1581121) (lf 106389051217826615441096736) (lf 3326223)) (node (node (lf 53328528793625) (lf 16644833376) (lf 53328528793625) (lf 53328528793625)) (lf 8560262142083443769540) (lf 7047258185) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331913224) (lf 121510330785989) (lf 974947)) (node (node (lf 1140957193) (lf 10469531676) (lf 1140957193) (lf 1140957193)) (lf 3959840787) (lf 68725987057693) (lf 1720444884563640414)) (node (node (lf 10404369013426501148690) (lf 138551351017536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 680003) (lf 1859683) (lf 3490073)) (node (lf 123705863954585) (lf 1925339) (lf 1117020816129196200) (lf 3260747))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 1777753) (lf 135255098540210)) (node (node (lf 14027071633) (lf 13087604776) (lf 14027071633) (lf 14027071633)) (lf 2040001) (lf 123709890863261) (lf 141304224751841)) (node (node (lf 51131384569877) (lf 16913031292) (lf 51131384569877) (lf 51131384569877)) (lf 117111747322053) (lf 59930162274341) (lf 3260711)) (node (lf 6644097059) (lf 15906611405) (lf 7315742821) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 15033491552) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 123709622493385) (lf 17249018089)) (node (node (lf 46731190509573) (lf 1409103) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311931) (lf 12913153249393756454942) (lf 3326211)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 8486430125394151096454) (lf 108203214782563847118569510) (lf 3506487)) (node (lf 15369281699) (lf 53331750363153) (lf 1957999) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (lf 127004935774371) (lf 46734814781461) (lf 7315529777)) (node (node (lf 253969) (lf 13892780056) (lf 253969) (lf 253969)) (lf 3288670225) (lf 1810525) (lf 141304224653533)) (node (node (lf 10330573015638421454856) (lf 138550948364346) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1441187618913386528) (lf 12986944727638820388896) (lf 3358995)) (node (node (lf 53328528777241) (lf 16644866148) (lf 53328528777241) (lf 53328528777241)) (lf 8560262142083443753096) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 15637815465) (lf 118761551708356) (lf 1007699)) (node (node (lf 3288604689) (lf 13892812828) (lf 3288604689) (lf 3288604689)) (lf 12550824099) (lf 105180088500219139439820828) (lf 140204310257855)) (node (node (lf 120407060603027) (lf 1597519) (lf 120407060603027) (lf 120407060603027)) (lf 1728707) (lf 6913024035) (lf 3277083)) (node (lf 106113677893777) (lf 6241787981) (lf 7315742763) (lf 3375445))) (node (node (node (lf 1122313) (lf 12482723847) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 53332287234073) (lf 2023543)) (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 136352328122520) (lf 139103053717661) (lf 1157564759124410560)) (node (node (lf 88521223397517) (lf 13893173320) (lf 88521223397517) (lf 88521223397517)) (lf 125907571875973) (lf 107598678058756990325784612) (lf 3424553)) (node (lf 11476967587) (lf 647239) (lf 7315693645) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 15436144742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468967) (lf 119311307448473) (lf 8523849851)) (node (node (lf 2080579607) (lf 15302230116) (lf 2080579607) (lf 2080579607)) (lf 1423205656265465914) (lf 17114603743) (lf 3547567)) (node (node (lf 12819112095) (lf 16912449615) (lf 12819112095) (lf 12819112095)) (lf 99135754527527676485877828) (lf 127008828350631) (lf 3473723)) (node (lf 11342749829) (lf 123709085556881) (lf 8523735143) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 64327672045589) (lf 1657385142991847472)) (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 68725718605909) (lf 16980476124)) (node (node (lf 14563877001) (lf 109964048269376) (lf 14563877001) (lf 14563877001)) (lf 12953575585) (lf 123709890961617) (lf 3277077)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 876623) (lf 136904835915945) (lf 3408201))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 58827831861283) (lf 14161600663) (lf 679987)) (node (node (lf 9731940489) (lf 126454307012636) (lf 9731940489) (lf 9731940489)) (lf 3422871575) (lf 123709890977949) (lf 1153061708313116862)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 55530505183301) (lf 15369789603) (lf 3522845)) (node (lf 123708011454609) (lf 7315497029) (lf 16040960235) (lf 3490133))) (node (node (node (lf 40133852209157) (lf 1105987) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125901) (lf 16711885013) (lf 17114800375)) (node (node (lf 14161240211) (lf 16644374568) (lf 14161240211) (lf 14161240211)) (lf 11585104750433446281242) (lf 9298167940976811344028) (lf 3162371)) (node (node (lf 990879889489084556) (lf 126457259802696) (lf 990879889489084556) (lf 990879889489084556)) (lf 8412670172896167502018) (lf 1062977070778040484) (lf 3195179)) (node (lf 8338730055520019054755) (lf 1695943) (lf 130307900350637) (lf 3440993))) (node (node (node (lf 1207006483456303108) (lf 16912539772) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 11745452199) (lf 9150593986187708924056) (lf 8523833451)) (node (node (lf 1253401) (lf 17047060606) (lf 1253401) (lf 1253401)) (lf 106115691405471) (lf 140202699612319) (lf 3178765)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 99135754527527676485861384) (lf 9076843046387410583718) (lf 3277117)) (node (lf 15369347237) (lf 1728595) (lf 69826438291503) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 10920688686960707141640) (lf 102762974708232082422267924) (lf 958563)) (node (node (lf 1433759) (lf 92369446043676) (lf 1433759) (lf 1433759)) (lf 483379) (lf 68725987057749) (lf 14093884496544902529118)) (node (node (lf 32437539397651) (lf 123158187999296) (lf 32437539397651) (lf 32437539397651)) (lf 1153027620231053472) (lf 9445746397716005191840) (lf 3375385)) (node (node (lf 87046201075363972919820304) (lf 139654889193596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1794253) (lf 128108474212521) (lf 3539273))) (node (node (node (lf 73735) (lf 10200743943) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 1108007568621060246) (lf 2023603)) (node (node (lf 10805715081) (lf 11544100904) (lf 10805715081) (lf 10805715081)) (lf 1396180759026647062) (lf 123709890928845) (lf 141304359002305)) (node (node (lf 33537319477275) (lf 15436636262) (lf 33537319477275) (lf 33537319477275)) (lf 55531042086981) (lf 8634112179769926238370) (lf 3506467)) (node (lf 1335331) (lf 15906513101) (lf 16040943787) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 1695879) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907620) (lf 15101272217) (lf 2089207)) (node (node (lf 46731190509587) (lf 12886310976) (lf 46731190509587) (lf 46731190509587)) (lf 104466155389082) (lf 1826911) (lf 3252619)) (node (node (lf 2214846487) (lf 14227767375) (lf 2214846487) (lf 2214846487)) (lf 1630279) (lf 1892455) (lf 3359031)) (node (lf 1315073083908046852) (lf 53331750395977) (lf 130307497500845) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 92369177608216) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 6376087579) (lf 8255135803)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (lf 140200551866543) (lf 53332690051161) (lf 3211535)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 128107668906183) (lf 7047274597) (lf 3408193)) (node (lf 1368103) (lf 14698586323) (lf 140203773452463) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (lf 6912532515) (lf 1744981) (lf 7449976881)) (node (node (lf 918820095555379332) (lf 13087473688) (lf 918820095555379332) (lf 918820095555379332)) (lf 4362477615) (lf 14967070931) (lf 14020088513050138345532)) (node (node (lf 10330320810210796666888) (lf 125356808634426) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1441187618913386528) (lf 12986944728738600517664) (lf 3408145)) (node (node (lf 53330676293663) (lf 138553498501216) (lf 53330676293663) (lf 53330676293663)) (lf 7969930299079227113608) (lf 7047258153) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 11879653543) (lf 121510599237829) (lf 974931)) (node (node (lf 5435957261) (lf 13087506460) (lf 5435957261) (lf 5435957261)) (lf 1532083) (lf 68725718556749) (lf 141304358887647)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 811075) (lf 6913040483) (lf 3522841)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 1117020815994978472) (lf 3293515))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 53332287332425) (lf 8389566565)) (node (node (lf 7674638256168252833928) (lf 109962437656616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1384601) (lf 139103322218653) (lf 141304224751809)) (node (node (lf 85837127537679366701088780) (lf 17046683715) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 125907840344261) (lf 107598678076773038304280644) (lf 3309863)) (node (lf 6644129827) (lf 14832738445) (lf 8389501035) (lf 3244383))) (node (node (node (lf 110512261111941) (lf 15301640199) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 136904298930389) (lf 17249018073)) (node (node (lf 10182728842672787832836) (lf 1695916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 68723570860061) (lf 12913288357382577569822) (lf 3350935)) (node (node (lf 10551960966121102983190) (lf 15435874383) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1646665) (lf 128108608643271) (lf 3522871)) (node (lf 11611218085) (lf 5436416017) (lf 7449960551) (lf 3506533)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 127005338427555) (lf 51133264076869) (lf 1657385143260479568)) (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (lf 4362477585) (lf 53332555817045) (lf 140754468831452)) (node (node (lf 10330573015638421438472) (lf 139650460008506) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 175926222913568) (lf 141302345490653) (lf 3391763)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 647245) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (lf 8560081976655523119240) (lf 120960574963908) (lf 1007667)) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (lf 12550824083) (lf 105181121531399715726917660) (lf 1153061708850118878)) (node (node (lf 120409073885339) (lf 14227767363) (lf 120409073885339) (lf 120409073885339)) (lf 1859779) (lf 7181459491) (lf 3326235)) (node (lf 123705863938193) (lf 7315529805) (lf 7449960547) (lf 3391829))) (node (node (node (lf 13745036271621) (lf 12483354682) (lf 13745036271621) (lf 13745036271621)) (lf 97318390292645) (lf 1549291054346862616) (lf 8523800679)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 139103053652125) (lf 1157564759124213952)) (node (node (lf 121506572230797) (lf 116561655005256) (lf 121506572230797) (lf 121506572230797)) (lf 125908377247941) (lf 107598678076771388835266596) (lf 3457321)) (node (lf 15235063971) (lf 778319) (lf 8389501005) (lf 3342687))) (node (node (node (lf 1155085) (lf 2031623) (lf 1155085) (lf 1155085)) (lf 11879702699) (lf 136904298930377) (lf 8389615723)) (node (node (lf 10256524826167014998022) (lf 15436447846) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1423205656064114716) (lf 15101321375) (lf 3383707)) (node (node (lf 10671579287) (lf 16913129596) (lf 10671579287) (lf 10671579287)) (lf 99135754491495030974873608) (lf 9076870068535266394310) (lf 3522875)) (node (lf 15369314469) (lf 123709085524113) (lf 7449927727) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 57727112241189) (lf 102762974726248130400632900) (lf 1657384043480219696)) (node (node (lf 1302673) (lf 16644243480) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 51133398294557) (lf 140754468831452)) (node (node (lf 972865490711134344) (lf 12885549120) (lf 972865490711134344) (lf 972865490711134344)) (lf 17248559295) (lf 141302345375905) (lf 3211543)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 12175328519692063703106) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 1342104577880973346) (lf 14966907031) (lf 111830139851395718072385586)) (node (node (lf 10805715085) (lf 16644276252) (lf 10805715085) (lf 10805715085)) (lf 170427658059798) (lf 139103053766869) (lf 1148553160883421374)) (node (node (lf 981886983818403986) (lf 15301640259) (lf 981886983818403986) (lf 981886983818403986)) (lf 55531042054213) (lf 15772475619) (lf 3522847)) (node (lf 8265006124671624773784) (lf 7315628109) (lf 15906726115) (lf 3539285))) (node (node (node (lf 40134925950981) (lf 1597575) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577765) (lf 14564368537) (lf 16712130791)) (node (node (lf 945853788618670227) (lf 138549740404776) (lf 945853788618670227) (lf 945853788618670227)) (lf 11585104749883086422042) (lf 9298167940976811278492) (lf 3187075)) (node (node (lf 120956816408716) (lf 16644636744) (lf 120956816408716) (lf 120956816408716)) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 3244331)) (node (lf 1351717) (lf 1827023) (lf 139104127639725) (lf 3473761))) (node (node (node (lf 86321394720901) (lf 17046683655) (lf 86321394720901) (lf 86321394720901)) (lf 12819226795) (lf 1794139) (lf 8523833435)) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (lf 140200686117051) (lf 17114587295) (lf 3244301)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (lf 114912455614661) (lf 9076870068535266164902) (lf 3326269)) (node (lf 125905692565637) (lf 6107603027) (lf 110621361574202983892762670) (lf 3391851)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 102762974726246480931749908) (lf 958547)) (node (node (lf 1695903) (lf 11544002588) (lf 1695903) (lf 1695903)) (lf 417827) (lf 53332555767837) (lf 1720444884832141422)) (node (node (lf 50031738724379) (lf 125357211287616) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 9445746397716005126304) (lf 3408153)) (node (lf 88521357631641) (lf 1925325) (lf 136904835670185) (lf 3162443))) (node (node (node (lf 188423) (lf 10201653272) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 1108004269683425430) (lf 1859795)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 170432221462550) (lf 139103322218709) (lf 141304358969569)) (node (node (lf 51129237069845) (lf 2031683) (lf 51129237069845) (lf 51129237069845)) (lf 55531042021381) (lf 1876069) (lf 3178789)) (node (lf 2617548835) (lf 14832738501) (lf 15772442795) (lf 3195229))) (node (node (node (lf 40134926082057) (lf 14227767303) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907596) (lf 16711885001) (lf 2023655)) (node (node (lf 15944596496389) (lf 1409091) (lf 15944596496389) (lf 15944596496389)) (lf 102816283967642) (lf 69825498701915) (lf 3260675)) (node (node (lf 6375612447) (lf 14228774996) (lf 6375612447) (lf 6375612447)) (lf 12027628456416746422278) (lf 108203214782563847118798918) (lf 3408183)) (node (lf 11342749859) (lf 5436448841) (lf 139104127393965) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 11543969816) (lf 95118293049477) (lf 95118293049477)) (lf 16040583343) (lf 104576584825608357357961242) (lf 2072701)) (node (node (lf 48930482233367) (lf 12482895930) (lf 48930482233367) (lf 48930482233367)) (lf 140200551866527) (lf 53332690051153) (lf 3244303)) (node (node (lf 18144022470681) (lf 139652204838996) (lf 18144022470681) (lf 18144022470681)) (lf 119310502125705) (lf 57731273498665) (lf 3440961)) (node (lf 2751782947) (lf 14295916691) (lf 1076488969238724782) (lf 3309935))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (lf 6912598055) (lf 51133264076883) (lf 7449944113)) (node (node (lf 918828891648401540) (lf 109961363914776) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 14967070875) (lf 114852565098911132447113276)) (node (node (lf 10330573015638421454868) (lf 126456320278586) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 175926223011888) (lf 12986944728738600452128) (lf 3457297)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 8560262138234951729288) (lf 57731139051561) (lf 3178821))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (lf 11342749833) (lf 990910679573217476) (lf 974899)) (node (node (lf 3288473609) (lf 109961632350236) (lf 3288473609) (lf 3288473609)) (lf 1466531) (lf 68725718556701) (lf 141304358887615)) (node (node (lf 120407194837147) (lf 13422362691) (lf 120407194837147) (lf 120407194837147)) (lf 1614019) (lf 7181475939) (lf 3195163)) (node (lf 88521223381137) (lf 1679437) (lf 1925227) (lf 3342667))) (node (node (node (lf 1368199) (lf 1409031) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 53332287332377) (lf 8389566549)) (node (node (lf 1204243) (lf 11274936360) (lf 1204243) (lf 1204243)) (lf 2039977) (lf 139103053717709) (lf 141304224555201)) (node (node (lf 85837127663781805736280084) (lf 17047249022) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 125908377215173) (lf 107598678076773038304280612) (lf 3375401)) (node (lf 87650737709102135901454371) (lf 15906480269) (lf 68726792478821) (lf 3277151))) (node (node (node (lf 110511187435657) (lf 15301927012) (lf 110511187435657) (lf 110511187435657)) (lf 3154468903) (lf 123709622493337) (lf 16712016089)) (node (node (lf 1237015) (lf 14228488276) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 15101321435) (lf 3482023)) (node (node (lf 10805829787) (lf 2031695) (lf 10805829787) (lf 10805829787)) (lf 44535120453641) (lf 131407277777095) (lf 3359035)) (node (lf 95119098552453) (lf 6510223377) (lf 8523735147) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 51133264076821) (lf 1657385143260479536)) (node (node (lf 647199) (lf 123155503644696) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 68725987057755) (lf 17181941996)) (node (node (lf 14563877015) (lf 12885450816) (lf 14563877015) (lf 14563877015)) (lf 1441187618913386528) (lf 141302345490641) (lf 3490067)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 745549) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 120960776315076) (lf 811091)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 1466533) (lf 123709890978005) (lf 1153061708850118846)) (node (node (lf 102815008776339) (lf 14228676692) (lf 102815008776339) (lf 102815008776339)) (lf 1613893) (lf 15504023779) (lf 3391773)) (node (lf 123708011454621) (lf 5436448781) (lf 7449960491) (lf 3424597))) (node (node (node (lf 22541129293829) (lf 12885426183) (lf 22541129293829) (lf 22541129293829)) (lf 95119232770189) (lf 15101272277) (lf 1040503)) (node (node (lf 82814444134824463330082835) (lf 125355600674856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11584825526706189451290) (lf 9298167940976811344076) (lf 1157564758855778496)) (node (node (lf 87971467575436) (lf 123158724870216) (lf 87971467575436) (lf 87971467575436)) (lf 117111747289221) (lf 107598678076773038304034852) (lf 3506473)) (node (lf 11476983971) (lf 909391) (lf 68726792429645) (lf 3375457))) (node (node (node (lf 42333143965709) (lf 2031751) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 123709622395033) (lf 8389615707)) (node (node (lf 10268893331) (lf 2031788) (lf 10268893331) (lf 10268893331)) (lf 1423205656265465884) (lf 140202833862815) (lf 3178761)) (node (node (lf 12819095707) (lf 17046683727) (lf 12819095707) (lf 12819095707)) (lf 99135754527523827993837576) (lf 9076870068535266394278) (lf 3195197)) (node (lf 125905424130181) (lf 941365585509941392) (lf 8523735087) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 57727112241161) (lf 102762089264516544363790356) (lf 974965)) (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 864788446912512144) (lf 68725718605853) (lf 2089087)) (node (node (lf 1269787) (lf 13893107776) (lf 1269787) (lf 1269787)) (lf 17248559281) (lf 9445746397716005191888) (lf 3277079)) (node (node (lf 53330676293649) (lf 16913465468) (lf 53330676293649) (lf 53330676293649)) (lf 1695949) (lf 136904835899593) (lf 3457353))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 1342130966160039970) (lf 1108007568621060294) (lf 2023651)) (node (node (lf 11879456909) (lf 138548935098396) (lf 11879456909) (lf 11879456909)) (lf 170432221560870) (lf 121510733455517) (lf 141304359002361)) (node (node (lf 981886983952621714) (lf 15302418532) (lf 981886983952621714) (lf 981886983952621714)) (lf 46734143692805) (lf 15504007331) (lf 3178785)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 15906726059) (lf 3227993))) (node (node (node (lf 22541666230281) (lf 13422878792) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 15101272265) (lf 2040055)) (node (node (lf 15944596496403) (lf 139649252048936) (lf 15944596496403) (lf 15944596496403)) (lf 104466155454634) (lf 9298154428528259072156) (lf 3195139)) (node (node (lf 120957017759884) (lf 138551887888456) (lf 120957017759884) (lf 120957017759884)) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 3309867)) (node (lf 55528088969251) (lf 1958095) (lf 139104127590605) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 17046757502) (lf 95117487743109) (lf 95117487743109)) (lf 16040452267) (lf 6376104027) (lf 8523833403)) (node (node (lf 13745439023113) (lf 12482797626) (lf 13745439023113) (lf 13745439023113)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3326221)) (node (node (lf 14966841503) (lf 126458065109076) (lf 14966841503) (lf 14966841503)) (lf 128106595147973) (lf 9076870067985174806694) (lf 3350935)) (node (lf 15369281669) (lf 5704933395) (lf 140203773485287) (lf 3506539)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 10920940888539839889416) (lf 102762974726248130400518164) (lf 958515)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 417811) (lf 68725987057741) (lf 1720444884832141406)) (node (node (lf 32437673615379) (lf 126456722931776) (lf 32437673615379) (lf 32437673615379)) (lf 565315) (lf 9445746397715736690848) (lf 3424537)) (node (lf 106113677910173) (lf 1794243) (lf 1117020816129425576) (lf 3195211))) (node (node (node (lf 319495) (lf 10469212167) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 1108007568620961942) (lf 1859763)) (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (lf 1581225) (lf 123709890928797) (lf 141304358969537)) (node (node (lf 33537319477269) (lf 2031811) (lf 33537319477269) (lf 33537319477269)) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3309861)) (node (lf 2885984291) (lf 15906480325) (lf 1071986469458690218) (lf 3277149))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062944631225090188) (lf 14564270233) (lf 17249018103)) (node (node (lf 46731190542357) (lf 1597612) (lf 46731190542357) (lf 46731190542357)) (lf 855786745484361882) (lf 69825498701855) (lf 3285391)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 12027736546106338197510) (lf 108203214782563847118798886) (lf 3424567)) (node (lf 11611185315) (lf 6510223437) (lf 1135037413930598604) (lf 3391845))) (node (node (node (lf 112710479093893) (lf 102264782405656) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 14967087323) (lf 14020088513050675347548)) (node (node (lf 48929945346057) (lf 13893058618) (lf 48929945346057) (lf 48929945346057)) (lf 864796144299262110) (lf 53332690018385) (lf 3260687)) (node (node (lf 35736342749213) (lf 125359358771296) (lf 35736342749213) (lf 35736342749213)) (lf 128106595147913) (lf 7047274537) (lf 3473729)) (node (lf 3154452519) (lf 1794259) (lf 1144045712696787118) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a04501861495e30a54148809e95df1f8c2a24aed8316142a522c67f0fc729143f14aeb88962b0a557c44b155d2ba632287258b921a0238fc8190e3d1bae37587248df71bec0494ae78a4a1572572c32f06dd2b8e0b8813695c31df43af8a9c95bf1644334474d8106097a373c6e70e991ea604987a910361be256ec2c713312b6e4df82228e9720643a54ad983e60ac256bc3c10aad2b5606f8aae95a7282c2854ad18536080454e8a2504412b265648998959f1b0c4c34acd84462b2e18689bf937e1d2a564c2c711ad2b1e1f0819506e60c34562c9bf0f292b0e1f0850a95830b8456047a18f420e52560c1890611278e3a688070e411eb64f187ac957f1f7c3a44abd866a160c2a74abb888e06540834ab98a9618bc20d4ab7888a0cd420b4aaf83162aba55ac46d1567165c3344ab188922abe02e810c82a7045c0bd8152955b020c0ab47bf8d8626623d1c7bf0dbf0e5436f87a29557020c1304aa983fe0ada391c7d90e452a9e1a58554954b26fc38f4aa38d0e18a42a34aa18b120f841b84a9f8a5e19741b0858d0ae52a0e32a859115052a763288201056d296e338864f14b61a0254dc6710d02272c1834a99807a00fc15d4a978afa080410e49e98c5a189c4f44a958b1615ba549c2010b02087a548c1950dda1a02547c0c1013d2a3629783470b1a15520f7c1ef06a21552545c9c1103d1e7629885508dab1b543ce839495130a341f38614950f19ac3404a858b6617fc13e827705ad2a0e1b08a490c7a15ca0dcc64f0bd615fc20f41b5836a02540dc46a382e2121c27b46a18d4618843504a818cee0b4253fc6270c5a1a7a53ec8250f5f20643d74a7b8c9e0ae253cc3f3087529de316868294eb0d1c2a84a738bd61832538c361088129be29985528f3f1e7c1ca473185360b4a374c6e90e6129b635b869094d70bec17e809e94d31ae4533c4eb0cb61ac2532c23f05b9298e2658a6187f210a252fc30105b11b9637287a685e70bc41794a5385b20b740b58a5294bb18f42144a5b8d3e29664ff881e943f126c28547e9943e1fa252bc6530d6e19a252ac23f04b5294e13a809e94a313ac21f4a4f83be0ac2526c1f3149717642a9472f90461cba51bc52f0aa90d1651b838707120d141f84a4986c2197421e4a478ce21a0a520ca41076d2916403882694870d1c2aa4a4187120e1c1a183f0947f0c9c194838685e70bcc04f4a3d8fc6201c3d84a3b9002185251cc26f02d6027a51bc3d107a60e22399c6eb0e6528d630a87ad10462002519c8010fbf208c3ef4a3187f610a21dbc389070e0edc1ac4a2f89d628b632d843a8e4f207439349cf939e1f7a515c5d90d1d24be38a8753903a1d4a238c92f003911ae238846b12f128a61fe80d48fc320643f048f991f2213400e4a2785920b1446947438ff61d0a50ec6190c2e27a64f4830693f719542c5866893ef27fc3e749e781ce287415d49b19362253432489510c8e255c33089fb0d1d26c63308857129624a44f3845313ee1904153842b003a0d444d849f793ce198442b894b12520ac44fb89b192a219144ab89b111c128964e08746944705c40994a218a66190a50fc82f0ffd2876083875b8eb620bc38d4a1b8bda179450cc093072a1bec40e879e942f0e8c26a49e78552279c1584a15897e10a24f3c2c7002e0034330894b1252279c4a881f90c8a255c4d8c68f0d2217544d84a1388ca283a508c4cb0d21283e25e84288ddb272c18746618dda255c322895113ce1982506c50514171e043ebc7d90fad208641088230fa128261fc843c940f0fe432146618dda255c323894d1252215c4aa864512a219841584a0585120c1a501c9c9100127d64ff87fe8cc318fc32082a9054e00741a885550cc210aa4f4c69d105b27a441647838f0627d434f47ed90321fb23b2c6eb0ec9280624e818f0a0927fe417882c92a71fb440c88328ddb187c30c861712a625443248955129a1adc36186c50cca197c16482c712b2253c4898887118a0a240ca86ed0619254e4a9895493fb14bc2c7856e92a71adc36186c50cc6197c16482c712b2253c4898887118a0654144895293f717644704953861a27a44a9416d82da034407849f983120c3a4fbc1e303ee00724fac6eb1071254e30f86190c2e1d6c41682b70d3a07ec10085e312a614bc2b746ed8ef21bb43ad882d05721a7c07384db13e70fe421d49f189961a4a4f7c8330ebf20643af49ed87f6190a4f5c195061927a6417877893cf07cc47049e587f210da4f1c8230e3927861fe842893bf129c341480d901a18d24eec09300c21be440d86ee93b7122c33f49d98f1e1c0e04986e50e05275e251850493ab07cc2a949d3832a0c223d9c6e90f6527360ca89cc93a3272c18449cf90461dea4e6c3090d06272e3bd89c9904620824e3c7dd138b20bc3f449c38ef22706417875a839b073429d49bf90321df24dec00901261b5c40e86fa937705240a3807102361bd436dc0090db31b6c36c49b9900e1f8a4dbc3ff088126d613f822c93671bac3c149b1896a131c1d249af81ce0ae24d6c8230f5926ae04a809705fd26a600483950db2205c3d049a78746135a4d2c6710d01268e3ad82b8834306b40d0809e934323ec4828901066a10521d0c3a10039107e100855f0c620ada20bc4170c3a107a4cfc2070bda157a250c3df0942142a4cec347084d) (q (ReplayFast.packedGroup 6 0x1f3c20b850b065e0f641c54b6783fa2ae2461c64f05362d9c08680e70e36270454e82b71186247a5b3c1090eb629ea5b2c337082d2d3606f86c50d86244c48d849d03162abc57ec3e115ab1c7c5814a418c2a1d2c4014a3f879627641af420d91ce083444e88bb145323bc47888d910fa0a6c5608449088e1de447088e91382195c3618a9d128f19a42c888ec926f1af4488899a926724dc44e420d9266227445d887d01be062447788f111b20a6c56087790efa270438f8a9d021a041c47686570096039c2c88a4906c22a0c334863d08020cac1db81c9041a1adc2b685530b6617fa4a1c0df093a142c20b83c9063e2ae2499c933113924fe2c5852f127715542a983bf06a924ce499893785c22362499c8bb10fa24ae06f818912530c243be871f021a017447049118c9e29ec15b88df81ce230e0fd8a82914b193c15b48858cb217dc2b6486b918e23044de485f850a171450c47cd8e061f3242dc5f70a6a16fa42cc2ad169a006242bc2ad02520b6242ac439087619741b148418a62190a41ec2ad05560e7a417c82316a209741e0842c90470f0c1df842c903b0ab4514481b8b92233a24bc6890d02125c254866d0f412056241881510330aac16e48178c8210b240ac39f10260ab416e45718ae218dc2ba481382620e7a408c01908e1203e01a8084868b0d1451f401d90c60072403c873100d201641e88048ff721bc3fd47f990a21fe2238c85f08e11fde43587f68feb21043fa47ef90ce1fba3ecc8770fb11f2e42287ca8f9321243e447c190ae1f021d2c85b07491dde42c877686530124194431d90a60c721b1c3d306c50d7e1e5835e86bb0f2c1ae435f86420d7a1aec32106b90e9642a83a48037006c1d2401180220e9200cc01907490076499801c900f250c00e4805910a00723fdc93f00391fe6488801c8fef24ec00e47f5914a00723f7c93700391f664a3801c8f97230c00e47c991be00723e0c92900391dde495801c873f0e7c00e43298652007218ec31d00390cae195801c87330e6400e4327864e0072196c32d00391b8e3bb86e28eeb1ddc3ba472d8eee1cb238cc7770e311bde3bb86f6872b1f2c1ca40938f96024a004c7cb00111ef63e587c88dbb1fec36e47b7902e1eda3c6c8170f191e7e40e879e8daf207436b47bb903a1ef23b7c81d0edd1c4640e87108df3206c37c47b990361fe23c2c81b0f8105963c281648ea31e143a8473590321cd23cac8190f291c3e411870e8e1b208c386470590461c123b4c8230ed11c2e3ec870a8e0f1f6438346fd8fb21bf23ccc7d90f311c0640387008f4b201c4024797900e1fba39dc8070f2d11f6417847c8e1320bc38440cf905e033a31ac8130c691ce640a86348e6b204431a470f901e18d22d8c7f70b611c363fa85b088fb1ee423e470b8f7611f21cac7a50729071e39d81c68e131ce40e341658e6a0592067c70b019d1c1e38780ce8e0b1c3406740b18e0a02c2380c70701611bf638480b081271c0404946f98df2024a370c6fd0125002637080088dbb1b7400446e38dc6002251fca3f14812ae601e8afc950b192455c49dd888a2b521ebc3d715090ede51f83b68c3b00ec4ee440b8c3a102a55ec6491579267e328899e963b195c58e4b0d87f62c32541c45d15052d061538a4e94f70a6c53d4209807e08221a0c31f068117d61e785f489cb0f3427244e3879a138a19fc31f067d018601d806080bf00ec02f435f80820d7a1aec04106b90fa61e483e881db00f407643d187a22d021aac32706a901a6021806887df0f441f743f187a20fc2078c04501e117f61eb85fc841f011c10744f787aa13da1a9c32706a50d5e19383568bff0f5c2ff41cd865a073229dc32d0a750d8e194836280d7010c03546a387aa1a8a0b6c04502d92d8e2f58b618a4a157a5afcaff0d052d76275851a96b719745acc3610ad91bfe37f80928daf1b5c0044b57866a0dba5aac60d0c2a179c1458a189473090412d476d8f0a1db23b3c82f0ecd20360608a388eb320bc4064729847e0b5a36cc12100121b6439446e5846e0e54372875880070484001823696a711fc3584b5187860f1412e4b4f95ea1a0a5a6c24305ad2d2e20584148e6f024c37c881b0e6d27f632e89fc969317dc35749a3905e268a21fc5e30c2510e621c8639087d2d1e3358682968b07ec15b4b438cba0d8421f46ff8ff61bfa5a0c3b907e12cfe24182d8967b01e40a74359864e0d6226bc13909ad102e317840b0a952cee077843a9673120423f8436966f0ef41dc8382966b13ac3564a518cb629420bcc0e702f1269e1ce89a696671a0c598c62b08292cbe3128418965b0e8c26744d987c21852269c4d90736134a595c0e708752ca607384db08752c9e0948150964b209433f4b238cd61a7a590c079034e055a369c81b0da600223c4c8170f111bc640b86f0963f19444ca4b1d88b210ea58dc6711633128c34147a78f4e0e5258bc3f9085529de30f8a76962b0a941584b1382162a941874a978a4a15f454b8abf0a8d2c462e08692961f0fe42288428961b12d42444b0b880203521bec43b06fa1102584c42b160f19041584b058c7a15da581c7d30a152c06323849b08312bce1c4857500962bca57fc62b08312bf607580e913792a6e1718a9a95f701741f0837295f3136c2204af78c8e1a1c57aca7d08312bce0fd82209407) (ReplayFast.packedGroup 6 0x65422384df09ba0c3414382810cae024c37f87570e56032c16a85af046e06ec1c78806805b00b41348099120221fc34886c30d6e240c48681950c9e0a2418687790efa1e044e089c513fe1c7c3ca87d703722e3448388fb0caa237c2c8862d14fe1a7426d85e308ba2e42106c63d0ad9026604c81bf0d22199414486b7113219dc32786c3111e222c444883b11060a6c4a3875d13821d7c3b4877910660c3434e869f032e06142f185ef0bd6179c26d84dd0e06224c3d38657074e08340a8811702da0b5421c8929045e15ac2ea85be841b1adc44c869d0bd6224c106816d02a1251e14486b7113219dc32786c3111e222441d829b153a29ec15b889301ce07ec0ff81fd041a20e441a89b30eda1e941868197030a024c37f87570e2e039c0768a83019a221c16a858907c208dc2d58614841b195435b88990d3a1a7c2f184db041902663488099037f01f40ab40998cca1adc36181bf01320f541e9897108721e1e0738a7a837f1d743b089c10ebe1da44d686e70ef220cc4a381bf1712261a0dfc64f0cee1a7434f8b89037d0e3e200815102da10ea065c121019603a408341bf879e19dc4308001851217bc2f3830d0302064437c80930dfe1e1c3ab87c709c60a6c1c7847708f60b5411b800103fa06fc10d821d00ba040c08085850682105a4a3cb8912e5026635b86c305362a7432b809912fa261c4ca819505121a4c18685c10bb21df43bf8781131e1c7c3a587950f4a1f5c2c2860f171a18542f1895907b20d842c88af281330a6c54e86c30c9e19dc53d82b701ce07ec04c894717120a6c32782b703fe07ec53d80eb01ce2a6433b8a9d1262257c4c08a830512253c186805d08921624514c19101ea198437f8a3f066e1f1c1b787910f2627fc4d6869f082e11dc27149478ef227fc34f84db0d26195c2ea85dd125124ae1ef8a18925310e421d804907fe100400d832a9093161c5ab420d887618f4331856e813325cc4bb819505122a0c186894d0ef21df402e844b13fe1e5434f8aa109b601fe1ad843880eb00243ab8236805b0264106887d11ce055c03a807f005a00d434886c30cca198c47483f117160e2c0ca8b80841b2364106887d0d6e1b0c44e88e714f224ac514420d841a21f21cbc65515bd083614d8933113a239c0c48ac11256037c51487791252270454e8657128d02661068849072e02640438156909321f45c98848972f06545c64b958032006c3e44b9391ce1164474819508ba2e2c5c0c8e10efa1e0438f87950fae2e32424c87d10921a4436186b7170223625c8c3610ada2e3e31e843691bf0adc46f82b8971b111c02e858907c22ac41b984110a152e0614d8b8b0ef2270454e8b81171a26541b0815102da1a8c21c4b8d85362a743278a7b056e039c0fd8a8311d92e065c587791382239c5c088f2971723a45c4c19517070a241864b818c9e0a6c53d82b701ce07ec34985c1170618f4320840106562e042db85d103a6075447088eb170f01742c48289157a2e1655f822297072154351815097030ffc200832b00360f1c0ab4b7f8ed21dea5bec1d505610836424820c96f3110c22e8b4c95fb062c24e844715fa2772330c64f053629ec5b382b684d30c0c33082cb04d22de444b4269888609a45bc88b71216037c170818906121df438f8ab108ba255a5bcc6650d2129e614d818915821de43bd877d0f0227044d6871f0fae29e2134c901125a256c4bd88ad05360b840c48ac10d221de43c086c30d6e27043b389ff0fae25cc4be84a10c9e19dc54082b705a61a7413485af125f07f408e86e48cc30c0c5bc82cb0cc2225c43f887905360b8434886b71132193c33b8289060e1de44e0876713fe29ec15b82d305a21a740ff81fd023604642d78237125e03b2330c661113e242c06f81890d221b0c35b8903121a111c24e8289061a1de43bd877d0f0227044e289ad0e3e1f5c0dc8417155e04342858907065e23ec02583d9165f0d841c249378036006447c46618536198445b86910d861adc45788b9032a111c327867705120c343bc877d138227fc3ca8a9d14f60adc34f88b301ce07ec26d8a830872229c1ad805d15411fd600d80190fe9198614d80df03122b043bc877b0efa27044d6871f153a2ac45bd8661128225ac4c989570b2224464888447126e2612488c361021a041c025805100ae039c1c38b6714920cbc15b83f30c2e106a330c0df03122b043be871f15620a6c3bc89c1153a195c3c087d70ef626b436186b70cc229e422389811222261a53cc0df021a041c028805714f21274285841707920c7c5b38b2f056d29e6498895f130e2d9c45246618312037c330894f088e127455d85050832039c26d8a7896f7195c3348691132616444ab4b79920222344bd8979115a0a6c56087790efa27044ff8795153a25dc34886c30d6e25cc4be864f0cee29ec15b869f01ce07ec26d8a83087225341ad881180ba112c550436980362042106c8e7041a2de445e889b11a60da416188be86d321ec06f844303122b043bd877d0f0226b438f87d7021a117422c88c5119a12742858369082d2de610688e711de21f45b5892b913a110c499845d12552d9e0ff8b6696ef136c2824b758f8e138a5b9c2c311e92cbe30b8b2e96db11ec36c420d841a2db25b8c01b00321fea5b7c6c50d86246a5b6c8ef16d70b0c46d4b698f56))) (q (q (ReplayFast.packedGroup 6 0x1b6606686d897af0f3c1e6869a97ab0c8c192875897a7015c14583e70df92f4633b8bcf89be1a7a5e6c1d70a52102c3ac4af38c2a183c1ef8af2979719dc2f7869c814b2ee42a7833b0f3d000600088bd1196235446980a50d212efe4648bbe814b21ec4608843118e1b1436186b7117e233446b80a5113622ec0ab8b4100fa1f2c5e4c2a90562095c3494bc78bc615ba5e2c5d90d252f0e53d875b1575029633b864f032a111c14d82e101be127456087790ef61e044e0876713fe1cbc3eb82b715021a7c34e81490942142c13585af014a28a23a1c6770c9e0a6c184877913821d9c4ff8a7b056e2a041698b930d3e1a7407480eb04d6070423d812104121d0c3954bc183e622ea5dfc011003600643e54b91851206545c8830e977b17ac326869a9777142430486a09773170c2938546976f0fd42468418976b179c2e1860e97671f5c3a74bb18a8e087429181fb0add2ebe04d8095052d2eb64fa860e86d300441b440cb922e032a5d5c5790a8e2af429289130b22247a582c44916091fd600887f4975300f401d8108974f178c2b64ba381be12745d189dc974b1f7c3c94ba38e3a26b455b4ba18b6617f25cfc195031222ba5cec289032a2e44186456b8cae15aa5cdc7d70a092e663eb8808972f111c06f849d08312e56297858b0aa52e4e33b800297231e043eb877d0f2a1c7c5cb4b8d8ada15cc13d85fe9717087411181fb009615cc1c38523065e152a5c0c3610a5e2a7c2b6827b0bfe083c2d981c90aa52dee24684990f4d2de62e085e30c1d2dc633b8307105a000a1edc3e307b628a2579c5e70f3d000e32685eb0d390006000800315e52d5632882010afa2d525b4c79510052d562928560969b11745594b058b0e0cd45424af3932e2b1e1618922800700040018b73121124de0088936841b16442b740038002000c1068690953300445b84a7981261bfc3ab872b046e28de09082d4841b25e410688949453137426f8a18928f015c0c9810c928701742c48222841b1a4c47789210d76266433b864f0d8e260c4b3886d127a0a6c2e085d91316251c57e8955041a27044ff8a9d14f60adc34f869d1322039c0fd84db0bc619741b08b05088108360c580df053619dc49484470e361eac3e7820d021a041c0eb81d900ae250a4a3c8ef116a17742ea89691682055c0a8807d16e204ac3fd4769821a041c02b8ab8841b1ffc3ee87ab0e8e1614324829b0cee24a4223864f0ed2153c2a3875f067618bc41984190d3e123426f84fd16a9000e00080030419230e028821e819f0fdc07480ce8ee300445ca47698b0a153c18f833d0cc2015c145822285df0fdc20c42698d8a1adc49240cb8036006400887f881631b1446d40038d221b1448c86c516de1adc4878915088e2494327867705de000c461829b0cee24a43278915121e213c45080cb153a29ec15b891f01ce07ec541891300ba0f84134828b02a2055c08b806d05a61da4058426980ba29ec07584470cc228fc0708268819719dc327844705361d743b1875f14521da439188330e560b4c34f816108f6032a001c29b0cee24a43278915109e062c0c181930dfe024c381872b0eae1e3c0018a9d14f60adc1af891f01ce03a407d81fb1506244c55087910ece27fc169869f08f60482001c6770eba1d7c3b4883305a62a0434f869d08f616bc00142ef85361b1435b89250cee24a43278b6f088e2454487884f128e1dc417788c3969a037c5bc849d1186012c02880570cc227043af8b691066164434e85eb123d1dc614d86771252193c2238915121e213c3b887730f1a28a454e8a7b056e0d7c48f80e701d207ec0fe86db15060144070891304d304341348aa094531d8c3af87d710661a7c34e84df09ba179c37f86df07ce126428549478316060c0c982ef0ede1bea494c64f03fe17bc15b89ef0d390836161888080030004016c30305950006016890b000223c204cc439087a1a9410640018536225c4bd8001013222dc0c480df15821de43be89c10e3e2a7455889119326195c4ab856b8b220d1622e8668813306fc4bd829b112e02642218345153a264c22e845912ae26142b587208f07161c1b7472180ba0a242c48ac68ad70cbc19a898d0b1607cc51b4345868a0e9e22c8984868b27043bc8b89112d0266000829b112e25ac4a0887101322a745bd865713260174224866913f615e44c6833505122b1c4c2851b09b60d14275899a868b0a6c54e864f0cee29ec15b81ff0ad61e0c1864099912e27043bc809913362e245ae898481331d7c419864f0cee026434f898509b6146a000c29b112e25ac4a08001116e062406f8ac10ef21dec3be89c1135a1c7c54e8ab11326255c2c8845d122100060df86650536225c4b68001153a264c1d3899b0d7a26140ca8289061a1df43c0871f0f2a1f5c5c689570b220d840ab807900d20d121d3c29b153a264c32b896b128221c4327867714f60adc07381fb03fe2a0c4ab805d074e0a242c4856b061a1de43be89ff0e961a7c11184db03aa2c1c21d456b8892017407586770c9e28a21d3c69706060e3e27c86cc84d31cec3904001912e27043bc800113361af45c4898480031d7c41989c10ef21d84373875d135a1da444b896b10e2193c33b869d0d3e000404cc75f1066193c33b869f09b61a744e087790ec61c8c3ae876902720a6c44b896b10e2) (ReplayFast.packedGroup 6 0x23e448286451216284c64784690852132c44f82c7117a2dcc481818f19213266164887e992f16cc3474c918512187c18687791382324454e89069923187c30b88de991f0cbc48488f9120a19144858a13120623ec6488c8f0852122c2c18c970d8a23d416382c9117a21fc390c44b0e41325e1f086550cd2164c16182c9117a23d443f805d032a112c1b9850b192b1cec3ea4c938512250a648c90911f221341b1865708a610dc21e842902ea0ef41ab800d059203c2645c8ff0ba2175c49b49bf937e088247ccc8b191e0ac432082a9054e10ac1a888f8991f114c4844c8d938a1582645c1f311b1322607384db10a92b6e56d830e990f19042144c85898e24da641c30b0c2a31363d2877e95eb191c06f84a715ea30f2582c65708a62792394c2ab0e51125624a8afd858e2352563c65708b2279e275843708721004533817301e1125633184948fe31934100830d0abe1e5c3bf4495892a26342cb8957158e1d3c24a898d0b2e255c02e858b132615e416189230512313224ac57912d6250443887f1132616444ab8ac70fca12543da86eb13cd125619a84490c92037c20b841b160a125431781d915f92b1e39189e68fe31fc42bc8ac6966b1df41864ac7958e195c292818905122cd43bc830c966b080432889c1138a06e42af899b0bc62cd257ec54503ae170a4f3cc63158d276639187d7020e2ca428247f1930a1fc44c685970b32255c57e88d48fe3037c4c2818b093a199c223857912d621c43248c8311aa2e8c4ab859113261494328820113b22e5c1f9863313ce195c10086510a4a10f421d835b09b615845cd87f093b3080432887ab0f6a2714375899f0ac2041c0c380eb13b20d72641c44710e616742c9895706c60f8455b87b50f5e1bac3e981070a06039c26d843899031e5c3b040dd80a203740864c7f8c5a1a7263ec29d053e1b5a63dc34718ee155263cc4eb13c931de31e842a98eb1bb434449a190fe26845b94c5587c2112402e86470b92315419a86290a8a2e941b949a19342240c14485790cc6199c28d852107b230b43a387ff0c2a172448285970b1623ec483805d189b08041104c2d89b627fc275890d0cd6193c34f49a19202111c24d819511b22684482859703e623ec61683e115aa2ac251ac71f0fa5268648088d90936111c14485790c8e14f42e48c4d0c5218ac63a89070b2223ec4d083e1146931d62e48195088e0a2432388fd11ee2a5c0ea81d903ae30b462887ab0f6a2714375899f0ed131362bc8c55189a23ec2c88906989b14942e488d9032a126c22382890c8e23f447b867f103e20ac54b89c50dd607540ec81d7133e30b43b44c459372209c3404bcd8c8a1724626440b888a126c3238683104a1f843d7881f066a161c55b8c6b188a10542e785c70c6618941fb840b0f4e2f340ec86e298e7191c06f84a7188e30f2638c6550ae615b4637c27b041d31b632b84590cd11eb620d87ad021131ae19a85870a8a18bc20a4c6985a60334633c2d105a616ac0908c658e5a1e9a631c0df03122ac2622c64707ea124c62286828167115c1b083830712055c01880b296bb1af422c8b5c98c3194c35e8ab498bf0f241e58bef16d20dc262ec73b0f6127e614489f898af191c61e882118ad316e15482a70ff51d6622383e70326287a2d6c5ad0eb1316608c817d028d315e22483e10316287a50dc6150c1e0f9c1ef8a1a98ab111c2e4858500ba0cd4323849b07c2314e33f83730f2a2092628c44716012736323849b1399313e14d8a9d13de2e4a626c67105c60a245484c4b88063126154864297b704745ed4c47904a1ebc20b4c45904a1ebc20a4c4386c2253a059c0b300d130c66118c309883136c5914c3f82b6058c28242a385460fdc3874c3d8ce20b944ef4c3b82b6042261cc5270a8928de2d78a36986f0a6c5544c35853603ac15c4c338f4214a436d483f907e228c50c4c2d81be0ac444f82a9054e30b2618cc3117ca2862618c281060d30be3d0878d06b930b60df88f898571f7c4d6833d03b22a12614c29b05a9309e14d8a9c984b0fd420a4c23850e06441874c21830603ac08547a38bce1a72255c7a30955307e0af82d2838b1d640e282d4983b12942e6867e98370a2c056861498330c8c18f8414980314a46004c178a5e16342a94be997522fa450c4c1591c6211c46e8a189827258c49a8865143130461ff864294e319745384c0f85360adc0fd8a9e981b0adc5b382b8981701440ec822297fb088c0de82208f532ff42b740a5977202942e5879e8b87172c2e185430f4e1b8c1fb80d908350fa63d483e892db25b400d80110032201a604c4db0d3d301e2f18b5a86d325741b4418780ae061c0864c058512236a601c1fd053a0aec07b82209803075c2a34bff80ae06440864bfd83f6075410e4bfb888210ec1b0847295e7185457983e70df52fe6170818f06112fde10e8023044117a636b86db0df617a43d04bf585362f525f9c48d0a0914ae295856097e300f401d810a97df0f241e7861287570eac1d4841697db0cac196864297d70f241e68508876310641d8841a97d30c8c18f841a97cf19742c68b8097cb06041844be38cee05745ec810697c30a1c0c8830c97bf06040b1810697bb0fd423b841897a7064c5e94bdb87ea123426e847c8db311ec36c4bd98cee058c34f415d82ba1a7a0cdc7370335)) (q (ReplayFast.packedGroup 6 0x19ac1b38c990ef21df44ff874b0d3a324c2f181d50ade18fc1584337866e240464c83670aea192c327884d121915d619b890119320d9c2ba8653109b0fe422986690d7a240c390832f085515d619b890108a60c0c1b38c9900ba0cdc480890d0e9e08044838655109a07ec45e890b0cd62c743cd88390d3a178c2ba856f06b60dbc1978c76963b1d943a882b919262b9614c8b7c909b22f4485890d0cd60d9442680e707f2114c50488550cd20d6c26d86cd0d3e143441b84270f322b923a7cc99117a242c1108cdf0e8e1d2c07389ff0efa2c8c4f583f909b62c744814337993201741b388bd121623dc47e8b9d12063344486866b0c9e195c5d2822119be1d1c3a4874f0e9627044ff89ad0e461e643be82b70d3a0cdc5f0829d0bde2ae25d2c6570c9e22f4485866b193201740fd8201120e2e942e085c9120a23640f98b94974b23e45d685e30aea15bc1ad85230a5e241419a836f174a15125d6cbad0d39338641887df0a89337e1108a250579334635e8c6c96d31af43344337993223e4070833702120dbc20d8cd101ce0d6c1f9843c94a3036407086d69343036408448f5892628623d6c61516d20dca1b3c367120e0a2445e890b0b1624142e48c990b2223ec02e857911f2212c47b88fd14a208846498bfd181607543d6877b0efa1dfc4d687df13921c7c3d2861507c20f944818b6711ea24042328c2d113e06241738497020a035c36d48f5917a242c2e48c9900ba03cc47c8405089231ac085848b02f626823d6cc9906ce241c2c888fb00ba15e41448a511926075411081ff0b1624146058bfd117a242c47c884b11ee23f45f08307061a27ac5b382e70302240c333889f0df623d436b8c2d1202112406c83f70f5930b65838a1494a30d9c4838289117a242c2c589050b9215e464c87470e961df4401830d13d618540bd890307b2198c3338c2d0a3d0d9e64c82890af208041b388fb00ba08843a389c1138a06e4486874b0efa156c42683630ca20af44f580e71206199c52843678b2e241429288bd1216172414482010ca215e464c88f919be18b454e89c30eba1d840ca87df0dce1e5c3d28903044215841b3861499bf22f44858597120a17241448579193223e466f890d19c21dfc413830d13d619fc0bd890309162d72670c597120a149445e890b0b920a2410086510af223e437389b90f2e1e9411085450ac21854025832f06b60f64333838499bf000c2f58bac99bb15145d2836a99b71a0c34083b5091e1e8266cc9ad0829335e57085eb051227a266ac48b08512b5656a810c99a71514314867e99a3110c45e890b082e126c22c8902999f1714667485f850a217c50c8ccf8cda1a02666c5ef0bce2862665c9ff1645331e0f3807d04c209642db824a998b062c4eb4c5d98ba0dca501c5c90b06280a618c66b150e1a0c60e85c5092630c264dc48b084d323e33f88210a012b9e2bd864d0bd62b9a5b1c57b16c52e9e001869d174e241a5c5c9d1150d0d9e1ad804b0af20f641b388fb0b2e11b4482838511ff0cbc2a248f5865e0cd44808465097e10ba46fc3e10a1122f66478903058623d447f866511be0b1c16488bd10fe2e74390890115e70cbc58b48df9426237c2bf8585120e241429788ff0cc6326a46fc8fb11fe197c33286630d6e243416188f5191e240c47c884b11ee23f416382c9117a21fc14481950c9e0c343bc877b0efa1dfc4e089c513fe26b43ef874b0f4a06e46628907198e2e0446f8901120a18b453f829d088e2e2c605869d09be13742e185ef15e533261de8358998f0fe421e8b0502ea32c427b4cc586b60d8448385eb0abb000c314855c9987182449586730d393306505850899472e546518550997f0c346268610996f19cc65b4cbd850a0c3265dc3f9084d32e62f580030d4219cc5144cb78cea286265aca29147e0ccc1b5476f8df61dbc1764cb38a6a190a658c4b5085132be33a869a92570f9c4954b85970a151a653c62f0a99329631986251819328e01b835491ff23fc5094c8b8d5a136c2848c8594160c3256fc3e10b12184a47fc8ff190a240249bc65508d22b7a47fc2c311ea323c48188ff0d1e322c47d8ca3113e063c46c86910bb217542ee8905126e11fc1a28591120e14943f8890d0ca63292651c68f1946236447f86910bba329a645c68f0b820b0c47a8289191e240c47c83e10b122e642228615113e200464589ad0fbe2414635848b0d2132b6222850a99571fa42ae4c8b8d2212e4645868e868b195c1a24ca985761d6c0844ca7897224da652c6b10d5a09f42fe4ca18a8a28f420a4c8f991e328447f84c1096224dc651c5d511b13286361868e95c30a245708306993f31343074b99893a0f84222818f1731321646c868f0d2217546424b358e3e2cd2510c2a7144132764cf8ab8990b23fc25a8c849937293446c48f99212284c48482c910fe327448388f91202242416188f50512326c48181950c3e185c5ce830d11f61de44e088de993b23e44808909058623d464d8903032a186c3f8890d0ca62e7464e88fa93872a744e1830c8fe315fc14485eb0fe1327632489051212191c485890d0d6e2d3264dc8f91202242432489050c8e242c36186910d1e12c46454c91897a323e361869091f30fe447c49e38446278c0854b998a162e6430a4a13858e22f247cc90911f2114c21548f99212) (ReplayFast.packedGroup 6 0x4b42444cc38cae19a2651c3c91985269e04b89a6985f0c846174c558caa328a42fc58318a9033e06c80ce808f011c02485708b870a3442f45418a82170a4d3c049134d1f8e32287e294372fbc50d4c2f879a30ba2f4c3cf0bd1303e3278c0e814b19240524ba580762e9219cc31f06710f6e1e683da8837192420d4a138c8e284a652c3cf199924ae1e4892a9407191450148bd807e22f2191c3231949107e328841e98d719246354a29879a28a261ec64518792076323881c974f19145d341b98cb206e260ec00f198d20fe454883e97b70844000486b908621aa04cc65d01312c6e1728b1a969b191c60e4a998cf62f6a067c29f019d07862e981e0947f0aa41584041808228fa472c6571699221629a88848ee323943b84a3992d22a62407c3c1101d0d8e024836283c3078451c497192e2004467b4bff8afe0a2410e4ba580ae2e92084c10917fe2e960288ba48e731d9439c4d0784760b5a3f4c7e90ac534163ee854a99b333643c94d0384860b72680c347085533fe2ea868e99fb0f841b54a8b8ce22a2a67dcaa5020d07e60fc82b099f30b2444c4cf792e2006c00c87d8934f17f41b183ed0a3e145c0d689a6890b0fe44bc417782ee121427b4cf58bb209821bdc44106f610ea679c9c90cfd1e762cd879c996b0d442ab86930a6212d42638010991f160c1f0844b0cd6172433f8c8f104a209c41484df0f2a1e943eb860d0a16179c2f781931969328e297856d171a0e742d98ca298bb317420a4cf19392276a677c641086d33b6197855487c70f8c0cb850a99d704a40aa433986660ce44d44ce98c92152a673c6a30881140e3e9850299cb1ac43568c9784fa325c2fe4c83832a0f846414ce388960f844104cab89661222599ccab0c1920764d689c916651a26094881c83df07bc1a886890a62132425b80108fc710ac214832f091615143f18684993310ac21483bd06ad311617288a09043062c251850b10421a1261ec5c9188a30f2344c1ef0c7a10b2342c6890c321a121f8c64d0be61a721ddc3bb07e128ce5198546969f191c5a74c8d91e21adc4794c3d8c8a17246194bcf8c9e2f3c37d4c338a4a15ec2a34ba78b9219ac5d34c318c8e30f25d3c67f0c9a2e9a608c2a90fb12e9e2f5881f138a14942bd855e95170a6c1718a9d15161a0a455c2a505b11fd645587f4941f0fe42278a0e970325a42e885d715312a3e0b38a8e96e709d413c81d295af196c60843c7878e2b5a5b4c3491611284e57f867e8837106c4ecc62f0a89124624884dd0a09149e2938c32937b13ac32d8436921302cc4844905824e1222059c0b31425240e1fc8453085123f60ca830e91f7116435e8ac711f2164c2ce836291f3194c5b448f793fe310245ec1ff03fa26f244fca35021515d60ba80f086cf27044e282bb0ac2039c1ad843c816702cc5b9433785ce31d20dcc361013102ce19b88fb06ce02cc4868be1120611742ba40b381660cdc47d88bd121619ac44f8b810006254c0dc489f917a242c33580b3066e23ec3af883300062e022bac5751202326422382890aea2404059833711f60d9c64c88bd121623e447b88fd032a126c4f587790ef61df43c089c1135a1d2c3eb8759143e0f6444f80e1194a105419783610716241c02582010afe088244fcc9913d61dec4d68575120222f4485889f07e6314244fc5751202195c64c88bd12160654223849b13d627643c04575866e23ec1b38c99117a242c2348575121a2f84481819505120c343bd87df13920fe447c84290856122c1978347120a17242c28cd28aeb193c45e890b0cd6227c0598657066e23ec234836107f2241c21d80e70ae9227e26d80b3066e23ec44f8b8186c2241a44fc0b306ce326419b88fb06b61944100889f121a2f844818195051215fc4e189eb0c6232343bc489f8ca222f4485866b0d3e143e41c88350eca1e5c0dc40b3866e23ec1b3865708ba19a4671890d0a1e02cc1fc8b05109a212e28684288a1f193c45e890b0cd6195c3ae88310d3a2c8c2f184db086e10e431e80e70ada0af4100890681672404671890d0c9e22f4485866b0422195c1b38c99066e23ec22e866911f21f7c0598437087a136c073869f107220dc3b287d7057a0ae466882010c62240c483850f17020e0c482832f0b9216142a240b393922404671890d0c9e22f4485866b0422195c1b38c9901e60cdc47d845d0cd223e442588f711fa2e9c26d869f107220dc41a89b30eca1f5c3cb8cd1120614342878511186206e417389070166227a668c19519a12e9e31e88bd1216338c486866b0cae0d9c19b88fb08ba10e4073864f174e15d441c89070eca15cc0fd82bc99c7195c1b38c99066e23ec22e88bd121623e45f08903032a0a24186877b0f0226b43ef87d719c62404223849b143e33441ec84db070610dc19783f30829338e32b8c9901e6117445e890b11f20fe45828a0909ea10ac078832f068e0aa448286430b921614291854499a3111c24d850497c3194c2368b68974b31f437d4575840215d40014b1d84f2083a19bc289066d27de34f89f70a0921361fc84530cae2c14504817508521d3e23f84f68c97171c0eb89a8866f162419b457593de0af219bcc9900ba0d9c45e890b066e110c224844b1202240c32b83f918da1af4486864f0e9e07ec10089070aea0c1c1738a15113d15d632788bd1216)))) (q (q (ReplayFast.packedGroup 6 0xa7414f8a7f0be6015402d8dd699cf0d941b18ce711a60d941b18cf71a1337644bc4cf79bca16040798967127a21b44bc898b066a149468487dd19ed34261008525138227144ff8a9d1a9a107c14f8a7f0be6137c07687150e2e342463e86ff0ea237a26f5c6ff1bd30a1c5fb4de783ee078c3fd4ce799ce379632082a9054e1104351814f0ff601f44774ce7856207dc0f187fb0802339c06a4de395b223ba6e4c4011b91378664c803708550dfe1bf83629bbf14c42df4a038512280a6eec7b3106d2dc61448b709af312d46bc417782ee0b625f9c4dd17e536de292898a833b06746db4ddb8c521a642af4dd98c92262a6ebc6d709be1bea033c04300cd37560098129167a027a6e9c4b902a137466b8816f029d373e0bf818d0dc1108625a84c7084232cc32183a50022006c00c832c9b9b1b3c3484b4b866a1f7c4d68b4b156d372e3678a2a98d31b3c3474185830a14125ccc983093a24840c786cf051216245618b990fb617044d9830b05ce1a3c4cb4c558b16315260fc9b3060d2c0e0ab8039099a0d4a1c4cc1f18d100c63128617065e00c420a83890f5e0f645814dc9825203526ddc011003636ea6e3c3510855371627886b49b870ef42674dc186a207d60fa85569b7f193c4cd4a4b9b3a22d20f4c1e9149536f62ed85d3147136ee00c88049b730a141834db7834e027a6dac5d10ee11bb60c786ed163136ce008801900361fba6bec89b1afa22ea6d8c8e90baa364a6d7c63d0d4a10da51ec545147a10726d6c4bb14711e163c286f2861f282c187406780ce027a56fc28915bd2c7e3278b1e9b57193c4924da98c9e22626d3c157010628e26b9c6911a561a3c45c8d7311e5369635c86ac971f115c2ca8361171e15ca6d1c5f70a6a15da6d0c5d51471367e009800b0fed367625c84cd1471366e2e0855303d223ba6ccc8411b21365e0a8815502d202d40db4d3187f211446984d95898e12d44b84d938032004400d801c9b230d441a683a51b1f006400d83269b1b006400d80110fed15661a685db0ab1362e3488d2b096a28e26c4c349085d361e020836e9b0b19444684d83808a012421e49a7934e027a6c0c01701e11c9631086170e4935fe34885d509720da26bec4b90baa2efa567cd7d159e266a6bec6b70d7a26126bdc97d0d6e25ea4dbc4f1136d35e626380ca8a070f8422588110f2a062c2814afb865e112c57d4cc1832a33041844d0d87f2343421e4d778c7a108c2ab45758aea10da69cc50b08ee139258cc6210c2e2c6204ec09d1a71095604e8254951f02745474cb5813a32d20f7c09d03dd004604e80108033027400c4859813a2162578c09d15e1006e04e801a901b02744064a6b813a29aa529c09d14a50bce04e82f2813f027404f41a1813a06826bac651116535ce25c85d512e135c60a78157090604da6b7c16d1adb1a8c21d4d6b896a131c51c4d69937215126b3c4470892253a6b2c5930b16233a6b1c5930b222312663c3ff198d0f1e01a83c706a935862c285469abf1a4426084b119fe28e26aec5e3193d2afe55f854a874f0e9c4cb4d5b9322255454f898a9ab325e445a84cb132d355622e8b42989b240c4bd4969989a0c32464c5cb14511876012861c8e7f00dc1ab402380461872004c0090e7e076a04ec969058e02744644b6388d231ea4b0c5cd0d09027604e896892bb01f40aa494b85ce27e248bc48b1621222e1008b628287050c09f850487ab078c0fb83fd06550f4e12882b0813b35544b082c3122e0f4c1ea8b0512ba027422e846112962e74445409d8cae0f4c1ea8437059202726aac3d307aa0b2432b8459013a10da53ec647066a172420a8a7d0cfd1c262948708839f073c107409d87a602741ea8d549aaf05ec0004c4d989a184a6aac439080203c26a9c1f3162935465c785769a9f093c0a74d4d84020ad268cc1e71a31229614d88a493cf196c4f34d4b860e272c5434d498d8634826a3c59116b53516323864512e935060bd830c8c4f126c5d342bd8b0a19140ec833d1a650ad615e8627056914e623685910715083632a820c84ab08fc29c825503be096212acd4104aa2c526a1c6310c460ada6a0c23f0a723502597c45d165d1b4e36986ee9a83077c12f41d38a6e074a527c2ab149d14e629c87289a7f097412c85c11a7b07542a34d3b931617244cb4b7384022e9a112c22503a5280e1f08a0294cb0a2446648199a6a160c4674539847e00540078a650556020c03c801b05e629ac29c881902de0c045b9827d04ae16fa69cc5dd0baa006a69bcd370b0a15fc4c44d37919e15ec4684d358b0a16244a84d338b92153a698c3430992109a697c349085534b635b8d2b8d1e0f0c3484d298c2e18843404d27879e1bec36b828917ed34960a88155016a021a596c39d1659285e1ce8a1694cb04b441e8a649a4711a44ce4c2b81c230aa177c0d905dd1a6e33a84dd0d36180c2804d21898a1a4268fc351102d347613a8258848f091c40c4d1b83c60ac268cc07d04c1345e0c9805702150916178824505ad34564d689c914252cee2008b3a999706a4593473793a6332c3bc41998e6e0662689c5670d593446292864f040215f42b087f30fda1d944198d0f94fe2a723adc10b0eb60af2686c3f913ca05d464c800d01e1342e16488969a1319243f38cf796fa152a5e3c1fb178d33360968154998f) (q (ReplayFast.packedGroup 6 0x31ae298855296631334129c5dd0d2505ae34985dd0baa36ec0968c6f02aa01e412981b702d60b6a2d8c7230b612a3633a84dd0d3d0156164805513310f561a383d515192c061a38b0907ab0f54215471783aa2c5238ac20117fd15762f589c513fe1572064c3fb196100ae24d8647168e20a43eb8185104a1ebc60c866b103e27fc34e8d51105626cc4e08dd7060e039413280c90df618cc63e8b0100561052388c7e10f5e329c20a40c9856e032415c418589be0612076c30d0a16099465140e5832e0c34057850a80ab0b1402a40c99aa2032420c862b18d61a7438b826b0dfd03266a880c901da1c5438b87110dfe0394135802b166135461e783cd0d4126d60fd89b48e33191414485c91a95015616480548a1f1c64287405580aa260a21cc14f02a2020c1278815099d10ce4e0840b08660ac421c81f103be0ca2219c9ff1382039c21986a28c37195c481842b068e0d8c582843d02ea1d3a2a4c5490c36153a02ac2c900aa2482644cc890d3d339e40f868282670b5c09982dc80ab0b2402a4b299382339c5948d4c9607165c53a4a4f831e0b9c18447f1962a293c0f887fb07fa10a4389c4c9021f12dc5c1405591a61fc402a83f9021e2c0c4cb86450e26262a604c9c113fe0ae46448b2296070fe44cb866b173222d466a8dd31be62c8c26d8b0312120b8c5458b471322207c32e89c10f0f1e1c21d4b039ba6262c436893d12ce0fe40798dc3054a30bc1588b471bc2207c4158deb0ea226442be8b029733063c2518b98965729241b08d50956f23c417188d88fe3234c02a810f14c60fe445a84291ad62adc4c587f11322197429a8cb319ee242433b8bf90ef227044ff8c0916551fc645a818f0a4a1fc255bc3f90e27371c62d8de282871114323849b164620c441b89ad0e261f5c0a18ab69bf72fe44168b929bf307546194cd98b060cd466c836a9bef329465b869c9bb71a8434f8675194931ae1fb80ec92a71114561413382de04ca38ccddb12a618b454e43e38c8e126c33584451bee1d743e883e30e3219fc41287af0fc231aa38cc4df09ba0f342e385cf14521e9c0ff8719056e0ad414f80ec92a717ac2bf80031bb6254c20f4df7888a161c3894df58cee22944f7869e9bb71d7c41987610f2e08042bf8ddb00052a5632b8a7b114a039c0fd843908760d8c31e8a9498ff033403a450f8bd6143c3504b83855a04a4681801880ab0b2402a4b619256184a52ac2751ad1015602a8920938f08045b043f18402229202ac05511a501be63f82b680ab01bc684898b00aa043c4bc886d127a03cc1f8844512aa2e0c3bc89c114aa136c26f8deb138e264252ac9ff1382339c34f8a7f132219dc15c890901ce05da27fc1df14a90fc64bc849d10da24f45c187790ef61e044e087d71402136c26f840b138e26446f589550b0e2df45a5406f80aa25e40c78b830ef227fc4e0877f10da24f44b380f31bea11144aa8be71322339c54e8d4d09ba137c27f862d053e1a741f880ed0be21c5438b87190f4e31f437f806f050e013c3804df580aa043c4bc8b830f021f5c3bc89c11402136c2058de29707063c5c1405580aa22d2107c20f0add015602a88d2881718ec5954055821e03cc4bc8c69132e19ac24d86471ba6262c6f98b2309b6015432e8b3b185e191c24d866b10da24f44b38b470816207c6f58954985f0b8c48488ef162a09546174df3932e20c46f3c9c91a7619fa6e9cde712120b8c5a3882b1366374c4774df1856237be4778cef968230be0f887fa80ab137c26e84db1a12262c4bc886d127a2644100857d0a4a01544e3875d0ec21f7c3cb855f0ac217c41ad8cef0a8e152c1d98c2e938f14942be8201153a353414f80e701da10e438a835b18fa15844e38d0e80ab0d9402a836319df07546774ded876e00dc1c34c6998d223ba687c1d91a1d379e6e182a51bce0ac26f5c9ff138237aa595c2990c822cac15c4deb86c22d0c6a8c0e70d47197415a82b903f618b453f869d09b6178c6a8417796862924351864102ed37a6054850a99df0ac431d8cee821f11540874c858512321446f418d850e06341864de58b1a14bc526410f821e0b24469410f8592043a6ecc64717330b9c4e88b46821f043c45a89790886117c5cc8954968b2d142b74b3196621a726ebc03d007e0ad2087c455021d374e6a9890905c628126e5c03506ad370e15680ef1b9131a66e68d9d0baa31a26d3c66b169a32926b4c16b06011c4e19a89ad16962adc20a81d703b20fdc36e871301c9043e164810f130531be0968dd28adb15cc2b681c918dd33de1528642960727144e08201153a339c6a6841f053a0a7c0b185f301da1c5438b8deb0dad043e164810e955b175400c80110f812a4e3d886291ad1043e490810f11a5044e0f882b0821f044c088810f055e117c62d88ef19ee372c03e8b02821f2a4c087811108be25e44aa8de31316369c477865d10da24f44b382b103e2077c3fd84011b92035409589090cee102c4cb8cb31b3a2ab400c4da791de197415881f103be1fec2008dc901aa242409582e3132e32cc6ce8da69a1f0cf42a54cf780fa055c0a780390906370a673c9c113fe343a549c9911526117c4aa4a93821e04444908ce70c760ac40ea8de311a601562c08967127a21b44bc898b1a120cd4292854b0fba1f9c4e089c513fe1d4454e841f1526) (ReplayFast.packedGroup 6 0x19dc0ca8447061a32f4144884311762304463829b178603ac0748b41194e039c50c86ff0dc220e432b872b0dd61db4090810d05aa08cc36d801f00a61f2c46282a90802035422e8d6c8a9b0654223860b061a1df438f810d032a111c305830d0efa1c7c5f8877f0f4a1dec3ef877913fe270424586930b82123424c82c70a9a186430f869f194e0adc27e88c1042e18520e1c05500b602a405f848d09320654223841303860c343bc877b0efa27044ff87df0e3e2fc42a6867717ea329a2a6cd51091a1264245819501661a4c2e0870d057203ac65883250a991c363168631194e153646e8d530a99070e16384130812038424684990c1619dc1428289118e210c460829b194e20e441887650e1e29ec15b81c31571182e163849d091602cc152869305620a2444d88bb04aa095c0f88ceb0f9502fe30580be8c3b1df43c0871f0fae37a4086460b888e0654076c28d07ce2b4c18640bf832a111c3ad80bf016606540e5830d088e19dc4fb84df09ba0f3430580ed0f9e1f6c3e889ff0dd626b434e810d082e099437086f1004b0c7c0128289194a0cc403040ed858e065405f860b0166072c33e8ac1032a0c344e984470cee27dc26e83cd0512370c46080ed178620e441880e90dd626b4296810d004a105a305c0b3032a072c560830d088e19dc4fb84df09ba0f3407080d9058e182c3e789c10ece27fc34e82650dfe0a24395886b02420a6c45281c105a9182e223819501b2038405981cb1582274c33e852d8a160c3433b89f709be13741e682850512370c304860b0e0621ac46080ed0f4e14b441882330e19072e22387790ef61df43c0876713fe26b438f87d717e20eec06f80d90cee1a744fb84df09ba0f342f78dc30bce329c0038c190c3e29e205fc195088e072c05f8b591946187405780a715a9328e163828910852d6626f818513ee1f44464c9ad15fd18760e580bf058e0654223861d0f9e1f6c3e889c113fe1bac4d68d51021a105c57f831f119118760ca844717d62fcc285828911820a144a98ca3107220c437589ad021a187420b48c9804a27dc34e84dd04ca2eec37086fb06621bc436780608777111c2858bf30ef21dec3be89ff135a1c7c5c240bf832a111c1dd875b051a02fa3adc03d007600fc3ad43bb832a137c0c280eb13ee1f3c31689a2817f037c166867d017e1f3c3ed89ff136635441dd40bf854a0b1c15880df032a111c28284db051222ec44d8b4103e22cc405f8b830f95072e0ca8447061a1de43bd877d0f0227044ff89ad0e3e1d2c3eb81850a160f9c223850b17e62fc46a882a5170a037c0708b590562232445582d7058e05b40e58bfb0d9e03dc37d4bfb854a22ec44d81f11b921f2a5ddcd511bed2e162238bf1082e2bfc1d5831f194d2d662238bf31aa20a9406f82b1058e23245ac8dc31bed2d6613183011ad205bc16e80f71176353c44d40f783fe086c07b82b49193237460c8ad90c9224d2367cc7d1819039615282d6815331a445a849d00b6037c4b38195088e02a441c8831106e26cc37589ad0fae0c3465e810d082e0614072895305121872054c6cf11de31a445a849d00b6037c436893d032a111c02a88c90ef61df43c089ad0e3e1f5c57f810d17e606142858dc30d3a02a465248c98d2222d4436893d12ce06541868ac1197a0a3448482a5145634ac684898b09a2232423f8b3f090612044c882dd0cba08ec180817317f52bfe30c8afe957f23bc51dc69119fe36722a6c31f0a9a24d2388cc5b056103b60c280ed0d3a0eb633b86730cea0bb43ba87a687530ea41d687108edf14c46ce43d194160c221ddc19513a632f43b7416b861a0a345dd40bf8972331a02dc055111e3804163887b00b6110c22280bf110d016e1088055111e38041dd849d10f2123424c848b1c062244287889300b6221c2c883611c0a0a2444885850a1e224c1b086490d221a4c2e0887d03e22e1202dc58505120844447883b110619f41f0887d02d600040bd8c85061a25a426f877d194a1d2c02d82228777380402a888f1476110c2228887058e02fe5ac88910c922afc19782c710f6143c449859106c20e1c1c180bf07760f443494abf8cae0b1c43d88910b0a0a2428788930b220d8455f8e05856218fc1538c70957f37b42b6804b0a462afc1114b5990f62f9c56fc50f112528ee7008055111e38147038891042220ec441850f11263824158863f054a0a9c0598677147617042e5868f15be198c443836118e128ee32a8585051228ec5d688870bc616445ac4e098a1e224c44882111076220c70485c10b9621f40f88adf110e0d842c8868f0d26199459b83b706b201a405f838295bf16143248b4b0ef61f44400883101ca06145468ca515bd3826287889311221614144864910fa07c451d888706c215ac5c2c6550422198c33283b70ada012c2918b84947719241f08b4b1475381670080551c0a381e163887a9c0b380402a8e039c06143c4498b950bb221f2701c1f310f9380602a88949bff17346524dfd8bba032a6f9c4cd0972032a653c69d194e1a7a6f1c8af173e37662538dd89467014408648c98bd615ec0018cb907be19cc31486a1119228cc306433f8f120cfa6e9c3f507ee04826e3c33b082d370e24c83df0a1532c66528df71bb60a1427e8cbe977732f41868df709be2eea653c4df194931be26684b91b75))) (q (q (ReplayFast.packedGroup 6 0x7c400e8129087205ec01188e906061a5c0118405000a26146a9897f0cd6191c144830d0ef627242e4867e8047011c0ea8697060600ac0118025132e0ac41528909017e31a445a402580b6008e09082c7030a195c01588d5008e075434b830300aa050c05980bf11360ac432082a9054e1f2c00f88bb0046122c348895d0cca35ba011c195017e1d0c1408677118e23044218447004603b406c81cb0a5a32f43e7886b138206f44524023888e065407680a9197a1be4377830d13ee137401187cf0fb61f444ff86eb135a1a740868025082d008e0ca844701da02a465e89531b8605ac41c86eb00460432090c185088e065402381d5028602cc33b80bf056218fc14c875b0502083c3bc877d0f0227043b389ff0e3e1e543eb8a7b186e229454e8bd70d3a070c5f980e903fa085410985e3021a0eec1d8850b0812104c2d6812087770c8418f8bf512720dbc6a389b087631b74495872b146d083e5c4818586061a5c02a82c710f600ac44b804703aa10140c288790512050c05982b10c7e0aa4153820f100a0c340bd887d17b62cc403e84b91ae236ec5d7826b8baa0982107c677053624a428788930caa220c41d87790efa27044ff879514f622945e8869d0d3e039c0fd82150426178c2f384dd150615dc495888706b611141b8418586061a5c02a82c710f6220c41d818f093a050c059867705360b845fc87790f0227043b389ff15321f5c53d8c37114a2a745408bd10d3a039c0fd88930b5e2a0c4958cad110d050e38b8046814f00d41aa402b8cd6011c0ea802b139a0b8c045cb15121100ae34b830300aa225433e83030d2e0154163802b10f5016e18186971c01011e34b8303080a061402382c70761011e34b8303080a061402382c70285011e34b8303080a061433589cd05c624241528447093606544fb84df0c8e2e641638047113622ec158825503e22fec3e580e7018e016c3e787db138227fc4d986eb05720ad434e830d02162aec14e826b014e0384435405b8d2e0c0c2028185058e111c24d866b032a011c4e682e3121222ec32382a515b2233c460875b00b5011e22381950eb6126c32380470fa2083c4d68c18808f1a5c1818405030a0b1c223849b032a142c33589f709ba0a244f5804701150ec60c28005028623541d88b9d0a1e2442107c195088e1f3c3ed89c113fe26cc37589eb0386083a1d8c0050d990ea62008432850330d44f78bd0841f0a1c140808883870384519408b8efa1c7c3bd89ad0ef227fc0ca844701162e120a1c05510f600140c2802b80aa225c366802b088a070a015c647173220ec441802b05c621f40598d531122050c0e1c8870ad62b7a0a1c3e30b0e050a0c2c055000a2254223819510da265c335849b0c8e273417188ef1212354c4c581851bce1f420c2c93d093619ac323805b8a16016c33589f709ba03b42e48ca714b219fa02dc6470b9e0ea4592400580b600140c2820f058e070a150c11d0412086e27187bd0e89070e47488cd01be0624532830d0efa1c7c558821b0385083e0c282c7000a061402d8055041d086e4a784430ef21df43a582a101ce03fc10d81fb04022a0c4c042a193fe27046a6898118861a8a120c7470e92270461586ce846733ec186420f919a23a4532850f1302083c2218449129e310c6f2897f0b0a08cc18680fd0206088c3a389c113fe1a8a119c4430ef21df44e089ff0e961a8c07f8222841f2334474850f13022994498895f038605ec0c88181038a0ec410783070ef21dec3be89c10e960a82107c655115e23a446688611262257c33e82330d3a178c2f786ff0ee60bb41668001097213346c985d50a6a1a3c2df8663048208f410743b19262257c41c88310eca1d44150c943129e37944bf85851856095e10e8223181a07fc5d242338c3218b43158677075a0bb41d887730f561bfc4e08aa8838b038406c810101ea22f415a8a250435070e287898110c224c44af830d0ef21dec3be89c113fe1f7c38f874b1286253c6f2897f0c921614615821d04462ee40ff81fd00ae1da45288c0d01b21bec3188a7f0db613846b0854b07661e820c2c005130503de3e684e2817f127406f8195088e2b0430e80a98f021f5c0ca83ba8113354460686cf0c5a2f3a023c447032a0c343c087d71b862fcc3be871f17e21de44ff8d510e96270407681850a0a254c26d8047118223146538df708ba18b46f582b7040e2342023c9ff1aa2270407b850f1bee249c0e18938800b02a402d8055017e00140448046811706544a382871669022633b808b011a02240ca8447051a0c343bc877d13fe1c7c34e8b930d3e179c26d8121021a041c4a3805901ce0b1c4628d5511a104863b3848d0932127407080d90812104c5fa8b7b0f421b6c39682a102420712023c48b01660a9434983d709161a4c2e08195088e0a341f3830d197e1de43be877f0f0217ac38f874b0f4a1f5c30a85090af2136c34c8657008e04344a38059058e234446281c388ba37aa023c48b0d260a9424c849d088e038406c8413058e0ac40e188d1113622ec023825503e2095c6758bec8387022402b8bd31a2e086c03982b303fa1bd45ea86da800b015402d80a9017e123424c849d038600142a64007845e0b52002c677032a111c16382330ef21df43b389ff0e3e35445e8869d17962fc46fb85e7000a001c14d8a788467) (ReplayFast.packedGroup 6 0xcd41b9860307ca27a4606431d8efa1d2c1448585181619243bf87a50ef61f7c4b589410caa183c30a85e3042a255c2c88717176108562c286490ef61f7c3bc89c1066a0f942a286311819024e3bf87a5051216145da877d0e96302c38f8779138225ac4a08871000a318c4ab846d0126172c10a862d0cea0ae415b87a101d207f436d42158ef227fc34f84db1bd5024e2c2877f0f4a1de44ff89c10c1e178c595863d1a8d016e0118d0a80772e545bc856e804b0a6c33b8289060e1de43bd877f13821d9c4ff87df0f4a2ed44528c3714f60b44169869d0d3e07f45ec847b019a00942e586e4804b2af430a81d907ca0f742f44023876216b401280050502226c01182e3117602cc1528b1507c606f2011c6470ab600ec01185c117822e52011c52f0b1619ac32a8681103e27044ff88bb0d3a07cc2f18b150ade008c059403b918e210c33586471036233c340881f105620944e0876713fe26cc3f0869d060e0c242f78607051a0604049874500762c5405988a5053600f616881c1041100ee0ea81bd0a8e153c0638529067a21aa012c66b07620a2401283c9079e2f5c20988350af216143d289630c2214bc47185c113a900962d6866b042a0a241d886970606009417180b3007a162c29782a5007617042a88b9500b607540f980370f922274094831d061a05ec0a78151078a021c04b809514bd0c763be83ab0e96324a01dc58b0caa00ec6a985890d2e0c721d5c6971aa60c765f388e0807714bc33582890c8e001427c8bad0bc6179c2f7856f03f600ec186818103220c745a6867f0926354c60a431d9056209441387510f5e1e9411083ab0c2900ee3358bad0bde1de43bd877d0efe27044ff89c90e961e945918b4d0442185401d83e902c60ad201ec66b042a001418e85c900790c7615288b111d6095458a81f107c61fba01ec66b042a0a243238585175a179c2f786dd0dde2d3433f848b09261b3c186817b0302064441f831d1b4e00f401d803f19bd0c7612a8b1502a207c4094831c8d9f161432387790ef627043ef831f1bae0a242c286470cd62eb42f786ef0cfe124c5a685e70d9e1e82377c5850512001427c882b104a209c4d987510f5e1f843d2830d0c2a06041d58221007e1a8c18fc31f064a151236ec5850512191c46e88470d462d3433f84930f421e9c367830d0302064438146cf8b0a191c3bc877b13821f7c15e8c010db603a414f82b88d47207c41589c113661d441868c0b0302064436786fa804b19ac10a82890c8e0c1c3bc877b0efa27043b389ff13921d2c34e8b4d199e2a1c34185e30c0217042e484930a5a24d447587a1004a22c449a886504aa2c540ea81f1043a088c3f781fd00a2031c36d43ab8076040c08083ab07d11a6616488888b5b16b4305c2c910f516b632383b1000a0b242a6419982520eec0a840ad8cd619fc1448bad0bde207c415882713fe26cc3a887a5061a18540ae80ad033200ec01f82208a5b1954296454d8a9a0b8c173887d10f202cc1528255162a07c41f188048a9b0a243358655060e1de43bd877d13fe27243a5869d150e178c2e085c90c022244296c58b0a5e1ea45ca43b187622354287899287630ec446888c71182210c3358647059221ec0018839106226cc3ef89c91176133417180b3054a2b6458a881b1bf2233a266c66b169a191c1838db906121a0c667828d030223d21f1c01307c510ce130825f04760a5a1f4c05700ba0fa2209cbd713ea2fba1d8c66b000a0b242878893042a22cc1d882e311da02cc152840984aa367c58a81f10fee0f8e09483bb19d605441ebc07914a50eee25984c317050ec649c8965051219ac3238719060e352c4c487790ef617344e08767139223b434184931aa6009601280b2850306246ec426b98c62a944fc421585ce27e4107c9cb03b907ae4ec841c83bb191c17389de8397124c34141bd837a07940ee81eb0f9106f645d81f103be1f2a0c2c33512fd008e0fd88a4800b008c4c18023000a050e16388cc8243064437d4005804600144c140bf938227fc4528bc70d39001601180bf130a23a434b8303080a00140ea8055111e08445a08b15056202cc31f863b055219dc0908b31003a299403e850f1302050c0bd830d0ef227044ff88a50d3e1a740fd84db0bc615bc333840a828726141088bdb1ae212e45d7826b1b25048614d8211115e2e7c5328ac113861de43be898113821c7c53d88a518c6039c0fd8a83129d02fe01188e90d2e0c0c00281d500aa223c430886312be191c3358de3027228fc090801d162a01f405982e3017e2d1c340848b0b8225740ab825f04c209b4547412186061a5c02a8023111e378c09c866b0c8e23a4498886112be095405982e30241009614d8142800b008c34b8303080a00144c2802501660b8c02a888f1bc604e43358647126221844af81218536048405fc81f017e27040fe88a482432d1c34084a5092604840b5c77913821d9c0a1c38914f50486171821114ca0c1a05fc29b05c619ac40f882b13821d9c4ff89b314f630dc61a8a8105a62c8c34e8c23019a02a62d7847b14f1016e0f18a6e804b1a5c181840500460a9402a888f000a26146f188e904aa0ac40f8801d008e122c01240478252365c67580d50106100c5c1402b81ce3722012c4050046218c34b8303000a015444789851bc623a412a82a50562)) (q (ReplayFast.packedGroup 6 0x16143868839106220dc41a87650ea226b43ef87a5176a07ac0bf81ff0bde0adc10e860f0c66150c20e417f82fe373c3db844d196e28641fa870a83d70cec2e581ea889b113407b470d8002001444a8d53131616140bf850f0e1a2642226c3f517ba107419a844c8e1b24f443686490e1a1a7c6ed86290c560cec2e58a3c8e1b136c22d865d16761c1e6778b148df30004183828907c70f8c46941e98b1e07a20cbc289183d03b60cb80ec8abb11142ae46f58c9e37d2287c64d0a1d19d632886748543192415046ef8c8a323a376c64f1bd500ae156802a8dbb192466c461d832618722aec6491695149e326855c864b0c9429346cf85ce1bb234ac6491a1d19d62be89c68c6f0f0c6be46118cba2e3a303c64d111517863228d328baf0b9c58c45ad89722f122a8c65b1b89153e32c8b488a7f19646d144cd86ca2062139c3c11b95073e13981ce83d314bc0f444798c5e107220dc001015302a44cb43e98312037c083428197be2f745f440ad83220a3418640a987d20a040568211000224f4436896708362424171829b0e8606040c8847913821d9c05488a503822a0223cc779103e1332054c29b0cd627043b389ff14f60b4c5408b230d3a2f2c07480a88837000447780ad0827079458a44098006149467043e9815a00041f1c2c5112902b60008997015a0f4e0798001005907761d68306815b00044698289015a00040ee83ad85c60eb20eec00112ce24f43358647060e1de43bd89c10ece27240ee8b4d150e2d1c1d6849305360e2415c40ad8c8e000400284f912ce262c69d88950b0a1c6417182e711de242445a81a904aa02b42458ccb078b055c1d8c07d0ff50eb64778d5312110eae2a9893b0bb6174c008432188da0e5a119c18901be08ca151c5b50a750a8622483350b06106c2a280d901c2149a12bc545187214a46a182098f3e1d0410441098bce32943cf80eb0e82042415c41c588920cd466e836b0c62268c3c8412183020482004c449066a2af41b985450836014c29480d90011008e2f585c90cd62a1c40f89ff0d39000616381c50002008c00286c3145622ea0e2c001000a008c3618257016607141708d491135071600280230d86000412b80b30cee071427c840505360a8c560877913821d9c4ff8c35114a2a041698b9317961a7c0e082a0854703cc33e889b0e8613146ab42579a42095c34786911a5612c40fc42578d1e0c742ea869109622efa000c00500461b0c00082a3156a165c31b8a4d04ad0a8e01180050d8600042368397054634dc1d580b3075a0b846a48320875b0014361846d072e0eb433b828916e20c1c43489390ef21df43bf829b13821d9c3a587a512522a0416988a514f6302c5da81c118fd0eb65b8898887571b0c69086910d1e34ac25882a503f2175400c83d302650a8e01180050d860004236839705450ea61648892874f0b2443e41f98bc216dc1528133001a005c0fc4001800a008c00083018d8628ac12b42158bae1dc2000c00500461b0c00086910d1e34ac258809d91c2027455640019a6a071400280230d860004348868f1a5612c46d985d511d5000610a83350c92017422480f3000a008c361867d080a0a2462f8301016619dc1708321098a000434a817b0b820c345c387ad0ef207641f289c117ea1982190c933063a0bb634882ed0d1d0c7626085dd0d290c06152868f0b822df45c34215866a01742248289060e317c3bd877d18561e541b9836f06420eac10a42ed8baa12c43fa42a385922b7a12bc68f0d2234ac2e884b10ee1090622c89fa838b008c16480050d861a3c3488d2b096236ec2ea887c82130ad414e8208820707c458a40958eca039c6a6409399d6020c5c14087854a22cc20488ec80b7350c2b0402380b6008c1d8800509f21a5c2028093131a021c3bc877d138227fc3a58095162a02cc33b8c0f0d3a1a7c2f184db074e2a5204ac8d503aa324c5f38956810f1a5c4c680f311aa0a24186817b031222dc043800111e212cc26181f312da174c5ca4087916e26341818b1503e607dc0f188070252053c0a883c5010e025c04a830110ad024e01180050762235402d82890caa13e4049830d0ef20c744e089ff016619dc53d869f01ce23c426d83a7075210ea049c02311aa1614324809300b603cc144896b128221c4202817b031206040c882410eba1d843b1875f135a1f7c37388331816040c0eb87170166000433b8bcb09161bec52886d707ee0a8c29f841c820716141448c0b0e4606440c08649038a088c10e80fb020607fc45e81090df60fdc177870708f20292120c58512d625044388257016630dc53d86610df603f41208c0a84af16144b5894110e20b3438b82570e8e1d244ff87df07c6172c1d682ed0d3a1dcc2f786fe87c716143248d610a9e18c419e8c0c84af302c12b409380461a5c1d888d500b60a2420283070efa1d2c3ca8093131a162c2978be712ae3154224858900ba324c1ad81d519da0dba049c289060e1df43a5877913fe1d9c4e0894110e216146058093063a02cc33b829b186a229453d82d30d3e07f40748b6c863b024c45b877f0f4a0a242c28bb50efa1d2c605877913fe27044b5894110e20a9418e85cb11e2095415881d503e20874111880703fa015c0638c0d117a1b6c53f84e10f410eae14483070efa1d2c2c28c0b0f2a1de44e0844900ba) (ReplayFast.packedGroup 6 0x270433b8c8914f50efe59a810a841b08341df81c912a200d407981dd06b60f4c146897e87a7193c4a8803500ba0fe42298867142a22c469a818905ce27e4144877915b62b9460443bf858e233a106c20d05c624240e4821b87f2114c152821a851b0a244088ac513d5095e2848c9506e108360e480350e32114c10682c707f223340ca864f06121cdc3bc84db1382102c10dcde10561083622983f90c8a0b1c40d8a151716062444d41dd88a6195c68641c9858e00d40e4830b129a25ec4ba88cb03ba25cc1f084cd0b920a245208c9283930b1c01a81c9061607760ea897b12ea232c32285c905122a6c58a8900839313e4327800112b624b44a6897b12ea232c266866b0c8a172464987470e9227fc3ef89c917721784543867f06660b9c2558477164506062578dac806f00dc193415f8382099c37240558cd614bc2c58655060e1de43be89c113fe1d2c34e85e30ade07ec15b861f1a961704300852c806b001401a8979112a289c22a805481fb149439c8a9c80ab1a5c181864f00aa03f44c5815f132e032425e8b810d25057e287899110de0f544aa858905121a5c181864f00aa19f4365815f116a07740d484bf0ef223dc28d415f86061a5c33e86cb0cd60a243278967127a0b9c18387790ef61dfc4e0876713fe01bc4e487a516461a7426d85e702be17344778d5312120a6c45282d1125e0b4a0afc6850c2a122c1ec851681fb1a5c181864f00aa03f44cb84bd13c210a43208df081fb1c6417182e711de24243f888b4806b0b244468035059203f444b82c710f61a5c6d4845315be195429789fb07f2240c3458643055e2e5201ac2c901fa225c163887b0d2e36a456f8453019200d443c84cb085210bc52e864107fa1a4c15883bf006e36ec40283570b6607241064035859203f444b8181111e114c06486971b520b1c43d8adf0caa0a240c7830d0ef21d9c43e8b4102be10a421584c71b7632cc2ea829905520a94157880510fe00d4170867705a208bc12f415f8c820ff40af82b083030b2407e8c91112d03f616482c710f603f40c088910cfa1a5c6d4830315be1b3422989fa8303223c3228b9910fa060443c42098e26011a0c0cb410c8a223c335867d0d2e36a418182890e3216142e48adf0d9a0b8c49b887f110e0a9458a83e103e21854402880119e2011a07ec2c9058e21ec0c081c50d2e36a407e852f15bd0716171887f1aa621f207ec6971b520a2418380fd15be1de430f8a1d0caa162c4e085e31689060616482c710f6224432280fc82bf07c440240fd8d2e36a42a68ade80471914326802281f7066467740f78b9e151201ec117000d00962de81d10a750016104815f004a03cc202830b10da24f44b388d30c9e00141f1855b0cba00f445a84c5070a242433b80f7051a0a1447781e90d2634244c585c10baa177451c847509ce0ffc244816d087629c4220844312aa0d6c2c1833501f61a7441c8831106e1d944d687df0f32095c1ee800881f70cd42c186770536193c2f3860919ba07141b5852901d603a43c8876714f103de012815f06160824469864f000a0f8c01e88b5070a2424262865d01ee20e441b89b30eca1e64477830d14f622940f480fb01ce03f40fd898b0d2617542ee8a3909ce0ffc308844112aa0d6c2c18b5681ef0094079815f06160824469864f000a0f8c01e88b5070a242433b84c50cba156c27c8967127a21b42028bcb0d3e136c47781e91a12262c34985c10baa177451c847507fe12240b6843b14e211044aa835b0b060cd407b87790ef61df44e087df0f2a095c1ee844306d503de056830d030203da01ec3e30ab6193c00284f9004a08241e98909053619dc56082e10ef227043b389ff186a0b4c5e5869f023a086c01e44098dda2cac26d863d180e1a821f1c30b0c9e0014012820911a6259c436815f13220f8c45a84c5081211241c28909172620e441a89b30eca1e5c05688ef186a229410387030f1e0d745e28ae7131510260af830b07c622d43278005098a264427c802512ce24f4436867d080a0f4c484829b0cee2e4c41c883113661d944d680ad11de29ec61a88a5040a081c55c86fb01c21eec5e28d09131615ec292833d0e1e102420b83f50b9612b21f1c30b132200941e98909172620b456043d3861608244698385882623ba185c64f00010a8632780048413193c012821107a50636008801b17d905fe2ec88ee82c317242248a7d094a0a820afc64f08350096327802482bb0b8424e818f0616282c4a9415b80ce0e12012c025083600040028895116a06a426288ef02ae2d045e483c48277056c0ae80b78c5a0ae201ec29b0cee00f44524025804a00041f14025800204ec484867705c20a24183877905361d9c168822f0a1e106c05b8585004902de4c88139131614bc47781f30bb2155c12f825b016e203a012c13b121219dc1708289060e1de44ff869f09b60004287899112ce24f44368895000a00944aa846f0dd904ee000889502761df43a5841b000a0a941f182890a1e26444778d531abe262c2c2845b0cba057a037c9ff138217bc0ff806e82bf0ac40ea8cef044603bc59d804b0a2204520a0c9ff138205840af8a7f057104fe6a884e102c60ae415a862d053a1a7400185e7041104ee37c800509f20004202886d127a259c47783e305120634186813b027e05046a98d091316))))) (q (q (q (ReplayFast.packedGroup 6 0x1a634b800308ba008c01a8027109a0d8458f83f90cae240c2458109032a0c2439b87790ef6136c4e089c9087629dc4d7402786061a5c001845d0046195c01a80f3004e0b8c1738909054a01542c8836100d2021c31e84010ae605dc07881cf02e60b5a043c361149210dc0b681750e9e365a034c30b1159015634b8b1f000201544654027806a000c22e80230cd60c2c465895b10ba24b44b981950c9e0c2439b87790ef61df43bf84db09be27044ff89c90e3e1bb434e89770be617c46a68a9d01d2187c14e8a77174a336c24f84fb09fa043436d8a29004e0a1c38040238006117401182e305ce242403483f9142a226c28782a1010d01a601182e31212106c0344023800606b401182a18b220d842554023800606b4011828d88ba195c1fc8d83160106b618580030d2e232c66b897717ce01a632780688087165c1a3838700862c02011c1ad119e008c46841ad99ae1c644c44069800611b400088cb0a1e25dc1cb8289125a21744ad866b006a03cc6a289750b921c642c288e715362eb417389090bde22b435182550cfe122c58a81f108e206646758515035a020c03483590a71086e34f84db0f0d05ae1858054821319ac466897f130219145948ce6809b23542878992807f0b1c4654003807e2554436893d000600d434b8303051a260c0ca844b02d60a84327804d13160c040f68b15121219dc14d82e115821de43c089c10ece27fc3eb88a505a20b4c34f869d04ce045c26d85af07b62c342858b8109161a4a026c03f02d60a842028211051a260c001895512ce21b449e867d006a1a5c18183331212086c14d86770c9e112c0ca82e115821de43be878113821d9c4ff87950fae29ec45282d10d3e1a7424880e90382099c2d7833907b601d46fd84a10b0604240268372866705ac01f83848603101433e821a854300fc14682a112f10a3601f8003000a283c4bc421b9ab237320b5c035007e072209fc6550b2619a201fc2c7007d02a62db82dc807f00fc00180a90616232c22983f9108a00d434b8a63027e226c484816b158102a632b803f000602a422980350d2e298c648813f121219dc42683630b1614bc52688e91266153209fcc910a5902a601a8003007e0c0434b813f061625cc144858907c20a340ca896906b617ac62a897680ab143c4bb403f807e00d400180550616232c10d890908a6298c44d82e1118a233422581950cae13341f08ac119821df43c084db0f2a1f5c4f28ac306b6122c1ee836a80ab283c226403f806a000c02a8333121234d432b80a908a60fe45318d83007e253c4538bf902d71de432783d2807f114c531869708260a2402e8b9f061a1df43a58221007e25fc49888af05c205aa199c21b015334d409f805d000a0a244ba885d125a25cc4f5819508960f84390877f159a32144b483330a861e9426f84dd1512329202ac003006a02a44848a0f061634d409f897510ba24b40b582e100a905ae14d867712520a2402e83070ef21df43bf89c10ece1d2c3d28a7b15020b4c6058bfd176a31fa09fc005129902a63618d2119221a44695868f061612c41b485d503f101ce332842880ab3524456400380aa1314327899702d60eb433580a912f212143268779138227fc34e85e300e6187c15b81fb13fa000c4c8407380aa265c335864f02d60eb401a84c5015225e4242864d0ef227fc34e8b230efa1e543bd89c913821e04108895512ce21b449e8a87168e16a41da84770daa1e843cf85ef027e000c3028dff0c02180c379878d0242016437e835f0c120db401480728d4311040b684888c9b00d44e983091306062445a844f1429184615881bf18b518261fc8055132e2e645a389830916173e22784288b7b112455881c301b21b8a273c49307ea2d3a0b5c055132e259c49e8035131619142738983032a13143278b9911de22d40f28385147e2424617816b09ba1cda273c05510de00d42738909000a25e43278485089e0f4c2de416b85360b8c322866b17160c242e7816a8b7b28543bc8ac11169139e02a8385098913862918d3c898b015401a81c981e600b207dc0fb056101561638055039200d446a898512ae1a5c6df800112f6104e426835b051907261638055000a25ec2328873039200d434b88d51b7e0fe432b850f132614bc2098a15121222dc1e984e688270a94503405580aa104c0e486970606131442684e106c515364e980bf0ef114b61fc8657109a0d8c2978cf689c31b344fd44c588a6104a255c46507f22c144258c6c80ab0b1c20981c9006a12ac48484650cd6015427088d10caa162c29780bf0ef21312273c7791581138600188391366131645d8ac103e630b444d405585c6015426240bf8c9e02fa01dc2890a5e162c32a805d0b1200ec64944c585c611941b18289060e1de44e08a7b01ce12b632b8a08807708840ea81fb007512ae20981c909560b9c2328d53113a0fe450a44ab8956354c45d80558512193c02a44ab8956354c45d44ab8a1e11566a988ec8827072420d890905c60b1c18584131195113618588ca88370c2c6a988e688270a243278cd700aa25da1eec32f1975095e38d8106841b0f241e582568393083457e803501e6072410681dd06b61a5c6df895707ba0a344c243e38c3e0ae21eec957006a114c1fc8873142a22dc1448189061a1de43be874b1926075404583d393fe) (q (ReplayFast.packedGroup 6 0xd7c0c28449007506164a78c4308ba15ac2c8809901ce0ad40fd85731b5e15c201dc05d0b1200ec0c2836e837b111c0de420b8422191c498895f10c229944c083070afe08043bc877b0efa27044e4874b153a333c087810917ee0a7c14e89a8834303ec0808657080a03cc0dd81a11211074e54e8c8116a9068607986bd158e0714338804918da15e427584590c8e001414483070ef21dec3bf89c113921e94667810f02121a0c5748bef091624d45ae851705360e540bd81a107b22a743fe82630bea25a20e2c6bd18c209041b1410181f604042218447089203cc32b840502861af40e281bb18da13ac56389091ac60b1c33888d11b0a0d8c42188c718c20ed446789c1187a102c5be410181f604040a181bd832a0c243c087d717d606b2080c64701f6195c20280f30d7a07140dd8c6d158e242416386711086231c14d83b513821d9c080877b139204240878ae90d020e246b28d8505710406338829b118e210c1da876705a60d6c2bc84eb08b21af43238309060e2f946dc817b07ba04845ae851f104a1c9c24583d906f21e546e98b4f118a04041b841bb837a1af4636845909d62b1c17e82fb0d5a01242b389a6832f27443404153832e20aa07dc99701f619c44e6864703a6259c49e886d116a260c14d84eb11de054c1da876705a60b4408b822f044a1a9c1058a390b4e06ec3bd89c90d0217046ef8d3a837708bc477886d12ce0c241838db904fe0a2409088d30ea6079411b8a3f04b206ec1d8422581f60a6c3388967127a21b44e683b50ece0b4c08b8647116a260c477815309d6196c35a820b044a28e21dac6470ef2207c1bac30717ca0f72112c8ef116a21bc3388647060616cc2dd85b90bee17e44c8865106ea1a0469d81f3147e096c12f855700f201f4193829718b608921bac29b0ce2207c41589c10ece26cc15c82d3060e039c08b841282a719c4261808302a61a042e08d3b03e62aac3a6827f045e0c1c5bf82d083a7265c07d8671139a074c4c14153903e20ac3b389b305a6054c18441d381f6074c533420b87fe32aa0e9c29b0ce2191c166830301e621bc45a865b09d61ab413e82ff034205640b7817303a6110c22489e70a36147c21d895506ea0d8424584c3096619041f989910d062a2c0c68651104a234c2d9879d1b6e1cd20e9c8b50cb613ac356886d127a259c14d86710c8e0b341da8191086609fc20d85c10b661a0440f876705a208bc47785fd0512234c0f28c1d147e316c3fd820b03a510ce14d86710c8e0c1c54d87790ef627043b389c905a2042434185ab094a28641c482670569106e436893d12ce191c1ee841384fe22d4338881f0ece0b4411788ef04ba096c03e8cef18b62c2a1dac6710c8e0c243bc877b0efa1d9c4e4871f02121a0434183b518ce0e2406c810681f703ec4844409888e260a07dc4090826111c45a80fb130506b600281ac81f70bec07d441385f6265c4b380050826260c0d6c19509362734184862d0c4219bc3bc877b0f0227040d687d705721f1c66880eb09c9104e45a80fb90de068445a82a501f623ba204c8b5054a215c477872902261fea1eec10f0212170a1edc18901be051a1d9c2e11ae5016646f805907650f5e2ce8344874b1adc1d243c187ce2a2448b850a87671f3427243ad8a76190a1d2c6af0d222d4c1accd2b0d1e16cc0c643398b7609dc2fe43339a561a3c2d98a38831b0e940c6430b8d723482180c5f716b5063600c818c854312740a3421b821226a2103cdbd11dd08162438a2283971ca4152865b037a22bc431885702262fb20e2c853127a23ec460419991de0b1c45d416b82d606620dec6bd14cd06b64e48109135a191c3418685103a306433683b30dbd066644d8857030306f458a416b858e0e12084c6470211043e2528960821319bc0e540ad864a152a026c04d064a152c3258544814f0a940098ceb07ae066204ac3c1014d02260e28896809b124c6124035856e0ae41038205157100160008035000a101400180f30606013447784851a5e316c034c2b100ab0794165404d800a1144001402788c618f429881811339008e2cd81ed18f50016000800512f100061638003006a1a5c011802708d20fe4426835b06c20004466861b032a23444608843118e233c69b8ae70a4e1fb43bc87ff106602b465e8cb907be172c53940018006008c0138697109a0d8423483f90c3600d40118001004e000c2348a63173e1a5c4268361009a2c7c1ad83f90cae0a2402a89eb12121de433b89c113fe086a02acd370d2e2c7c181828913d61de43be877f0f0227044ff85270e961e9449c88691312302c03780890142015c5e98a89159a01b42e088ed03aa10ca021c469008501362878980804f008c001845d006a1134185816b12e61644327828913d61de44e089ff0811008e000800308da1b0c1cb8c9100a9000601188d50006117432b86970606009c6df800112f60fe4426835b06c204244c980951319009e0118003000a25ec150804c8047008c00186970606009c084806905c60b9c48481ad11362c5445d8d31037a043c48141ad80061a5c426836106b60fe422e8657035a34c46978b15120610ac0ea84b7065e0ccc18088eb04aa2e0c3f743018c8a0c02199c8ed04aa2e0c3fb43018afa14945948d04835b22c445980959a222d5426d87f3012a10ea084c6cd11c9) (ReplayFast.packedGroup 6 0xbf400e8dd5162a00ac0bd81d513c503fe16388bb162a050c46281d503e6065424d8953099a233c031c55d0fa101864748b9d11c100ee45d8b1503e600ea016c2e312120e14016405b80c6079c01c403b854a226c45d818104aa011c2008b2d07590026002800900c2266c01d898700b6235c5c88959032a111c184877d0e3e070c3c087d70efe1e943a5877b135a1de44e289c11332195c4a2896f10ea0c0c079820b132a2f9c2c8836108ba263c324858507820c8c5cb88b9019b021c31e86410ada0ac2030c009000a00ec0de898680b700240028adc807713e40048005133225144b780cd159e191c16388d7140a1de43bd877d138227144e4871f0e96043c66781090f3e1e9c3c5806112b20d7402d8be7131e1c942c28ae90c5200ea02dc995163e15fc100805a80c30a24002894512de21d42c4805d17fa018411040cd801200144cc865718da15e416388d7019a191c324899b131e348455a88b904d62562066c0050012266432b80cd12b22ad4190898f132a2c7c29288f30076266c028c68f0d220c742ea84b112e100ee0048005128a25bc43a8a050b9201443bd803b1802151434a89c901d20cec667821a819b00240028289128a25bc43a805d04d622e4690899b140a1dec3be89c90e3e1d2c0878ccf021208845fe879f0f4e01860ff81210b7901463f387e1136620941ba403b8ef21dec4e089c9057218b457440298b9231d2004c0510052002406f81890076111c0c2806108ba15ac2c886b70372033407382890465018624e8447031201844d888c5129203b418487790ef61df44e089ad0e3e2e5c0e1832280c312740c480608077014408080290012001407f8acf0076050a07fc56b058e089a030c3d112a5014608080290cae00240c48051130205fc223849d0d6e339426d821680a304040048189030a014422388cd14ca15fc1008305038a1de407f89c11a9901460c281010052195c004818900a21adc67284db09e206b424e821680a3062406f8061019a25ac4a089850afe0a24100849d01da23f411981c513861de40288631053a271464e4227929e09ac4664217941a0c220d6c68f1a5636c20bfc981037a264a080c0290cae03cc35e8101088623e40bf84eb1a262b1a0bfc0290cae048c0048189020203cc0148657088623e42028495037605fa080c1010052195c07981ad041f1af42758ac718da159c6d241ad820200a432b8122830b0b1c01441238d7a13ac5348c971b490406014800901be062416380cd020212545f08289030a255a080c0090312037c03040cd91aa01862538309020223243bd4029835a002449e896710da037c0c4800506121de43bd877d0f021cbc4d6871f0fae048c35c840913060fa40868a010942127430e82a1019a058c0a48ac3082e11ec272802900c106b600481ad1306127449e896710da102406f8189000a03b418487790ef61df43c0872f135a1c7c3eb82a10292105c1f4810d1586141461f84a1004203a423d84e500c31f143e187c70f121bc436d8c7d0f3e1bfc1a080610462080c0eb870883db18cc5cb41ad8012048c32d84eb1b4a06b419941238312259c49e8997094e0c2408087790ef618b4310866d0cde19c44e0872f13920ae41ed810f01d603a46328122835b12c43484185860a2a94631417f921219c4080c20f0611026624c8dc680cb0ffc27886a0801302640808009116a1adc5cf88b501320c243c087d70cae22bc2238b9f080a1a44695848b09a22b0c23f88a70ad63392004c09902020c0c07981850d6e0b2c080818501321adc4c1819506121e043eb877f0f4a1df43ca871f0ef61f7c4d687790ece2704436893d08121014079821102fe34244c5800912aa06b434985c100ca0e144778909166217540f2829b147211d4278865b07fe122408b816d05a60dec5388621132230d415b857b136a286a032c065044e1c420d6c1951b8627144e0893d12ce122c6ce80ed0a0a169c1c28909053606b44c885350b2a0c020d6c6510a4a15ec01a899f01c20a02004c19515860f842c1848b162200220bfc0990d6e065418487810fae07b40d689550b3605fc109c6930ede154a0d6c1951586122c5e288ee830b0264348868f1a56122c25c85c1157e195c0c282c70c6e0a242c28db1032a23f43bf87810f4a1f5c30785e30d5a111c5bb41858cae1a4425c848b1a561a3c0c2897f1b66065422385b306121ab43c084db1735061634884b91a561a3c5158db48203026435c8d21116a03ee35c889d1a5a0bb204cc101116e250443880fb0cae06144c28195088e06b41448b9d0612255c3bc877b0efa27044e287df0e96082c4c9859108ba0d141b0809901ce0ad458981fb042e084c0258a9f0ae60e1c4c68523065e33a2112c59108ba0d141b0809901ce05b415a82d903f61a9c2b8420b851208042bf8a9d1a9a107c0e2829f053a03ac2f680571a4d07164df8304835b040457e80fa830b195c163818512160a6c0d0c8d50d7a03cc63684eb158e0d6c0e2898d03a6344c4c94185854a23c412a8113100e029e09483bb014d0406080864701f6195c20280f3030a22a40d088af088e06b20d0c6bd158e07140dd88b1051224242e48a9a830b040407d81a1007708443238657037a24c44af8a6504160c1c2ad87790ef61df43bf89c113921d2c3ca87a5199e043c08487a10f1a))) (q (q (ReplayFast.packedGroup 6 0x16c07d869304be122c036814881f717746d0405b89e22c32029c65b11a6079435c898312f219f445a8d5914c62cc41588bc50d26110c228805b131617544aa832f1472160c1f0836b06b60192028c0f300a900ae4698199005600244bc817b0312065445a8983097e00b60f286108057009c4698199132e0c0c36880f3001200b4184877d0e3e1dec4e487790ece27040f284f90056014458a89090ce20a6c02982d30572041409e86170d05014e15a81fb127a21b4338829b15d20b4c16882b90236070413386170ca2333c6ad805300e9009e00489790332009c066ccff1b15014602888b4804f234c0cc865b132e03cc0168027131634ec32280cd031203ec4c184a302861a1207dc009005602da066c38501f6242413f8a9a804f03cc0048979005a079432d816b0312009c4c180cd12aa114401140cd894606242258ac30fb626cc5274027801225e4015810106121de43bd89c11392009c1b1858f0a5e366c69480cc804f166c0138a4282d707944bc88b501f60ac462d822b03dd055658d81439396293a07dc1e5116a0e1415880fb18b5048e2e48ce282432be446f410f87c2112c21f8c8a820325e4242844f137903361f180b786121de43bd89c1139234a405b8680814f195c163884508a60fe4481842b096e0d446c88841054e0aa41934087889e31e2028c00912f2260c25f84850b9d00ae4bc80e7090a113c5174009800a00ac4cc800500560024028890d05c6266c17088b9058e235c1d98acf088e0654144830d0efa1c7c0e1874b0ef227144e08b9d12b2352432b894512de0c0c0798101132a11742c88361019901460158005133200ac0028087117201444c3849d088e037c0c482c711ae2e741448959061a1dec3be8781135a1c7c3eb841703860434285832f00960f64144830d0efa1d2c3bc89c513820014015894512de0404597899480a300140158009010e22e4173899b11e61efc0284087800a00ac4cc80a7058e3524002802b130e065422388d705120c343be871f03861d2c3bc89c513822e744ac8657128a25bc18180f3020226542c8836108ba021c0bb863d02da31c41238b8c814f00ac00282a510ee101418188f304aa044c3ec8a3f0252029c21c812910ae295416e410989e6241207fca19040626a202ac055162902b624c848d082202b207dc0ff01f61aba07fc07d1a3a307207dc07d183a09dc12c40b587e62be204ec155016a054204dc2fb05ae09dc35a402b82120274015800901fe1adc34785c10d2234b432b809b121224cc1708a2b0baa03ec44d88b10fea2e7c144858508fe0c346ae86ac821300ac07f8657054a0e9404e840501e60bec15286b70d1e1a44696810909a20e8c2418ad705ba07441248251162904261078122813b00ac07f86b70d2212e46a481390d1e17042458d2d0cae026c31b8db1032a111c5ce8289013a0c343bf87810f4a1f5c28284db0d5a178c1ac85b30c1e339415382a90ee200442c28de50fdd03fe0e4809b858e026c00488b505c20e14484409b8056026c18180f30cb623bc1c281e514762cc407f86a9021e1a2c2ea8a3907fe12240b6816f06fa0dec17f82790211043e0f28a3f10de1c4403e8d19101a374207fcb3103ca196c07f8d9d14721a4c1ff84f100ca1544244836102da2e841be837b04f60426147822c81ff079432d886f0baa1c4403e8d1904be0a4c14785bb013e13d435a409b80560024202830301e60e1448482e111de22d451d8b3103ca0c2c51f80ff06a60ac402dc1e518b601f402d80390452098460e868b013606dc0ab40ff966221bc2ec85ad042628e411581e11a320e82018c3ff09e210ea015c02b132e002407f890905c20a6c45b82c711aa0a2432b8405060603cc0d08985032a111c5ce830d1386255c3bc899308ba27042b5859103720d84073816d077e0ad415c804b03f6365c1c38a9f091600c41db40ff928225ac07982a501fe26140ca8447058e23541448b9d13d6255c3bc877d1382271438f874b03860404112899282030a24100857f138635346a18221053a015c64e40ff8cae101407981ba80c31f7c4e480478cfe00ee3148d608057018400482e3121203cc016802b058e0b9c2028303007600ac152800905ce03cc02388af114622a45cf844709360a2407689eb0ef21df44e089c50e3e08940e18d75116630342bf8d4d0c620a7464e4047854a00ac07f845d0cae00241738647080a0c0c07982550226011c0ca84470936042414480ed13d61de43bd877d0f0227044d6871f0fae08940e18a1f17d60c8c1ec8415065e354c331810106520e0a084c49b032a095432b864711ca15ac08087ef0fee0a242e489eb13861dec3168cf28203095409484011a060eb2023c2a50226095443181cb003a29ac17d82fd1aa604a420080471baa340c32180c3017614ec6648b2e81ff03cc47488dd11c60654223849b051203b44f587790ef61df44e089c5135a1c7c3a58225038623b41918651040215fc6a68c511806350c64e403b88ba195c0c0816b007610042b583610d5210da030c00905c62424079802d0cae10140dd402b80120b1c32b82e7080a03cc0dd8d6701fe01840158101173a229a080c2a50c8e09540898b151aa607545ce89510f821724144840113d6190c3bd85230fbe3582015c2a5115e253c0e58a6504aa044c2c4805d05f6) (ReplayFast.packedGroup 6 0xb21b0cde500590d66659802c86a7153c01643418a7e00b2199cb4300590c86538802c863b2cbc016430f927e00b2185cb5b00590c1e49b802c860331c401642ed982e00b216fcb9500590b4e5d8802c85a3216c01642cf910a00b2150c56b00590a7e524802c850b27ec016428186c200b213fc5fb005909e62fb802c84d714dc01642678ab61682124c5670059091e2c5802c8483196401642378cba00b2119c591005908c62c6802c845b156c2fe422b8aee00b2114c56f0059089e2b9802c844b159401641cd8ab60732110c55b0a75086e29a802c842714bc016420f8ab6167a105c55b06c508262ad85a283ff0054009800b08e200240ff4203866a1924222849b14fa2a4c20a41ff90a20b0c43741ef859221ba0f0c5231ac107461f381cb85161852023c8290fca011a0e4c30f1585070624d8a468377126c2e48a12837319bc273405b851223f2016c02d132100ce1cd805b025a00cc692402d8392247c01681d112ed00b601681b9054a0fe432181c1132611540dd41c18392247c00289950d6e1a44696868f096a16d46c641bb8392247c01681b91312172415283f90c8600941638d370a46114c3f182e705620b7445988ed025206ea016c9910592072448f81e1000a26544c881c113021af401641c191da072448f88931322241c0e089930ce20b8c0f089d30ef627241fc845315d226240f981e1168228fc0e5842a838323b40e4891f000a26544c886b703c21a443478d2d096a07020f0c9771322072448f81d180120ea20e5c3510fed07261618990838b19bc247867e805f00bc06241c38cee1a7a0bec0eb02fa041a0e0c5d51b1906f63f081ac837707c40ef87f68373195c4c841b78b2e2d8a0d6c6450b92160c2a241a18fbe272455140af8326015c28580af0445066632c8cb2830b121c5714181840215fc2b0417f880203bc21e417986920d0c6c7417782d2236a0afc00901e6009c4be899900aa235a07fc28b0441035e07f86c301ad03fe07f86b701ad03fe0af85990b2e03fa0afca5702be0b1c64880fe82bf057c31e85311af2348a0afc34714ea17446bc842e81ff057c07f88be82bf0d8c42640ff9236244c16488810896114c1fc805d109a0d6c55087950f321f4c07f81771142298c366815e82ef062c66a8aea81ff0b2429780fe82df176c2e980ca82d7129c33f882901be1ecc20b415f8fca2024414876311b6057c49183e10b122454487891d10be172432289190c2a0a2c481848b0cfe18b431086291ac20764606415f8d1e1a4451581690baa35e448e84b902bd05a62ea8dfc82cf03845b2415f92322e8c4504143858e22fa09fc53f163a153a09ecaef0cfd04d614582831431047633685c70cfd046e32389ad13922d7a087c2c91119041616b83390d5d04060ca810e81ff2204492891b1b56214432a83f9109a114c67b835b06c2242448983d30f22204207cc00512fa002444c40ed88d2195c55940d78d221a3c69584b50ba2032a058c4531975029e5b7868e8137001405888ee80c7160c0c7849d00c6254a04bc1f703c60caa043cab711b500b622784eb07f228b432d8d83010e00b453386ad135605cc13e809e805b13ac32d82a514ce1ab432182fb0b7215a42fe4027801206640138031005a232c35b8d2d0d1e1a442ea84b5177d01465988d7f0d1d00c602883f9004e114c01688d50062242433882e3012e233c574882b13662b04184889b032a2854466409780622424016829b00a2009c22988d50ce20b8c46088c701e6026c466819506121de43bd80a713821d9c4e4889b05a20b4c08e809681371af45638c6113f60d8a04bc4a30bae1a1415b85cd0b8a057a018c02d004e01440cc82a511aa195c18180f308a60fe43218d53012e226c04d88cd05ce00c4462881b19c5026e15286570d7a2b1c2758c6d0d5a026c2b385b90bf9025e50a818100cb0ab4104405b896e333202cc5d318d500c61fc865708a6360c481842b142e0ef41a484d509e200c4241883d13da2c1402c836105fa360429d40598aa2190c16f8569047617f202ac45307ae04fc66183630b320772029c16d01e205a40a740518012232c016c2c7004d00ae2e48974804f009c01586b9130600244bc867d11a6066418180f303ca014402a8069121218fc14c863b0c82316c154801f005a2fe43be879500a6242435c898317f21e043eb87790ece270418180f3027206d417080d7032a00244bc893d12ce21b424584b51ad61a2c09a85a700b208bc16882cf0c4219ec08c82b7057203e425080ed01fd0166437885b0b7e096c4c886a50d4e17e41498651013e05e415c4053978a1a4c214842d131603ec2218451065e01944aa835b0b0633f2016c8b51ab200b44ae8167036e025c1498c1c80a301440cc800912f200ac01386b91306065433e896710da1a5c18180f300aa242417088b51ab2014c53186930f361e54221845101f626cc37587d3020e04344aa8475061a03ac142805880a3066400489790056234c0f280270d72260c0ca886f060603cc18487790ef61df43c089c10ece1cbc38f87950fae0144484829b00a60404310867b186a0adc15c80e700b603ec034869318b6122c0a4806d04c20a4c1478229013e00e427a84250815016e32d896710da1a5c018805b0886114408b810d12aa0b3c133805882030b4c1688117045e)) (q (ReplayFast.packedGroup 6 0x121c25940018596000445f41ff846e0fe40ff402180420ebc03844e9800a0a2401388f280cb0b0c48c40038006019209ac003026902b600180ac809b000c02644e7800626a201ac003006905860018160864b000c19244d580061bba269c003179d134600188bc8647000c19144cf80063272266c0030a81066e001819a88b7000c60643db80062862052c00301490e56001839487a3000c36a43cf80061b7a1e6c0030f3d0f2e00187a68793000c37d43bb80062d9a1c9c0030dc10e46001876886e3000c330436d800629e21a6c00315710d1e39d876a85670014065420d8c620acc2b0409190fa002446d408f8cb6118c22d84368007000c4b3408d87da06cc00e40038006256c16182c90119000e001894912ce0244047844b0d31023e4b382c912ce22240478003129201742c480031292259c04883cd041a0654267400392ce1a6400180f312ce0b1c463834d068e0db44b1434787f2259c1a3820286db15f41c8434d92ce11a432b82c707f20a0400b8903069a086c59c83708007259c2348091000625ac16388c7099a2454002896f05121b3c4548903096e194411982ce812302444b3841f08120e4a048c00312d60f3c1e4809112c6259c20983bb0af2172430687ff100627143ca82c9058e22244638675060e252402e836c8777330c4b34393922a00144b7409192ce02441e783cb08260b1c1428651118e08042b189c50ffe2fbc14484ce812302444b185830af6259c183894881230e4c2bf809087270e4c4a4858901230244463439387ca0df21c8c00312d60f3c1e583c90b920f6a0ffc28103fd000e0488002871b282c5fc4003918e0e340018967079e0f2c1e482c3122a0a2432882010fd2184a1c6c57f000502461638966811f0b1c46340038006259a046c91500122222001c00312de0eec4a4839307220e34048808f011a29b435b848b058e1a3c46385c109a2256c2c484d509a6304c161891500120f4444444d588921a62269c649066a0f2c1e486dd0c5e3372268c48b07260e441c68091011e02341e683cb059210cc26588890a0620fa267c2c31229000e00184cd1229000e1dd8002859f0a041fc82cf02f210aa1ddc4cd122a259c002823312de0b2452b888908d20eea266c2c312cd131623186ac898710cc348404d8c8a013201ac6510069130632783be802f08cc00b40fd8ca203f2023c5c9008d00ce25b803280df193c03741a18c8a06820a0c64f02810f4635b83d082ff117c0bf41c38c9e070a08ec645023911ce27c8472897f13e426a44bd89f2134225dc4f9099d12e627c86d0836b13e40da44b389f213da258c4f909a5007628f801c895f146400e44ad8a3a0072255c51b003912a628b801c894b148400e41b1836200720d9c1b30039068e0d1801c834b069400e44998966007224bc4b100391256257801c889f113c00e445b88b6007222bc457003911be237801c8923144c00e43eb87d600721f6c3ed0039120e276801c88db144400e446789de0072232c4e90039118e275801c88b3143400e445589760072226c4c3003910fe260801c887b12fc00e41a98352007221cc467003910ce25e801c88431ae400e441f8d92007220ec6c10039106e22c801c8827119400e41af835e0072205c6c30039102635e801c87d31b1c00e43e588c600721b8c01b003200443bb4227846e0a04113436d87960f241b8836d08862bca1eec46d00390f6e2928b32877700244ad434d88a608cc1408b3714b900ee3ef803a85a7170416f42938fc20b4a00bc65705020c0400b8044851f0a4c147809e835b0cd420e862f03590cfe04e838702a1007600e8982866f178c115413d8a660cb200ec3dd003a25cc004834c803b114c1dd813d12fe0b0c48d83e3003a2332032c2e70512172432289f918ea1dec3be84a90fbe27243a58545092e302c19f401d91d20f6c2e4891b0c8a0a2454d890901e62d0458a81f1003a0ff40328429115e2e7c245833684d7195c13589ed012d04f6229813d0777261c002834d8586246a09ec13d04260fe4215834d06a20eec15382a900390eee56b81991b2504f607983bb04160fe43298b05027a13c41548d9908550f8e108802687b7260c1ed891b000a2b3c4c2898714da34b43478db1096a25cc00483dd8592223a1edc2c3130505fe140817e87af114414f43d585e60b621e9c3e500810f4623082848783080454e8a2517fd04ce5758c951021025e00b823f04aa04ca005c00b012d05e60058178833b002c0ce4037801600da1dfc00b07a50df6005837c8777002c58043b580162a3a1d9c00b17d90ec60058812875b002c578432780160c9a196c00b06590e7e005839e8743002c1d0432b80160caa1d4c00b10290e660058398874b002c42a4397801620321c4c00b14d50e1e0058a5285e7002c179409f8016027a1c2c8230bbd0e0e10982470aa90ce61ae852a840711a421541ff88a210da0f7c00b06520cac079800908e21fec32b813d88a60112024c9b317f101162ba843c802b126c3238583066a1724101862b0c5e04f2009c29b1385002e005886f0092011422984ac8017004c005801503fe07bc40240258ab6009209fc55b067100b609f802c8333066401641058ab6041205fc0bf00590dfe1cb802c8547156c15141e983d200b21bec3d500590de62ad837e86eb108401643638ada) (ReplayFast.packedGroup 6 0x8dc021417187f2113c21440eb81d6050426f816481ef09e435a40ed82e213aa05bc42d10461cfc158409d8a8a30e429285f4813718bc1fb809181ee0132043c4db095d010e1fc845105020a7c0fc89e4806723bc1d380f3013a026c47880b7042a1afc46d809107c613a447388bb0086227404388eb0c8a17240768bcd11c224242348b150066198c0ea8a97059d078e353830d03030a4c3be4087874e03cc05b88ef042a1afc04888e70086227446d83e3117613a404e8195013623c414688e10896162402e8181162a236404380bb05be1704641418183aa078c0fb89e315b607bc0738689010d010e1d380b711de085435f88db07c622ec079809111ce13a404e8195013623c417384a312961b3c3bc877b0f0227144e487d70d0a2bac2e085c911c223ac021846916060d6c1be85230301085647780b701360274161838e83f305d42594105928e28d43ac40b791de2dac04e83a711de00141f188f30cae22ec14480b7020a16241448100820b0e9c267809c81db0e9c1f188bb0b120a2404e809b11e2172427684d8816f0e9c1f188bb051223bc00488e7000a195c479809d013623c446e88e101da0c1c4758bcd12120a941a98104813719f404d80b711b600141d380f30122239c50883e3117623bc32b88f3013a06545368d2d0d1e122c25a85c1042a1dc447585b3180a16140fc86ad11b224cc26d805b042e320c3bc844311c22704613837e842b174410a40b7858623ba04ec8ef0586143428888f10c8a23bc46d800511e610241d380f30122239c209865707c622ec60285c91536118c1fc89090876039c0b680b709f222741c4843d013902de0c482e7016d144647788db000a0e9c079809111ce23cc20484c28a1b23bc46d800511e610241d380f30122239c209865711d603b4142820b09fb0fe41c34369840217242c2866b0c0e2e9c4e287ed09161ffc4198368874f0e9c477409b91de23c404d8c8c87c700141f188f287bb0f741bf44fb857e234a230c4210d221a3c24b8b8088bf092435641b188be11844aa411b894e046a0d1c1b10346027a195c3fd0655069e42b838905f60bf40d38dd4857306140a842b7938207f415b41638cd62c8c34e82b90bce058c1e78b7489ef0f3c3e34479933611e456743d587aa266a23ccac904d211e4277c2c901f111e647981bf07c2160c164889900ba112c23c879b0fb60dcc575832f091602c223cc28908f113b614484cf901611e64d989ea87ab104c2198a60867303ac1c9834d0f1a0ce2156c2ad07aa04bc04f40e381c60cf423c869489630474600867f0c52151434a833b09cd12a6179831a88e309a41e3ccff1b2a1a421d4c1d9118506fe0bd83a90592226407c8189117210f40df43a9832a33e20dfc413168206fc21483fd0fb10e5e0f985d9196a2b645a08c1081ff015c07f438d9842088c10f8283051607f41a689a109a1011632082a900890e1e231841b086d013e145804f04450da62f58bbd0c1a136c1ec84a886a706542bf82010712270c4f580a10c620a743bc877d138227143a582b517ee133a18ec4ab07720072187c43f0d190196473806512f10a1e0f982ec8323084c17683c70aad02ee171829b15c1019603285c10d1e25ec05d890100560b0c48c82e303e60b7c14d82c715c2232a087c2ff0d5d01964bc806500a225e4347897b007e25e405d8901051206446a28a9a80a30a1c4bd85dd0baa0da402888ad0d22125c4bc82c9111a062c08785790176240416182c71232232c17082890026320c18e410f850e25ec2ee85d506d201444568691092e122c05d890112f2043c0c58345129a0b0c575838d12310a1e4bc8287007e064608780bb12020a6c0f9892d0586246417181910512281454d87790c2e270422d8a9d056e007c109824703f6089c1874287850e13f218ec23312990a1e6a280bb12020b8c3388681105626cc4bc8a05007d08161cd83a30bbd06d611b8281167102ee27e80bb050d030e24b869081770a9415889790ca60b0c48c82c7119602ec35883890d5a178c34b81f103e6077c23880c312f60d4c27b8a6d04a20ea2061c9750b0a0a2401580c30c1e0b9c40588ad136604a46a08b3c81870a2450285c90b0a327a05dc4fb12320a1c23184fb0a22143405d84ef036a0b244bc40bb89f6081428884ed0a1a0a941c380bb018622ac1cb817b0d2e19f448c848b08fe12ec25883c3077a354c0d38aab12ea351444681d5063a057a288c97b06a611fc348450d840a13ec48c84db09da22ac1c486ab167a22b452782e7031e128c3bd8781042e27243eb84430d0a141c01583e1129a2acc4bc41a183421dea281c1a50366027a102c205050e13f648c84fb858625e2276c919050f00144be420592f2354c24383531a8a25d41528097058e194c46582c312320a1c456820505ce034c158864303aa148c0158a05139e35821a9c97b0d1e34ac2ea8368850f0a9409484ec832307cc002897d12f2195c050819112020a941c48287020a0d4a143c8ab090e1ac20c8c00512fa25e41f188cb050e06440f98013050a0e0c19782a108361c844a6435386a60b7c2ed8368863b17241448047152e1f5c575894d063a25e2149c74b052513e632d84630d6113de4bd8d7b0d1d13be12a82a5067e024c276c11308e10ed61cb8d0707690cfe096833e8567125c21f82b289d7)))) (q (q (q (ReplayFast.packedGroup 6 0x5a445c82e707f2153432185190a4617242c287e283c30cd41e94163858e107c123829b124a102c491866b1b56213c48788bf0cae0ae40ea81f303e2077c28c87f90b9219142c280c70cc60784574867f07fa05a448c8b4d0926058c3ee8bb918020af42734163938227fc0b141e1989e207c41280bf0fc2078215cc41f048e249416688bf189e195c20589230592199416f83fd056214b451f86410ff201f4029843b08b211b415c42df8cca198c32b840b083e091c49189250cd60b2416f85190b9219145748a5b103e0c2426d80bf01ce18f421d42df8cae2494335821305be02fc2e0816f103e1a043428647091628c42b24247883e102c00281bf13362b7446b867105c60a2405d83050ef62724574851903e6091c16f841b00b2170428882c90d0a25c407c848b14610c2620f881f105627044d9830914f62492184c005037e0c22217c52d02260caa1fec2e3188905a62098169087a14b432083fd085e00dc158456581f224620b4c43d082610a2019c169006505960b28032828f051c01945638e0e00ca2b0ccf500650ed61da803288e311c401941bf837e00ca0d3c1a70065094e12980328abb3704019405180a200ca1e3c3c70065024e0498032872f0e5c0194103820600ca135c26b0065025e04b8032851f0a3c019416f82de00ca034c06900650336066803281f703ec019455b8e2600ca02cc0590065156668180328227044c01943ab875600ca1e2c3c5006507a60f480328aa32574019454f8ab200ca12ac255006515366a980328a872b6401945419a7e00ca29fc729006514ee52680328a73216401943ad875a00ca29bcb51006514d641780328a5f2c84019452d968200ca03cc079006501de03b8032847b08f4019424f849e00ca126c24d0065090e12180328a57175401945278ba600ca128c251006501f603e8032847f08fc019425f84be00ca12ec25d0065020e041803281030204019407b80f600ca14ac5dd0065096e12d803284c3098401941e783ce00ca0efc1df006507960f28032841b0a54019407f953a3534073807f041913861548c4b09c20ac2262c65b09890c8e1918b968a43345c26882b489ff13fc019427d988e1a1a116c27d0459141e2918634847708ec019425984b200ca055c3e70c2602ac28345098ce61e8a0b4c68f0d22125c0b4437d9a72142209ac37d0269147e1538d1a866f0a9467b802505b907ee4e089ff114a1a740fd8336899f1adc3628899000a220223dca2b00650ebe205869108160ebc21fccff00650ebe24b843f1b7509962e081f30aad07de0fb8231154d059642b82fd1ba9051e1ac82d101a6353a051c2e70b92191463a82891c0d00860c587230dd21f5c0868149028e141428580a300420ebc23d84ce82831854132860c827727fc4e084df187e050409d81648a3b171409a8b608a37106c1424519931e001448e4517892e10fc51c4515978a00ca289c5d900650d861b08032850f0a1c01941f383e600ca288c5db006513ae17182e70562242445a8033034e33ba1d4c3071a69050e0a180328733002444841f183e200ca1b3c2010b0a0ea407f86450b9230041a682830bda183a148c00900c9054e328836681670a4401940619c0e225c24580b311221914030815305a7075404540b3912e0224245803303e62c540db80b280c3191414485c90b0a2a5c183888709d60184400415385c619c40a986828393112c0ca81c8836f02ec1698476828706dc1cc8143162a02cc1588b41147e0b24320866516120cbc1938d2f06a2144444b888711220b8c3388a028a2314445e6872112ad14463908950804f009c43d41b782860b1c018860a82870e641618b150166050c161838f0592220449183990a222474289847f096e228417285150b82338c0db89128a2b0b7c0db820b1609144e161851302de0b7c0db86530592082c22980451b3213e2289c3fb02de35da288c399160e0b0c49185c90ce2122c322867f104a1e542c28399059222045a08a3f0ff21994697842b15f6244a1ccc2c3091607540f281f103be07cc16482af0cbe199411084b7065610ac19783270e2602cc0bc8923117e24742c285e10b9219c43228a4482f33264215817907320b8c46a829b07820d621ccc005085632640bc8399032a0a6c18487791382144454e803111ad144610d80168733225c43d88910c8a2a2c1ac422187320ff42158c99077a12fc1d18643044206d21cfc2c91101072614481c887330e641cf84be8a1b0e641cf84ba8a03195c20d866883eb07d401944f988a62c5a27bc49b0c8e19fa0dec3350cd6172453e867f0c5e06f441244158b0e112419a89ad0fbe30ac20a409b80ba161c224833518ba0dcc3c989ad0fbe30ac04d441581361052276c49b0c8e209c3ea8b4d0cfe14042e284f709c907e60c5889f03f113ae2e484d8820313b408043d380ba160c224884907a60dca274c833104a193c591867f09b6122c25544cf8dee0f2a258c2fb095f341c019447782a61a1219cc5250afe0804328875d0fd61d244cf80ff07520ce46a641c5893626b43ef89c905de071425843e38402189c1b4429387f20a4a1d3c44f13c90d4e1a9850a86fb1374657435388ee1422167c41507ee0fd42734293889e0efa146c44b1129085e33b80be842b2edc27340eb830603aa0fcc4a315d9037606e83908087) (ReplayFast.packedGroup 6 0x43c09981e503e6004400189251246146445f838f08a6240c6f0848b16e60c1a087cb15058624240088003124a0b241cf8657071e0b1c15888bf1b56190462783071226114c022844b00ba0efc1ad87911541010e3e78aea8023114c2968003000a195c008810f13360b241fc8163008610a425b864318ee0ac42a18de1069208820b1c00515ba235c44c8303054e0aa415287d9121234bc171842b12b2274c197835108960174022877d0a320d6c3ca87828087010c4848b1502060fe4008800505922264001810f0cae07cc0ef81ef0852156c1104043800a0044087899b05c60fe456e88d70592226400189d30ef2270461380430562150c6f040ed92120cdc0b680ed0875043e002801106060e5c28c867d078e11e44ac8469004e2b7446b82890592133c0df86570a5a0cac0f7810f05523654158835903aa00b65658714804f07c45b44011805a0a9c15482c902e6009c35b868f14da34b425a852b0021009e01682a70552195c32082c902e6009c0b184530cd210ac69782c706a2099a0b1c02d0006050c3328c8680e710bc039413383e2077c195402d87f200b2080c103012e0caa016c657005a190a00cc019002205ca030c6b70d1e29b469684b5006314ac0c6402d804e00b4018868f08f614b415140318cae0b2431e80270006150c163852d056207340ea81f1073a0e8c1d0890308a6122c25f81790ab62422016c0030d6e050c31e8072804f000c013867d1206050c01681f307061094142402d804e19f4001890302860b240308031032a0b1c183848b0392040445889510a5a12dc26481331b660d6c0164101804e19f400189030286195c164806100620a240e483a9060e2f3448482a50206058c1d9855b0202229a0e4c0270cfa000c4818143059201840188195060e122c17381c9005319141448028839307244a8417383de20120b1c2a704d5043e23480b18852362419540278162195c48482a5020609ac1958359004e29b469684b50319009e4848103054a09ac1958003004e19940a18428804f000c32b82c9112e24242a682c7004e0c1c1d4895705120402058c2c908a6101400180b10d6e050c62640b18cae0c1c1428173059a0ac4584827301620a1466183070cae0c0c0ee8247049213d4087403393921f7c32285250b9223fc13840038586000c20482c902c6130c1d78291006505ce0f881df065637820b1c0030812058c0328173056610242098cc3058e099c20484131986194c27e83f906ee080a0b9c0030812058c0328413060e0a140b982a5020609ac1958c9882e7000c204816300ca104c66182c90586194c27e846304920894123846307f22b5c3598359145a05cc17f80f104ea09bc29a801884e30a6c33882e50e1e1a1c1f98c9a82c70b0c0b1800912460b1c1618009117e09c448782c900060acc13b809285730d9c15d42b38836000c204865315660aca13bc20104ee1fcc3f589c50eca1d443ff87df06ce0ad213bc4630812194c33a85e30d5909c61618009058e22fc16480030812194c1ee851b1226024c224805d0b921404231841b048e0b1c16188bf0006194c29682b1022607543fc8abd08021f941c3879906b62122123c45f0089058e20d82c9112e0b1c43d82c31102000c204816311220a1405d82b882c7058c16488970c8e0b24163887b058622042e4828902d32a6c04541638592225c32382c710f60b0c4408003081207540f980930836330c2bc85c905122a5c1bf8887157a1f84401860f0bc61312058c0a70d5e09c413b8258814f09d4137825881270e6448e400382c60b1c16482c3012600140df80f911ae22642098169198622e42bc800312b20a2405882850a32029c1ea40b1800a226446b895900ba15e41338ad10571029e32282e700ba0a242e48a9b05a62b6a001c093000a058c16480f90826330c2bc81691172101444c82c711ae195c4a281bf05860d9455983dd0a32149400184c31335024e32b841b0586058c49280a712460b1c45f809315660f741b485188127058c1618925014e248c058824712320b0c1cf82c7117e244c02e84490cd215e44928dab05920acc28c80930c820a94022890906b60efc3c8884881270b0c48983350b9214b4492811305621fe40ea80930802152448484c10fb90ace16482850a86082c0224247858624641618925058e22fc1cf824705be1462123c64707c60dfc48984490379029e34882b30a56029a058c2c302c602c4261892281630b0c0b488a1082636ac16388bf124a058c182851906d2091c183881f01620a4c48440b18586249416388bf02d222840b18413060a146412388250fc20da43348579054a02c419787170bc102c61fc80b106b2125422a80ca860b0b0c16388bf05bf0a1462782b98a9a2422123c66b0826058c2e4864506d22ba433f82e50916242452e82a50206190c135832a82c7102c20f816312120a941238925124619ac15c89190826197c1fc854d0c86146429185c90c8a0b7c33f848b14b90b7e16388bf0b0a20943f087170a8d0ae6205841f048e248c492866b02c6242416388bf054a191c331865f0a9a2c5438b852d0a3207c42e485850ff2024c33f881f104a27143f086070a8e2af4291891305020d8a049c48b094e228419f8092848f091c20284ee848f107c0b18909058e001446b86570816266c152897d0826)) (q (ReplayFast.packedGroup 6 0x1a4c347842117f2018451f8d9d0a5a0ac4001863f00fa03042df408f984e1d744e4829b0ce205940474081858224844848405017634241628a27051203f407c80890d1e108434982410562316c07b82d104be096c6ce8077010212f414b847f04fe09bc35a40fd932e34ec54d40f785620aa429682410d261a3c21080c100fa020425e83a308fe092c13f82750d6903061308baf04da0a5c12580c1073a0e8c6b884bc8177101416080f9011224841628a2703e603dc32389970a26118428a80bb050e064410989550a9a097c1308289002e24245d7826d077a0a5c1aa815d018200346b8806081ef07cc1608921144e0a2407b85c10a2605a44cb40f7880a02ec0f981910a9a0b0407c808904820b1412f8261039e2ebc136829705fe030405e851f04960d0407b8431086a045205dc2c11242289c2a68909058a150c31f8c5b01fa02ec4cb40fd8a76144c0998208811f03f40e983f306b6023a0b7c15700c1059632382e30381055632281550115058e293855c828712dc03041358c7218f433b81fa82670d2c0fa403f835200fa087c0011241040600080f881ff0a3c0f3825881f3001449040ed87f2114468040e18002234a05fc43d00c102b61a984cc814706bc0304093854a14b458a83b104a20b72044c001133101ce17289a480c3000445a405b87f60402029c3f907ad013e17487750795012e31f8556807f095459383c48077157431f8542806f0aa42a1401b8db6060c1c9401980360062015c3f701b6106200bc1f30a26155a001c7fb00030b0c164802b0002005c0f98002802f024c4ba4003802e000407c80030d6e11ea001cb15121200ec00b8001000628fc296854302e618fc01b803f0012022444b849b036d00fe032888d129a198c67687208077005c0278001007d00ae00b8001009600fc002800112fa019429e8d7b0056351432b800305121614164888d032a2f344848b150a5a07540f88663152e07bc01d82e7115a078c42b403b8512016c548803b0ef5012e00b804b009f0024163860a80970b24001804f093614b4324804b0012195c1448585002a17244438a9b12120a9458a81d503e22a5c0b982330962014c43c885702ca05ec18680610d4e0602030c6490512172454b8009002a0a844434053831e028a027c04b0012195c00182c9112e133c5368d2d0d1e170429582890b0a36ec637847f10f21ab40c785e3193e0c32025c00109dd005e000800305920e7c487884f123214b416388bf00a607540f981f101261fe43248585002e248c02587ab0f6a1ec44e089c513fe1bac3a889b91772013c4928dab01d6181c05f80ad0a92302c2e586050269013e00089190c92000c1cf86b70d1e17045d580728097000448c82c903e6024c32481f100060e7c02586530d6e1a3c536852b02ee37cc0398481114207b4030404b818e161448c864903aa111c427890f124a36ac02587dd0fce27044e289ff00de03ac37587510c0e02b4070804f176e02645dd40ad818e111c4878521071a039c02e80ad122502fe0638447121e0cd419e89130a42039c056c45d08020a7a025c585123219240ea8447109e243c5dc80d7017e1f4c41980ad066a0cec07681fd18020a7407f804b014a123434d404b92261614487878b08b60d743b0845d03a61b9c1198281043e012c1db40ff853a07f42c280ff056e1d1a076ca8d09cd02b63248bb90a922a142a585cb015a14a416740d7867a038454240bf8fda181c3a5871f0b0a075448c8447121e0e34025805d122608cc0398665050237b200bc003073e000448c852d00a607c43fc82c903e6024c0ea82c70c92126c45f80470fae1d643d980151226172422e8401017e20943f08c331ac2148c00b40bf909e19242c28447121e17240e2875d093606ec33f80e10c5a188422d405380060e7c0008919058e22fc2968447109e243c1648b1512120a6c158863f0c76190402980930c92161405f8923002a172448981c50eba2a741198281060102fe14d88bf00c201cc1348677189e02fc180879106b60a04408891280e71a44347852b1be622845d18345122501862c284470cce198c348868f0a5605dc6f9847f1142037c0c58ba3122608cc292820106f6054c073825680a7000c1cf8001123214b415882a90ff218ec31f8b1512120b2416388bf00a6248c23d86630a75014e01b891300ba16241f08447109e243c24d86470ce2315c450807d00a601841978c5d06e618941fa87910f261e5439d89c113921f4c4018c35186e2d3433f875909da369c28e40618706155c627820b02de26dc49240378b2e2a9a000c00109f10046320842e80030b1c2968903091600040088003065e1094161839f117e00dc15882a90ff2009c1a88913123a34d422583e100ba0dcc3c987df1392018449186b70d1e14ac6bc40618c8a172466940378022000421282c3109e243c1cf8423065e194c00181d503e600dc6f0891d05520d942c280610286248c18385e10fbe0ce2021c817085e10b2000c10f00021a443328c87021e00040398690800314b402182c3021e004425a81770d1e199406b865f1af211c416482c70002000c19587f905520d6462780ec80870044161810f096a05dc347865f0cca198c001839f099622840c5848b08e20b24163800103e2040c01382b11212244c31f8677189e02fc021410f8586) (ReplayFast.packedGroup 6 0xa6434980fb02b6122408b816d08820d6c1b587910f361e4c3ca876713661f7c4018bf90032049c30c800701fd076e484809d000207944cb82e30ce2065e3228d3b032d0276000898a80331a4c16585c10a5608442a2854918720c7c00c852903b611d439e87b907a20f7c0a0809d0c19079e000830301e60b2c10880c283cb05ec0c4816e83c7262c2c18954805f01dc1e183b9005e09820eec0b70d25074e2288a61036a06ea0e6c0bf14c10726139816e838b002401440ef8c461894032833501dd0706009805f074d06fe098818082bb00044cb40cb82be057404f40198032032a064c451019106ee02981bb03fd06f633b82d50db21a7a097c3f9089e017c009812f0749067626d80e7064105d603c816e8193014c0ff8175019206720ddc175033906de224805d18762ac20d8c1290ab106be0b48013031d053e03780dc8273063c116818c810b04e40424061829e01820a8c15100c106b6226806083571264030419f833e018203cc07900c101f603e8060835306ac03041a789960182041c08300c106862648060825b04b4030414d829a0182093c12700c1049609280608297052c0304129825201820cec6970965066634b85fe81131ad4044418f8d5a02220c6c6b101110606357808882ff1acc044417988ce02220bbc41d011105ae204808882d309e4044416789e602220b2c2fb0111058e17e808882bf0be4044415d85ee02220adc4f10111055e13f808882ab0bd404441498d4a02220a3c6bb011104ee35b808882671afc044413184820222097c45113e504ae32381c4806715ec01941198ce213a203fc65100fd0456327813a82230004165409b8c92026a084c0010ac503f6322841481ef193c14940ef8c923282071c64519a501a6000806881b7192407140d58c8e06b2069c64702d5034632481ea818f19240de40478c8a011a016c49d0059011631d8044818700140af40978556025a05ec21303ed01462e08050817711240b340a78a62058a01fc497007d016e152805a812700046f740038002000a047c5d11bbd022e000895480f7002401480f300f61572040c465011101ee28885270031019e000889480c7000449e404b898e094a024c421011100fe1f48690805b037c0c58148805300044bc401388c60222001c013000625e4296802903e6150c0248207009500a60018979005210e4530802d0866265a016c013000625e4014843914c2115451c843d00c2262c00882c101f202244908a270cfa19141738d3b0b0a018c3f189090a4a0a940cc402993160b044908a270052242401689970c8a018a016c2c1124200a4484829b0026000c4bc80f901120b1451380fb13e21a4c03082891ad6063c4e1821b04f2090416881cf068208a42d2846b06ee2c5a014c013000625e416080f90112248451382a5162a016c0ea8def034e01840c78029132e03ec34982891ad600b40cc40298582248407c8089162a37bc0d38061031e0a944c58a2709d6128c0144013800625e41608921144e0e8c009803f091635ac25b899700c20b9c0c780670052262a033c00312f2289c1608921074600fc6b58997096e018429682e7091600dc3fd803b0b8211da01fca270582248400189790736004c1fd842d085211ac088803f132e14b4024898b04e60d5c0ab81f102aa0182024c03706a21fea01fc9550a2a1a4c69a827306ae170414481570206136403089090092202a009c3fb087212542144003858203e40448003007e03ec00984210185004e033890905822484513803f01f20224144800301f611d429585c1080a02ec684898b10da24f403d863b0c820abc1538c5b0552007c04080611b3a14bc084807d0aa20f1404f848702f6029c009827f0d6902062c2828905c22fe424e818f0ef21dec3bf87670e5e1f7c3d28c011512183c30a83df1376036c27385e90cf20464398407b8a5a01ec01f8113000603ec3fd840301de035203dc03f02260b0449080f90112019c48480bb1316289c2c28289000603ec2e084051a1214b43fd82b1025607540308a9717f209043bd87df09c1019e01f800301f60a94089809280bf196c044403f80be24244cb803f0116017e20280bb1a120b044908063144d000e20280bb1a120b044908a2700be24240018063851203f2001c2c11242017c484829b00060abc6f781d501f2022451386930d1e10841e0824100ce018c0304067848236741688147047a0672031c29b07820a240ae817f12a9017e00182af1bde101416080f90112069c02f824f05ba0b5c098838900f600fc4cb868f0d2612f4210405f8006017c01f899680bf020412e823b058203e404480031bde069c03080c7055e07c40ea8405017634244c58921058a289c436893d01e61a3c3498421091633240c782890b0a018c4aa805f11562cfc069812f0a72027c03383b9018a04440ad838b041e08941208cf680bf0e2418680a10ef61df44d687df0e96038c111821d00be07f43694081858203e404480031bde069c03082af03aa02ec4c58921049a0b7416b83b501a20e2405e8115007e265c347842100c606c201fc0bb1316289c2c282af03aa0b0407c8089124213ac01f85c903422812001cb15000500fe24d848b094e00fc0304003880a02ec684898b058203e40448921058a289c4848081184e1d844e087970ef219d42f1808f132e))) (q (q (ReplayFast.packedGroup 6 0xd0c02784ff04be0834042404f840a025a023c03f007a001c04e85c90c8a011c484807301ee207a023c05b0206113c64c403f8002265c1f484c2807b028c05f4035800e048407c402f800e0014090810e805b0c2c0c4822704f60662012c9ff1519007e140801d93fe27040e18a7b026a067200dc979088612142144019837600f40ff401583420d3c0214007803a065c00c818b00a2128c04e8001027603cc003801512f2006c00f890902aa22ac58a816d03aa011c3eb8aeb00a6255200fc00112f200442e4864505ca2c6c091882512aa1f8400f82b118b61144013401f83aa0abc02a8d608037000404e801d000e01440cb813b003200544bc893d0036242402d815501ca0a94012805f0c85006e322829b006a2c6a00ac18b094616142e4800110da24f432280df088e0054082812b12aa1c743e8880100be041c08689d70942039c26d802d1212055407280890bc604fc307832104320fcc02387b3172d006609d8197000e0004028801d013a006c00f801912f1007e00d8007062a00bc000800700360c640418317062a0044296809d003a014409d801f026219f401f808902ae03140b4824b00f2177c12e403f81060044000803d1472086c32182a918b6061403e8060807b050c2438150803319f42028019060616142e4849b009e1f443ac875d000224f43228671053613dc41287e1057a116c3118d6103aa0c5c18c803d00fa1c4200fc01f01422424017cb15115604a40494019921200bc00c401f82aa0284484401b800221b449e813b032e001c0288303003a0274034890900e2006c4bc80110142007c01f831b01060eb451c81270286059c244403f813a00740288007032e04ec034890900e202840cf81a9007e027a050c29b0ce216142e480fe806b0804328881f1056209441389c10ea21f843d282b8803719c42c285c90c8a126c22384f7009e20943ae87d110021ebc3f08759057a300401a8131030206342f184db0c1e0a0c00d4071800201a4484829b0ce216142e4893d0606057c06583110626028403c80ff026200f44bc801100e2020c0308143147204dc10d8c48807b0a6c33885850b92191424d84f7009e207c412875d0ece1f8415e845b0c46150401e806081ff00043228525153a1d743ef89c90a8a13dc33f832f12f2122c021407181960c4c0ba402d8936111c68a87d1198a19141728b1b18e606e4415833d0e66316401684e50f0a01c2027c6450fbe0c7c02740fd82960b6a062c14902ae05a404f8a39028603f2046c20d075a02cc09282ad018a0182028c00100a2265a017c20d035200ba028c13b000e051c6958691087e1a3c000801d013a023451c8197025e0144684847f0b0a111c5d18955027204c40c680cb014203fc38d871d138226b4615832281ff037c223818b020e039c07f413980be04e209dc00702430afc07040f581ce03d409040ab8262086c0b4822880370bbc055801b0a0904be21f8a4b0d2100d614d8034823b127406f802b0429001e087819701e6001a07fc13107fe056c140844081fb049c24440c38972030a062c07d0ff5023600080cc80f700046b5801106b1015629185250262190a01fc157037d007600e805502ee00fc00080fb0d1d00ce32280df094e112419a827c803b007415f8054803f04c40b48180803b02344cb801f003a03f402a807b12120a6c469809d018a194410080ef05760f94019875c81fb039c09740ef84160702062c05502ee05c422a84950137038c51c408d8586015200fc01d000234244cb819700aa027403d89091a7619c4172897901be129c34388250f5e1f84009805f02ee035400f895480f705dc0aa82a500f6140c18d81790275007602a80a3017e015400e806b8026017c0bb801f88ae02340b9401d8002234c04e8997032e01540bb806500d2242414d801300be21b449e80a312aa00740c6805502ee0194051809d02be032c1d6807902de028422485850b9203cc245849101de03f4062875d00d6007c22d401d803a12ac1ec848b013501a60aa80fe80ab000c0e6810f023a015444a8007800e01a202ac16b00a900661528018839b043c01481af8012065e0018066809f27240278684823b000c08840e3826206ba00cc07b0032027a048c7df135a191431783f70d2a0242027c9c90fbe1914071867f023a0cec3378671009d06560ab81a2820b111c082402f80f205bc030812d025212ec29b802f0329060e0c184df13ed065611f850c82f305e41d641898b6a16cc1854173819606320b2c155031901fe4e289c108a201fc0ff41638392010a09dc17f05ae063409f813080f70a9403d40bf839a02fc02183e5039103fe152807b00320eb404f81a90635020e0d0808302dd00660b1801880f705942574019824a0b62003c007091603cc15382a902e60a9431f8909003200044cb82e30ce201ec004802913a61dec4e486850d061704322855d131501ee1528909003200044cb867105c6001c07982a7055205cc00480290c7e02fc24a818900f6265c0cb898a80330a9448480090052001c0d38433032a122c07982a7055205cc320800117f21e043eb8aeb12aa1144697400781e60a9c1548173001200a415286410852205c68f8443065e0d24139834f03ce00140ed813b0092262c4aa81e30e42234c1f082a51212001415382a902e6007c18186410c76) (ReplayFast.packedGroup 6 0x169426082170c7e0dd40ee4025854a01ec01e401d8002065c4368007003e0044251809d003a13544aa401d803e074c0034011800e04040318011003a069c348804306322c3c0e440118022048200cc143147100460ae801d0032007c04e80a11212004401340198032007200dc35b18520d1c1b74019800e193c000886d003e065c002809d0b92161400c819f0352027c13180250086006c587832f12aa017426a83e106e61eb4247849f0f221e6c14589ff01d62eea012c86d003e001c04e848b028613540dd89548023067c0d4809f00220a94012824507090066000886d003e001c04e801912aa13542458162804f020c296800102060a9402d87fb028606c451c4025833e06a41d682f3013e08ec07e825c803b00a4002c0010066065c04e801f005e2e8c4aa80070c9e062c06f849d088e21b449e80050cee0a6c62789290502007438d803503ae0372002c01f005e065c019849d0316037c003809d17462554013864f088e21b449e8025000a075c01f8aff005500fe3d587b50dd6053a015c09d03ae076406f801f031612742238649000e00ac04c8419023a133419286db0c66179c3aa8929046a16c406e4027813a192400f80070fba27143038237050200fa002c04d004e3774002404d813a16143248bb901be007c24e8447000e18a457f8d610f561ed42e586eb008d00fe22387e70fca1bac3d987d7020e106428280e70169009e04e858501be007c2238007014a00143d587b500de1bac4a384d2800b02742c286491772037c00f849d088e009c003800501b600ac04c8419023a0c941e783950c6607f43b9875712520bac11c8021038d009604e8649003e001c5db80250f5500ce0cb80f3000e1014002810f004e265c436893d005e00cc484803f09162f6c18c8690807f02742c2801f088e001c01f81d903ae013441c8831106e20d43b289ad0fae1e941b881d107ce064c056404d813a00fc0eb81d9000e19dc14d89290c9e007c2848a8d009a27043b38a7b009e03a403a404d813a075c0ec8585003e111c32480070f561ffc17784cd0dae0744269403f800e193c00f84470cee060c14d8929013a161401a89c10ece27fc4528a7b0a122a340fe80e912560db402b81930516142c5d98222806b001c327801f088e19dc0c1829b125202742c286490e8e1eac3e787dd015e0bbc06b83c909a2029426e86f4806700cc18c812e80670a946f8805b0362292a013c001003e001c335867d1a7613dc00f882b103e000c44a8447000e20a43eb802f0936045404e8649104a1ebc17788270f4a1f844e0893d0cfa34ec2c2806f057a074460084d1069a0ad200fc0270052000c000800700660014087803f003e028c152805b035a06ac51c8243062a0b5a00fc9090536014c33e80071a7621b449e88950cd6027432480350b0a01544aa801f0e361eac3ee87ff103e300415e867f169a124c026840d080e103c61c83cf09ce1f1c0748a7b0eba1d7c3828833023e138c0e1404d800e001404e8053057a161433e8d3b0c92300414d866b125221b449e8895006601b406c8411009901b6327839118360dc40cd875f10662f8a02ac007053619ac4948c4f0c9e027422480c7092601543ae8793186a078202ac449066a161402a403f800e00140878033014600fc152805b035a06ac51c8243012e06c42ac808d0126053412c405b82de054403e8129025a025c3fd403f921200d400380530cd619f404e86491a7600fc00f805b103e276a02dc053007e00d404e8585000e19f469d829b0c9e24f444a8005021e00cc0518649003e115c3ee87ff094a046415e83d90ebe072c22d403f8536001c01a80530cd624a4627809d0b0a0844327886d127a22544aa85a5066a112411b80c7092600fc0f08c350eba01564d687df0122058201fc007189e02742c2829b0c9e19ac32487910f261e6410b80910a0d00ce000802f00a600cc02a805b054a225406f886d127a001c32784a70cd619f4002810f013a19242c2867f103e20944ff87af0fc2036c06880d51802255422b803f015222ac2ef82f10786140c038405b8066014c017889500aa037c436893d000e193c253866b000a043c04e864900da19fc2c2881f105620944e289ff0e661ebc3f0860701b6034406a8c0100b608dc4aa8457050200fc455807108b210dc2008108807f027400389c50c0e27fc327811702da033c199829f007e136c1f9847c80e30bcc59183ed010d01b60198053005e225402a80df000e193c253866b0cfa009c002810f013a192433f881f105620944e289ff0e661ebc3f0860701aa255422b805b00da06d426b8c41063901b622b84ab094a120c1f683ad0951016e0038005021e05ec0d28503075a0bc411d88ab04ba045c03681448067242402982e5094e00bc0038677013a1924000819700b61a1c019881f12aa007e4e080070c9e0fc400f405b8002014c02ac67d1a75014e0038005021e00044cb805187d210fc28b8690809f29ec5ec81bc808f061c5d4806f02fa0f6a01fc0070a12139a013c007004e040201ec69300b602da013c2c1007a011c04e803f0c8a00bc00385850b92009c48482e500e6296c40f84db00fd009e000803f000e02742e4804707ca19ac322867d005e0a94013848b092a115433f8a39103e15644e2816d0c0e014a013c05b004e02c421381df047e)) (q (ReplayFast.packedGroup 6 0x1940b280df0892129c484829b0ce20b9465480e7088218f41f984010016005457b400d8002001c0078017057e002410581c100be0824004806d001a006c017400f801e004600b80010106265a007c007001e006400880650c8e048410080170012022c03380010b022774239871b0e3a017c4d68b9707e618cc3178152801f006400880650c8e126c090800f088a0f8400385810422005c004800100da065c034800d04120174484867100510046003800f07c200440908211001200040cb828d04120072008c0010021006600380170012082c099801f08e6011400c401f800e002400b813312aa0f84090821104120a3444a8011003b001c004895507f2005c02f805d041607e4073844102b601b401980551471003e04580098002001c004800f028e1a3c348843f01f611fc09c4017800e143c090400580e2015c01b803b00090026161800f001201aa007c2bf11a6003c02040098002000c00440158b820092004c99700f20afc44a88d3000e00244bc82010ca2001c49e857f0082001c06f844709460b946188af5023620a431787eb004217942af400980020022007cc4f000d0026160800700da00dc00680090a5a0ac43fd802700fa00e41bc8381008900260048c5b0031003601b863f003a044c19640078002001a004c02700fd001e00a800712f20034098800f0092005c028802d1242002444a801f0056013451c402b8092005c0988497010206340c789ab02ae0fbc0d184ac803f001c007800d0092005c01a846f009628e40318030801f003c4908015035e25e2007c003000e003400a803f005600f40098043001e135c1e183bd003d010e0bb8042801f001c0068013001d007e036801e808706cc28180cb02ae05fa01ec007001a05dc098803f07460204625818f031a37bc0ab815502be032c07883ff088201d4125832900ee0eb412c402b800e00340bb8131003600ac0d6809a8057001c0068013000e0034098801b0146003a00dc0a302ee02040d5818d095a032c05c816e801f003400381770262063c0c684ad02d2032c1f58a38801b001c07c800d0006013c469801512f2265c01f8895007a2554007806d00b2006c00f84a7065e014a00dc0f9000e028c01e8955009e234c0078589002a25e444a844900ba00ac48489970cd600fc03680590086007c12f832f045e073c02381ad14720ac403085bb0c76045c00d822a808f028c02d400f807a2554015804f11a6225400a8979132e03e449e847500de003c2e0804680df03e400380a30356016e00c816f00fa316a007c06d001d014e2c480df0892017420b87ab0f6a1ec403786eb0e7606dc0c38d86808f112406f84a70cd6191c327867f01a6345440f83310e3a20c42848046807b00f4027c2bf01f1013602480e2809701240988497010212ac0ca818e806305a405581cf00f500b634782a50d22125c0184017852a0c3a006c3e900b5001e0038017005a020c006402d80c6001a00bc007009603e2003c01512f2001c0d78920800f265c15f801711a600544bc893d10da00fc0cb8447005a255402e858907c200ac484804d1056209441388290dd61e543d287d7184220441b9832f00a60504003404d8ce20f842c4805d088e01b4323849b002a00fc27b8b4d0b8217140298043065e09841b98c5d075a1e443ca862507ea05644e087d3079a30dc3ac83c8805300a4012832f0b82314a016c06d009a1c4200bc2bf11a6265c00a8979127a00fc0018197002e2554239802d008300ac484402d87c2162402e84470cd6191c24d802d09ee014c197837318ba1e441f984c0805b126c40f8825105227043d787d714f6229405d87590775005e0168040801b005401f807100da005c039804f00860ef41aa825f0a5a00ac00680c0807b00b401e404b80e21a3c00a806d00860c5c025402d807e00d4016400f802a00fc00f83a3073602541aa826104be003c059824a807b08dc01f803505020d8c01e401580020052018c2950061005600a8085132d020e0a3805a80af01c402b8083002d0216036803f00e2015c00f8083806e14b419340158cfa000400a407f83e200a2002c13d000901ee0478004807700ec0024037806e001203cc0ed000901d65108004802f005c002407386c20012038c513000901b60f9800480c707a4002405b88f6001202cc2070009015e2ae800480ab153c002405384ca0012027c5150009013605e800480971584002404383220012020c287000900fe1098004807b0bb4002403584620012005c00b000900ce02c80048047008c002402f87560012015c54d000900a62aa8004804f0d2c00240258aa6001200fc557000900762998004802b065c00a89968033150c002401580220054002851f006e150c3fd803b1a3e12541034015800a03b44aa800501e60a3428f8213006e15343fd890907c20d44172826510410046002851f006e150c3fd80a71a3e005400c400786be01043c681930f8a0df2002c063000a00a40038101000213ec00e8011132e313c4848103054a033402583151156009c16b4011800e04040008011003e128c04e8b7309f50076000801d004a265a013c53f0762090c51c4025800e007c0808001032e13ec008818b07f208dc064895508960174012871b0f221f3c557810b10220d6c07a402587f208dc01289090002001c08084fb0422) (ReplayFast.packedGroup 2 0x3001204440008007032e003c0e2800b001a03ba000c009000208440cb800f038a0014061400f8012043a006c3e50045002e0808009800600440008007001a005c00781770ca20024105889512aa0afc0708209040201740e0801300be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h31 h43 h56 h60 h64 h74 h90 h92 h94 h107 h120 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z926 27),(R u121 (R u107 Z2106 107) 121),(R u56 Z2860 56)⟩,⟨⟨Z292,Z3945,Z292,Z292⟩,Z1187,(R u101 Z2307 101),(R Z3180 u64 64)⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,(R Z1604 u91 91),(R Z2456 u64 64),Z3388⟩,⟨⟨Z764,Z4148,Z764,Z764⟩,Z1864,Z2657,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z995 u28 28),Z2144,(R u57 Z2919 57)⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u57 Z1253 57),Z2344,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4076 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2487,Z3436⟩,⟨Z788,(R u101 Z1899 101),(R Z2696 u120 120),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,(R u107 Z2222 107),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z368 71),Z3985,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u90 Z1432 90) 92),Z2369,Z3300⟩,⟨⟨Z668,Z4099,Z668,Z668⟩,Z1735,Z2559,Z3500⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z2753,Z3750⟩⟩,⟨⟨⟨Z164,Z3925,Z164,Z164⟩,(R Z1128 u94 94),(R u107 Z2259 107),Z3095⟩,⟨⟨Z455,(R Z4005 u22 22),Z455,Z455⟩,Z1503,Z2398,Z3325⟩,⟨⟨(R u7 Z720 7),Z4119,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u107 Z1799 107),Z2618,Z3577⟩,⟨Z897,(R u56 Z2028 56),(R Z2802 u120 120),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3831,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z940,Z2124,(R u56 Z2869 56)⟩,⟨⟨(R u7 Z303 7),Z3949,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u56 Z1200 56),(R Z2325 u125 125),(R Z3184 u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z4062 u60 60),(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2460 u64 64),Z3397⟩,⟨⟨Z770,Z4153,Z770,Z770⟩,Z1869,(R u56 Z2666 56),Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1013 92),(R (R Z2166 u74 74) u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z341 7),Z3969,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2349,Z3247⟩,⟨⟨Z631,Z4080,Z631,Z631⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2497 57),Z3445⟩,⟨Z797,(R u37 Z1906 37),(R u37 Z2703 37),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3902 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2238,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z389 1),Z3989,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u90 Z1436 90) 92),Z2373,Z3309⟩,⟨⟨Z678,Z4103,Z678,Z678⟩,Z1753,Z2564,Z3509⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),(R u56 Z2764 56),Z3755⟩⟩,⟨⟨⟨Z188,Z3929,Z188,Z188⟩,(R u7 Z1145 7),Z2263,(R Z3099 u122 122)⟩,⟨⟨(R u27 Z496 27),(R Z4010 u22 22),(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R Z1521 u22 22) u26 26),Z2411,Z3337⟩,⟨⟨(R u71 Z736 71),(R Z4127 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1831,Z2632,Z3591⟩,⟨Z903,Z2033,(R u56 Z2810 56),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,Z2135,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z316 7),Z3954,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,Z2333,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u92 Z591 92),Z4066,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 Z1637 92),Z2471,Z3413⟩,⟨⟨Z775,(R Z4159 u60 60),Z775,Z775⟩,(R u37 Z1879 37),Z2681,Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u107 Z2201 107),(R u57 Z2927 57)⟩,⟨⟨Z360,Z3974,Z360,Z360⟩,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2358,(R Z3260 u125 125)⟩,⟨⟨Z644,Z4089,Z644,Z644⟩,Z1723,(R u121 Z2519 121),Z3456⟩,⟨Z802,(R u37 Z1910 37),Z2722,Z3712⟩⟩,⟨⟨⟨Z155,Z3910,Z155,Z155⟩,Z1109,(R u107 Z2251 107),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z424 65),Z3994,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1469 u31 31),Z2377,(R Z3316 u120 120)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4108,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,Z1758,(R Z2588 u122 122),Z3515⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1988 71) 101),Z2784,Z3759⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3935,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u71 Z1165 71),Z2269,(R u57 Z3112 57)⟩,⟨⟨(R Z540 u91 91),(R Z4015 u22 22),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1581,(R u107 Z2420 107),Z3353⟩,⟨⟨(R u71 Z746 71),Z4131,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1843,Z2643,Z3601⟩,⟨(R u90 Z907 90),(R Z2061 u120 120),Z2817,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z2140,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z322 71),Z3959,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1235,Z2340,Z3225⟩,⟨⟨Z602,Z4070,Z602,Z602⟩,(R u92 Z1651 92),Z2483,Z3430⟩,⟨⟨Z780,(R Z4166 u60 60),Z780,Z780⟩,(R u101 Z1890 101),Z2688,Z3658⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3886,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1047 u5 5) u22 22),(R u107 Z2218 107),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z364 71),Z3979,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R u27 Z1364 27) u28 28) u31 31),Z2365,Z3293⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,Z1728,(R u121 Z2532 121),Z3477⟩,⟨Z810,(R u101 Z1933 101),(R u101 Z2738 101),Z3733⟩⟩,⟨⟨⟨Z159,Z3919,Z159,Z159⟩,(R Z1123 u94 94),(R u107 Z2255 107),(R u121 Z3036 121)⟩,⟨⟨Z444,(R Z4001 u22 22),Z444,Z444⟩,(R (R Z1496 u94 94) u125 125),Z2381,Z3321⟩,⟨⟨Z705,Z4113,Z705,Z705⟩,Z1763,(R Z2593 u122 122),Z3525⟩,⟨Z880,Z2011,Z2797,Z3763⟩⟩,⟨⟨⟨Z287,Z3939,Z287,Z287⟩,(R u71 Z1172 71),(R u37 Z2285 37),(R u57 Z3123 57)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,Z1589,Z2435,Z3382⟩,⟨⟨Z754,(R Z4137 u60 60),Z754,Z754⟩,Z1850,Z2647,Z3614⟩,⟨Z913,(R u121 (R u107 Z2093 107) 121),Z2847,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z928 27),(R u121 Z2109 121),(R u56 Z2862 56)⟩,⟨⟨Z293,Z3946,Z293,Z293⟩,(R u56 Z1189 56),(R u101 Z2311 101),(R Z3181 u64 64)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,Z1606,Z2457,Z3390⟩,⟨⟨Z765,(R Z4150 u60 60),Z765,Z765⟩,Z1865,(R u56 Z2659 56),Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z996 u28 28),Z2148,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z335 7),Z3966,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1254 57),Z2345,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4077,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2488,Z3437⟩,⟨Z791,(R u101 Z1901 101),(R Z2698 u120 120),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,Z2223,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),Z3986,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2370,Z3302⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,Z1749,Z2560,Z3503⟩,⟨(R u1 Z827 1),(R u101 Z1939 101),(R u56 Z2754 56),Z3752⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,Z1129,Z2260,(R u92 Z3096 92)⟩,⟨⟨Z458,(R Z4006 u22 22),Z458,Z458⟩,Z1504,(R Z2404 u43 43),Z3327⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1814,Z2619,Z3578⟩,⟨(R u90 Z899 90),Z2029,Z2806,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,Z947,Z2126,(R u56 Z2875 56)⟩,⟨⟨(R u7 Z304 7),Z3950,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1201 56),Z2329,Z3198⟩,⟨⟨(R Z571 u28 28),Z4063,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1630 u31 31) u64 64),(R Z2461 u64 64),Z3401⟩,⟨⟨Z771,(R Z4155 u60 60),Z771,Z771⟩,Z1870,Z2675,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1014 92),(R (R Z2167 u74 74) u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z342 7),Z3970,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1279 121),Z2351,Z3256⟩,⟨⟨Z632,Z4083,Z632,Z632⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57),Z3446⟩,⟨Z798,(R u37 Z1907 37),(R u37 Z2710 37),Z3707⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R Z1075 u69 69),Z2241,Z2999⟩,⟨⟨(R u1 Z392 1),Z3990,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R Z1445 u91 91) 92),Z2374,(R Z3312 u120 120)⟩,⟨⟨Z680,Z4104,Z680,Z680⟩,Z1754,Z2565,Z3510⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),(R u56 Z2765 56),Z3756⟩⟩,⟨⟨⟨Z191,Z3930,Z191,Z191⟩,(R u7 Z1148 7),Z2264,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z499 27),(R Z4011 u22 22),(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R Z1522 u22 22) u26 26),(R u107 Z2414 107),Z3339⟩,⟨⟨(R u71 Z739 71),Z4128,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1839,Z2636,Z3594⟩,⟨(R u90 Z904 90),Z2052,(R u56 Z2811 56),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z973,Z2136,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3955,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,Z2335,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u92 Z592 92),Z4067,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u92 Z1638 92),Z2472,Z3417⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,(R u37 Z1880 37),Z2682,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R u107 Z2211 107),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z361 71),Z3975,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u27 Z1355 27),Z2359,(R Z3261 u125 125)⟩,⟨⟨(R Z647 u69 69),Z4090,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1724,(R u121 Z2523 121),Z3458⟩,⟨Z804,(R u37 Z1911 37),(R u101 Z2729 101),Z3713⟩⟩,⟨⟨⟨Z156,Z3913,Z156,Z156⟩,Z1112,(R u107 Z2252 107),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z431 65),(R Z3996 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1470 u31 31),Z2378,Z3317⟩,⟨⟨(R Z702 u94 94),Z4109,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1759,(R Z2589 u122 122),Z3519⟩,⟨Z859,(R u101 (R u71 Z1997 71) 101),Z2786,Z3760⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3936,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u71 Z1167 71),Z2275,(R u57 Z3116 57)⟩,⟨⟨Z546,(R Z4016 u22 22),Z546,Z546⟩,Z1582,Z2424,Z3372⟩,⟨⟨(R u71 Z748 71),Z4133,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1844,Z2644,Z3602⟩,⟨(R u90 Z908 90),Z2064,Z2824,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z991 u28 28),Z2141,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z330 71),Z3960,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2341,(R Z3232 u64 64)⟩,⟨⟨Z605,Z4072,Z605,Z605⟩,(R Z1656 u94 94),Z2484,Z3432⟩,⟨⟨Z782,Z4167,Z782,Z782⟩,(R u101 Z1891 101),Z2689,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u107 Z2219 107),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z365 71),(R Z3980 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u27 Z1365 27) u28 28),Z2366,Z3294⟩,⟨⟨Z655,Z4094,Z655,Z655⟩,Z1729,Z2537,Z3485⟩,⟨Z811,(R u101 Z1934 101),(R u101 Z2742 101),Z3739⟩⟩,⟨⟨⟨Z160,Z3920,Z160,Z160⟩,(R Z1124 u94 94),(R u107 Z2256 107),(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z447,(R Z4002 u22 22),Z447,Z447⟩,(R (R Z1497 u94 94) u125 125),Z2382,Z3322⟩,⟨⟨(R u7 Z710 7),Z4114,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1765,Z2594,Z3572⟩,⟨(R (R Z885 u22 22) u26 26),Z2022,Z2798,Z3764⟩⟩,⟨⟨⟨Z289,Z3940,Z289,Z289⟩,(R u71 Z1174 71),(R u37 Z2291 37),(R u57 Z3124 57)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,Z1594,Z2436,Z3384⟩,⟨⟨Z758,Z4138,Z758,Z758⟩,Z1852,(R u56 Z2648 56),Z3615⟩,⟨Z917,(R u121 Z2096 121),Z2850,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z932 27),Z2117,(R u56 Z2863 56)⟩,⟨⟨(R Z295 u69 69),Z3947,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u56 Z1191 56),(R u101 Z2313 101),(R Z3182 u64 64)⟩,⟨⟨(R Z567 u28 28),Z4059,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1627 u28 28) u31 31),(R Z2458 u64 64),Z3393⟩,⟨⟨Z768,Z4151,Z768,Z768⟩,Z1866,(R u56 Z2660 56),Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1001 92),Z2154,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z338 7),Z3967,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2346,Z3245⟩,⟨⟨Z628,Z4078,Z628,Z628⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3439⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R Z2699 u120 120),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,Z2234,(R u57 Z2951 57)⟩,⟨⟨Z386,Z3987,Z386,Z386⟩,(R u92 (R u90 Z1434 90) 92),Z2371,Z3303⟩,⟨⟨Z674,Z4101,Z674,Z674⟩,Z1750,Z2562,Z3505⟩,⟨(R u1 Z830 1),(R u101 Z1940 101),(R u56 Z2755 56),Z3753⟩⟩,⟨⟨⟨Z183,Z3927,Z183,Z183⟩,(R u7 Z1139 7),Z2261,(R u92 Z3097 92)⟩,⟨⟨(R Z461 u26 26),(R Z4007 u22 22),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1510,(R Z2408 u43 43),Z3328⟩,⟨⟨(R Z728 u31 31),Z4122,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1818,Z2623,Z3579⟩,⟨(R u90 Z901 90),(R u56 Z2030 56),(R u56 Z2807 56),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,Z2128,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z306 7),Z3951,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u56 Z1202 56),Z2330,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z572 u28 28),Z4064,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2464,Z3403⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,(R u37 Z1873 37),Z2676,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1019,(R (R Z2168 u74 74) u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z343 7),Z3971,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1280 121),Z2353,(R Z3258 u125 125)⟩,⟨⟨Z635,Z4085,Z635,Z635⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2506 57),Z3449⟩,⟨Z799,(R u37 Z1908 37),(R u37 Z2712 37),Z3708⟩⟩,⟨⟨⟨Z152,Z3908,Z152,Z152⟩,Z1103,(R (R Z2248 u43 43) u60 60),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z398 1),Z3992,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,Z2375,(R Z3314 u120 120)⟩,⟨⟨Z687,Z4105,Z687,Z687⟩,Z1755,Z2566,Z3512⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1973 7) 37),(R u56 Z2767 56),Z3757⟩⟩,⟨⟨⟨Z247,(R Z3933 u60 60),Z247,Z247⟩,(R u71 Z1158 71),Z2266,(R u57 Z3110 57)⟩,⟨⟨(R Z515 u43 43),(R Z4012 u22 22),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1525 u22 22) u26 26),(R u107 Z2415 107),Z3341⟩,⟨⟨(R u71 Z742 71),Z4129,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1841,Z2641,Z3596⟩,⟨(R u90 Z905 90),Z2055,(R u56 Z2813 56),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z974,Z2138,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z3957 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,Z2336,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z594 u74 74),Z4068,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u92 Z1639 92),Z2481,Z3424⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R u37 (R Z1888 u5 5) 37),Z2683,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1044 u5 5) u22 22),(R u107 Z2214 107),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z362 71),(R Z3977 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2361,(R Z3263 u125 125)⟩,⟨⟨(R Z650 u69 69),Z4091,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1726,(R u121 Z2525 121),Z3467⟩,⟨Z807,(R u37 Z1913 37),(R u101 Z2732 101),Z3715⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,Z1115,(R u107 Z2253 107),(R u121 Z3027 121)⟩,⟨⟨(R Z436 u74 74),Z3997,(R Z436 u74 74),(R Z436 u74 74)⟩,(R Z1473 u31 31),Z2379,Z3318⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4111 u60 60),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,Z1760,(R Z2591 u122 122),Z3521⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),Z2788,Z3761⟩⟩,⟨⟨⟨Z284,Z3937,Z284,Z284⟩,(R u71 Z1169 71),Z2276,(R u57 Z3117 57)⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,Z1583,(R u107 Z2427 107),Z3375⟩,⟨⟨(R u71 Z749 71),Z4134,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1845,Z2645,Z3604⟩,⟨Z909,(R u57 Z2070 57),Z2832,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z992 u28 28),Z2142,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z331 71),(R Z3961 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2342,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z609,Z4073,Z609,Z609⟩,Z1659,Z2485,Z3433⟩,⟨Z785,(R u101 Z1892 101),Z2693,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1053,(R u107 Z2220 107),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2367,Z3296⟩,⟨⟨Z659,(R Z4097 u60 60),Z659,Z659⟩,Z1732,Z2541,Z3488⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),(R u101 Z2745 101),Z3743⟩⟩,⟨⟨⟨Z161,Z3921,Z161,Z161⟩,(R Z1126 u94 94),(R u107 Z2257 107),(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z451,(R Z4003 u22 22),Z451,Z451⟩,(R (R Z1498 u94 94) u125 125),Z2385,Z3323⟩,⟨⟨(R u7 Z714 7),Z4115,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1787 u43 43),Z2615,Z3574⟩,⟨(R u90 Z892 90),(R u56 Z2023 56),Z2799,Z3775⟩⟩,⟨⟨⟨Z290,(R Z3941 u22 22),Z290,Z290⟩,(R u71 Z1175 71),Z2299,Z3158⟩,⟨⟨Z553,Z4054,Z553,Z553⟩,Z1595,Z2437,Z3385⟩,⟨⟨Z759,Z4139,Z759,Z759⟩,Z1853,Z2651,Z3616⟩,⟨(R u27 Z919 27),(R u121 Z2100 121),(R Z2855 u120 120),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z935 27),Z2118,(R u56 Z2866 56)⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,(R u101 Z2317 101),Z3183⟩,⟨⟨(R Z569 u28 28),Z4060,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2459 u64 64),Z3395⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,Z1868,Z2663,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 Z1010 92),(R Z2164 u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z340 7),Z3968,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2348,Z3246⟩,⟨⟨Z629,Z4079,Z629,Z629⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2493 57),Z3443⟩,⟨Z795,Z1905,Z2700,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3901 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,Z2236,(R u57 Z2952 57)⟩,⟨⟨Z387,Z3988,Z387,Z387⟩,(R u92 (R u90 Z1435 90) 92),Z2372,Z3306⟩,⟨⟨Z675,Z4102,Z675,Z675⟩,Z1752,Z2563,Z3508⟩,⟨Z833,(R u101 Z1941 101),Z2758,Z3754⟩⟩,⟨⟨⟨Z185,Z3928,Z185,Z185⟩,(R u7 Z1141 7),Z2262,(R u92 Z3098 92)⟩,⟨⟨Z493,(R Z4008 u22 22),Z493,Z493⟩,Z1516,(R u107 Z2409 107),Z3335⟩,⟨⟨(R u71 Z733 71),(R Z4126 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1825,Z2626,Z3589⟩,⟨Z902,(R u56 Z2031 56),(R u56 Z2808 56),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z964 u91 91),Z2130,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u7 Z315 7),Z3953,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1209,Z2332,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u92 Z582 92),Z4065,(R u92 Z582 92),(R u92 Z582 92)⟩,(R (R Z1632 u28 28) u64 64),Z2469,Z3408⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,(R u37 Z1875 37),Z2677,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R (R Z2169 u74 74) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 (R u90 Z1316 90) 92),Z2356,(R Z3259 u125 125)⟩,⟨⟨Z637,Z4086,Z637,Z637⟩,Z1712,(R u121 Z2516 121),Z3452⟩,⟨Z800,(R u37 Z1909 37),(R u37 Z2716 37),Z3710⟩⟩,⟨⟨⟨Z153,Z3909,Z153,Z153⟩,Z1108,(R u107 Z2250 107),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z410,Z3993,Z410,Z410⟩,(R Z1468 u31 31),Z2376,(R Z3315 u120 120)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4107,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1756,Z2567,Z3514⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z2770,Z3758⟩⟩,⟨⟨⟨Z262,(R Z3934 u60 60),Z262,Z262⟩,(R u71 Z1163 71),Z2267,(R u57 Z3111 57)⟩,⟨⟨(R u107 Z523 107),(R (R Z4014 u22 22) u60 60),(R u107 Z523 107),(R u107 Z523 107)⟩,(R (R Z1526 u22 22) u26 26),Z2418,Z3351⟩,⟨⟨(R u71 Z745 71),Z4130,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1842,Z2642,Z3599⟩,⟨Z906,(R Z2060 u120 120),(R u56 Z2815 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,Z2139,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z321 71),Z3958,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1233 u120 120),Z2339,Z3211⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,(R u92 Z1650 92),Z2482,Z3427⟩,⟨⟨Z778,(R Z4165 u60 60),Z778,Z778⟩,(R u101 Z1889 101),Z2687,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1046 u5 5) u22 22),(R u107 Z2217 107),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z363 71),Z3978,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),Z2362,Z3291⟩,⟨⟨(R Z651 u69 69),Z4092,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1727,(R u121 Z2529 121),Z3469⟩,⟨Z809,(R u101 Z1932 101),(R u101 Z2736 101),Z3727⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,Z1121,(R u107 Z2254 107),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨Z441,Z3998,Z441,Z441⟩,(R (R Z1495 u94 94) u125 125),Z2380,Z3319⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4112,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,Z1761,(R Z2592 u122 122),Z3524⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),Z2796,Z3762⟩⟩,⟨⟨⟨Z285,Z3938,Z285,Z285⟩,(R u71 Z1171 71),(R u37 Z2278 37),(R u57 Z3118 57)⟩,⟨⟨Z548,Z4051,Z548,Z548⟩,Z1588,Z2432,Z3380⟩,⟨⟨(R u71 Z751 71),Z4135,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1847,Z2646,Z3613⟩,⟨(R u90 Z910 90),(R u57 Z2074 57),Z2843,Z3808⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R Z994 u28 28),Z2143,(R u57 Z2918 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2343,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z611,Z4074,Z611,Z611⟩,(R u37 (R u1 Z1666 1) 37),Z2486,Z3434⟩,⟨Z787,(R u101 Z1898 101),(R Z2695 u120 120),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u107 Z2221 107),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z367 71),Z3984,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2368,Z3297⟩,⟨⟨Z664,(R Z4098 u60 60),Z664,Z664⟩,Z1734,Z2551,Z3495⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),(R Z2748 u125 125),Z3746⟩⟩,⟨⟨⟨Z163,Z3922,Z163,Z163⟩,(R Z1127 u94 94),(R u107 Z2258 107),(R u92 Z3085 92)⟩,⟨⟨Z453,(R Z4004 u22 22),Z453,Z453⟩,(R Z1499 u125 125),Z2392,Z3324⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1791 u43 43),Z2616,Z3575⟩,⟨(R u90 Z895 90),(R u56 Z2025 56),(R Z2800 u120 120),Z3776⟩⟩,⟨⟨⟨Z291,Z3944,Z291,Z291⟩,Z1182,(R u101 Z2304 101),(R Z3179 u64 64)⟩,⟨⟨Z555,Z4055,Z555,Z555⟩,(R Z1600 u91 91),Z2440,Z3386⟩,⟨⟨Z761,Z4147,Z761,Z761⟩,Z1854,(R u56 Z2654 56),Z3617⟩,⟨(R u27 Z922 27),(R u121 (R u107 Z2102 107) 121),(R Z2856 u120 120),Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
