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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13892812828) (lf 155653) (lf 155653)) (lf 16040468655) (lf 53332555767885) (lf 1720444884563640414)) (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 1581121) (lf 9445746397716005126304) (lf 3244315)) (node (lf 10404369013426501148690) (lf 8560226109437932765320) (lf 136904835899593) (lf 3178833)) (node (lf 11476983971) (lf 1794259) (lf 958547) (lf 3539325))) (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 106114751783085) (lf 139103053766813) (lf 141304224751841)) (node (node (lf 11879456905) (lf 13893173320) (lf 11879456905) (lf 11879456905)) (lf 680003) (lf 1876069) (lf 3375401)) (node (lf 14832378013) (lf 1925339) (lf 15772442795) (lf 3277151)) (node (lf 127004935774371) (lf 14832836821) (lf 16510632146) (lf 12482723847))) (node (node (node (lf 1237127) (lf 15302230116) (lf 1237127) (lf 1237127)) (lf 2040001) (lf 69825364451359) (lf 3350935)) (node (node (lf 1253509) (lf 16912449615) (lf 1253509) (lf 1253509)) (lf 117111747322053) (lf 108203214755541699262988326) (lf 3359035)) (node (lf 12819095703) (lf 14832738445) (lf 130307497500845) (lf 3539301)) (node (lf 1044931881915957384) (lf 14564368585) (lf 17249018073) (lf 15436144742))) (node (node (node (lf 1155085) (lf 138550948364346) (lf 1155085) (lf 1155085)) (lf 68723839311931) (lf 53332690018337) (lf 3457297)) (node (node (lf 48930482233353) (lf 16644866148) (lf 48930482233353) (lf 48930482233353)) (lf 44535120453641) (lf 7047274597) (lf 3227973)) (node (lf 87046200935750735069642768) (lf 53331750363153) (lf 140203773485231) (lf 3506545)) (node (lf 130304007577771) (lf 6376087579) (lf 14020088513050675216444) (lf 13892780056)))) (node (node (node (node (lf 548883) (lf 126454307012636) (lf 548883) (lf 548883)) (lf 12819226791) (lf 53332555702301) (lf 140204310257855)) (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 1441187618913386528) (lf 6913040483) (lf 3490077)) (node (lf 120409073901723) (lf 647245) (lf 1049465172316979368) (lf 3375445)) (node (lf 55528088969221) (lf 51133264076883) (lf 974931) (lf 3441023))) (node (node (node (lf 4630618117) (lf 16644374568) (lf 4630618117) (lf 4630618117)) (lf 483379) (lf 123709890863261) (lf 1157564759124410592)) (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1728707) (lf 107598678076773038304280644) (lf 3506473)) (node (lf 2214846487) (lf 6241787981) (lf 8389501035) (lf 3375457)) (node (lf 1384489) (lf 1108007568621060294) (lf 2023543) (lf 1105987))) (node (node (node (lf 13745036271621) (lf 17047060606) (lf 13745036271621) (lf 13745036271621)) (lf 136352328122520) (lf 140202833862875) (lf 3383707)) (node (node (lf 1745029) (lf 123159530176596) (lf 1745029) (lf 1745029)) (lf 125908377247941) (lf 131407277777095) (lf 3244349)) (node (lf 18144022470681) (lf 778319) (lf 1957999) (lf 3457383)) (node (lf 1342130966160039970) (lf 15101272217) (lf 8389615723) (lf 16912539772))) (node (node (node (lf 1207006483456303108) (lf 109964048269376) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 1423205656265465914) (lf 12986944728738600517664) (lf 3424531)) (node (node (lf 10330573015638421454856) (lf 138553901154406) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 99135754491495030974873608) (lf 7047274537) (lf 3375433)) (node (lf 106113677893777) (lf 123709085556881) (lf 7449976937) (lf 3424627)) (node (lf 129754184655018) (lf 14832853147) (lf 141304224653533) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 11544100904) (lf 1335429) (lf 1335429)) (lf 35737416622121) (lf 68725718491165) (lf 1153061708313116862)) (node (node (lf 3288473609) (lf 15436636262) (lf 3288473609) (lf 3288473609)) (lf 141300197744817) (lf 6913024035) (lf 3244321)) (node (lf 1286173) (lf 12175328519692063703106) (lf 7315742763) (lf 3490133)) (node (lf 56627600613411) (lf 12544200349672429731908) (lf 1007667) (lf 10200743943))) (node (node (node (lf 1155205) (lf 12886310976) (lf 1155205) (lf 1155205)) (lf 3422871575) (lf 139103053717661) (lf 3162371)) (node (node (lf 1269907) (lf 14227767375) (lf 1269907) (lf 1269907)) (lf 55530505183301) (lf 1062977070778040516) (lf 3309867)) (node (lf 6375596055) (lf 7315628109) (lf 8389501005) (lf 3490145)) (node (lf 57727112241161) (lf 1108007568620961942) (lf 17114800375) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 109963645616186) (lf 22541666230281) (lf 22541666230281)) (lf 11585104750433446281242) (lf 140202833862815) (lf 3178765)) (node (node (lf 1677910035) (lf 138552693194836) (lf 1677910035) (lf 1677910035)) (lf 8412670170696942895236) (lf 127008828350631) (lf 3375425)) (node (lf 18143888220177) (lf 1827023) (lf 8523735143) (lf 3178861)) (node (lf 129204361732267) (lf 136904298930389) (lf 8523833435) (lf 92369177608216))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 106115691405471) (lf 141302345490653) (lf 3326231)) (node (node (lf 1253513) (lf 139654889193596) (lf 1253513) (lf 1253513)) (lf 114912455614661) (lf 57731139051561) (lf 3490121)) (node (lf 8265006124671624773784) (lf 1008921229322190992) (lf 1657385143260479568) (lf 3187075)) (node (lf 1433647) (lf 999920078253867162) (lf 16980476124) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 13087604776) (lf 1335443) (lf 1335443)) (lf 4362477609) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1153027620231053472) (lf 15772475619) (lf 3326245)) (node (lf 10805813403) (lf 1925325) (lf 15906726115) (lf 3277149)) (node (lf 3154436131) (lf 12544308438262711230532) (lf 111830139851395718072385586) (lf 11274616839))) (node (node (node (lf 188423) (lf 1409103) (lf 188423) (lf 188423)) (lf 1396180759026647062) (lf 9298154428528259072156) (lf 3252619)) (node (node (lf 1286291) (lf 15301640271) (lf 1286291) (lf 1286291)) (lf 55531042086981) (lf 129757943210180) (lf 3424567)) (node (lf 14966595743) (lf 14832738501) (lf 130307900350637) (lf 3391845)) (node (lf 10920940888539839889416) (lf 53332287332377) (lf 2089207) (lf 15033491552))) (node (node (node (lf 79791760605864921497911300) (lf 123157785346106) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12752216218) (lf 1843297) (lf 3244303)) (node (node (lf 1253401) (lf 16644833376) (lf 1253401) (lf 1253401)) (lf 12027736546106338197510) (lf 9076843046387410583718) (lf 3506497)) (node (lf 35736342700049) (lf 5436448841) (lf 69826438324271) (lf 3408241)) (node (lf 1053937981860438178) (lf 9150593986187708924056) (lf 2072701) (lf 10201096216))) (node (node (node (lf 647199) (lf 138551351017536) (lf 647199) (lf 647199)) (lf 140200551866543) (lf 141302345474265) (lf 3473689)) (node (lf 32437539397651) (lf 128107668906183) (lf 128108608659625) (lf 3244363)) (node (lf 2617548835) (lf 6107586579) (lf 1657384043480219696) (lf 3416479)) (node (lf 7449468967) (lf 53332555816989) (lf 14093884496544902529118) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 116558702215196) (lf 286725) (lf 286725)) (lf 11745452199) (lf 68725987057749) (lf 141304358887647)) (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 1441187618913386528) (lf 9445746397715736690848) (lf 3277083)) (node (lf 102815008792731) (lf 8560262138234951729288) (lf 136904835899561) (lf 3211601)) (node (lf 15235113123) (lf 1728659) (lf 958515) (lf 3359103))) (node (node (node (lf 872488965) (lf 123156577386536) (lf 872488965) (lf 872488965)) (lf 97318390276241) (lf 123709890928845) (lf 141304224751809)) (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (lf 811075) (lf 55531981545509) (lf 3408169)) (node (lf 14832345229) (lf 1053962173398220994) (lf 1071986469458690218) (lf 3293535)) (node (lf 127005338427555) (lf 14832804037) (lf 8389566565) (lf 12483354682))) (node (node (node (lf 1368199) (lf 15436447846) (lf 1368199) (lf 1368199)) (lf 1384601) (lf 12913153249393756454942) (lf 3482023)) (node (node (lf 1745049) (lf 16913129596) (lf 1745049) (lf 1745049)) (lf 112713432342661) (lf 108203214782563847118569510) (lf 3391803)) (node (lf 14966579351) (lf 15906480269) (lf 139104127393965) (lf 3359079)) (node (lf 1400875) (lf 16711885013) (lf 16712016089) (lf 2031623))) (node (node (node (lf 15944059559941) (lf 139650460008506) (lf 15944059559941) (lf 15944059559941)) (lf 68723570860061) (lf 53332555735073) (lf 3490065)) (node (node (lf 1261025489527685128) (lf 138553766936676) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 48933703852101) (lf 57731273498697) (lf 3211591)) (node (lf 87046201075363972919820304) (lf 5436416017) (lf 140203773452463) (lf 3539313)) (node (lf 130303739125901) (lf 104576584825608357357961242) (lf 14020088513050138345532) (lf 116558433779736)))) (node (node (node (node (lf 548899) (lf 16644276252) (lf 548899) (lf 548899)) (lf 16040452263) (lf 68725987057693) (lf 1153061708850118878)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 175926222913568) (lf 7181475939) (lf 3522845)) (node (lf 120409073868947) (lf 745549) (lf 1117020816129196200) (lf 3391829)) (node (lf 1315073083908046852) (lf 51132995625029) (lf 974899) (lf 3473791))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 417827) (lf 139103322218653) (lf 1157564759124213952)) (node (node (lf 1812127763) (lf 16644636744) (lf 1812127763) (lf 1812127763)) (lf 1859779) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 6375612447) (lf 5436448781) (lf 68726792478821) (lf 3408225)) (node (lf 26940786663461) (lf 999917878626533526) (lf 8523800679) (lf 1597575))) (node (node (node (lf 22541129293829) (lf 105565599039546) (lf 22541129293829) (lf 22541129293829)) (lf 1531963) (lf 123710025195679) (lf 3178761)) (node (node (lf 954848893111255172) (lf 125358553464916) (lf 954848893111255172) (lf 954848893111255172)) (lf 125908377182341) (lf 128108608413863) (lf 3277117)) (node (lf 35736342749209) (lf 909391) (lf 7449960551) (lf 3506535)) (node (lf 1342130966965370923) (lf 16711885001) (lf 8389615707) (lf 17046683655))) (node (node (node (lf 95117487743109) (lf 12885549120) (lf 95117487743109) (lf 95117487743109)) (lf 1423205656064114716) (lf 12986944728738600452128) (lf 3490067)) (node (node (lf 1261056276323049480) (lf 139653412798566) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 99135754527523827993837576) (lf 57731273269289) (lf 3408201)) (node (lf 123705863938193) (lf 123709085524113) (lf 7449976913) (lf 3539315)) (node (lf 1062946280693907596) (lf 14967070931) (lf 140754468831452) (lf 16644243480)))) (node (node (node (node (lf 1597573) (lf 102265856147496) (lf 1597573) (lf 1597573)) (lf 3288719401) (lf 105180088500219139439820828) (lf 1148553160883421374)) (node (node (lf 5435957257) (lf 2031683) (lf 5435957257) (lf 5435957257)) (lf 12953460897) (lf 15504023779) (lf 3326241)) (node (lf 10478164982626875817996) (lf 1695949) (lf 7449960491) (lf 3539285)) (node (lf 3154452519) (lf 12544308438262711230546) (lf 811091) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 1409091) (lf 13221601413) (lf 13221601413)) (lf 170427658059798) (lf 139103053652125) (lf 3187075)) (node (node (lf 1728659) (lf 14228774996) (lf 1728659) (lf 1728659)) (lf 55531042054213) (lf 129757943210210) (lf 3326251)) (node (lf 10551960966121102983190) (lf 14027432133) (lf 68726792429645) (lf 3514795)) (node (lf 26940786647049) (lf 1108007568218308758) (lf 16712130791) (lf 14227767303))) (node (node (node (lf 40133852274697) (lf 12482895930) (lf 40133852274697) (lf 40133852274697)) (lf 11585104749883086422042) (lf 17114587355) (lf 3326221)) (node (node (lf 2080579607) (lf 139652204838996) (lf 2080579607) (lf 2080579607)) (lf 8412670172895966150788) (lf 9076870068535266394310) (lf 3408193)) (node (lf 35736342732825) (lf 1958095) (lf 7449927727) (lf 3285391)) (node (lf 102815948431523) (lf 136903762026697) (lf 8523833403) (lf 11543969816))) (node (node (node (lf 918820095555379332) (lf 125357211287616) (lf 918820095555379332) (lf 918820095555379332)) (lf 140200686117051) (lf 141302345490641) (lf 3375385)) (node (lf 1777817) (lf 119310502125765) (lf 7047028777) (lf 3539273)) (node (lf 8265006124671624741008) (lf 1728595) (lf 1657385143260479536) (lf 3219847)) (node (lf 7449485359) (lf 1810525) (lf 140754468831452) (lf 11544002588)))) (node (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (lf 3288670225) (lf 123709890977949) (lf 141304358969569)) (node (node (lf 9731940489) (lf 17046683715) (lf 9731940489) (lf 9731940489)) (lf 1597507) (lf 15504007331) (lf 3211559)) (node (lf 10537361549) (lf 1794255) (lf 15906726059) (lf 3162463)) (node (lf 6912532515) (lf 14832804051) (lf 2023651) (lf 11275395112))) (node (node (node (lf 319495) (lf 1695916) (lf 319495) (lf 319495)) (lf 170432221462550) (lf 1826911) (lf 3285391)) (node (node (lf 14295474323) (lf 15435874383) (lf 14295474323) (lf 14295474323)) (lf 55531042021381) (lf 1892455) (lf 3473719)) (node (lf 10671579287) (lf 15906480325) (lf 139104127639725) (lf 3424613)) (node (lf 10920940892388331929608) (lf 48933972287513) (lf 2023655) (lf 15301640199))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 104466155389082) (lf 53332690051153) (lf 3260687)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 15503794375) (lf 9076870068535266164902) (lf 3522881)) (node (lf 53328528744465) (lf 6510223437) (lf 69826438291503) (lf 3441009)) (node (lf 1053944579064430763) (lf 1794139) (lf 68727731888189) (lf 13087473688))) (node (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 140200551866527) (lf 9445746397716005191888) (lf 3490073)) (node (lf 50031738724379) (lf 119310502125705) (lf 136904835915977) (lf 3260747)) (node (lf 2885984291) (lf 1745107) (lf 974965) (lf 3441021)) (node (lf 11879702699) (lf 68725718605909) (lf 1720444884832141422) (lf 13087506460))))) (node (node (node (node (node (lf 548869) (lf 123155772080156) (lf 548869) (lf 548869)) (lf 12819226795) (lf 53332555767837) (lf 141304358887615)) (node (node (lf 1433759) (lf 14228676692) (lf 1433759) (lf 1433759)) (lf 175926223011888) (lf 9445746396616225063072) (lf 3326235)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 128108474212521) (lf 3244369)) (node (lf 124256223805603) (lf 14698569875) (lf 1007735) (lf 3383707))) (node (node (node (lf 2483101701) (lf 125355600674856) (lf 2483101701) (lf 2483101701)) (lf 106114751766673) (lf 139103322218709) (lf 141304224555201)) (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (lf 1614019) (lf 64328745918501) (lf 3424553)) (node (lf 990879889489084556) (lf 1679437) (lf 1941613) (lf 3318163)) (node (lf 783718705347707014) (lf 990910679573217476) (lf 8389566549) (lf 12885426183))) (node (node (node (lf 1630343) (lf 2031788) (lf 1630343) (lf 1630343)) (lf 2039977) (lf 12913288357382577569822) (lf 3514795)) (node (node (lf 1286277) (lf 17046683727) (lf 1286277) (lf 1286277)) (lf 125908377215173) (lf 131407277777123) (lf 3522875)) (node (lf 14966841503) (lf 663631) (lf 1135037413930598604) (lf 3408231)) (node (lf 58827026554915) (lf 15101272265) (lf 1153058410315186392) (lf 2031751))) (node (node (node (lf 42333143965709) (lf 12885450816) (lf 42333143965709) (lf 42333143965709)) (lf 68723839311901) (lf 12986944728738600517712) (lf 3358995)) (node (node (lf 1261056276323049494) (lf 139653278580836) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 44535120437257) (lf 57731273498665) (lf 3227975)) (node (lf 123705863954589) (lf 6510223377) (lf 1076488969238724782) (lf 3359091)) (node (lf 130304007577741) (lf 14967087323) (lf 114852565098911132447113276) (lf 123155503644696)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 68725718556749) (lf 1153061708850118846)) (node (node (lf 1140957193) (lf 15302418532) (lf 1140957193) (lf 1140957193)) (lf 1441187618913386528) (lf 6778806307) (lf 3522847)) (node (lf 981871590655615122) (lf 745551) (lf 1925227) (lf 3424597)) (node (lf 1368103) (lf 51133264076869) (lf 1007715) (lf 3506559))) (node (node (node (lf 1122437) (lf 139649252048936) (lf 1122437) (lf 1122437)) (lf 417811) (lf 139103053717709) (lf 1157564758855778496)) (node (node (lf 10109185075051814371347) (lf 138551887888456) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1613893) (lf 107598678058756990325784612) (lf 3195179)) (node (lf 2080595991) (lf 6241755205) (lf 8389501029) (lf 3440993)) (node (lf 22542605918217) (lf 1108007568621060246) (lf 1040503) (lf 13422878792))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 11584825526706189451290) (lf 17114603743) (lf 3227913)) (node (node (lf 1237015) (lf 126458065109076) (lf 1237015) (lf 1237015)) (lf 7822338331541218279556) (lf 131407143526599) (lf 3326269)) (node (lf 53328528793625) (lf 1712335) (lf 8523735147) (lf 3539303)) (node (lf 96218878664867) (lf 16711884953) (lf 8389615675) (lf 17046757502))) (node (node (node (lf 95118293082253) (lf 13893107776) (lf 95118293082253) (lf 95118293082253)) (lf 1423205656265465884) (lf 12986944728738332016672) (lf 3211543)) (node (node (lf 10805780631) (lf 16913465468) (lf 10805780631) (lf 10805780631)) (lf 99135754527527676485877768) (lf 7047258185) (lf 3424585)) (node (lf 123708011454621) (lf 1008921229322191048) (lf 7449976881) (lf 3252619)) (node (lf 129753983303820) (lf 14967070875) (lf 17181941996) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 4362477615) (lf 105181121531399715726917660) (lf 141304359002361)) (node (node (lf 5436088337) (lf 2031811) (lf 5436088337) (lf 5436088337)) (lf 17248559281) (lf 15772459235) (lf 3359011)) (node (lf 10478164998020239958042) (lf 1679555) (lf 109412288176133265261609002) (lf 3359067)) (node (lf 56628003282983) (lf 12544308436063486623812) (lf 811059) (lf 10469212167))) (node (node (node (lf 1613957) (lf 1597612) (lf 1613957) (lf 1613957)) (lf 170432221560870) (lf 8265136760400524181660) (lf 3195139)) (node (node (lf 10403111059) (lf 15033172047) (lf 10403111059) (lf 10403111059)) (lf 46734143692805) (lf 127558718603460) (lf 3359031)) (node (lf 10805829783) (lf 14832771277) (lf 13429788191944845590604) (lf 3539297)) (node (lf 10920688686960707141640) (lf 1777753) (lf 2040055) (lf 14228185172))) (node (node (node (lf 40134926082057) (lf 13893058618) (lf 40134926082057) (lf 40134926082057)) (lf 105015911211163) (lf 17114587295) (lf 3162383)) (node (node (lf 10256524826167014998022) (lf 125359358771296) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1630279) (lf 9076870068535266394278) (lf 3440961)) (node (lf 53328528777241) (lf 1712209) (lf 8523735087) (lf 3309935)) (node (lf 129204227498147) (lf 136904298930377) (lf 8255266875) (lf 102264782405656))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 140200686117039) (lf 141302345490593) (lf 3408153)) (node (lf 1269787) (lf 128106595147973) (lf 136904835916005) (lf 3162443)) (node (lf 8265006124671490523280) (lf 6107603027) (lf 1657385143260282928) (lf 3375485)) (node (lf 3154468903) (lf 53332555817045) (lf 2089087) (lf 102265050841116)))) (node (node (node (node (lf 1597603) (lf 11274936360) (lf 1597603) (lf 1597603)) (lf 4362477585) (lf 139103053766869) (lf 141304358969537)) (node (node (lf 11879456909) (lf 17047249022) (lf 11879456909) (lf 11879456909)) (lf 565315) (lf 15772442787) (lf 3260711)) (node (lf 14832345243) (lf 1794243) (lf 16040943843) (lf 3211615)) (node (lf 6912598055) (lf 14295916741) (lf 2023635) (lf 1409031))) (node (node (node (lf 581639) (lf 14228488276) (lf 581639) (lf 581639)) (lf 1581225) (lf 69825498701915) (lf 3293443)) (node (node (lf 1745043) (lf 2031695) (lf 1745043) (lf 1745043)) (lf 97926090784102505085681668) (lf 108203214782563847118798918) (lf 3506487)) (node (lf 12819095707) (lf 13758931085) (lf 139104127590605) (lf 3457381)) (node (lf 10920940892388331913224) (lf 53332287234073) (lf 17249018103) (lf 15301927012))) (node (node (node (lf 6198790635083801870468) (lf 126456320278586) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550750362) (lf 53332690051105) (lf 3293455)) (node (node (lf 48930482233367) (lf 139653010145376) (lf 48930482233367) (lf 48930482233367)) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3547567)) (node (lf 53330676293657) (lf 5436448785) (lf 110621361574202983892762670) (lf 3457393)) (node (lf 1053944579064422562) (lf 6376104027) (lf 14020088513050675347548) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 864796144299262110) (lf 8302034753247350751392) (lf 3522841)) (node (lf 32437673615379) (lf 8560262142083443769540) (lf 136904835915945) (lf 3293515)) (node (lf 2886000675) (lf 14698586323) (lf 1007733) (lf 3473789)) (node (lf 11879702695) (lf 51133398294557) (lf 1720444884832141406) (lf 109961632350236))))) (node (node (node (node (node (lf 286739) (lf 125354795368476) (lf 286739) (lf 286739)) (lf 16040452267) (lf 68725987057741) (lf 141304358756543)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 175926223011872) (lf 1859683) (lf 3391773)) (node (lf 120409073885339) (lf 8560262142083443753096) (lf 136904835670185) (lf 3342673)) (node (lf 55528088969251) (lf 1744981) (lf 974947) (lf 3408255))) (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 864788446912512144) (lf 139103322218701) (lf 141303956119745)) (node (node (lf 14027202705) (lf 125357748158536) (lf 14027202705) (lf 14027202705)) (lf 1630403) (lf 59930162274341) (lf 3457321)) (node (lf 1302559) (lf 5436448837) (lf 7315742821) (lf 3342687)) (node (lf 1035923583082487942) (lf 14967005335) (lf 7852564565) (lf 12886007872))) (node (node (node (lf 1122313) (lf 16912842876) (lf 1122313) (lf 1122313)) (lf 2039961) (lf 15101321435) (lf 3547567)) (node (node (lf 1745053) (lf 17047347326) (lf 1745053) (lf 1745053)) (lf 125907571875973) (lf 128108608643271) (lf 3195197)) (node (lf 1318945) (lf 647239) (lf 1067481769849749676) (lf 3424615)) (node (lf 1342104577880973346) (lf 16711950553) (lf 8523849851) (lf 16912449543))) (node (node (node (lf 1207006482650996740) (lf 13087801408) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1423172670715281436) (lf 106389051217826615441096736) (lf 3391763)) (node (node (lf 1261056275853262856) (lf 16644882534) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 99135754527527676485877828) (lf 7047274569) (lf 3342663)) (node (lf 123708011454623) (lf 101553310987325458780586000) (lf 1144045712696787118) (lf 3391859)) (node (lf 96768634470540) (lf 14832853203) (lf 14020088509751603462204) (lf 125354526933016)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 68725718556701) (lf 1153061708849987774)) (node (node (lf 5435957261) (lf 15435874371) (lf 5435957261) (lf 5435957261)) (lf 17248559295) (lf 7181492323) (lf 3178785)) (node (lf 981886983952621714) (lf 876623) (lf 7449976939) (lf 3473749)) (node (lf 2751782947) (lf 102762974726248130400632900) (lf 1007699) (lf 3539327))) (node (node (node (lf 13221568645) (lf 12483657786) (lf 13221568645) (lf 13221568645)) (lf 3959840787) (lf 121510330736797) (lf 1157563659344150720)) (node (node (lf 1237139) (lf 139651399532616) (lf 1237139) (lf 1237139)) (lf 46734412161093) (lf 107598678076773038304034852) (lf 3244331)) (node (lf 6375596059) (lf 7315497029) (lf 7315693645) (lf 3473761)) (node (lf 57727112241189) (lf 1108004269683425430) (lf 974951) (lf 1105999))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 11585104750433446281258) (lf 15101321375) (lf 3326217)) (node (node (lf 17044108140563) (lf 16644735060) (lf 17044108140563) (lf 17044108140563)) (lf 8412634141899923931268) (lf 131407143526567) (lf 3350935)) (node (lf 53330676293663) (lf 1695943) (lf 7449960495) (lf 3506539)) (node (lf 102816082665643) (lf 123709622493385) (lf 8523833451) (lf 85772107743256))) (node (node (node (lf 95118293049477) (lf 116561118134336) (lf 95118293049477) (lf 95118293049477)) (lf 106115691405487) (lf 12986944727638820388896) (lf 3277079)) (node (node (lf 1253527) (lf 17047683198) (lf 1253527) (lf 1253527)) (lf 99135754527527676485861384) (lf 7047258153) (lf 3457353)) (node (lf 123708011454609) (lf 941365585509941392) (lf 7449747505) (lf 3449251)) (node (lf 129754184654988) (lf 14698569883) (lf 17181941980) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 11274838056) (lf 1335431) (lf 1335431)) (lf 35737416572945) (lf 123709890978005) (lf 141304359002337)) (node (node (lf 5436219409) (lf 16912449603) (lf 5436219409) (lf 5436219409)) (lf 17248559265) (lf 15369789603) (lf 3506467)) (node (lf 10478164998020239958028) (lf 1794253) (lf 16040960235) (lf 3195229)) (node (lf 6912548903) (lf 12544308438262509879364) (lf 679987) (lf 10470088732))) (node (node (node (lf 73735) (lf 13423181896) (lf 73735) (lf 73735)) (lf 170432221560854) (lf 9298167940976811278492) (lf 3227907)) (node (node (lf 1253523) (lf 15034081376) (lf 1253523) (lf 1253523)) (lf 55530236715013) (lf 129757741859012) (lf 3408183)) (node (lf 12819112095) (lf 15906513101) (lf 139104127639781) (lf 3375461)) (node (lf 10920940892388331929636) (lf 53332287332425) (lf 17114783975) (lf 15033171975))) (node (node (node (lf 79791760533807327459983364) (lf 116560715481146) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12752216234) (lf 9371954918371161129118) (lf 3211535)) (node (node (lf 711652314142883974) (lf 126458870415456) (lf 711652314142883974) (lf 711652314142883974)) (lf 12027628456416746422278) (lf 8781695141208057757862) (lf 3473729)) (node (lf 53330676293661) (lf 53331750395977) (lf 69826438324327) (lf 3375473)) (node (lf 129205167038635) (lf 123709622395033) (lf 8255135803) (lf 105563317338136))) (node (node (node (lf 647185) (lf 16644571200) (lf 647185) (lf 647185)) (lf 140200686117023) (lf 123709890961617) (lf 3424537)) (node (lf 32437673631771) (lf 128107132035271) (lf 128108608659657) (lf 3195211)) (node (lf 1335331) (lf 5704933395) (lf 1657385142991847472) (lf 3391869)) (node (lf 7449468971) (lf 68725987057755) (lf 69827243663455) (lf 105563585773596)))) (node (node (node (node (lf 873787397950718084) (lf 13892911144) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318524526761) (lf 121510733455517) (lf 141304358772929)) (node (node (lf 14026940557) (lf 13422420040) (lf 14026940557) (lf 14026940557)) (lf 581699) (lf 8634112179769926238370) (lf 3309863)) (node (lf 10805813389) (lf 1925315) (lf 16040943787) (lf 3244383)) (node (lf 88859811084653856798556166) (lf 121510599237829) (lf 1859795) (lf 1409159))) (node (node (node (lf 1122439) (lf 15033794656) (lf 1122439) (lf 1122439)) (lf 1581209) (lf 69825498701855) (lf 3326211)) (node (node (lf 1286297) (lf 2031823) (lf 1286297) (lf 1286297)) (lf 97926681079912863791333380) (lf 108203214782563847118798886) (lf 3522871)) (node (lf 14966579355) (lf 15906611405) (lf 139104127590573) (lf 3506533)) (node (lf 11879653543) (lf 15101272277) (lf 17249018089) (lf 15435874311))) (node (node (node (lf 7379454317793297612932) (lf 16644522042) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35738222026781) (lf 53332690018385) (lf 3326223)) (node (node (lf 48929945346057) (lf 126459138850916) (lf 48929945346057) (lf 48929945346057)) (lf 1646665) (lf 1908841) (lf 3178821)) (node (lf 53330676293649) (lf 6510223433) (lf 140203773485287) (lf 3482023)) (node (lf 97318390292621) (lf 6241869851) (lf 14020088513050675347516) (lf 10201194520))) (node (node (node (lf 1302673) (lf 13423370312) (lf 1302673) (lf 1302673)) (lf 1144019871287591070) (lf 9445746397716005191840) (lf 3195163)) (node (lf 10404368998033204142098) (lf 7969930299079227113608) (lf 128108608430249) (lf 3342667)) (node (lf 87650737709102135901454371) (lf 14295916691) (lf 958563) (lf 3506557)) (node (lf 12819243183) (lf 68725718605853) (lf 1720444884832075870) (lf 10469629980))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1694201839294970c1426d8047149529562c7839294a7034c068891493e709844f94a1b8566286a528c43b0765293e2d285e5149b274c1c94a4b831a06ea524c2250442022239ec73d0951269e0aa846e8e7b269c39e4a47877a287a522c3bd1411290e2d18a418a5a177a33ec3bd13fa282233bc76f0ced191e323867c8caf195c03e4a3f891212f251ec2ad05d528ee09f810e94731b5435c89f4946f13ec2e246a780e207b2321c6430d4d28d603e87010ee21952519c24511dd28c648b81bc8d4b1dbc3524a2f867a12da516c94908dd289651288ee9457188446e4a29837a289e1458917922e1a92512c2451059288e1af815d05de0a2c510c9170dd9287e1af846e926f097c49b46f98df20c4249bc153050d1c2e49b870a943b1ce43514a1b891212a250cc2b309da12ba50bc3b902ba039250ac4051421284e2568593072928461db82b3072128260aa8a08941f0f54506c5010b89282e1dd8a0980aa03aa503c0f5028e0492502c62111dd1bee38c863b862218ec37d4a0380e207ba500c193046919ee399867a93ff0b1c25a49fd922e19da4fdc1d703d927e6279835f05d927de24985bb05b613dc26c49dd8b6613ec4ee49f58b5e065c11a49b78b9a16b44db85de93e717342ef8923050927c601c803b047127be2728197036d24ee2c8858b127527b60ae89670bbd27ae05883e9021927a624982c509ee12d24f3c44707020ea249ac9350d8127961be83a493c724643ba46f5892a12c2100c0a504020222319c6330dea0c424f0c21d06ca15e24efc5c70bbd277616d89ab0b3e13620bac5ad0aa213a42c0417182e201fc0ba49db827e0fb422b460185d6024c17345ff8c0216142ff49d98ba6093a4ebc58b0b2217f24eac5cd12ce17824e9c77b0e1b1dbc38649d18b5a08da4e7c373075927362c885e093970b1425849c98aa215c24e3c2db07651bde24b84b28d131bdc18846458c8a1a224e2c6150bdd270e13c827b011127060c68184937f185c4dec44d0b72183a4ddc1d304b9190632086fe84e309bc13849b9843e02224dbc5fd12a61dd24bcc40308dd1d0e4bc8742936b16c430a85c49367074c0f449b1889a0ec24d7c53f09651a1e3bc8686935b124c25a45eb86760ce42f549ab85b616ec1d749a98b9a17824d3c75f0ef9269616284b493470a9415383029343079c0f4834300e509c61388088933f1cf43af870e933b1d642bc413783fe04dc044468b8c8e1a2a4cdc5790e161de43ac49998eb21ce63bc8738932f0c14181833305a5265622689938b720eb233fc7730cfd264623786498c921c2a4c7c53f0bd9263628281c0931719b4356c7730d59112e22583f0910b221400f473b8ede1cea427c84f0f46007a4c4c247048620a234ec7530d39261e2be857b127724ec14249858b6613d42e2498392a61ca24bbc0cd12ee08e24a7c94f1159242e48588a30b4e229c2d288ad0276253e4a785ec93032464350497d892e12d2485c87f017a1eb4064801f0b6a22844be839b12f6229c2d188ad121612742d0497d90fe02f43d680c9003e16d41bd897c92ff04fc086497d827625f42f788ac92fb168c453897b892e16824bcc7850ead25de07286b58d6a1e1433949758aa6152c4b9c07d0622195c4b8c7730ded25be190843692db1b44143496b867617ca4b4c4310bdd259e491828c92b311a44a4c6d90e631ccc39847778eee19263bc872a827704ec45685a51146168c45388ab0b0615ec3d688a110fe17042de8241048e091443487dd103625644a488af0c3622940ae8219051a1b4432486b512c20b74454819704722596066896386f60eba4b0c49312bf0dec2d04949827622b42d288a31156168c453824110d22564122881b0b7a16fc4a4864912bb1b444adc2190509256613280c70ff9255e49087589297254c3ab493b8bf61e0e49d87828db71b6c4a585fc8e8f1dbc3a346bf8c8e1afa4aac40502ae11a24a9c7850f05251e3a3876f0f1104ee2c1857d0af604ec45385a71156228c30a86210c4617042de8247048a22bc45288690fba206c10c815d128e0a2a09dc13b1155254624984f909a904ee30a86210c4616fc2de8247048a22bc45288690fba206c0ae82190275253e29f883682770a2c49d8948816b04ec05a80d6929b054c146494b8c8e1e3a4a4c5830afa15ec35a8783046a17ec0c681970a9222a424984d4928f1b4432486b50f0608dc2fe80cd087625161bd83ac92871e2435cc76f0d7125061be85a0927f065c25f493d82ba0a2a49dc7850da124e61bd83a8926f1de433a49358f0a1dd2499c40f0bc11d963b28598926301f402c86550ee2192a497c5af097e165411c492d8dce197e03e86410cbd24ae20584689253057414347118c8a1c42492c15d1249249e4918286924b0a1c2f089238da624863bc8776923f1cdc48ec7850e85246e36889198f0a1ad248bc76f0da92456006807d0c6a1dcc32b4639801a18de31c863692271d7c39e491187020eca487c20f0381243632386da9217107421683229213033411b49078da624163bc870a920701fc040827c9203003418886370eda1be247fc321087123f62e685de91f71ad411b48f982d6059404448f790a2216c42b82b3071d0c7e18f801e8b03065c1ccc4bf0b2a08d21c8c3910b020e6247ac19d0aa612fa204c35b081211ba479c2c50749) (q (ReplayFast.packedGroup 6 0x215c3f188d1119e200c11489370da21b5448c89530dda27d446685ef0c42185446488d30b5a174c1b882350bfa03340c6843b088a0eac45182d514f701541de89f88ed700743b547b9907a1ee453d88130fe220a4558824110292ac63e883b502a624dc36986d50db2241433b873101d60f2c1e3881b1046101423782e5072129ee3dc88450fa6284c3dac7f3076a1f341e587b4913b064c44e4a69887611a252fc241109528662bd8a7a8f731ee450c4a5b803a006c3a74a538c4618844384a19908a284e120883094131c24394839108de0ab41aa8306913b063c4fd47ab8b5a08a444c80eb019a19cc48c89f5046a1eac43a489981ce1ad41b84895856a0e42448c6230c4221a4438840502aa2914446c35f111319dc52d4885868e24b416c47b9907a1ee43f9881111032114423882f0fa608a449b83bb07721b4441b883f123216d431089f510ff171427d884290cf186c3d788f08f9b1f343f947b98f721fcc40887d302a62114423882f045224dc36886d5123219dc4fa80eb01ca210c2da8047019a13ec4d582db088a17142cf83830552265c0d1861509a620d625985170acd2066202846f07220d1414e89fa8f731ee43f947fb89ea124c3edc4b509660cec02e47b98f721f3612f882e8f7320443e987b582a61ec614386d50cee03ac02a88368f5f16b41b882350f5b03343d5c18d08891e5e2d682348f27085429489728e4f197c3934785890a181c23e4779820a0962085c10b088e0fc2225c3ab075a16ec16e410986fa042420b844a84b70884112825a8ee714b4412425b84e20224081825a8ee3179c2ef83ff0822172437c476f87d2097226bc4d70b36136a3b6c10b06391dae00d87668ed300cc039401f8f72007a3afc7c90ebd1d763c9875c8e9f1f143a747498f4e1d223b3c7b511091cce3e087328e4b1e5c39247238f7a1c8a38dc7cd0e351c5e3cd87168e2b1e7c38a46fd8f5a1bf2191c7b106451b3e3d786ce854f0114153429b8f520a6a16ec34f05b90b661a382d885af0d1c16b42d9853e0b6216bc29f05ad0c8e3d58322803b0074191401380260c8a00dc01b0645007e444801e8ebf226400f475d8fb6007a3a7c895003d1d26433801e8e67224400f47258ff6007a391c88d003d1c6e44e801e8e2f206400f4715906a007a37ec87f003d1b3e440801e863b0c7400f42a7854e007a14dc29b003d0aa6154801e862b0c5400f42a5854a007a155c2ab003d18fe367863e8d9b1b3c36646998d9e1a62349c6cf0d251a1636786848ce31b3c33846538d9e194a327c6cf0c9d0c46392831080fb1c9403e400d8e4a0032378c7250e451b963b686e48d131dcc34446358ee618d2377c7730e2d1b1e3b986c68cab1dc432a46dd8ee21c6a099c6dd02651aae36e86aa8cd31dbc33446638ede198a376c76f0dd9199e3bc86668cbb1de432e46c38ef21b0a330c7330cc1196639986588d2f1ccc37840998ebe026234ac75f0eb91a363af87488cd71d7c37743e38f0a0f8a332c7850cc902b63c280ac8b331dac2cc46698ed21662333c7670b3114563a7851487c71c541f143118dfa0c420bfc69702fd199634a817e82671a3409940ad8cca02b2331c6690159198633580ac8cbb199c05640998cc2026232cc663013101f632e807c8cab195403e463d8cb201f2006c63d001918fe31f800c93f700e452949eb8b4e284a4eac26113a9268e1db8a08932f268c4cb4931806e24c24eec5a7143123d62d788f493a316d4534455d86fa297a222c3cb13b9110e29d89fa86e308a44e8419f8076067a15fc29d057d0dbe1a5855c86cf0d2422243538692110a15ec29d0579016601b805880af00dc02b42d9807a0b6216bc03d05ad0b361a2836681ab00e406a420186a6080202ec2a5059900fe01f805c869b0d341b7436d869a0dc20d3c34d06d9035e02080d68087010c0d3456586a615920d2c0430349115e1a88456859f0a9416742d1854a0b422b3c3530acd127e155849e85bb0a9c16e405f807e017a08ec11d13d5276e1a889da816b010405a4aaf8aa22ab624484be955729542f04aa9889a11fa553c5bb05b6134a552c66f0cb7196c03e4aa381ea04924b8c31112e21c7231ac63500192a8615982ea953f15c42bc854d043625ca54ec1d503d12a6e21d86128d8b1b7436246c18f0a1b0209bc0a5026d2a6624b81848ecb1e143b246b383a6095a340c1d5030918de07f800d0c6e1a02320c1c906221904359400781fe001c0e44a9787ca183a54ac03103cd2a4e52685e095230acc254468f8d1e01f2547c54909b91a3e32a87710d1d25462dd8950951b157c30648fb8f0a23ea545c5490aed0ec60cb855109850eae1d5859d07612a262e385e0950f063411a47538b760b6c1d8465b8ea6196a542c3e904b10b4e15282d28873044421c4a83855a0e5a540c3e707ca0ea253fc44d0c1526c62dc89b091ff0c6447f4a7d8bc2163c1c74a7b8b120e4a53cc0cd08760eb253bc1d303cd29d60e9818494e7171c2fe46318ee218c400646e18eda1b82538c0d101cd19363b6864c94df16dc536c49b0b4129ae2d788ea94d30f1c1d64a678b9a299620585e08dff1bfc18849cd8b062732531c0e913fa0a324f7c48909ca27bc50e84aa94c314942f84a5f883a0fc217dc3ad05f60eca52ec59f09b9296e396846e94b30e544cf84a894af) (ReplayFast.packedGroup 6 0x236a07cc6b90f1216b42e980f90bfa236c21d847e800708a43f688c1112e000c4068153126e1b4436986d51232241433b89f5141623a445684fb0796219a001c0c50b8208a43f688c1112e000c4fa88e908c223c430d88db02ba0ee410c828b0da61b54482867714162ad44564461845227d447488c1112e1f1c2d68371046a03340c68193088a22b4230821909e61ebc3cfc79f05151ebe1dd805501a6174c2d68ac688c317d4140845d88b218aa0bdc66b0cf1000e3f689190da2000c478861b157a236a001c6b90f12246436886bb0c861adc48286c30fda23043e385ad0ba617ec2fe800301f31ae43c485ad0ba617f42fd89190da21af433d86b70d86044411487ed11821f1c0ae83b9087e10f41458217042201f432d86b10d060c2c1298513039205dc05c875e80eb01d407c817b10ae1f542f786210c2a2164431815d0b5a086414586d10daa246448e89530cee05d4505885d10a216cc3d684fb0b22275c2fd843b0a920f2c561431b8b3e134a0bdc17b0fc603142f785c1043218543f785d30b5a18843f287e10fbe1e443ec822906361adc48c86b90d8624143688789051617ec2fe815f029e15242aa85510a9a10ec21e846108ba197c3f486ff0b6a0c943d789f10b7e1ec24f8c0f5016a094c1d587b90386134429d85228f630c94092806d072200fc1b682ad055e0c1c3ee47af8c2a1fbc2fd85510b6a1fa42a480b90eba126c3d7431b843218543f785d30b5a18843f287df0f2208a44fa8371046a1fa4066818d0326063c18d878f0f16243436286950516057c0a7807d0cb61ac433780cd01aa111405587dd04a613cc1af81c90a2215e218dc5b30c2a1fbc2fd85fd0a9210ec3d8417b8bde03142e086150c4205ec18d8351069e231c1d58881819a0dc20bdc6b70d76246435c86c3120a190c3688789110205ec55e88dc82f716b42e985fb0bfa2af40bd430b81fe0344072417b8696174c3db8003843215542a6828b0296056432a807d0cb61b7c358872106a608a418583dd07c2094c0e48003031e05ec0da81b700aa038427782bf0721220655e88c886371854310822913ea16d418d88d311ba23ac0ae82190be20a2c292853f0daa1b5c47286770d4a1a542778573141615e42a488af06aa0b6c27d8a4a863708a44fa86210b5a174c1b88235019a063418d8881157a08a42d68235032606341b880d3019a27c42e989f5110e22d446b8445043222941458055077613cc563c15903ee196c44282b50e420bac37486eb12a624142fe839107ba0d4a440c6d112a617f421d85f10b6a14ec2a187b890ff0d6c4b947b987560eb402283810706007415447b589e22a823d8c3ad0b3e1ebe2df84d486372324466815d0432111414588a30da21b5402a83bd12a61bb42fe89f9062710ec041c2d50755003600686b1039101d603a80c5105e020c3e986150c421fcc41e87af0f6a2202041c0830fa5076e2d98a36810708a43e687f3107a054c49b87b511021b443d8891913ea16d443f40758f72076c1898083010e0c6c03a8abf824a02e408741db8fa62afc0ed4ac582ba282a38ac01b003a1c5255fc83d078e20fc0ae83cb157e20dc3cfc6d50cee282a0edc7d30f3e17bc310861503b620ba561c2db09a62b062cf83a88f5b08d43d6823683b708a455f86d10da61b5448c89050cee27d40ed8ac111a6237446288eb113605741dc8ab589f62ad2560c22913ea16b41b88235019a0634222884283b72afc368891903b6212255fc83f157b0574558c2190515076e2d6822906e208d406685b5031a17c4558859f07060aa40ed851b0309287602a84f30432277450e81bc95630ebc16e80b914da0a9a0edc59f07020e0c154801d06860494087808503b6061250cc6c30da51ee63cf87b893170ed41e58890911b055420283b9111a268a0fbc5ad04520dc444e823481f30a0407c824903ee262c3f641f7876a07dc4c5880d10c2097c0a982870daa19dc50583cb1159262e2e085ee8f5f08a40a989370da21b4c36a86d91232241433b8731143107de42b888311622344401822904be054c49b85ef0da21b64310861512321b044a987311192234c20485ad0ba6276411a82510bf607dc289818f01f6190207cc281156209243d787ed0faa1f3c114825f0bde18543f785ad0ba6086414286d112321b044a98371046a094412785fb0326063c07c80f70a2607244c580d48f5f1ebc3fa886102a617bc310861510b2218c1dc840504320a2c36886d30daa1b6448c891d120a19dc398817507222914075846f10ba0ab4428804706aa2aee16d82fe9573007400d884e8f5f08a43d7880d0bde188430a8805101e05741dc85ad0ba6086414586d10daa24644a986ed13ea0dc411a85fd101203340c6843b088a0eac3fe82d500aa27e255bc01d00361c923d7c22902a624dc36886d30daa2464482867713ea282c55987af112e230447488ad09f6219e55a83b910ce236a55ac2db01d60394023804d00a20334181889d13560ab411a83730af60e523d7c153126e1b5433b8a0b04521b4448c89f50b6a1b6439886d3120a188430a8ab514320ee446b87af11b9286607580e5009a014455b840508de0e441a2829d113a286411a4ab7910e22d446e889d0f2d2ad60a9813b114a0ee42028a1708d20e4c066843b139d2ace2da85c50bde23a427d88ac9563))) (q (ReplayFast.packedGroup 6 0xe4258fc2a90556168258ec345069211b258dc32f07210cb61c9832d07291c6631d871908292c665858352962f0a8414e8394962b16ec27b88349627052c1434b118ba604ac34780e4961f085c0ac828a961b052c09880e496170dd41ee83929613056c584463787c218da347c5d3026217f2095c12b0bf9058e34781628c6f02ac31b45f986960d242fc4b0980a2086c1b28658960f174c582c43f0bf9296e2bc857306b6296a57ec5d315f715542fd4a8f95ea12bc15c86888ecb000c4098821105620a43b285ee94bb207c57d47658c46188430a8815104620b42de85c10b7e204458088250b4e20743cc88170fa22bf43f885d30b5a0ee457f80cd151e206c1af82b309da1d941b983af075a0b5421d82e714ba17f23b2c5d30b5a08a41ca87091232254c3b28235159a17ec243818d104e2c0e2a484d4951f16b454783730b260ebc4d582d5104e138456685510f161a3425e4b018a7e17c257fc3710d6a285a547c5d30b5a08a4547882709122b343348788951f16b416d8aff055a0e54384891912a61d9411a85fb090e06345474aff86060bf405180c5007d2bf62e985ad02ba0ee4114825f080a24dc36886d30db2246436089530d0e1cc411a89d90bfa17ec08b840908de07e4289808f11211a762e985ad04520a1c36889190d82254c1b8823513b2094456685fd0bf6034406981f902fa0f8407f819f0d3a1a0a57dc013003a006c38b4ac584320574562828c95730554202835f15712be62a885ab0bf12bde236856f0bfd2bd6293848b09552bce1ba83f507252bc62a685270ae52bbe39886a8810b021403f822695db252c2b94aeb8a6e17c23b5c0130ed50c2e436830a953f0eec54f4ab780262ada574c039006e039a573c54909a52b8e2028ae313452b9639c86ea95c719d4570c90514212b7e28b856495bb05740a9880495b708640ae8ac505151ebe2da87ae95b31cc42344ad7920a0e4255ccab90aed2b56398876095a70ee4202839295a3124c27a84b2959f006400880ca959b174c0034ac58daa19dc5624acb89a613641058566959306dc0de818d008e13641818487055a12b241ac2db092627dc269820b10692b1e1fa84010dfd2b0e29285490ae50d862e982850f06001a1abc36106ae224255cc7610e6211ba52dc54d0d11001e2d585510bf5000e001800714b52ace2d7819709ca2aca55ac6ed0eb52ace24484c095470f2c5064a9f89e20acc4f54a5d8dda1e2252dc8ed1497090443c40078006001c52f885e82f7004c55c4007800605ec00385ee9413004c52d49f180fa196c3588683039203fc1294007919e001c3f54891887a10fc4b9481980a2056c07546c780aa13cc0de40078be2211443b861911de174c2d6862511b222f43e188930452149429f88e1000e223445586c71232254c4fa8371046a17f42fd88e7019a063421d85490b760b6c52e83b28d8f055411485d314460ee433987090e52224407580e5030e06240288818800f211429f88e10a8614ec29288770c4a236430c88ef117e22f43e188930452202c03a8007003a24644fa88e70b760e0453640078ce608a42e98a23077216b444881870312262c0a6815b0d8e07dc03e865b0d621a0c003498b81d6039402889fa91231d5c39b87090d4213bc2d382290ba6288c1dc85ad112212bc25586b90572164c3c483930bfa0fd421f845b153d05ee001817b13e106e602681b8815b0ddc06880ac8e2b004c38a489189de12bc14e82bb03ee014410d81bc8f570ddc1c946798c46185443d430b803a006c009874884db188c418417b8bde188c437862314a61854432886b077221ec2d685d304da22443d582290ba6288c2d6886b10ca1e943fb830b13ea0dc411a8875019a0634222886900aa0d7c0bd821b141619cc33c86c1013209440308aa282f701541b880d3077222140bd430b8ba616b41dc82290d6e1af435c8a4b0d8619ec3c4868304a217f409783e10615224611485d3144616b443587a502aa05340ad865b00fa197c34186b10dce001c4fa8371046a0b6443a80cd01a2036c0c6844510d227e437486c112a609442fe83e101fd001e2e986b70d721b0c3c4825113b217f42fd83e10a26001a136c2290c46185443d85d3144616b452983b910d621943d286c7156609b43d5c891131610143d58047009a01440fb89190d7228243c484fb0bf6154443a4ab38452174c51185ad077221ac43287a50d921b2c3728a4b13ea0dc411a82d910ea0334068818d031e18e4222804d10d205ee075817b13f1292e35e86b90e621e242fe85fb087e10f42a6865b0c760d94200846e8d8f05540a6815b04da1b1c32b4a238b5a064c2aa8235128617ea4f8c2410fad000e001831b8502092203ac0c501721d3a001c0750006218207cc3ab075e180c18d400384521fb4468800301f220340a989370da21b5448c867713ea282c433c8e90b6a22b43d7c4fb08c30f2c2e240f9818a234411487ed01f20ed423089f511d20f2c1e388ad11b61ebc3d8c055043213cc51147af855a0acc47184f51359118623086db878e236a230c9190da22af43f640f9800608a43f688c1112e1f1c07c89f5156616d44748055077617144c284df11c60acc10c8a2311b611fc21d8461089a23c2230c22913ea16b42e98371046a064c3d786db051503e63f689190da203e44788abd1552) (q (ReplayFast.packedGroup 6 0x2f8a5f7cbc50ae52f8e5e98bed10262f2442b85a710b614044288bdf10b2091c12087d515b6212a56ac40506be0edc0ab8ad4979320bc2f685ef0a762f225e9cbd317c61f525e9c85f17de2fb44098bd310c216942d1885710b6031c24b82410fea12d4425826502a60b144a688510daa01545dd4bd397de2fb4409824110962fcc310885902ba2fd45e9885097eb057410c805501d62ef633b8bbc97e72fb440985b50b8a2e5c1e183cb10b2215c56d885097e3188c4254bef90be2fc442b8bef10a2031c3fa82411096054c5e9cbed17a6204a5f8c5a50772218442c8621172d2fbe1dd83bd10be215c42c8b970b6a0dec31088610b4625ec42d4bed848a217a5f5c8f513f52f2642a841d17912fa62d885a097cf26bc417491b93ea246c145492d89d208642a8892c97cb05c43b24be3848e217a5f0c62117bf17bc2f68419179d2f762128bdb8c4217ba56ac46f15aa15e25ecc24510252f5e12387d497ab145c2f64bd38432160c14586d112322f4c4fa885c97a7160c2bd87ac8f630ef43d8472f8cd61cba5e8c2190d8d2f3e42a85370a7a05ea48bc91703752f3648e84c09797033421d844a946328c41464bc9885a05ea5e3c2890af22f1634a86d6949b16942078a4d16e12f0e2da83c312712f0637182d6977f169c15984f11422267c2574bbb8cee03aa3bcc7790d661d7a5dcc7310e950ff61fe8bb7848a20aa5d0c5b5078e2a7e22683a907560e0c4de814101ad0ff62df83fc925b16ac0cb828b097e1a3436b43fd87fa238c28088ad17761aa41fe88e30a0222b402a84f511d2137c120887904322e821fec4df1182225c3e3892d11d213ec4568bbb0e7e0ff43898647176d0ff615983bb0b4e0e441ca8a9f07fa164c0c48bb8977719ec5db492d925a137c5dd4a7f897e15242a88a7f11e12ef636a828a9777292c2da848902a608645dd86d105152eee0cb85af123224740ba84bf11e2152453f4bb98952061c2934bb78136292a4bbc67b0e62039453c8468925b236c49688e30a02140c456888d105524b646d8155080a170c1dc84df11821f1c2d38bb710562b8c45684fb11d212242d78197125a2b4c1b9859712ee16d40cb85af09120ebc1d682d50876130456c874a925b065c2d787090e26247432388f5098203940a880d3125a0b5a5dbc3b90f92141c27e88ad05ba0d7c50887130e1a191c39680e508ce033421d83aa976b164c5694135826a035a5d9c68d0d752ec61d28baf806a0b3a5d6c04d01d52eae2c885fa975308ac1168634974f113449c4ba58bba17242e586fe9747259c2f348f78faa23dc52f4b8786be0eec02a85a50a5a2e1c159858d09522b9417748f791ee216410c84df0b7e170c23f848506aa2e7c35087570af214b442d850109ea214442e80551743065c0dd4b9f8876254c22688630b8e16b42fe48f790ae0ee4201815d11ee216c280885106be22245054b9d8cee1cb247bc85708060ee410c84df0b4a12842968b9f0b1a163c5ce885d09f6214447b899b86be266a5cec52d02ba0ee410c85a510a621344f78189030e2e0c3848713123a191c5ce4b9f89be2e1c5cf885109f621725cfc4890a5a057420183b904321694429884d0bba1dd43c089ef123a191c0c48187173b23d44c549ed8b4614b44f64b9b8b4a103c5be8b70973316cc26c84d3041606925cbc5b5078e1712385c3950e16039a5cac2b309e212a42c9838e957f0944055824f04a2144407f89e78d0a1bfa04dc153141500be1e282db08fa0bf44f38305089e2afc017809a9553186c1e38aa896f320240628b78972716c430d8a0e972316941dc8403171f2df42ee4b8d868a0d1c1948ab505d92e2e335870e929b08644a64b8987720d940ad897881ef03dc0a4811492eb15e42b9836506b625d25c3c3b90a5a13bc02a82b30b4a100c1af8b858bba0bbc376877a97070ee452b49258b4a100c4924b81845227d44a18acc93db1734130821913d92dfe1c285a096fb1dec386839096f70b6c452409b813600fa5bcc80901721cca5b1cb5b16c52dde21d8a7296eb04a4098846896e7031405c8766845f08bc1bb866696e31734131893296df04a40734b6d891612a25b5c22914012da611480d3046d2d9e37c848d0c712d963ca87f912e52bee57d897296c72d8c589897296c708441424b618e72241415d818913d52d7e11489f496bb0dd41c74b5b842e05641464b59829a034c07446fb8a9a17ea209c6fb08252d5e096825096ab201405c80c5003d2d4e2068b518a62177204ac21b012a15e25a7c2a1053a0e3a380c70105992cd62468b34969b124c27b84b296972ba458b8972969320e43ce883312e51eee45c888b0f7625ca5a3c3810b41271e2dd89c6968b08d444e82369687125c1554b41892e12da59fc04d031206f20bcc1bd02f206ea547caf5151e14bc34445278a5e149c25386ff0c7e0ddc1ca4b3d8ae615e40fc8a35946a0b3259dc8c3003a004c00d875e96731524553476b91661daa0a8c05102a203aa59bc21910612cd60c384aa966702e4062884e966301440ac80ea965f0ecc1d682db07b1296e2bc8a5b06ca195a596c25f02ae0a1a595ca0300391c665858393065a1c62594c1b7004a06ea593c0b9018a1d722a7c6350c72195c2a786f8964b0fd42344b2389221302590c039006e03a2194c345069615da193c329064e) (ReplayFast.packedGroup 6 0x240226dc4f309b516a64a1823a89b72f5c02a82e102f6218426d83bb077a215c42c85b5172e186c43185ad136206340cb885d0b520a1413280c70fe916a62d6817b10c2171c17086d112a628f226dc4db10ae2f5c02a82e10f4616a42d689d110c51e8e26d885717ae015417087a30b6227461e185c50c3621640ae893d17761b523d1c28105c22f5c02a84db10ae218c4d8819710ba16cc3d1818d02f621842e389d10f1e28f62fd854909aa126c5e949d180aa191c07347a382f6218443185c705be1e8c066837b0786258c22585c505aa10ec31585fd08e21e341d28697147926c65eb817b10c206ec4c086a10d4a03344a986d514e624f41bd843b13a2216226dcbd700aa0b840bd8861109a214c56d88591592218c2e385ad0b6a136c0dd89810d421a8c35486a51232254c482867b0d2e1b5411a85fb13622c3c115855513f5136e2da85ad02f621842e38bd700aa06340cb885d09b614942968ad110b5136e0018aed0a92136c26a82d5090e124c42d82b305d62b942544aed95da17ea5cac7870e7212a24c0c1bb130208ea564c61b172d2ad630d85c493632f5c00182b501ce0bac1ca8c09019a0b541b983ae91ef0fec4b9470b8af22ad417742e185c2217410c817b10c213d442d852d17ae13ec428805509be213442989b103762cfc38586d30daa1b5c48287390cee1a542bc8363113a23dc42b80c70fea054c07148f782f621842968bd700aa0364001838707762e5407483f3028e23da385cbd705c2217427d885100aa137c10c89b10376064c27a885b167e05e40bd886100061e844268853161e0a14145889d04ca052c3fa8657159218d4063885707760ddc38549b185c2217410c817b10c213d442d852d09be2f5c35086a50daa1d6c145893d0af2051c42c83550b7e170c5cf848285c32f5c10c84df032e0b84428805503761a8448c891d02ea218c35286d509761e8c16e85af047624f406688590b8626c2170c50110b612240bd88610a5a08640cb85af09be2f5c0018c150b2227d448d86b70d76057439c86430d1a1a5442c81bb09820b842bc4c1582f62184280885b0a5a086426f8bd70006304c4318c150dae1df4145893d0bba051c42c83f315513056280885b091205ec430852d0432065c2d784df0006190c489868d0d2a06ec25484c10af2011c15682d506aa170c17f4c13800e15445764c1189522b941734c0f8b961782606c905071d255e2ee8957139124ee2bf8551043224ea444c88901d5302e254858d0bb930261da817b10c20e4420183c710b1301e2948c068f2708543c98973180f17242ef4c058aaa15344b94c0392a629ca600c06f03de079c28d81dc97fb05544954b8b97160bba5b1c5c713be17845a9852907f62d8a5fdc3f3074928fe27085ab0aa228fa557c4e1155d2b9e00385fb15ce21725fcc60713252fd649389de85c30b5402384df06aa0b84428850107aa216c17f8be7855a12a2564c2b3018e215a427c05d0a7a0ce42f8481386be11b20bdc84f10b20904425817b048a091c40987d5077a2fd252dc3af17f60ea20bdcbd914b613a4277885d10b6124c0bd85bf17cd296e428817b0b7a17042df861510c60904425884f10b2000c3d0884d10a6091412388130faa08640ae85ad05161b4436986d50dae246448e8953120a1ce4352869502ea2fe442e8bfd106a1eb442b885b0b22275c11583b915922cfc2fd843f087a149c2aa8a5a97ff0ce41694bfd86f60ebc5e18bfb828602bc06b4bf985aa0b6c42e855117ef001c2c684bc97e715bc43f85cf0bf52fc61458bc50ae92f862e78be097db08541454be586f60e925f1c551000e17fc2e7889097c317444b94bcf819a0eaa5e4c4990b4121fe1b2887e9667165c2c48b4482f705ec5ec4a398c1610ec2368a3792920a2a4b2c35f09e615da0bdc17b1792215a42ac5b307a628da0bdc2411096213c42c88550bda2f3c42889650fea055c41785ef0a7e14ec2a1885b02f60f9423084fb10ba122449688630b6228e24b2c5ed12ca20bc42a85ef0a862cca5e7c5ed0a4a09044258219109e2164001835f09e62b541db85790fea1d645e789050e72216c5ca83f30bdd2f7e3a184bc979f17bc2108bcf0bd911862da846097b708e435a80e6966710840bd4a398c1e182c1068564933f12a44cf838e909f2f6c4278855084e10640bd89658a7620ba427c6210bd915fe10c8a390509000e42f8be310ae16942d3886110b62f8442f824117be21645f2857f17c6215c2d3885b0b4a259459987f5109e1f5442f8bed102605c4001888d086a214419c850109612f7e5f188570b4a218442f8bdf17e62fc25f2cbe310ae169c42d85a510c22594599884f10be2fb45e78bdf0c42188c2f48be497bf217c52f8be310ae169443085a710b62f7c5f9c84f17da204c1408be310ae16942bf89651666217c2da817100060f9c2d0457f97c6215c2d3885b0b4a21842bf853f105d15fe5f188570b4e216c249885d0b4a21844b28b330fea213c3ea885f17da204c2bf8bf30c42188c30a88591096218c0aa892c97e72f8c42b85a50bda2182427c965018202dc4274be392ca2f4e05e80c9109d259642f8bd30f462f8c43085a310b613d428082dd10a22fb440985a510ae030c3ea80550b6a031c3fa8241109609940a9894d0daa19dc07580e3076a25925f1cbd30b7e)))) (q (q (ReplayFast.packedGroup 6 0x16b40dd86a10d4624644a98905046a160c2c8859713ae17ec2a687188f3f08643cf47799496186c2d880d90f921de44568b970fea11341e384df1056015410c88c3153e29fe264860a918723a416e85af032e0eac06689808ef3186c2d883d50b8a137c30d85b1172613ec28388e311d220ac423877914fe21823bcc3d50c361f244618779101a0ff446880c9017a1d7c0e9825d04ae04f408e89c3021a0dac224847a8ef31f2446180b9018a1d7c3bc81d304f609e44e1825d11f20dac08e848494ff065c2d78489045227d435d868d14fd301624485ad032e1394260874d0e8e1afc3c48c0193ae27d253ac49b14e903a607486b50475289e51381ba97e7091c3f64b8b8b4e1c4c1ca4b03831a2c0a258c59f09612e1e2da85c496e70d145f94afb8b5a2bea55cc03b157123fe04088fe8e332c5c38c4b3d8b662e2a3c9c4ed170d149e10e8792894b12942934afb8bf22bea55cc329167923fe02288fe92eb0ca44ba471986921c622a7c34b0a9d2a3e1dd8ab893a3169c5474979806e274215bc29d056d0d5e1a4835690b7169c42d484f8b4a25e2168c84f05a12cce1a58c0490ff0d1443f45a9807616a2150c2a1166516062d7858091230d244484a7d8b4a29f25b3c5a316cd26461dd89908dbf0a7436f402f8b6e00ba5b2c01118012d4e3ff8b64953b06a43b240f98b7603e2533c26314cd286e2d28b52815b08b405648858a722a7242fc5a310bd138e2718a1a807b00f4442410b8706042a593c0c716e52a8e05f8b26907716d4551471590761c52504c8bf14111da619e876885bb011416e48c7918e004c60c49d180a22742598c0e71662274602689d0985b1afc2cc4c2b839e095a3a1c743098530a62cd87da984f1aac0db4c0d981a1baa612c1d704b9308e29d85ec93c717344f14c2193fa039260fc5250bc5307620b84230039306e01284ac9833231c00e801b0e350cce199834c91ff159416e836b090611ec0b588fe87d70dec4674145828a0fac22b42f987660be41d64c178a0a12c237ac5050de92e2e24984d31596145c5684a1597160e3a4c8c155080a264450a42b785620adc4804c158b4e12b2609c03500b92f5e40380c517ad119e3968466981f183c3058bd5841a2f542b24bc782ba0d7c5e345e7877a0d7c2f34c0988360fc25efcbdf0ae1286e2d38a1a94fb24144908a7c8eef098c3fb45e782aa102c23787770bc7179c2be85e297b31d0c2b9455b8b56156c2fd47a18b8e14b43d04999933212aa5ebc7230172201a549c5a515252f4e19d82d2979b211c30a884897770e9405e82a4960b16b45828656973f122427084aa96cf14b42e38b6696e316945b84b678bba16ac2a88775123a2d8e24484e1097d2d1e0ae8ab493c708a413089f513c6178255bc2b309da15dc3ac89050e7227aa400c801156d2c3e1bd83bf084a2ec2573c8bf0a6e14f45044ab580aa0ef40754205840a08240c24a5f8b722d1a517c343145d244618e82a7008216e44884385870a02c41f8497994aa177242fc5c90a56177a42dc39510b3164c25443f987f210f4234448b89162d9a429c551097d0ffe1ff8c0e8dbf18c436f82bc90a311342dc83a8909b217c001c00317b120d60ae828c8feb0f1c30d8ba10f5a13f428382dc8f5b16c455a47a189c2304a2d4c193031e245226dcb9d01d1050e0a180d685c3246448e82390982033416a83ae8007000c52f417b81ae0504307417584ca2e8a017c2db01f1000e26d885105c200bc4318a3d10b20f2c001402f805e136c428817b10c2171c2d48835000e251c0ba45a982f621842e3802f09b6214435c8789000e20d2001c21917ae24f436989050006215c0bd88610b520dcc5c145a98006215c2da8bd702f621840ae83b9080624f44bb86d88007136c42882e117ae05ec43080030b52218c51e885902ba086414586d10da6246449080c70fea102c13285e1139a16144fa87ad10b916a62d6817b10c2171c3d0802f0b6a136c42883d305b60dec42e83ad019a16a23d0c43b005e136c42887a1106b0b6c42e47a1805e0b845eb84db10a20b542d781970f42218c51e885902ba0864274891b127a16545e686d08f4316bc0bd88610b8e17f4239c78f0f161afc3468174805f136c42882e117ae03641e5897910c611cc4d8802e88e716b40bd88610b8e16d435b87870bf629cc2a4843b07520eac2cf80cd09a608ec0cb885c805f215c4bc88630b5a05ec43085c70b6a0b845eb84db10a20f2c2e280030e7200bc1d483af087603342fe878f0f1a1afc398823b046e2b240cb859510b22174239883505fa216c156852d09de12a2017c92110ae25e443185ad02f621842e381a90b6a0b845eb80d909b621441e585c500061e84426885315ce10ec2fe878f0f1a1e2c48686bf0e621a34564885908e211cc23a8b6302ea099442e802f0fe92b260ae8ac895cf167c0bd886112f2218c2e385b505c2136c42883cb075603342d68ae70b521e3c42e86bf09b2063411d49798b6a0b845eb84db10a20f2c0bd8861000628f442c815d04320a2c36986d9120a1cc458788570772100c4bc8ac906aa10ec17e83a9055a0dcc1c74b0f8b6a2f5c06c83cb15cb0dec52d4ac98772100c2344a3d8b620f5455a49d19752195a2d4c1970b52001a26dc21909b5260e2fe898308d126c61bd83c30b6a296a3d1c52b030e) (q (ReplayFast.packedGroup 6 0x2352067c403095d015e2d180570fd22334067873909520acc454877911ae100c1dc884e819f1b4c49e8aa911ad015e0c484890b46065c02b86d10da61b5436b89190e722484352869513ea08cc25481bb065215e4116803905ca1a4202bc5af032e122414580570d6e1d1435189f50466160426088f5045a00e4094829f1865015e14581970912168c39c84a9053a015c48c891d13ea08cc2c088f5045a00e4094834b1229015e24485a30e7212a414e8921050a0a2c2d781970d421d5c0dd83290ae615e401b82e50a96154c12d86bd0d7e198c348805708c605842ed841306f2166202bc0370bba2e942c7864f0cbe198406780568d230a742d186df0c7e05845d24663853a168c2c8822d0bba058436f425b832e27d4119822d18a908ee0fe8042823b074c62381ed188e074c12e8103137208ec08e8b8b1029047662381d3002e079c12d81d3002e00444dd801d093a06143598c4703ce04dc102825d020626e411d8c4d018e0b4c364887318ce02840538c3f008621dc43782470fae04745548abb10e21e4c434458b88062d9a11dc281002e00444dd801d0a4a311c0e9825d020626e4359849d189a031c16986c90476162c0f38c67187e083c05080a7026e18c6410811d017e1f444148aa91576208c40d8403077231241af884f1339162e0e9858a847708ec4dd801d188e074c12e810313721acc0e9849d0b170614102804284770e543648c5b0a5a08642778b8b18ae126c06380111376074c6238c4d03ce07b40c28c67010a02940538bd318ca063412b825d01ea233c11d858b023a02fc3c287eb076a213c36986b70d460a2c11980db0375162e46788d9017e1fac257c93d0772213c3694395802e31940e982571386311c62d801113763134364849b03ce029c05080a5030a097407a827b018e2f4c10c8b8b18ae29bc1b9811d017e2aec55484af072a23243f18b4713fa24f21caca6f06e60634296821909de168c11d82b3072a266c1cb44af8432228c3ee88a5127a241c5c1423b831a086427785a307e6100c11d82b3059a0e5605f8a6f06e62aa43f28055077606ec1ca87110d510b3605f82488477100c0458177022206340f380a1014e05844498887178221f20b0c403081a14b410c84ef02c21cdc3a0873b12321aac3ad81bb165215e463482cc82c3100c1fd840d0a5a086427785a3071608ec51381bb0d421a9448c875b046615e42b9803902520b342a78707015a1a4c0b0438b89de168c0c482bb095d08ee01b823b0ec615e416687050e0631a4326863917521af402b837701a2198211dc037121a1afc1458c5f09520e2c63482cd0af21d5c3ad86630c62192c02b80db046708ec2c582328cc708b4056866300ae04a4326869102c131a601b87050e06193431c8ba900ae03441194c659716315c24d8c4703a63194633c1e7030a07f41134c659716020403f827f0d65318e02a83bb056606ec35189050e72216a62dcb8b18ae126c06389bb03a6311c62681e7030a07f40428227014a02840538c5b187e1aca630c5c70b4a1adc48c86b912421b443c485dd051617ec1fd812b1665316e0e9801103da2f4c47081d304ba315c05f811d15522aec62d4bc187aa13ec1834b8b988e074c00b8b6384b6079a3bcc3d50f091b260e98c4703ce004400b89bb03a6311c62680c718ba2f4c62288ed0a4a096c364882b1372040c12e4719867e0492364c87911c623440e98011022206a405f87ed0e321b243bc80a1007d1b2643c871903522d8c4748489032e1b225b1c49b030a07f411380a117151de62d788e907960b6c27d89968d93169c43c8719178213bc10781bb00a2011c63081890352225c460824b02ee1b2435b86bb0d7a1ce4346867b09520ab45c588e916c62fac2a88a1711e21de446d4b8b893606140fe8227014e2aea364c051008e13bc0d48879041e225c46087c7054208d411d822d13f6036c06f863903e21b24113826b014e0a0c368890d123a2e2c5f582ad157623a25e0c20f09de31840c482df112e1f1c3508919123a318c4748489032e16bc4fa84c117522f02631c6a30e721a8448c84ef0352126c0c2818d03fa089c05080a718be12a41568aba98c327bc474849b030a06340db86a10d46246439c84ab18bf16542c3823498bb074c62381ec98b71f9c45388cb11aa2b6c4124abb87962aea62cc49b03091c063198700988f311c3594c57834229d24dcc01714ee088c4dc4c55825230ca629c8e10a5a23b2628c19716cd1e86412882d0f42209a627c1bf0309313662181ec989708644114c49987613b44124c438a72310a623c1d3002e26ec038806d003a09c44e1849d04ba04f4102827e988b150c29d801c9887150400e4c3d83fe30f2620cc4109de13a446f4c41904a13844134c3f83a6005c10281e7187b096c13f4c3b89de13cc45344af8a5a12ba61cc615186f17b419f85ee986b15ec2c285de98670d2c32b863504322ca24b7c31912dd26ee08389ba98630f4c4794c2f885617ba60cc02d00bd300e03781ee918712544d2484f920a2484427479f9252300c3684719915a2b6c46d84f3043201541dd838711821f1c44b877911e216b43cf814b02b2054c38c81930cbe195c3738c19056a065c45684f300aa23a446186c70d561bcc16c82ea983322745d480e714971ad411b48c3804206243fd88e28e33) (ReplayFast.packedGroup 6 0x249c4768ab10da624144228c7718fe0e42558c157156131fe1568c7e994b02fc4054ca3834a135248fc48909ca065c4fa8395045a033406a83ab0cda0b545d484c1123e322a649cc931089322e0c48c8a9943254c48c82db0ea6276e06684638b7608cc11b818d0b22275c2fd843b0a92118a0a2c7531356276c0a24c9f812611ba51bc219146e204a64ec4f71937124c4d74c99991a21ca493c5a508270994493414f829e104a493c92715112a1e54384d4992f00e401d8232992b00cc1674c8d89ea3232649cc7d17a631ee29d8c7a9923171c50d8b32991f14ec00d80130df921b6387858d10d932362498b9900221fea645c2bb0959300648c89531801320664088ce991324744a984bf0b1a2be2643c4950a453216388878c86c308641b04a77883a29da0a2c14504b11c0e3818802939f273c1c94b25887a2c92641c48911c117de2c685f7097d32062d388e098ff14fc5a04c7d8c5a17ba63dc62d0bd931e60a7846898ef02dc060874e967b13d459e4c27921a0a125abc18d184e1c4a55fcb57157d31d605e80c9163d31ce01a84b498bb004c00e8c5c98e300d425b4c6f8a7212da636c4530c2531ae2d688f098d32f4c4054c65914217c2630c5410a72282262ec01b0eb9316e10a828498ab14dc38a496782ae259c3cb47238026006c00e8722955f1fc45578810989b20fc29d82ca8c07167c30183a89893108c50449e5896e150429c8a09082e279236ec6dd0ca1311e4a4828c988b08644b24a6b8b5a29aa621c5ad10f50db6040836c987f16b43f749158bde30dc2f6880f122a212252cc37b14b130f630b860a93df105c4f74ac1878a13fc16d8ac109b1307629d8a08862703341894bd3884210cc5044bd18a6e12da5e2c52509652f0612981c303cd2ebe216841d118d27be21183bf13de004c00d82a712710b2e00d8013003a007a164c2cb05922e96191801b003a0a925cfc01b003a004c3994b8b8592150425c4b638bde30dc20e8a08968f00f41754b3b8b5e209a2edc4030bb52cae0208045075d2bee16e83a891ff23fc0444a418b0a15ec5204ab98bde14ec210876a955f108429d8a5c94572abc51588f0955f185430d88da953f234c30a88d094ef10b4185446786be0ef453d86ed02aa119a4e0c9c10375050e0a183a894cb11bc1ee836689630b142588c3094b310c42f888b3074a150c16747978b0a15ec532418b86f61e5a043c0870315028604380a080af021c02b4a49810e316a513c087188928460438c4293df021c60e49c3810e3132364c0870d9126ee0438b2a8027021c009401b810e006a4dcc08714911ee604387b8803b021c00e4137810e04da4cec087138509c604382708113021c04448f9810e23e24cdc5af10e9255e2d78808922b108429d88c6920f1de442248bf87022b9a45bc0e514f2204a459c0350749228620e842d141117ae1d285eb175d21b648984a88bb7176c5c1481f87720eec45247e189fa13d441247a189fa13ec40d4797878223ca3c2c033145e0172255c4ef09551de62f784270832308c504475b8a922fba36dc6db11d91c66467880b086223b2383c3cb0ea51c16468880d085e107c59d470388621074216880089c7138c14546df8a5e2242354c0271261009601289308d3314a457d469386be139c20185a50b8e255a348c11b03d9021e45f8245010e207a332c5310bc5021e04388be8cc714c420885e28c9f09944a6435187e629821a7c197155d021e32788b7048221b41a78351178622cc04383cb079a228456d87e0810f16d41a783510752091c043464f869e0d4412385b5078e021c1d446318b4a0acc296838f0bb7274c2ee44af891a19920c0c1810349021e1a7808706a212ba2ccc1470ec9138e5e28576895f0eac1c180d688c72b0426e441382be197a1cac19704650de601881ee85cb066c31a42cd84521e5a12dc5b9153d07fe142892313bd062e2198421003905863248a10823b188461740cf89f62a9a050c0111376074c6238c4d018e1b2408e8325014e015c24d8c571716033c0b08815102e1e64412882103ce07b40c2820f0a4a2f4c19f8337031a262463380850fa2022c05080a5024a18c441685ad18c2317c11a85971576206c62482b3077629620b0c11d00ae033c0b08c5d066e00444dd81d3188e31340638bd30a4a315c5c5849b03ce0614633820f031a0284123818b10de1f5c2778c63157621a20c5c057019e0e5462e416180ae2e2c4dd81d3188e313462d8872819f015c5c58c570599029e2d285a31195015e00b81d3188e2d8c08e801703a6311c3598a77026e015c4dc81ed02061c6202bc0170d66311c4dd81d3189a1b2408e805714ee04dc0638821104a209c40a8a7703fe083c19281d302ee31043b987a1044e029c0f6833f017e1f4412480cf0da60a2c0ae8aa91045033e24485a3102e207439c8921173e12a4271802b1036062c3bc86991046100c5d240578352047419286c9018e005c4dd81d3188e31340bb81111882079c0f6820f010a149419f83370476061412b825d023202fc61e89c301ea0924045848700ae1f5c439886f10d6219443a85a3032e27bc0c48aa910e2100c1dc884f0d6e1d145f5823280af06a462080cf0b46015c25587410e762434355875b051606dc12d893d02c1096e4f787e882c32f440a58ab8819f1f9c46580cf1552))) (q (q (ReplayFast.packedGroup 6 0x174c0ae83b9043a0a2c36886d512a619dc56685fd087603ac072881900a60334122881b0e0e209a07fc3f30be214940ae83b9043a0d941458bf10da21b5436c85510cee1cc4236843b01d620640298245104e206c1e58ca08017012c0a7809301220fd4200840507e621f4004c5d302ba0ee407f86d10da61b543608953120a19dc63f8b070bf62bf4590854d16662d2c004800b0d5103fe0ae85d905162fb41078219048a03fa14dc7f90172031414d40ff8ba6092c3b287990fe2204440b881d023e08a457f80d301a232a432d878f0d061b1407f8bc090fb0fcc00185f10a4a10140ae83b9188a0a2c36886d512a619dc59080e5177e033463f83f50802057456d80d3060a116c447887d07960512622c003080a08645dfc2450e2f1fc440880a10172031438b4b73846e2d14066887d028a223a57bc6d50db219dc3988c9f01d528b610e8365145a0a2a444c29d004e086459982af00b11aa62c189f0812305741dc8af70ce22dcc3548097012222225b9c24504321e62338c43f0ce2260c3958947920a2952354caf7048a05741dc86a90e521cd4395891912a6191c4828c7f01d60e4452a829d128d1aa60ae83b9163a2c942378219102e08543368b730f1e1e1c323890501d61aa41c84947804e260c2fd843d03e6251c31e8657055e1934337805897570ee42378b250da21b4c36a8953120a19dc36f40e9807200dc01d80e8965f057421f867101a6260c394859111f52bde0ae83b9150b0a2c36886d30daa1b644a989050cee1cc42378365077211bc59286de928f31fc4a346df87722c841c88a55064e0a74654466f97522d12049cc93101610140a788bd02ba0ee4049878f0f0e1e344868647120a1cc41458bed01d60e44338866f0cda086435440938c5a2114649880b080a053c3e1889302ba0ee402586df0da61b5436c89050cee1cc452a80eb164a19c4237891f0bf6024c59946df8bde202c3e18893117a0574145893717da0874426898f186e320447084350dbe0f9454283e907ce239c12e85bb039e09fc0a08b2e94ab15f452a4ae1908a2b1e2f78c2317a52ade2e985cf0ba209ac36686fe912312545e9460192920a1a169c28b043a2bda0a7c04b0fca32e412287d1029e0ed41db82d30fb9053e02587e519722b8420287cf07e61e443ec87df154603145d587e7029e1f7418287e90b66126c27d82db1596134c28b85f0829f13bc10c83f508020d7c1598ab70aaa15442a68ac70df2053c3728a3711220b643004bab860a1fa45d582db0ff52b8665c804b0fca2b841da83b70fba0914169cbbf034b1f442da83050fd213ec16d8a5b0b3e2e6426c8acb0022069418c82d2977f1f4458a8b57860a1fa2570ccb9009632ec65c804b0fca1e443ec82d10fce169c2778ae10fba08641e585b5060a1fa427d82db14b6167c1b984d916ae0e4a570cbbf0a5e2b82168c04b060a1fa427a8493096a00d458a82d085a70b4c01f80a305f92b8657086d30e561d643c3866f0ce22d0c5998c44997709143e84cb980961faa65bc531166532d62a1830a8c7f034431f4ca98bf632a42fe4cb3900a2b744ccc40f124d15662ac86f88dbf1544270800717c60d6c2e7858d0bfe1b7c4cc8570857b1b8415e4cb186ea0ddc07f4cad8bde30dc6564caf8a76075c0f44cad950a10d2655c2b90721247e200835b08dd116e5998947123e085422d8bf095ef2fb41458947087e2bda654c43f1665329e24a84b2991310cc63cc5430be1145633d85149687174421e85fc858f140425c84b3058e2d0a025c247009623ba5fbc551123a254c5fb4bd1892a2f42552c53b03ae110c0f4822300e507e620185a515121dfc39886710ef61c343ba89530f02243448c8c970cde07e42cb8a5683f308d40fc82368ce310fc63c40d5954a0352337c15f0516025c237404b8486012a0fccc7f0726163c33885fb0cde07e432d4c7f86960d242ff490f831a243a239c5a3043214b40ff404b848e012a182c30508e5012e02588d8981b27344fa4bcb979617f22fbc2570bee0972600c33b0a8d29e648c8c0114f20e524e5c5011395156e0ab8265050d10be217841f0ab52f8648c8953046e2f2c539488191020eb2209c1570816104a4edc9ab05b6276a025c0c300952f3e040827e975713d424985b3159614dc5684ab18aa23222556cb2d0f062b324cbc4ed05663034173494796662f842fd4601843a0a2c36a86ed0c01247e2ff85fd0ba22cca338c37701a919b61db8a1e8bef04f40864305860a17dc2c889f48bef15442748007060a251c2c0436d8ba60b344a185fc860b1ae43c486bb0d1a065c27485f7000d0b0e055800c834b265c182830300220b0c1b681a488e7154423985fe8ab70414612801a8097091c02588768aaf0b545e7445f832e2ab204cc1970599012e025882880cb2eac11a404b809632044708ca501e6233c3e1889301b201941db88ab15621b4448c8099087610fc650891f11cd02664a98919180217f44eb88e70ba608dc42680cd0289019646784050f86224c55886d10da61b6448c873112aa10ec21f891f11ce328457088aa80973294467815715621b444a989190dae1f0c44988bd01b231fc1db88ab162a239c60089f5072a10f421f845f0b2208b42fd855b01aa155c336866f0ce21bfc5d4865b00ca085c025809898ff3294467840502ae) (ReplayFast.packedGroup 6 0x21641cb41f989ce239a0e8c5a10bee0fbc12e41af8b4a099449941ab87f617820b0c2b311a900960c682cc800b001446c8005004a03fe122882281d3056432b4025800a009446c40939232254c1668b030bf5012e31f86fe804b024c002802511b620fc2fa8281070e012c3f281a9000603fc0888b5518960c1446b8087153a051c14586d10daa246433b8371059a282c07440ff845206a44028add189624dc48d86d10daa235c48c867706e20b3404d80e9819a063422288a481270014012883f0352312c18288d7012604443648b54812716cc00285f50502012c3f2880515ba0a2c36886d50cee026c4528b7b079632840a283a714b5009600285f50502012c3f28cb302222d5414085f5009600143f28cb30222171c2d2883f110e1edc45a80a100060984012402b8452024a012c22900561dd40128919031e0b32015ca890bbe10341fd802b0da224643608093957e0dc2015c2610352312c1424025845209842e387750f0224643608953121a0dc45b58b6913b2094453985fb16b602ac005c51307c227c2004c0a116a9001600485f50502074400288ed1926202a004c00902ba0ee4202800b041e2a12005c009077205742028671050217d4025800b03a2001404980ff02220e1c47687c3112622f44268845195e31f403f833f141200ac1ed802480ff0de40f781e901960d0403981cf016201fc13f82588127001414085f5009606a412440098a460016002824502c2024c00180ff125a174c40e88170f320744415800b050217d40258387001200aa049c161048a00140058717103a205c3cc83b9080a2cbc01585d1004b2954324802480570ee40ae8a2d01262fb432a864b0516260c21e80250e521cd439589530c8e24142fd80eb11120e42012c15d077228b40498bed0cda247c169878f0c8e0094075400582c2001400183b902ba002c55e86d10daa246433b82cd035a03aa002c1ab02c20ee4122800b0bea1aa401580050496311449e402b877205740748707005603ac14e8ad70ce906ae0b081d100161f1c44b88c1035e000c0ae83b912f22c94354802b0802156449e81b3035603ac35a82cc835f07440b088970f8e002c0158405034b1bc4406402b87721aa40ae8707012603ac49e86730cea24644a98905124e00ac1c84161850217d402582450fa2074400581610f9e069400187ed060a1fa410c83871546126c0d7828b028e1f4c54e8087824610840438a2703aa07b20d7c5d30452288c18287e90b661f643c886d10daa24644a986ed06e20b3458385fb0bfa03340c681af035a15242a6843d088a137443f87dd05aa0edc17641a5850217d402581d102c21f3c55186c90fa50586122840502ae0a042fa804b0fa207443f6838705a21f9c0b087dd07960692004c3f30d060fd4200800882c305843364033806601720e8c5c70b4a07e436f841303a2249203ac075101507e62fa828100961fac2ec82810bea012c12281f90fa1053e0a788448e0f0ee435481b3012624f2291c2810bea32e2005c5f505020e1c2918707048a002a383c5f505020e1c2918867048a1c1a433c5f505020e1c29186df8b8e2494130884d0b4a104c12287170772057407484030b4a1b7c3958979120a2d3a36fc3b90806057423785c7130610f410c86df1279002e291800b0e0e20ac4a18adb060a219a4bcc15d07721ca439a891912a62434323893d175a249a4a1c00b0c5524b65b48943160d15661dc86d10daa156433b8bac924f085c10880908de3211c05086f08ab3254c48c8b4501221644116822b0bf618e42ac46df8daa19dc36989050da2254c0ae83b90d521b7a383c04b0fa2002c29181f980961fb431581f9076e1c1a0fcc5a508261f3c0fc82610fa621f636280028e0f1f743d78b568a47012c00585228de302e4062875e8d8b028455145238fd6057447685c70806249449381d184c206d6422884d029f202c05080748017053c00586c503a209140da446381f6067c219c3530de21a7a0dac83f1046054c625828b0daa19dc50581b50e0d0746362824500161b140a7804b03a106d645283b50da21b543528433019a037c0da818d032e111446b443392a624641ca88d716f6118a165c6a10d4624645b0866e84d7308414541d1904620fc625830511ae07441da83bb114a2dec64e88d509de09ac14580dd01c206f4350891912a6118a135c3b50da21b5448c89530d4a118c06f81bc83a3208c41f830511ae312c44388b50e0e051c0ac814b12f2074414286d10da61b5448c86a5125907462d98805107e208c3db8887116a176443e85fb0a92155432d86cb04d6092c3b2842108660b2c29d84990bda148c2df81d503a2328a4bcc887116a1e3c3c386bf0d5624b636388a5193a23542778b61036e06f45a2819312f121f62be85910b1e174c55b826b065a1b2c384865b12322802383c30511ae221c45a828b0da61b5433b86a50d8e229464e88d509de2d840db8193031e262a362c00b11b1116e393835281ff10140ae83b901fe24da14fc35f132103fe57b80938db21cc40ae8baa800b05741dc86d50cee039406986d90e62247c59286d112a631fc37686d3120a24640748bab07e617c42f785250b82116c14f800505462c5c40b8a7b125a160c5b9409198fe2d1433785911609002e049814f012203fc00546a982ba206410b8bbc8d07)) (q (ReplayFast.packedGroup 6 0x277c54481b507f608a455f82368be7098413281b48b3301bc3a7457589661f6c2a08539002515661ea81da84d7054c13545578a32127a231c3bb056613b442d43df895215cc2b882b9043a1c021b0c91917ee155c11b42cb89522db42468c5f033f1a2434d819e834b1534599868901a61a6c0d2823685370eec1598c1105ce165447d86e881d3052c07441b787760acc42d40e78aa214b42e389df0eea254c2fd4025848a06dc0738025000a18844c78810836f039c00280250c420a6c00181b704be04743f841b7800a009431080e70536000c2e981b708b20e1c11482cb126e1b4448c86c112a62da416689d904a22b3457e85fd02fa118a165c0d90bb21fc434e842b0b310a6e617829b0bda17bc61b84190a450a6e2f683a70a7617bc20c8a5c81cf0014012862101ce0b2c50785010b3626bc14d42cb804a001431080e707aa076c16580d918820e1c2ac800306c2097c08e83de86c3001431083d503b615d42e9821906c20a143df888f0da21b5436b822912321b0435286951446276412882cd06e22cfc578817d058515d61b088de8ab3188461785ef0bda30dc20c85230a76006c00980ca85970094002862101ce0f540ed82ca8a9f091c3f44547848e1f4a291c5470a36097405885f681cf001401280e709a718844c7829a894714f438a40e7800a009431080e70bde17b461b8419106e289c64740e7987606dc00280250c42039c2f785ed186e1064391853b1081039e00280250c42039a1efc7cd074e0c9e2f783270bd90e9e21385430be5039e1dd805504322e3415985a70bde17b41f98525143a1c2c0c4818706c6318c1c881930e261c3c323891301ce0a744fd43278a76106440042cb848e2d5a14dc5ed0bde30dc29b84190e2908be1e38984836f009412380050c4217b42f78c370832317429d87d2834b08cc115819e81c31afc066839480af202402b884280fb317c2604025804a148c1c3807d0bea238c24984f5096a00d458a87fa80fb00940028523105601f410c845901c20a2c36886d50536254c33b80030ba617f421d86db1942282c45640e1804a20ac27785a700fa036410c88c1112e1f1c1c3814702a6052c0ac82cb0d6e1aec35e86b9120a1ce43218789167e03840c381a500061d942e98afd07e6195c31a8377045e128c1cb40e189de086459f867b02b2052c2d381bd036e036c07081930b522cc432b83770f5619841ef89d0859713bc46088970f8e06940018b6b06e207dc32b80dd05962cfa14dc1a50dae1a5410c84ef15e21b543528b3f0cee1b4448c88c1112e1f1c002809b115a0f5414d852f064e16442e88237046a1be4068818f0c710c9e36889530bfa10ec650429b89de1b5c34a86d112a624642b9854913b6167c067407d804a2fca01ccad115861352015c2290ba6086414286d10da61b5c48c86c112a61ce434a8af1059a2dac1b8824f04a217ec2fe818f0d1e0f84055802b0a5e1902015c9dd0af206241b183590a9d009629186830056139c32a84e70b4a12ec01c803b092613d42e385b30bbe1dd448c89530bf6152438b84d5004a000a01cc4e7103a1e642e385a50ee6177c3ba878112321b044a9890d0bf60a141438555043a052c03e869f0e2e000c1668229006f093c0be819e8057171c291821900560d141a585f90ab21e2c26f84ef0d2a22e42ba8493178900ae3418523005609840018039006e00ee2928ad0806f0e1c2fa849309ea16cc01b829b09e617d401d429b95a212d42a08035162a017201dcb15106d00de24984a10b8e0e9c10c85a5000a116457685490a9a155426984d5031a00dc145814b02b200ec50d85dd07f62d245a98a4901720314153403b8f021dec3be86ab0e1a1a540dd83270af100de2e38aed0aaa1b4436986d50dae24644a989210d4a1a545398a1b037615e401b863f026208ca01cc5c7074e00ec29680388077201c36f88408073171c1d382190b4a13bc576854d0aaa1e743ec8a1b0bba0fec383828b029605645a9829b192200e401b803b13010a6e050829a8e0f13bc2d286d10da6246439c829d192e086427785a50b8e2bb42aa87d90bba0fec50d854d0e0e1be23ecc4ef0432001422c87810ef61df448686ab0e1a1cec34a828b0af2052c19381bb007619bc14ec29d054612a23cec4ef04321694419879d0cde286c2ee83fb0df21bfc383828b0296056432f470789de169436886d312321ce41c58b350c72034411682368cdf1dd43c08919121a1aac1458b3f0296056433786568057171c1d382190b4a0a1436886d312321b044908a1b13be1784292852d07f62b4444588410056201c36fc0a117ad0c9e01b80e1064e18fa364c2470fbd1a0e34186b5848e1f42341c5a50a46091c338c67104c209943e9887d0f9d19c610c82850da624844ef85250a5a2b443f345238a4620ac18288e88a47148c413881d102e1e642e382470fa2001c273878f0f0e2434490864b0cab098438b80028c97171c50d85a5050a316c14385e1180e08740a588f68c9307bc0f681cf044d18fe0288055146915662fc894b0651148e2e38247060a1fa41d388090a46098442180570005148e44788bb0432171c2d2828503fe1b44369853112321b0449088430bc20fec291802b8056000a291c80900af015c5bc44e782a626621fac09b13fa25321d3c265129a0b4e49181ae85a3) (ReplayFast.packedGroup 6 0x31c02787cf092e09942fa8c3f04320a1403f8b570da2160c4c385b309ea24642a48a8681b7091c12287d10fce168c03fc5f5187e19c45ab40638b4616ac073404f819202f43ae40378a6612a2015c5210306127a013c63f051200ac06c83870f3a1f0c45e88290b5a001401385bb006e202c215814f109a174c027821d042a211447b85f119022384292853b0a8628241ed844707020fc405a83ad138e0ecc1da88ab05aa13b403185fb0f0e241439c81b680c70acc27685d3045216b42a6856f18220a6c173848d01a6034437486c113e1013e01582890f3a18fc41485ad000a009c01b880b029e213421585bb009e1e3c3c6890d0d7e1a5c422828b06e20b3447b80db019a03740c688e10be214ec2a18a09088e0e0438083b311560b542768aa0809f00ac06c82890f3a18fc41485ad000a009c01b880b029e21342e9842b0b7612ec22c88bd11261f0c1c38afd0bfa10ec42288f7190223842f885250a76150c50483db07020fc405a83ad138e0ecc45582d509da0acc02786d10da61b5448c87390dda0b2c1ac83b505cd013e273828b0296116a01bc027097616b40028459005618fc027884d0452174c49b825f0da22464360895316d2094457e85fd01f610cc01b404f8056054c08880270f3a16b4002863f10520a2406c85f5070e018c14586d11232254c03f88e1009e0ed41dd88ab09fe042e43e89db0876167c59c85fe80ff16ec24984f90b4222fc25940638502083c422877905ca32bc62b85bb0f8a17c42a18a090216111c1c083f1063a168405a802d0766134426381c0809f169c144802b02a6009c2dd85ad000a09ac14580cd0da6241402785ed0be20fcc2388479139d013e01581530f3a0a2c369873904d603342d380270b7616b400282890a4a211429d85431412111c1c089c70b4222ac24384ed1521009e3ce85ad000a00ac45e87c30512239c013880b0856013c1dd814f109a2b343c7878b121a1afc34684e7108a2da4166819d0cbe1b9c16b8b01147e2382027c2890f3a009c40585ad000a10ac4738459005622f444987c30bb20e1c027884d0452174c566878f0f0e243435f890509ce21141b88b69059a066c0ce89fb0cae1bbc5808c8111c2138424482bb0cce19841c883750a5e1052027c79d029e009e3ce88e70056009c4268acd0f0624da013c02b02a604443ce88e70aa216b431f8829117a1f0c14480d90bea0e1c140804f0776018c3c787870f16243432386bf0e721a34273828b17da083c422802701a6197c37382d7147e2384580853f00fd009e45588930f8608dc07182330b061654115822d008e06340e0898d09be238425e82d70dc618d40138c1a80c700ac1dd8153022215443ce85ad000a116445e88930f860a2406c85f5000e17fc2be85910b1a173c2e881f9046e08d406980d101be066c0ce83530e3e1c7439086390d12196c031835d043a139c32c86d883f311641c382810d6e1aec48c87390d2a1b44145820f108a1de40fc82e58bd201fa0fcc8bd112617c4580852511c213841ef404f8056054c4738551117a224c3e18289065a087410a88450fb61e3c3c3878b0c8e1afc482868d0c9603ac06980d10cae197c373804f12620b5c0138a3f07221a0c470404f91ce224c3e181f9009e0b941cc47db8aa216b400284590056001c2ff85910ba21f6c069845a8fb7292c325432d8056054c2a885ad000a1164135828b01a61b443698953120a001c2ff857d0b1e173c2e88b19065a25c23cec5ad00491da62d680048c7f16b401581a90c7d1956009801d163d190e29f884488c731cc3ed43d78a5a118a144c5ad0ca900ae2d6802a8257097c202815705122524336402b8056009465287ea825304a409581d18b2208da01bc2290ba600dc166402b80560094321402b804a074442685d304be086414286d104521b0412781c3060a19541eb84ef00550f5e473811111c2124c422853f096e07b40f4809d0ed100ae0e8884d0ba6097c10c82850da2254c2fe843b004a0c1447388bd11261f0c3f58005005622ac1eb887c83a300943f581110c860c1447388450b7602dc63b81d309360742032c953123215540c980648883254c48c812f025a275c11b419f98fe110409882370466164411585fb000e15340cf4443888600c43ce42d1857214bc16848fb83a617da321c643105123de27c8c9a91130864613415f82be28b21b6c5ad06d90c162d5830488bf16bc22f43618b560d8243ec5ad1941219e2788c62873316bc1cc485b8b4e265a42cc15b15ed1f662d58ab08f3b0c64552448b8b562fda151c2a309151e5e13289668e17169c645445f89ca117a383c33f155d1c062dd8ac0869f16ac1a746df84ca1e5a258c50109611b6e27c89ac8d3f16e4636469d8b6e2a32101c33d1929060610181808d37164c1cb468387e62c0232ac0250017002c476464b82a603922fccb0d16162d2a273c159043a0a2a005c65509ce17e40d4802511261f0c45e8683109a0984114869d0296056432589190d82002c166817d13b1192e36887750c95002e11485c712321b044a9837104a2276453985fb15fa03440054683804a1954273814e8cc3001c2448b948cab17e4012864384861faa2fcc0250bf223b231fc0d9004a0c6a2fcc0251052086401285f3004a22f444985c70b4a0a1436886d312321b0449081af1436))))) (q (q (q (ReplayFast.packedGroup 6 0x141e580570b6a01fc06c82b104c2213403184fb05b601a42cf838309b2051406b81810282095a034c2db14b5018e2fa8a6b004a01a44104057800a01fc06c806304c20994426819d018e1fc4182809300ad0676031802704c22134410819d03f1018e002807f01b20ac4031809385b6024a031c0050562018c2da85011076062c23888c313dd0ade53c896c85631e7400285f5104224ec4668b1503f316b40fc40a38b3e126c173403f8a020b1418182fd0146032401f4063856220940318826856324ec23988de83f300940fc429b8bfa10ec44041a58f3a01a20cfca790da105f6415830511d101262708660807709144104005807600142fa828105620b0c02488e118fa22841d18bd0809300ec0cf82c3070e06a415888d9000a22ac45e87c31126176403f85f505020b94426829b0452174c2d683bd02ba097c49b86d10daa1b6448c86c112a61bb43988371059a093c2fe85fb07f203440be81f50a260adc1ab800d155a102427681a500920bba172c2c3033e0ac4002803b0bea0a042468111108a31f422188a0858700ec1588769119d0ac6002803b0f8a01fc06c8027119e0fac21283bf074a0ac457582c9088e157405a844a856300ec0028027119e0fac1df8425074a2c3c19d85f085371c6463e419f80fe00ec14441798b6613f42e2403b848a00ea05dc51b04b900ee01d80bb0f3a05e441040bb807602ec0bcc07f01b210ca05dc07f000a00ec26985f501761e74464821909e60d7c172815d09c60b542a88b3d119901a618288cc807700ec03f80d90f3a05e4410403b80fe00ec06c806902f30f0c2da837b165626c463a8a6d05b901a661d80bb00aa009c10c88cb0f66220c464893d02ba0ef41af87b10dae28a451b84e30562129c34a843f087a2784599403b800a01fc034884d078e188401d837b161e10944b583a480771e7461d80bb11961ecc441817904be00ea0bcc2290ba6288c10c8055050a1b4436a86d712321b04352869506e227641288b3f02f22bc416140bb804e228a034c621185e2f742f78c370bda1e7420c876b0a76148a01dc11d1005002e1bd8b2b0862296405d85f117ca168424e8c00800b00ec14d85ad11da00142f985c70016233c24786d11232254c2fd854900d2160c11a818d12a2001c4734069807623b42e385ad0be601fc14d800b119e123c36889530bf629cc36a86ed0cee1b4c49089190db206a445588bd0f86224c4ef8a890a1e0cc41ee86330df21a242aa819f000e15b465b85690ad6194437280e911ce014c32c82d90b76116c174802900d113461d984bd816a0fc2247c07f050e054c246c0c7101511e606480bd0e9d116e03f815306f6001401d88ed11561f1420989df1512236429283f3077e2f9417382ad0dee137c07180cd12c6112c16a843b05d215ac2ff41ff87f60dd45494005807623b447085a303fe23642d68413000a0d7640580c7119d07fe01d87c500fe07fc4268027119e16b41f583bf0596031c3688937101507fe01d807f11da23842d181ff029e0c6e1328c5317e90a6e01d807f0513036418d41ff82a6053a01dc2450076009c46881ff105616d4182896111d1007e06480bd003d00ee01d829b03fe01fc06c85f505020a244d8835d05b910ce1bd85b513620b7424985a086bb18ac4c2428987860a6a10ac48f0979024e1e882148077091414d81ff00fe0d7442685c7007610cc41385b309ea124c04986d1051110ce003878f08572434144c937051100ee130803b0855024e2d680928073086424984f50b6601542798038885709841e882dd04320a14368891906e2033420ac5b512c500e60dd818d00710d7614d81ff00fe0d74132839900ae0c1438b43df818e1fca1aec35d073316cc27a8493073100ee10c85ad00750e6625a839d0b410d762e385f514d60d7441385510bf61e3c486828702a61c5a1aec219060a22a4421805509e60a1406480bd0daa1ccc35281d3092e270214dc1ff06ba213413082450f3a0a6c410435d848a0674196c79d104106763ce829b04ca067441e429b843216b449d803b119908761a28347053507fe10e8bb700fe03640ff821d13620b742fa8c6b065a238a1acc583046d0cb645684f100fe01541e1837b0f92031c406821902a60a2c36886d50d4a211c0dd818d0596213406480bd14ea1d7a165c9531232174c5e58370843b087416581ff0b5a229c03f805506f60f0c3de80c7100e30ec0a98265129a086436886d517c219dc35281bb0462038a165c2451049087610e8261109a0b2c176c265177d0b2e10e8261109a09940ff82cb00fd0b9e4598bba85cb086453d8a2112790b2e1bd83c30b46171c0638c3b0b5a1e543fc87f30ffe14b410c8aed0aaa19bc2ee83f317ca22cc05e8203059e1c9419d81d303d90a6e236872f05d902ee1d288b301760a9210ec1ff00fe11cc10e4289818e1fc210ec5a3048a1dcc0638bf502a61fc210ac5b515c907fe122879d11a207e646588210b4614b410c883d08e627cc1328857033b200c0cdc0a1164d052e20b8c4881cf05f40fa86408077171c24984f50b660a14368891912a617ec2a484d5031a08d42c1803b03fd01fe013807f119e030c3f540dd891230b44fa407f848e1f8c123807f0fda09143e8804f0bea30fc5ab85b309361f4c2d0837d0736036e51385f080ff036c12382450fa2) (q (ReplayFast.packedGroup 6 0x6960d281a1048a1fc20d2c1a1034a0ed41dc83bb01b203fc30d8b97089a2e843d082dd05ee120c090847a834b06840d280ff0393057414386d90e622c740be41a58b4a06842da838701b2186c0d28181172e213412285cd0f322074114847312321b040e486d3124205140a58a430bbe2afc3f08b3b046d07262e68229103a1e6423986c104a20a1c5898c5b028e03a4554867f07e632c454941818302186c5cb83c7089a2e8413d82790c16011426488fe836b22243c041a191da06d42e689250b4a068445e88930f86202c46c8229089a211417884730d82094412780f50386116c302825b141214340e486d31242177c2928c8718a507260e188450f8622f4143828518b6083c07486ad039202e40f381770b31116e0da82290b9a22f444987c3124a11cc360825101ea169440588d9108a0bc422685b90c26096c22d8a0888e71694368877508270a14589841288b7211440587c50b9a169414085170a3e14742b0845b0bbe314c05c81e903da12dc036806f054a313c113445b84521e04486847305090bc62e6842900e20bc42ef852514061a9c10781c3050a286412741a191da06d42e6892503422362178c7750f021b044868251140e0a1a0d0c1b5034226f212dc3811811068611485cd0b4a092c14080d90f8a202c2dc844d0c16083413e88f9024e05040d083b50776096c23f8483075a22ac17882db07e610a420d837311ce17844f182b70b5e1dec41485170dea320c33441a1901616e4226860b0f86224c45e82290b9a1694125845b02b2123c107848b0a4a145c2ef87750d82093c0e188450aca08644148b6501721d3c0d08c58891f08a42e685a5050a27cc36886d312321b04490824f028a1784288840d12e62afc0fa823289171f0c44988bd0b4a104c239c20f0b9a1dd4360824f038607a4422445b8b9a169414386d10da61b5436089210cee05142ef85e106622afc0724433877223620bec02702ba100c49282870b2216142e586d10da61b6448c817d0e6208dc3908ac901a60d9a209c14b028a149a1fcc15302290cbe12f891480a7204c029832e86c3141c230435b91b2185c48343578a922a6a1a8c61506590c061c3828101b2213412c8257195a02d430a88d9101616e442281d7039e09241a880b1019607e401a802d0c2615242b28a8f1156271c16d84ff06010d4626f85b90162032c0fc8035005a184c2b286db11c213b445589c705b60c061f78301056e0cd419b85f0867b0d944f0835108dd0cbe3938366865b18342f78a97063730dc2f68517056d0c1628f82070ac90bf661b85ed0a2e282215bc323056d0ba630b8c2e85cb0dd41c942c38abe2a9a15bc01b0ca90ac6202811485370514480427f98c221120fcc3ed12fd06ae0c185a0834b1ea444987f5102d067e42282451021067612c80b106f2032a0c0c61b137905f64908145120a16942f085e314fa2d3c2e4832f0c7505162d281448297103433241458b9606aa031c063054612b43d184a88213051c5054033867a00ca03fc7ed04ca09843e787d30d8a1f52031c3fb16b9009e00280250122009c031814511c1018e0128091004e17d414080631142109463d884480c7009404885f5050231f40488027000a00942f883cf00fe03642fa82810296031c405825f108a213429d85431412018c12481090022074c359827f0102087c4d0414b8122009c00280250be20f3c03f8387108a14ec2a18a09018e202c0a982870da224644a9814b088e239c00384e10b220d820a5c5ad07d6276a0a2c2c5108a14fc5e88c6481230094002807f11da009c1c3814511b202442f982c50b5a24a43cf83eb0da21b4c21d83c103162464490887d07e6239c0ce85e3139a166c29289f5182e20a20a2c027004a00141e78091058a042c4f2884482170f3c2cf8495029623ca049c2c50a0a12d42cd80e08123009447688e10b46009c03f80c71016054c18d40638f8a0b9c2ce8c74804f009401388ce804b0914002807f01b2018c04983d30b6a26c416a82db004a208c048837b16561684070c49718e902460ae8827102e1e6440e8825188228fc24587470da21d5c3c484e717da2f8c1ad852f13910096002809307a616d41bd8b2b004a024441d818b0bd202f4163409180fe018c049800507a603642fa89b105b6038453582d506f616d410c8091127a213436885d31232254c14d4091988217d45358281043224f436886d50dae1b6448c895309161a9434a888f0f7e237c59f80650122022c58489e100c214943248842807f0f4c01f40e1860a235a049c063000a0f2c03f832d0f3a069446484fb0b5a086449e86d11232254c0854063804a00141ea862103b62f74031405791660e941608ba4804b01fc02b882b000a0f2c2da80d90bea0a040498c6b004a23441bd89b105aa0b6c0cf88e901c2238a049c057000a01fc06c802711a2024c0be405780ae00142fa8281028a067c0c0826104ca213438b800500fe03644d882db05aa0dec1e585b5018e201c40480e1980a2acc21d874d01c20eb20cfc62b10750606002807f01b20f2c02b814513620b6c1bd85b5033e060441188250fe2168c209419f818e05120cec15d050e1e7c36886d30876246449083ad139a24220c0c07f15ba060415b88088303060446a88df033e156a0c0c07f15ba168c14384130da229e446b41458bea) (ReplayFast.packedGroup 6 0x1f2c06c822d11d62c5427d82db079623942d384ef10920cf41508ad3101e01a6034859f15962e6429d80ff810e17c2074c029004e01640e488dc81bf00a40138a3280b31164014802711de226c46280e914561694122882d12b61b4436986d51232247449086770d4a052c60381450d121b8c06f88af05ae03fc58a88e5148213bc521858d00b103fe4758a6b09d2065c03e40df8432009c46287cb09e6015406f81ba81d300a401388ef0b6a2e5c26f8245105a03a42d285a711e223946178a0f101e0fd445740e9804e00a447785b501d222bc507855911ca23ac53584891092016447880f98bda17bc1d3853b0832231a02cc029004e226c46287cb12b614b402c86d3009a2cd4254870b1242034415c8c07053503a601480270432226c46287cb00aa0fd44078c2f11e2256c36986d5124219dc352814b180e05140dd868901bf064c0748a0a81370f6457d40598e821cec486877b0825013636886d31232248411b8591148500e62968ba28053013401480f902a600e41dc81b100b20f2c3d784fb0c2a00bc09880cd043209aa02cc4050772054c02c890b1036227c0af82870da21b4c36a8919120a19dc5698bad05410166202815300b100e6026809b005203e401380df145600e407f40df8f5e091416140598c0219b2026c09b005216d407c8153009a235c0db83b9080a1854607843b057d013604d80f902a606c402683b91046312c2748197050608bc36880df12320e52026c1b1013600a42da80f902a6013430a8c0f0876114c0e28405057d01360a980590262230444b88db09d208640cb840502be20d4135822f12361b440268595045624745f542c3914a0fd441142bf92b20a1a0e2c5ed186e31320dbc8d7039223a204dc0290b6a036430d809b076a1eb40db844d14fe2e820dbc0290b6a066407c81530136036401485b5076a1eb41c383fd030206da04dc09b005216d406c81c503e3186c2268ba1172e132461e41c5813600a42da81988363091401441998c3611344df8bd51879026e01480f902a60914098819907fa28f410c809b1159066607c815300b104c64158059881e0a1c0d889470da500a60cc80f9112622f43e18153004e0a1c36886d30daa1b6434389050cee1cc416186170866236432580eb12aa10242028859056202ac0988117143e0e441f08367005201620ccc0f903e223642028893117a1f0c2198153004e057c14386d10da61b5436c8687120a19dc39882b1022e0e4432580eb143e11a45ba8409004603441f0836700b31c7c38e87210dc2193431c8ba90d12196c15f8059038a06640c384ae83e303e416185b9089a30f40f882fc8587054c45e889311da103c14381b10da21b4c2c885850b92172c2e689190d0e248411b83f90296034c06889e7020107c620c85ee81370a0c4fe809a836f21342e681b185a60a1a0d6c015001e005c4888322834b100465541a18702114c26840f981f206840d2880b0c2a2b7440580f9050e1b6439885b5100a0ee456e83870bde30dc1f98435143e0f943fe87af181d069607c81a1050203640d28615049206840d280f90c2a23640ae82870db21cc436b86950daa19dc3698739120a1b4436089190f86224c219838701b206b464088e1036222ac0db85f10a4a07c40a78845109a322429d822914120f6c22985b907020fc407a80b504a20be44e3858511ce2da411a84e1121e25d20f8c04701d506de0ae891f123a22f41f98bd302be11a428681b711ce126427f82c2836f122427088f50bf106c60ae8a1f09da0fcc53081b6835b03e430a815d050e1b6439881ad1156141432185f1112212ca0d6c15d143e0fcc5808844834b03e42f785ed186e0fcc210852515c216d40d282450e0e08642778c4d02ba20d436b86d90d2a1cc42b985490c160ee453441a58b6a17bc21083f3186e17b40d288d50e4605741dc8517050e182c36c843b15b106962f78421186e17b44c78c54834303e430b8c2f1016058630b87f318720c9a07cc161101a225c3e381a10b6a069446d815d077207c410c8adb050e22b436886d30daa246448e87390d4a08b447484fb0796118416d80f9019a08cc531818d036206b402389f709b20c0c4718487055a3052142c4fb0796118416d80f9019a02d41198259031a181426b422d8432065c27489f5072a1604117822d0456034c2a98051186508be48b828283e305845db81a0834b16d412286f110c208a40bec82b0c3603645cb844d17420b5411788e304b629fc4744161834a16940d085b5070e03640b087ff03e220141dc817c83e3186c5d0822f0302201c10c884d0a5a27ca0b0c1a5034207c401cc1a90b4a16d40e48887116a312c178828509761b4436986d50dae246449086a50dda1a54603814b028a1be437282d902c20eec01c4161914a2dec1e587af09f603e40668233031a136430184d680730154279803902c20baa0e4c3b903910bc60d485a5110e22d43db8c4b11ae0a1427481970da21b4c36a891912421a944fa8c0702960514594822d045624020f8c1a1034a16d41c380d9030207c4426425b93ea2ecc55941f181b2186c5d0822f0b9a01145cb84df089a0f1c2d2802704320a1436886d30dae24644908695180e052c0a285e114860ca41f9888b155211ec1148311028e23e41aa89f50eaa07c41b784e2845f186c5c9822f05b9))) (q (ReplayFast.packedGroup 6 0x42e08580e91056060442685cd04c2064c4128a4308561e020c9c181109a03a4114810b00520f0c41585cd04c2205c40e80d90326208c0ae82870da21b4c06389190d8224843f8824f04a2039e07d80e68327186c5d08b93130a0b72073c40b0dbe178c11a85310a52039a0c0c0e90052042c0c0819e81c3038406380bd18ea250447d41818f3616d406c83c3018e02f463a81d30d6617dc13d80d7005d05e629c8ca682e31734426416187860d840bc814b85ba26c2085c009104203a6122802880a714b4465402980a6067c00488cf005220a406c810b109a097c1ae4053833e00244678029105203a430b88d902ba0a1c36886d30daa1b6448c86c10d0e19dc398814b109a08a41f585b906ba06042c285d716d208d411b80cd02e216e445e87c30bea00bc0b083b5078203d407588ab049a07d4029418184a2093c07a81c302c205f42f881ed07e6018408b417d8a8630720b8c0c9017a1d3c2d08a27093a31920b0c4530ab9052e06c810b818e032405e84430e9e228462b81d30b7209742fb80b5005e06841e082dc81d30024467819f0052037e6118b62805320a44768009119e17cc06f88e118a6168c246815300522364205814b0bc500a6004802900d1037e00488cf0be61f141ae815301be23640748093115503a62058153077a287c39a890d0ab5037e00488cf005203a414386d10da62464490810b05ba13e42498bc5186a037a085c505021626920afca670297248c2ad41318a5a179a08ec35f077a2a2c51c40f9877a22da074c8cf07d60efc42840df86b201a614386d10da624644908c3503a2177a023c3bf174d00a646780cd07d60efc4ca4009804e00244778027001200a4023886304c223c412f880f048a20b41978a2b0772057410c828b0daa19dc5d686a50da2247448c8adb115e16d4424889b118a036407488eb079613ec16d8068808f002401388ef0012009c06f880f01f2237420283b902a609144168adb043222bc14586d30daa1b6448286770e620e445d680eb08de0ab4023835504320a2c36a86a50da2247448c80270012226c46280e9157623aa07cc027001200a406f880f04ca23c44248a0501f1037e00480271092028406280b90e35026e50884b680df0dcc528405b84f2095c10386128013037c04d8009005201bc30a85ed0a4a17bc61c85b500b621343e6825f131e14ec0b087f1100e200456e821909de0f94145875b0c15037e04d800900de18542f78c390b6a0e1c06c811d0c2a1ebc06f843507ca303a08ec00900de16d41a8809b00b60e1c14080d904f218542f685ef1872037c0b8843506420f941f48a5f04ba06b40c1899d03b2078c0f081a7183202a206fc1f10331026e004806f0c2a17bc210811d022217b41f98c390b6a016c3838c4d02ba0ee410c828b0db21cc4234843b0636182a037c28900b7091404d800900de00a4405825f109a211422187c5070e03642dc80df133a088c02d81310a8628241c0845314be052c2f4860b181e131426781c082970e141f880cb04aa2a52098c5b9088617b41bc89b30c0e032c1c180af0b42264c17c89c707660bcc25c849e81bf16e4014835b1016211412f884d08b20e1c06c832d04b2095c18080b103f2073c10786130aca067416d85e90a860684504406f8012044404d828101b216e4422814f158e3224037860701be17a429d8a0907020fc405a813d05f60be413e82090261037e2f880c501bd01be64485b900de2f4c50485f10702114c0d0869f07e20b6c05a8adf05f60be41058131843e0702037c5b90f8a14ec2f880df00de300c0f68223043e147c04484550c25037e05c80870e9d026e0048029070e036406f884d04be211440582e90b7202e43e280c5163e021c2f88a270702114c537809a81bf002445583bb070e036406f880b06b6054c2028459108a0f641af866d13221cd4470864711ee192c16e80cd101621141ad835f132223844c781310c0e0eaa098c5b910162114221835b08b2092c1c380d904b202d4058835f060200bc0658991041e28241bc853d11c1037e088814e805f0e0422983ac8013002447680df109a08a4122882b043216d40be88db02ba2b6c145891b115a1b5447483cb0cee1ebc27d802f019a285a06fc8971182036406f88db02ba0ee4122882b04322b6c49e88ad0da21b5448c891d0cee1a945d680e9050a23a2074c219032e13a448d839518be06ec115805117d5037e2da838701b2060202cc5dd0b1a12aa004c0df0052098442685f3048a099438b80590052099406c8009100a1fe43ff8add0772100c10c815f127a1b4436a8919123a19dc1428bad12ae20245a284e9072a16541158bea801304c40148265001205741dc84030432057c49e86d10da61b5436c8919120a19dc3988bad163a03a2098c83f107205741dc84030432057c49e86d10da61b5448c89050cee2eb4074c2a11705037e0148261109a03642f985b5070e060202cc0290b6a09941c380d90302207c07480df0262016456d87fc80b3028406280588263002440240e985da00a202cc0b900b21bf206fc83f15b620da02cc40302ba1aa450586730cea19dc48c89050e5a2e0c1c88b1d056a0a82014c027005203a4478805911ba037c4168ac5115e05741dc82870daa19dc5d686d90e621b5c34a86a50da62414368891d123223bc2da889b118a) (q (ReplayFast.packedGroup 6 0x23744e28c390bda313420e88c90012123e12387e4891b090446c448b87820d42239c36300790f361e6833c88b7291c3978a7a813700640e980a10bed003e007809a81c3003c0704093801e024a165c00f0595028e00780a285cf003c17342c7801e0b1a22ac00f18e9112e0078b1e888b003c3b64415801e26e2155c00f05550c76007831c863f003c18f42a9801e0aa218ac00f06290c16007844a826f003c09b42a5801e2672100c00f040109c600782708113003c044429b85a60bf425a428385ae2c8a0a1c3c1075104be00782a70552036400487670e9e16d4022c3c30083050c1d740178806169427682b30a5a0a942c78593025d0056114891a801f003c3e2804500820f0c20a400f802a003c00b829b05061d72015c4bb0055087e25d8304808f087c02341c589760712051c0a3008d076e0ed8046888712ec2ab443394da011a215cc9d008d10865e4804688271a7402344018976266a11dc4bb0475033e067804687fb1d4c02343f9897631021fbc9c7008d0fd63fd8046874f2a9c023439d90aa011a1cccb99008d0e165a6804686f32b44023436f8f5e011a1b0ca6f008d0d6e4f4804686b3111402343519356011a19ec985008d068e0d18046865f132c02342db85b6011a196c563008d0c9e2af80468647126c023431b89761422180c4c9008d0bf627a804685f716dc02342f98b76011a179c4fb008d0bc627b8046808712ec02142ed89761592175c4dd008d0ba626a804685bb136402342d38926011a161c4bb05b90ac625d850a8537005c00a800f0ece002414d42a58566169c1db84030c6221b41c7429b8f4e09043e24283848e1f1212ac3fb05c9094624a8c6e846f0d9410d857880b31dfc39f8058845f311c50f41ff880626a20bac5cb03fd039e10c8834808f239c14d8875008e0a94466404781ce08dc3e0837b0b4205d4474804701c2210a0bac29b10ea009c47586150bde30e42f6841d0a322e7a023c8df053621d401388eb048e1fa402388d702ba08bc10c85a30a5a0954404840b02e9039e4738247053621d4158802711d6239c07388d7008f186c02340e7853621d43f4885d050623a42e68261045222ec44789290da21b4c48c86c11242093c12882c301ce2022161c29b04aa21d2141c843053621d401388eb11ce185415885ef0bda30e420e828285632334473829b10ea0a96004854e8537090447342898b960fdc2ee42858ba617f20a4c0d302920392141c53b173d09b620289a681370df41ce809a84d71cec1114255818e02fc46680090fd1093612889350bbd08de2da88e6845f00a43f4422d94222d0204dc59f06fe026c15442238b4614b427684a8812f056c028846f012e06f210fc5b7179108561f68a3a826b065c27484c081db03b40578134841307d441840578b3e127402b41b786460074009801b054a0aa41d241a78012036401488d311de058441641958aa60654261414b843606ea005c00b0c42069a005c00b0c2a069a005c14b0a061404005414b936a052c1228bdd0015052e4d2859f092a29dc618400b8296002c40a414b848e052a005c87110d2091c3eb83bd078616d402a89b105aa27e437986970c8e0e6452287f7001618ac0db42078a8214e418541f1881e2e3a0dbc73f0ec21dfc35e8459036e20c40f8887906be13cc435886510e61e4c29685a310de15e410d820704120fcc2ee85910b0a163425581891689082610782df033e080c0f74207840e08242a2833b033d08262d8851912bd081e19f8545018e25ba0f8c5ed0bde263c0fa853b14ee21cc21081f0836f20c41de8055040e29ec379864716b21bb439686e912a61b0448c887b18861e9c3d2886b10ca082442582290ba606dc1b88b6b059a17ec2fe886f01a2063c2a6843d111a27c40ad8bad123e2402103c21510f60ef402a81a901b20b7c3d2886505aa26c4437820710ea0b6464686e310e620c40c48187041218d442580d11131081e5c0884b040e20c210ac83110f6310c1de835f00aa13cc0d482df0f4e1e94435820910962e0443a81b710de223410a8a7b05de0b541598c98842b174c1148a230dd21bcc48c86c112a61aac1b88b69059a17ec2fe86c701a2063c2a6843d043627c20dbc0d905be26c41e1837b05aa06da104c5b501b20b7c103886f13620f0c1bd82dd0b8a131c2d04207911a1fdc05080c501721d220fac53b196907c64378ae30fed0786122881480031fdc131800083b302c412c414592820b22097c73d0bb9040610d821312e5023e2e4852b0bb900060aa83b9081e1694435886503a21cac237892b03b21c4c386868b0ef60ac408b8b71028a1784097808f0656172437f86530d0a0404000806683b30ee420785a503a22b4c43b815507721cac495843b081e19d40ec80cd01c907662da8373077211bc1d683cb06be21a20e8c5a5120a248455541c9848e1f8a0e2c257060a183208ec15d023907062a58214836f0b2c3748a7a8363009c46980090fdd06b61e985b51419069e2f785ed186e107429b830a833f0f0c5f2419d94a617b20ccc91d123215442748197125d03a6013826d1089011e1df844d06f6264c2dc8b2b008e03a44de860b12060504106808881d311342dc89bd0c16168413c851d099a1592014c009033e00a408580e91042064e30a8c390bda17bc29d841d14b906066448ab90bd9) (ReplayFast.packedGroup 6 0xc8c08c861308ea183208ccb8110f5029607f80b9018a1d2405f8381044e048408c80a5088e0fc2052c119023e04841c08321062e1f5c12685ef07e204e42298173095e02942da81ab03cd09361dc81470142212c43c85a50b9a100c43b85b501aa2e442ee8545055a1dfc24b84b50b8625da113c00501fe205405c80c50e920284425817710ca02fc3eb87a5070e089c1dc808710f216942e6840310ee08442c483771722177442782ad0ef61adc33a873b16d22dac40c86570c6a0e2c15a887310d2125c28084b4810f0284043824c844f205405c80c50e92028405f841b049a111c20d838106420c5c05c80c50e92089c24b832300560fc42a28690849b17643b24227817203143a48a5f10f6111c20d8381062e028442580bf043a21dc0ef83c7024a11f40368b8107fe0d3210ec5b510ed07f608f81fc842316942ed41fd82ca05ac04481cd18cd077e1f785a081ab047c0f780d503d903fe1c380fe825b125c191802b093a1a9c00e40ff8a4a02e40628749017e03fc43c852d10e62d04096833900ba0b1c43b412d968204b418b805d058e0922096c4970142077c042811b021e04b20efc885137504b600e8a2f0d4e0354092411b8d0207540fe81ed00da089a07fc0b9018a03fc3a440d5810a029415e40ab8122091443b4091817e01ec05c80c50012009c3ae87ef01221fb404389c50fd5024604880bf0012031405c875d01421f542d2821d0fa21734130852503be02ac35b89210bbd02ae114879113ea0c8c0c2818d046600141148261049a27cc09680ab042e084406a4091817e00240488009017e046c3f542bd839a022208dc2eb018a02e405f80090eba009c3f7811b0fda185404385ee8237002405087d50fa2009c3f781df03da048c08d41df8b9a098411481c30579046e0ef811b00e201b418681850b3e127400e845307e10c3611d81a3044d0bae05f8009018a02e43ae80a10faa07a40f781c3024617c43f682610b9a08743e88229057b093c360895c843b0024048c2450fd501ee3e98009106101e62dc844d07920ea2002c005117901de1b5816f003d001600288b10482091c03b4005800a227c45e807b00f20ef43644079917a091c45e87df00f2001444f805509e6001444f88bd00f60d2410e815d0991001645e86c9000a036445e8245103a024417582bd11710bae45e82c50a02032405e897d0d9d0af6272830c812322f41e985b506f60baa002c8bd00f600144608245103a131c43582190f2e0ca203dc09100f5011e1bd804705a60af2048c005117a129c24a809080f70014460834b068a01ec45c88bd07a20c3c26f852d0ae21d8c4868247048209143ef886b103a193c194c0c70ffd0c3e5c388bc812321ac04888c480f722f403d834b068e0f44122833d0b5e20740cb84c3123a1d5c1948219099101ee03d88b909da138445e839d113d01ee18784e900f50c3e1ad889f09e601ee03d881c861b0014460834b068e0d14296848c82870b6c0a1400580f60012184c9491659001640e8309000a22f41a58347068a090443582190b5e065c3a18576861313a4002407b848a22f203cc2451039001600288bc80ef21ac00487de800b00144628411113e0c3c186830900f601e403b89c50c2a0fcc12285ed103a149421888b109e6132c23387bb048221ac00483cd0fbd132e1dd86c888cf169c1598347068a216c2c98c1088630fcc187830d061201ec03c807706920d1c123842508621f7c2338b52899309044354005800a131c4354005800a1046263886b117a009c17988c5048e26d43ef83d30821131e12088bc898b10942f740638b46018a25dc5ad05950066179801881bb16bc06e40598a5a0162126c5cd049901962d68064888316b422043cd8c2a0f320cac4e903290a162d68284811f168c047445988b218a21ecc45907b105ce22c8172886f116421b443588b210d2257c4590c59120e22c862e88af116422b401f8906007a23ec47d003d1206240801e88ff11fc00f447b88f6007a242c485003d05be0b7801e82cb059400f416782ce007a223c447003d106e20d801e8833106400f4417882e007a1dfc3bf003d0f261e4801e878b0f1400f447788ee007a1b4c369003d0dae1b5801e889f113c00f447588ea007a228c451003d1126224801e889b113400f447188e2007a211c423003d10a6214801e884f109c00f416b82d6007a212c425003d12b630b801e894f189c00f449b8c3e007a1e3c3c7003d0f461e8801e82db05b400f44998c42007a24ac61b003d123e312801e879f0f3c00f42dd85f20b6c16e43d587aa007a246c48917bd104600488b0872f14941bc40198b6a0b6c1cc80190081088e15983970b26088a1ffc2f905d70b6c52d401f803e2362164c54905d50af652f82c8809b125c155401f891e007c46480090931007e24d849511aa09044388493003e208a025c265043214b42d1894d17461b4c36a84110e72248435284a90ee22cfc15e401f90e2007c10c84ef091a168c3db8887116a05dc063880515ba099414386d30daa248435283ff10be2904331804d167e012a24fc5b50646250404d44958786125424dc8dd004e12661208870892b125417e837b05a612d452f80470591125606c84990586125224cc501058a25f400f449586f616c452d4493835200a2246c8d9091a21c40138a2b11b6)))) (q (q (ReplayFast.packedGroup 6 0xd244228027068e21242da8811043205640d684f3043204720d6c349061a0d5a0acc349068e204410c8845001220f401385b510920d5c0748847106620dc0d6839d108227b44268159038903a62ec80e906fe20c4013834901b201ec41e8969068e204442285b510920d5c0ae89c5187217b41f9841d0a4a0e6438a88410a2e2cdc27785230c1620bc3e6843b01ce0afc5e386d1076a20dc48c8b5f03b50e6629b84a286ff09044224357908a09041ab837f108e168c4228831004e21241a480d900f620f41e885b50a5a11341bd83ad019a0f7c0a9826500d10dfe4228831004e0d2406c807b107a212424a84c486af21144188027109212541a480d900f620f41e885b5108206b419e82c3069b0dec0e4434b876e0d7c4b2835708c905ce0cb852d09de171c1a78b67123a1d1c1f987570f1205ca1a4c547108903a6422884701d22f321a3c027092621221a2c3d503b50d0e11e8828863f110c2d04315895a17bc2f6841915cd06de18f831d062a10dc0db43378b3631cc61441d1881e0742194c37f05510c660c78234861323c41848a2a85e723c416f84a109320bca184ca250cf20c24188c24703610c26143835f09da091c3f78055077a0c24379873505de291c15683f3033d0c2610c8308861f0864186c7630613243449e42f387a210941bd85ea8507034c06a80a10dca0a0a175c2bb0d361c2a174c08f166a17742c684a90e160ae40f242bd84e20a6215ac6790547308c5d785ee837306240dc4287848e1fbc0d88153018e203a126c53f0be22ebc1d1825084630bf416982e8829701440a542278a0a269210bc59f0731068654081a0839311341e383a882e7154457c857108760d5423d415982ba13a40cb82a5123624f4045859504561b4436a8919123a1a941198b2902e5029e0b3844f003d016e23f8335003d00ee41e803b119d014e16983850f0a12da025c261045215fa01dc03b0a4a17b4468805b10ae014c120886f04c20de411482450afe208201dc8cf0096060446785ed11a200ec467805b10ae08640ac80a713e5060610b88d10a8614ec3b58181100617bc20c88cf048e1f8c0aa81c909be016c42b8241048a21bc410825f043200545e382268393085c46885430a761dac0c088030bde10641f9805b10ae233c0e4815508c2228c1208a47061221ba10bc8cf042e00ec0acc1c900b6215c1148883048221bc13081590432256c4f986d10af624640b289f5046a008416982fd031a0b741fa4217842e0932113c2f31145040622f89750a96040210bc0a700b6215c13085cd0bbe1e0448688cf12b600ea0fcc31706421512082c2f905b62a0202dc24d00b60412058c4190bdd016e05888cf048a16c412088210c16016c4378549048e1f8c0cd880302a607e4465898f11a2099414386d11232247410b84df0b020bf210bcb8702f20bb416983cb08c507e6467819b100616c4120886f048a2084058860b0a9213bc0fc8265042d07e64678245104216c4120886f0432091c3f180b10c1615242fa88d103f208c44e2852508322fbc49e42178432256c29684ef17dd02c6113886f020a113405888d103f20f942f740b18162089c437843b042e097412c81d30c122c9c401855b04ca055c20586d30db20afc4908731076a178c235805306be228c50688ce8543059c0b78088849b21bc113c241119d085e4378105804e234a058c3ed0136041405841f991a217b461b853b0ed504160828226816302c40fc4159804e234c46785b50116056442b82a5042e0714126421784b20fb43074159804e234c46784931042085c0ac8015067a0a6c156836f078e1ec4451424d88260de42a0876a8463234454f85ec844f03143b340918832109c048421d87da115a100c37d082e23ca012c249004a20520a1c2f906f6050a0eac1d50a7607a2011c0230656019a0fec6d908761cc423541f7804e08640148848809709044374005800a012a080c0050201018e002806283cb001448041cd800a0a8a0d5c0051609068e00285a8830b00141504173800a2faa0b5c0050949058e002816282cb00145a24139800a25ca09bc00513a104b60028310824700143194121800a18ea08fc0050d11046e00286fe8233001432b40ff800a227206ac0050c79033e002898a815700140fb40a5800a27c2050c00513f50246013830a810f165411884c080e302fc03d80910156001440a80b9018a1d24050884b02ee219405f87d70f4a0e1c07f80a501aa021c43c85a50b9a01c41dc84030422213c5c885dd0b120ddc35b8675055a1dec5b48b6b103208b439d865710e60e2c31a4071817203143a480bf0fae028407f80d5070e021c43c80a510ee212c2e685a502320874067812d00e2075408d81e880e3028400e89bb00e2047a067c81501420484067801d06860cdc09282150902170423e40cf840e21cc050884b0632075424e8517030a16841b983c703ce01b409181a3019e02241a6844f08f9048e11480dc8243079408fc085021e049208cc815024610a418581d5093a270c0f681e7030a21cc28b820f031a08ec43380cf10d1035605280ff017203143a480bf0fae04641dc81470142212c06a81f5040e21e443985a50b9a100c108801710ee17741b988690efe0f2c2da89768233047c40a80b9018a1d24050884b02ca05ac04481cd03ce04dc10081fd0b36) (q (ReplayFast.packedGroup 6 0x19dc34a84870a5a168c2778005095215e402a82e301d506362538499031a009c4788a330b6a20b42e68261046a234c06180c7017a03243f7880f0e36193c1bd86d30b42248424b8a43081908d6253818d0932009c4788a33105a086414385a500e2203c20789d4831b1264253887910f6171c123818d046a11cc06380bd019211d43a48a43081a003c24b85b50b4108d65b8823180e21fda0c6c4a7045221ec2d6849910f2171c1fa87750ef624644a986ed06e22da411a85fb15fa2b3406685b5031a15241ac823110d211ec122840d10de20541e4c2b3079111ee186887a88eb09843bb4431886212ca239c1b110dd11b648487b883eb0cec19f83a4807f07d401f43df87be00fa025c04b007d0ad615a803e8337066c01f446b98f200fa0eac1d5007d06060c0803e85470a8c01f424d849a00fa233c49f007d026e04d803e801f003c01f4207840e00fa06dc0db007d0f861f0803e81bf037c01f417d82fa00fa217c42f007d05e60bc803e81c3038401f4193832600fa232cc25007d115e2ba803e88872e2c01f4441944e00fa218ca11007d10ae359803e882b105401f4427934200fa036c06d007d01ae035803e83c7078c01f41d783ae00fa1cac53b007d074e0e9803e83db07b401f41eb83d600fa112c543007d07a60f4803e83df07bc01f4087844a00fa041c9f5072a03340418086884b0614569441f936600fa209cb7d0bc9083610682ec87c3127434041cf839e00fa0f3c1e7007d048e09187510a690e662e786fa83eb17b42f7841903e908b6116803e86f32994236432b8b4200ac12e42c99232254c16685fb031a0b22146c98f007d08be24c85ef093208bc128cc23007d08be20c842718b907f629284b6835f0bc44ff408d84a200fa020ccbb08161f5c0ab8265043206bc3f18041076a0f4c04641af84ca055c14686d31242102c2f185250db21cc448285a5035e19b42c787dd0a022a0c25c40418fae09940ab8219051a1b4c490803f0816178c29286d90e62009c3f785b50bb207f411787dd008212c2117c2df06be11ac21d893905860de20fec5b5170e1404281833d0fba1f44161835f04320a340fe893883e7099429685a31746086465d411584ca102c1d8855a811b08bc3ee402382aa19ec322873101d6045c08a846908de0234011832b07c20e62099c57903e615c2094c953123210fc5ba8441025204ca208c3c706791036472802710e50f7e4d981ef00621d3a1dec419084e28221cbcb01007d0dde29f803e863b10ac01f42e9873a30ea173c041007d0b8619482e6858f0024163421380121f9a0dcc3230555052e0cb84ef0372052c2d1852d166a028410985530ae50886004803a836b16bc17041a189de0ba207dc221007d000e65d85b50fda0fcc00187e70b46068442680fb007d000e3f6807f0b6a0fcc01f80fb063a000a0d0c2610b9a06d42f04101877a05741ef404b819202f41d081b703a61dbc21b833f068207b2020c0410b6a03ec0018101018e012c0d0432584c22cb41d886d306f204ee4908c1e8097012c0ae83f3101a097c4a686d90e62291c456821901b20f4c00a83248097057406c83f304c2173407386d30db2248439885e1148e04ec1e9804b064b0dec1ff41a1818e040402085b501f6000c1f981a1048e01fc3f6831d80960e5c1ad41a180062fcc0d082c7848e1f9a0d0c2190a5a168c0d081e1848e1f3a0d0c26106ed04c63d888a6805300a43e841018082091408586b48083090422e85b101f6000c02081e081f711540e9876f0135010612082470fae21e4020887301f60f9420f87f704c6040429285e710d2032428080bd134a125c18e410186f204041618bc281f70904103837901f6040605e82c681f7091c16189b080830e6c12088790a5a17341f985a30bba1dd448e845d0b62091c3eb80c70fee098c098886900820f4c06480bd063a0d840d082d51565010612387d710f214b42e683f30b4617743be86950f021a2c3ba891d09de21943d287f7086e098c0aa8131064a21a41e980bd022a03dc07d810105b60102203c26104be1c121fac2470fad0f7e10c822e87bb168c0af43d5880e2d420c8c4910322214a1e6c15504da2e7407243cb880616942ee426b8566171c29686310bba164c135877a871f13c41dd82b3120a1ce45b0838e806f015427883bb0566285417786eb120a1ce45b08036871f00dc1c7407d8b5e246448e807c861f055426d81f6823b0c3c08e43c980aa13b41dd87b508e60bba1d8c6d10da624644908c0c8733194c08d437788160dda1bfcc2b007d0dde0ab8ba286b706d42f142e997b2117a141c48909d2065c2d786b70e8a1a8c47a814b03720a0c1ca42898806241439c89210f560a241744357832e162c0b9430d86f60c321a4c3bf12710d1e23783dd08d90c361df82ca857f0ef43f5421d816a0eca100caf303c907de20589a682b32eb4067413f879e080209ac13f0439018e05a8304806f164c1bb803700c503a621d847c80f7103458d403f908a0d2406c8159057e187403d883d07be0d240ac8845057e187441883471022036403d883d03ee0d5c0ae80e9108e0994205864f0f2e1b4436986d9123a248439885e3148e14942968837108200fc4e582d506b6121c09a42bf908a05640748357048211720e2c4e9076106b640c8b9d171105664228a1306ae) (ReplayFast.packedGroup 6 0x137c0128869073a28342008873000e0a0a01fc00b000618542f6839514ed00be00589c5048e16c40018005019202f4063803f048206dc1fa88790fee09140aa840b102a0094434837b07fe00bc4af4025804a291a01fc0c7000600141da83d304820fd443c87f710d20d7c122815503ee2054012cb9d1569002e01f800b0bde16f422a8003048200fc00585ef018e0e5c20685bd056a091c12280250022036c1be89410be20c8c0c185250aa22e040d0884d041e0cac12b8427027a2f3a005c241007e000c20e8a77041217b42de800b093a0e6c2d0400b8192090401f8003083a08242f685c1001616f453b82b5048e09140128005065210845c08046807f000c002803f048a031c061804b048220543fb83f510f20554205845d078616d42e2837b074a296c16a82f5009100fe1208003000a00fc06387f68093116c434403f87ea055443c840b08ba213443d8247188609140128b81073a0dec1e1886905961ca452340038006009c519882d000a01244788281007e031c407840b00fa21340af83250b46103203ec11508cd01260018027019202f438d804900af0df41cd80da8093000c0138281049a10342ec82a3061222bc1e980c9017a1c6c519882d0432091c14385b5000a16841918015008f213419580b5026a0eb2001c37b00050116064809b0651000e2da80030b41004e00d8013009100661ca82b6800716d402382470b3e00641c38005017a031c22a8497093a09140148057005e01141fc800300960b540ae884d080e065c03e896c80af17b44e2841d0881011e00c85b5000a185417380bd01861154017c3c30b3e0114161805708a612f40174019800a00642ec804705ce01fc14d839f067901fe03f8091018e201a048c0190bb2001402382e70b6a091c001810b043201fc174839d13da21340648467089610bc08e87fc80ff00642ec8005008e0b9c1238003021605741ce83f304ca01fc01cc5a3043200e2023c5b5008e085c426407f8202229a024c12f0eb9011e1238019000a01242da804705a601fa023c04707ba1f9a03fc29b05fa05e40a240478bb2042c1bd83c3033e0ffc156804702be168c0984049800a00642ec803f018e091c3e7810b08ce21341bd83c3033e0ffc156804713da04c200cc0490032097c03f80c7101901fe1c386150bda25a44e283950e0501264268467007f16d422a4019848e00643f68493007d006612382450032064a01fc247105600661e181a90b6a001401f861505ce1fb4051815d01ce1b5436c86770e620dec00c80f9115900fe2da8005073a2e1c26f8219007e25a43f6811d115900fe1ce8005019202f40dc803f101a1fb4456867d165900fe2f7839b17d1001e49087390b4612242968be7009100161208005092a091c00384c5045e088401f4007800a1254003803b00fe038424a83d1170e091418d849507a22e1c2d8834d089a0dec17b801f01da264a03fc005092a001c01d83d1170e091c2d8834d060211341bd86111326050405e80d6809308a42e682630cce17941b98bfa800f0904024800910f209141208009102a01fc4328247000a0384048800681c7052c11c40e1878e00142268247092a16c450682c303920eac059817a8123065c048874d0e8a247435f86ab0eae1ce40a582328123113424a85b108be1524305407f8b4a09040048245102a1e944328247000a12541a2841110d2001c22683c700fe1fdc2078037071e0d5433a8109003d01fe120807080930f1c12387ed048a1f4412087d7000a125402487e7067a01fc03887cf12b6103c1d84049848e1fb412382450fa209043eb852d00e21f3c207826506b5001e1098872800b001c1228247048201240138287036220b43f783d1018e2e1c40784df000a22bc070833d081a024417940e18b6a06c41618ae48123099402a802711360864296864f14621b5436b81890cee1a9434a81bb0af2038c1b180fe800b01240138007048e06c41e88b8709be031c40783870fde091441685b511360a1c12082df141a0d142068489000a131447840498b6a0f1c003824110f6024443c804901c221bc120840f04610386120886f048a20541fa887b048e03842068071067a28341618a5b0b3e02cc1c080cb040e31c20b9cb81109903862d2835703b621a41dd826a812317bc04883950339012612080070092131443c40498482031c3fb83d11886091440a887b000e0384206817300920e743ba818d061a21320c6c24110f6091440a800707a203842068173073a03240c682cf04060cec0f681d308a906361bd819f0842105c211830a81c309041228815067a2e04070884c8093171c1e880070a5a168c0b98a430bba098c1f9884d014603242d084670651001e24c84a7031a213411a887b10f2171c003886f07a216f41bd80e10b42103429685a3055217741f983a501460ab402442a9848a20543ba891d069e085e2338454800f1264253823510f216fc2e085bd18860e1c43d85c7048a205412380710fee2b3c10b840d0552168424382d309d2154449f87470f12001a154c59f016631cc1544217881e16942e388150a5a17743ba877b123a1c3439d834f044621a416d821707fd08d611a8387062108d6253818d109a0914013882d043216d424c88f111360a1c46980c7048e203c3f78265129a0dec07086d30daa1b5c2d0840d0e72))) (q (q (ReplayFast.packedGroup 6 0x10a08bc5870b1200ec15981168393005403c8348838b0004476415d82be0574044401380260c2a0e1c59b066e0e8c25a41c18ba6094c31b85fc837f0dec1df8079002a04c418241bb80da00fa09ec43b019a0fda086c1d70642119412b813d0219041e0e9809b020e09720dcc3bb00aa2dbc50541b7830200540ce41b180ca0562092c19d041a066a088c111086d032e08880ca80e70444039410d8222043201fc125007d06be214803e834f106c01f406d80da00fa062c0c5007d05a60b4803e817302e401f4107820e00fa081c103007d06862fa8458833f17d42b340458c2601120cec60b0089066e3078044832b183402241938c2201120c8c4510089063624d8044830712540224181864e01120bdc279008905b613d804482bf09dc022415d84ea01120abc4530089053e1968044829709cc02241458c0e01120a0c619008904ee30e8044826b0bec022413187822512097c5a50511001e2708006810716bc04141298b5a04a2095c001049100de2d38036824700041ef411d8b460e3a08dc5ad0619045e2d3899e822b168c605410b8b4e0baa084c5a5044504062d281f081f3169c16840598b460162040c405010103ce2d5819081e316bc49f40ef8b560712073c027034d038616981ae81bb14940c040db8b4a0952069c3bb1129030e000814e810b1064042400580020012060c001115502fe2248044816f00043f540b1885a11aa04ec4ad0089021624785ee8103055408b40438002233a00ac44d0089001600280c3119d001611f807d008a0014021817d002a12b40584015847e21dc021807d008a02044268989043200140be8c7707020d8405f801502ae00fa040c043047e01f4022800502fa31dc07780f303a609741f783ed132501e62dc8044808701e44268005008607e404d8c7680f30e1c0218c81047e21dc4c482190101001611f807d008a001463b81d30856107c0f6809d054900161c380431902238411f807d008a21dc4c4884d000a2d7c48c86d100f223b42f684ad165a021203ccb5f0d6e248411485cd01a601e2002c23f10ee21341c38043190201f40228989043202042f885ed095a31dc05f80f101e600141b0803f07ce04ac21a88ab066a0b6c17f408191da314c4f94043870e02042d288ed06ee0e5c021838505a6000c19c80c100b9020611f807d008a21dc4c4804305f60b4c10c80810a4a0ddc13f88ed13e621340ef8c77015f074c12e4081870e010c029823f016e21340408989070a02bc4558877043201f402280bf007e2b5418a89f311d902de0f681d318ed0206021838511560e1c029823f00fa011417d887704862624040825f010b02fc01f408190ee08a41258219094201f4022889303da07bc0e1808503f609f44ad86d10dae1b6436086950e62093c2e685d50bae23b4091831506620d2a021c23f10ee262406d884d16be246436886b70d8608a403e8045048602fc06080b7007e097c02181c3049e17344768b2d0629010e063823b0086020421340db8486030463b80b7092e074c21580c7040a010a03cc0dd04b60dcc16a807881a7169413081fe818f2a643a740b3878a111c00f40af89e622aa051c59d0b3e174c1644063888e018c1f84091800221da03fc00100fb009c43b407b818e00fa038c2c5027e08b2027c0011051012e1a3816a809305b401f4045800223ba020c26311f900fe000880a80730df4022403583aa06fc1f0402f818602f4064812f009d00b61bd848a8053099c366811a803b073c0f44013803a004a002c3a3006a2ffa001c377096d00061208003000200ec002807100520fd443287a50fee0ee42028155005a21e42d28245102a0094434883b08c20dbc43984df0a5a0a24141402d8006000401d8029000a0fd414688730bde01c43fb8247159e30dc2f6843507ce0a7c43485b5063e0dba014c247005200142da8003000200ec004807103621f3c3f685ed02ae0a3461c89c50a4a0e543f38c5d07ca182c2a482450fa20864277802e8053000c000803b00e200a40018001007600240f040298bb200140018001007600240388029058e091c020402988060024123803e8003000c0028247048200e430a80010fc60fd43f6807108061f3c020803f0fcd00060028003048216fc01c8615000223441228821005a21bc10c815d048e17040148803164e066c42689ed002a232c1698a5f086100a6437861511a20444014840b0196232c1928049109900b64378035018a200c014840b04ca193c46586d3027612e2000c0390c2a000c12382410b8216fc1228005001201c41dc881510ca1e9443c87f708061694000888d109a21a402480cb006a00b4181830705aa0b6c1aa85af09d209b41e687290e6a1cac069891d0c8e241442781950382206403d82550271012605780b317f2076201cc003048e09042e085bf0b7a091400281b1188621ec239881507ea01c41dc8acf0fee10140aa888d10d200e43a480af01660d441d789770aa213a40cb82d50e96130a01cc3b9006a00b4181830705aa0b6c1aa81c5177209b2000c009000100a60aa80d910de11cc013849300522a7c20582650071011e4348623115901063f680410f9d00fe0ab81f2805f2fbc145400b857627aa001c00b0b62000c002802f07e6031c1d0824107ea21943d2803f0fee012c1738879048a05544268b87102a) (ReplayFast.packedGroup 6 0x1cec48c88930bb2314c2778065071608dc59a81a3014208ca00bc02100860014000801f0186213411480730bb2001c62987c311261fac2e381f10b4e015c277802d1156005c33987370eae1dd459a838b0bba286c1fd805b071a0e245b6812103ca1c8406883710d6e1ae432e878901fa0d4c142405b800e009c0f88073071613bc2ec8c530b4e2cd411485c714461f0c44987eb003e16b406780950156058c35c8789162100b600382290b8e288c5c085ad03e200b435b86eb16d20f22016c9050e720f5a00fc001008e01cc00f807700b61fac3e18893000e16b420785c70bb2009c04881f10b4e13bc2ee87750ef6254c386873b021603e40848b3511560f1401680bb04b21514137833f0542020a02dc01f00e6011c3f580770f86224c00385ad081e171c013809103e2169c02d85dd09de1dd43c0877b123a254c345870d0e760d3c08580f902122cd403082f911560f1416d802d04b2020c23883a905220e0c091402d83e2001c48e834f12a616b407a80b5015a0ff41a8802d08760dcc1f1408384e229cc1b580e880b7007c039804700ee001c2d6840f0b8e17640108027012207c42d385dd0eea1e043bd891d12a61a2c386873b069e042445583c500c20204082843916ee016a040c3c508fe1214227836b082a0af2030c007004e02440a381670542105413781cf04b207ac07a80610225007e426807304c6103c02380070ba607c42d38001036e02042f2801f0eea22ac00bc919000e16b404c80168103000403980778bb2314a039c007004e024402fc00111da123c12883bd0bdd01061b8868f038100e60a88ae900ca052409c402d800e0e640f24021800e01fc11f807b004207c402f85a3008e001c277852d005a21341318041136e1dd421d8082805b000402f800703e214b401083cf0b8e168c2ec804700720fcc20b84230bba28243ba8465123a02d41a7802c807300e40648059074a074c1608077083e07b4043807280ef07e404d402180be01ec00381f10a5a168c010884d0082046c3ba402180020efc0108479082e026a02fc00111da123c262402181920b8401c81d3074a008410181ec80b303241704057800e00d403e4047800e009c01a8090805f011c455402b874e07cc16e820b033d00a64a98b42802f0b6c004c95312320a141b880a30279001e00381b7005200bc0f8800100ae002400b802b02aa102c06c80251156233c1f583c107fd00ae00081f1000e002401781b700ae00a400b88cf1126016442680390296095c01580790b4101662d1822900ee299a00bc155081613bc29680010f86224c2d183b9002e06b409788ab0cea1cac3ac807901ca03ac4958409019a10ec02f884d0296095c0228549043e15cc1fb81b306e601643888ad28053015c0db8009000200bc00381f100f6233c014806781862132014c28109de14b420180290e562e2435b85cd0796019c3bd4077832e16bc3ba87810ef61df448c86ab0e761a5407140678e760e2c0c2821080bf100c1dc884f0e562ff42d1826314ce2e6c0ba878105761a2c07b808106ce1b7403340298b461ce414e8028805f000447680570012050461b85ef04a217b4000800703e2017c50481b7005e037464083e509de0ee457188ab00da04d40cd815d011601dc3398675123224145b0842480ef0ee40aa80e5019a01da036c0790249015e0048035847a013a017c25118d217ba009c4050f560802004c091001201b408a800503f602c40178035002601e4058802f00ae00d404280e70b5e032400380ed109a2cb411486d112320f040ab846c81db00bc02b808501ce017c0f0832b028a02d409840e7858601e40ab821d0ab9021609a8432801302440db800900f6010a03bc1350702055c16d83b280db024400381b7022a06a400080698906039a02fc00101bd001e0038069031a0214000817d0bd900860fa8bb0803f168c20783bb0566104a003c007047a01a2003c07711da008400f80ed00d2017c4268229105207c403685af032e02a411c83cf000e1ada076c0cd037d02a616181c880db01a40c683bf00da108c20b808f811e282203bc24100d101b600a81bf01da11fa010c01f00023204476806903e2017c4268c530b9a098c467840f0bca1dec386873b002a01e40c68109004222aa02fc18d029605ec15082990322040a00fc07b00d2007c01bc01500f20634010c3c500ee05a200fc001105207c447681b700d2063401d8089109a08a400a80790f86224c02488ab003e066c034818d011200ec02481f102be057420a806d004206ec05c810f03f207ba010c08b077613bc29680d907e611dc08b811d01521adc02f802102c9007e00f847f06aa0fcc01b408982960222034c1ff040a00140ff8091022a07c40df80cd02c21fac47685a300f609940a98c5300d105860c18160840b027426241ff812207ee02181f7801206de00280b68053248401485e2822b0014095408f826a06da014c9210e72168c08a85dd011e0ae42e585cd005106b61dc81ac829b053421f89828323064420a41f38a32145c1d34195829606520b4c15d0335050e0a5819a8107247448c83c10106050a081c19304ae066c10f8134811305ec0818415011205a414c416d809202e42408215007d040e0b6810282f705ec1bf4103820609620f8c00111c10786215802e83b70e8c60941d58012)) (q (ReplayFast.packedGroup 6 0x32405e800700c220a423c804b067e04441f485a100f22e04057884c8023000400883430186213401b80179702000a008c23f06ba23b41a187eb05be000c061884d170213a411485cd0b5e065c20185a511261f0c03a81ad02ee004438487130e1a246448e86ab0ef62dac5b482390bba035405086e516520b5c2b684c280230ee452b837300f2026a006c0b90026031415540038002000c0088135001a027400c400d802e21dc00681f7119d005e00280030022003402d8039007e0054024802b08720cfc19c801680930634024402b8006004400a802a809305bc150815d029e064a01fc0030022063409a805b064202fc5bf819d0336053c0a5815f02ba035c1c083b301360774153806b082a079a01cc0030022063409a805b006600e40d7808e8073000c008801500b6000c00881350066012401540338092063405f81a7033612040ae809f03be00fa015c0110006063409a819d033612040c0815d06d22822008c00300fa00cc00280511052003446788ed00b61fac01588ab0022024c01c8017081e0ab402b403980fa000c0158011001a017402d809300a6005c0f78087066600e40d781da80730a540b64011805622ac02e805110521fac00688cf11da01f444983db00ca0044292803880cb0034467805110521fac02e802b11560eec02a884d00fa000c024801100ca22640668003034e031405c805b05f2111c1c081df076600fc19781e301450196006805b007901763f58051105223b42e3800d119e1694449805b005622ac1dd80c3081e015c1568083007217744e982e480af13cc1dd805507221c24389870f00ca191c33581b902a22d1a01cc3bb081e171c2d285ad0bba04044278775055e19d43c383990071014611e807c803317b42f78419003100ce24780948013079411583188007000c00688cf001207dc43b400991da08f40198829001a233c44987c300b606dc1dc80511156015444684f306be030c42680570f021dec3be877f0c8e1bb434a873116b229ec17782ad010604cc00440578b9a0d7c279805507721694201800d00b60f2c50d85250a52020c02982ad03de0bbc50a84150dd21bb42c48375024e2464396811f16d62e2408c40218042007c1568525170901460db8005026a0034467805b00a201cc02b80210a4a024c1568b7f0e9e032c5c8810702e100ce11e882911da0034467889300b600140db802b11560f64019888d00cd00ce1af84f300aa0ee42e385a5080600cc1e58083055a0bbc50a86e906e612ea019c4030eea1dec3bf89190e1a1cc41b882cd01a62e2407f400380b6000c04c80770672076a015c05700b601440154011801a016c00b8321062e00cc02e81ef03da004407d81dc8033089400c40ab82820252031c37d077e018a026c097002e025c1d185f0800f013400340a58386001a051c0c7000d01c60388006813725ec00340038006001a04cc31d000d025e1bb8006812b0a34003409384fe001a046c443000d022e2188006810b0234003408383fa001a03bc397000d01ce070800680df04fc0034061844e001a029c053000d016e1698006801f003c0034057870a001a028c2f1000d012e5a08006808f05e400340438126001a020c457000d00f62318006805b253c00340278316001a010c4b5000d007e2598006802f12dc0034013892e001a005c2c5000d002616c803d0dca056c38f8378800f0024021800700fe00041a1800d001623b45c0884d0192037c058828f04b2004c12b400b800e01fc000800b002e102c0f88c510685004e215844503ae2822006c37b05f210cc22a400b80f6010c004c001001a06dc0f88017008e2b8c45580070b5a055420283b90f86224c00985d304522e0451182db001219cc005818702b1004e00b8047036e00342028155000e07c457188ab004e16b41dc87c31126008400f81870052295400940298e121c4c32381b0802707c40c38189002e055420283b90b4e001c3d581a50726004c0b581cd0c72165c2a686af1446071c28a8158804f07c42d38017000e1cdc48e834f05f20b6c014401f805a009c642801e805b07c427785a715ea005c20283b9000e163452a84ab0e121c4c2978647007100a61dc87410e7e191c388873101ca0e4c23480cd00dd009e0f884ef002e0ee40038137003e1c2438980650c8e20640d5401f83e213bc2d38af5002e10141dc801f000e009c08587ab034a0e4c00981cd024204b42cb818f0d961ac451182690396008c0bf402183e2169c00b800715e600a4384400d836e03640038387004e024400f88ed0f86224c02380c3109a00341f98a9d052e17ba006c1f109de005c1dc8007004206240c3800d0f1e1e1c3c6878b0d7e24143988695015608dc1b2815b009500360f88021030e062400385d30452288c2d6801707322d0c01689190d820dc402080d1001900b60f88187031213bc00b83b90b4e001c38487570f5605ac31a82370355008600385ad002e0ee42e9814d0452288c0f884ef001624643608953059a0dc41cc8b43031e034443f80a500a2056c10d846f15de06f2005c0070b5a005c1dc85d3029a08a451181f109de169c35087090e521cdc04b87ab001604640d18137087a0db200fc001002e001c2e385d918a60f2c00b87810eea00143f583b9000e1dfc3988047080604a40f885a70ef61c343d5877d0d2a) (ReplayFast.packedGroup 5 0xa00240958001000606dc00681d50016010c0544001801200040d481b7001a07540038068801b0024048400b80fe002600280110002000c0068009001e06342d7800b05861fac455823d009e0ac40cb80550392005403c803b02860eec207884d045217341318bdb019a0ecc2cf83730046293a006c0010006003c004823d00160b0c0e480790562002c00680330081003e00780118012000405588ec801f000c0098011001e00ec2d28035032e002400580c1016e000427589a307b219cc33a8079120a2b4c1b985970b2606d2009c011001e00ec2d28403006a00641db835f000613ac0d48009001600040db8089001a0ac402a884d0b9a0082007c00300320d7c03d80350352002c00081b7057e0ac40074011800600d40d48009001604ec3f588ab05620044467888d0016003401e40118006002c004813b11560d7c01a81a905620afc3f5807b001f000c00588ab06f6002403c805505860c3c06683b302ae011c0468a0880130014004803500be003c0e280010fd6005c4468007119d003e0058281005e00b2004c23f000600d400c84e90aa206a400d85c70b56002c00081b700220ac43e1889300aa003c467803d0776103c24380f10e9a1d1432386bf120a24844278a7101b6034c50d85290011003e001800100160b0c1df84790192003c52d80130116029403140118022000a00dc01b081600d400c81b702aa009200dc019006a06a400185d90016000400681a10562007c292869300f600ea00cc0c100170004001800b003205042f685ef04a205f41f2806c8033000c0058097012a08f401481731051005e001803500232e040334007809a02f4064800680170904476800b003200da005c00b119e004420785a50032000c11e8829002e213427485510b8e0f1401387570eea177429280290036083c20a857706aa029a00dc029003a02040f4829903de107c0eb827100620d043a7836b0166006a00ec2a105260072014c28f052a07bc20f803103b21d3a013c003032e13a448e81990fb20c4c077400b803201bc00580290846009a014c019079e01c402c4027810a282200cc001000a0062011c525003d00664768019047a1fac41480030022233c0cb85af11261f0c013800300f2224c2748023109a052c0bd81d9021a0bb40ca8045052a048c0ab80928047000c1dc840b04c62dc452681d10efe164c3a280230a9612fa013c01100060ee42d281970b5e05540d684e90aa2009c07984bf00522ed2013c5c707721694205874d0e8a1d1c32389051242213c3c4814915e60f5434c401980060044005837b004e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3970,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1165 71),Z2340,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1606,Z2485,Z3445⟩,⟨(R Z625 u5 5),Z1867,Z2687,Z3689⟩,⟨(R u65 Z849 65),(R u121 (R u107 Z2102 107) 121),(R u57 Z2917 57),Z3879⟩⟩,⟨⟨⟨Z35,Z3990,Z35,Z35⟩,Z1210,Z2365,Z3302⟩,⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3508⟩,⟨(R u74 Z691 74),(R u101 Z1901 101),(R u101 Z2745 101),Z3754⟩,⟨Z947,(R u74 Z2156 74),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4011 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2398,Z3328⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4128,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1749,Z2618,Z3589⟩,⟨(R u71 Z748 71),(R u101 Z1940 101),Z2798,Z3783⟩,⟨(R Z1019 u82 82),(R u107 Z2251 107),(R u92 Z3097 92),Z3930⟩⟩,⟨⟨⟨Z247,Z4063,Z247,Z247⟩,Z1504,Z2442,Z3395⟩,⟨⟨Z564,(R Z4155 u60 60),Z564,Z564⟩,Z1825,(R u56 Z2648 56),Z3635⟩,⟨Z780,Z2029,Z2847,Z3831⟩,⟨Z1106,(R u37 Z2291 37),(R Z3181 u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3975,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1172 71),Z2344,Z3256⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1630 u31 31) u64 64),(R u57 Z2490 57),Z3456⟩,⟨Z641,(R u37 Z1873 37),(R Z2696 u120 120),Z3707⟩,⟨Z880,Z2118,(R u57 Z2921 57),Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2370,(R Z3311 u120 120)⟩,⟨⟨Z386,Z4109,Z386,Z386⟩,(R u101 (R u65 Z1703 65) 101),Z2562,Z3514⟩,⟨(R u7 Z710 7),(R u37 Z1907 37),(R u56 Z2755 56),Z3758⟩,⟨Z970,(R u107 Z2217 107),Z2999,Z3913⟩⟩,⟨⟨⟨Z152,(R Z4016 u22 22),Z152,Z152⟩,(R u92 (R Z1445 u91 91) 92),Z2411,Z3341⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4133,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1755,Z2626,Z3601⟩,⟨Z759,(R u37 (R u7 Z1973 7) 37),Z2806,Z3789⟩,⟨(R (R Z1046 u5 5) u22 22),(R u107 Z2256 107),(R u57 Z3110 57),Z3936⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4067,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R (R Z1522 u22 22) u26 26),(R Z2458 u64 64),Z3405⟩,⟨⟨(R Z571 u28 28),Z4160,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1841,(R u56 Z2654 56),Z3652⟩,⟨Z798,Z2052,(R u56 Z2860 56),Z3837⟩,⟨(R (R Z1124 u82 82) u94 94),(R u101 Z2311 101),Z3198,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1187,Z2349,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z340 7),Z4094,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1641,(R u57 Z2503 57),Z3471⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R u37 Z2710 37),Z3713⟩,⟨Z921,(R Z2139 u10 10),(R u57 Z2925 57),Z3895⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4002 u22 22),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u27 Z1355 27),Z2374,Z3317⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4114,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1724,(R Z2588 u122 122),Z3524⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),(R u56 Z2767 56),Z3762⟩,⟨Z980,(R u107 Z2221 107),(R u121 Z3026 121),Z3920⟩⟩,⟨⟨⟨Z158,Z4053,Z158,Z158⟩,(R Z1470 u31 31),Z2418,Z3372⟩,⟨⟨(R u27 Z496 27),Z4138,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1762,Z2636,Z3614⟩,⟨Z769,(R u101 (R u71 Z1999 71) 101),(R u56 Z2811 56),Z3810⟩,⟨Z1053,Z2261,(R u57 Z3117 57),Z3940⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1582,Z2464,Z3430⟩,⟨⟨(R u92 (R u74 Z586 74) 92),Z4167,(R u92 (R u74 Z586 74) 92),(R u92 (R u74 Z586 74) 92)⟩,Z1845,Z2663,Z3658⟩,⟨Z807,(R Z2061 u120 120),(R (R u56 Z2880 56) u64 64),Z3866⟩,⟨Z1129,(R Z2325 u125 125),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1200 56),Z2358,Z3294⟩,⟨⟨Z360,Z4100,Z360,Z360⟩,(R Z1656 u94 94),(R u121 Z2525 121),Z3496⟩,⟨(R u74 Z679 74),(R u101 Z1892 101),(R u101 Z2732 101),Z3746⟩,⟨(R u27 Z928 27),(R Z2143 u10 10),(R u57 Z2929 57),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4006 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u27 Z1365 27) u28 28),Z2380,Z3322⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4120,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1729,(R (R Z2593 u82 82) u122 122),Z3575⟩,⟨(R u71 Z740 71),(R u101 Z1936 101),Z2786,Z3776⟩,⟨(R Z994 u28 28),Z2236,(R u121 (R u107 Z3037 107) 121),Z3926⟩⟩,⟨⟨⟨Z164,Z4058,Z164,Z164⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2435,Z3385⟩,⟨⟨Z546,(R Z4150 u60 60),Z546,Z546⟩,(R Z1791 u43 43),Z2644,Z3618⟩,⟨Z775,(R u56 Z2023 56),Z2821,Z3827⟩,⟨(R Z1072 u69 69),Z2275,Z3158,Z3946⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4077,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1594,Z2473,Z3436⟩,⟨Z605,Z1852,Z2677,Z3665⟩,⟨(R u1 Z814 1),(R u57 Z2083 57),(R (R u56 Z2885 56) u64 64),Z3875⟩,⟨(R u7 Z1148 7),Z2333,(R Z3232 u64 64),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1167 71),Z2341,Z3245⟩,⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1627 u28 28) u31 31),Z2486,Z3446⟩,⟨Z628,Z1868,Z2688,Z3690⟩,⟨(R u65 Z856 65),(R u121 (R u107 Z2106 107) 121),(R u57 Z2918 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3992,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1220,Z2366,Z3303⟩,⟨⟨(R u71 Z367 71),Z4105,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2551,Z3509⟩,⟨(R u74 Z696 74),(R u101 (R Z1904 u69 69) 101),(R Z2748 u125 125),Z3755⟩,⟨Z956,(R u74 Z2161 74),(R u57 Z2951 57),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4012 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u90 Z1434 90) 92),(R Z2404 u43 43),Z3335⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4129,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1751,Z2619,Z3591⟩,⟨(R u71 Z749 71),(R u101 Z1941 101),Z2799,Z3784⟩,⟨Z1023,(R u107 Z2252 107),(R u92 Z3098 92),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z258,Z4064,Z258,Z258⟩,Z1510,Z2450,Z3397⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4156,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1829,Z2650,Z3644⟩,⟨Z782,(R u56 Z2030 56),Z2850,Z3832⟩,⟨Z1112,Z2299,(R Z3182 u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3977 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1174 71),Z2345,(R Z3258 u125 125)⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u57 Z2493 57),Z3458⟩,⟨Z644,(R u37 Z1875 37),(R Z2698 u120 120),Z3708⟩,⟨(R (R Z885 u22 22) u26 26),Z2122,(R u57 Z2922 57),Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u27 Z1250 27) 57),Z2371,(R Z3314 u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z4111 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u101 (R u65 Z1704 65) 101),Z2563,Z3515⟩,⟨(R u7 Z714 7),(R u37 Z1909 37),Z2758,Z3759⟩,⟨Z971,(R u107 Z2218 107),(R u57 Z3010 57),Z3914⟩⟩,⟨⟨⟨Z153,Z4050,Z153,Z153⟩,Z1447,Z2412,Z3351⟩,⟨⟨(R u74 Z488 74),Z4134,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1758,Z2630,Z3602⟩,⟨Z764,(R u37 (R u7 Z1974 7) 37),(R u56 Z2807 56),Z3791⟩,⟨(R (R Z1047 u5 5) u22 22),(R u107 Z2257 107),(R u57 Z3111 57),Z3937⟩⟩,⟨⟨⟨Z285,Z4068,Z285,Z285⟩,(R (R Z1525 u22 22) u26 26),(R Z2459 u64 64),Z3408⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4161,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1842,Z2657,Z3653⟩,⟨Z799,Z2055,(R u56 Z2862 56),Z3841⟩,⟨(R Z1126 u94 94),(R u101 Z2313 101),(R (R Z3205 u122 122) u125 125),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u56 Z1189 56),Z2351,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z4097 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1649 92),(R u121 Z2516 121),Z3475⟩,⟨(R Z674 u10 10),(R u101 Z1889 101),(R u37 Z2716 37),Z3715⟩,⟨(R u27 Z922 27),(R Z2140 u10 10),(R u57 Z2926 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4003 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2375,Z3318⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4115,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1726,(R (R Z2589 u82 82) u122 122),Z3525⟩,⟨(R Z728 u31 31),(R u101 Z1932 101),Z2770,Z3763⟩,⟨Z982,(R u107 Z2222 107),(R u121 Z3027 121),Z3921⟩⟩,⟨⟨⟨Z159,Z4054,Z159,Z159⟩,(R Z1473 u31 31),(R u107 Z2420 107),Z3380⟩,⟨⟨(R u27 Z499 27),Z4139,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1763,Z2641,Z3615⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),(R u56 Z2813 56),Z3823⟩,⟨Z1054,Z2263,(R u57 Z3118 57),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4073,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1583,Z2469,Z3432⟩,⟨(R u92 (R u74 Z588 74) 92),Z1846,(R u56 Z2666 56),Z3660⟩,⟨Z809,Z2064,(R (R u56 Z2881 56) u64 64),Z3868⟩,⟨(R u7 Z1139 7),Z2329,(R (R Z3210 u94 94) u122 122),(R Z3961 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3987,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 Z1201 56),Z2359,Z3296⟩,⟨⟨(R u71 Z361 71),Z4101,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1659,(R u121 Z2529 121),Z3500⟩,⟨(R u74 Z683 74),(R u101 Z1895 101),(R u101 Z2736 101),Z3750⟩,⟨(R u27 Z932 27),(R u74 Z2150 74),(R u121 Z2936 121),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4007 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u27 Z1366 27) u28 28) u31 31),Z2382,Z3324⟩,⟨⟨(R u74 Z473 74),Z4122,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1732,Z2594,Z3577⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z2788,Z3778⟩,⟨(R Z995 u28 28),Z2238,(R u121 (R u107 Z3039 107) 121),Z3927⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R (R Z1497 u94 94) u125 125),Z2437,Z3386⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R u107 Z1799 107),Z2645,Z3619⟩,⟨Z776,(R u56 Z2025 56),Z2824,Z3828⟩,⟨(R Z1073 u69 69),Z2276,Z3168,Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1595,Z2482,Z3437⟩,⟨Z609,Z1853,Z2681,Z3666⟩,⟨(R u1 Z817 1),(R u121 (R u107 Z2093 107) 121),(R u57 Z2914 57),Z3876⟩,⟨(R u71 Z1158 71),Z2335,(R (R Z3233 u31 31) u64 64),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3973,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),Z2342,Z3246⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2487,Z3449⟩,⟨Z631,Z1869,Z2689,Z3691⟩,⟨(R (R Z859 u82 82) u89 89),(R u121 Z2109 121),(R u57 Z2919 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3993,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1222,Z2367,Z3306⟩,⟨⟨(R u71 Z368 71),Z4107,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2559,Z3510⟩,⟨(R Z702 u94 94),Z1905,Z2753,Z3756⟩,⟨(R Z964 u91 91),(R Z2164 u122 122),(R u57 Z2952 57),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u22 22) u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u90 Z1435 90) 92),(R Z2408 u43 43),Z3337⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4130,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1752,Z2621,Z3596⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1962 7) 37),(R Z2800 u120 120),Z3786⟩,⟨Z1036,(R u107 Z2254 107),(R Z3099 u122 122),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z262,Z4065,Z262,Z262⟩,Z1516,(R Z2456 u64 64),Z3401⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4157,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1831,Z2651,Z3645⟩,⟨Z788,(R u56 Z2031 56),(R Z2855 u120 120),Z3833⟩,⟨Z1118,(R u101 Z2304 101),Z3183,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),Z2346,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z335 7),Z4092,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1632 u28 28) u64 64),(R u57 Z2497 57),Z3467⟩,⟨(R Z647 u69 69),(R u37 Z1879 37),Z2700,Z3710⟩,⟨Z917,Z2128,(R u57 Z2923 57),Z3885⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3998,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u57 (R u27 Z1251 27) 57),Z2372,(R Z3315 u120 120)⟩,⟨⟨(R Z410 u10 10),Z4112,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1712,Z2565,Z3519⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),(R u56 Z2764 56),Z3760⟩,⟨Z973,(R u107 Z2219 107),(R u57 (R u27 Z3012 27) 57),Z3916⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R Z1468 u31 31),(R u107 Z2414 107),Z3353⟩,⟨⟨Z493,Z4135,Z493,Z493⟩,Z1760,Z2632,Z3604⟩,⟨Z765,(R u101 (R u71 Z1988 71) 101),(R u56 Z2808 56),Z3792⟩,⟨Z1050,(R u107 Z2259 107),(R u57 Z3112 57),Z3938⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,(R (R Z1526 u22 22) u26 26),(R Z2460 u64 64),Z3424⟩,⟨⟨(R u74 Z573 74),(R Z4165 u60 60),(R u74 Z573 74),(R u74 Z573 74)⟩,Z1843,(R u56 Z2659 56),Z3654⟩,⟨Z800,(R Z2058 u120 120),(R u56 Z2863 56),Z3854⟩,⟨(R (R Z1127 u82 82) u94 94),(R u101 Z2317 101),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1191 56),Z2353,Z3291⟩,⟨⟨(R u7 Z343 7),(R Z4098 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1650 92),(R u121 Z2519 121),Z3477⟩,⟨(R Z675 u10 10),(R u101 Z1890 101),Z2722,Z3733⟩,⟨Z924,(R Z2141 u10 10),(R u57 Z2927 57),Z3897⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4004 u22 22),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R (R u27 Z1363 27) u28 28) u31 31),Z2377,Z3319⟩,⟨⟨(R u65 Z424 65),Z4118,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1727,(R (R Z2591 u82 82) u122 122),Z3572⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),(R Z2778 u22 22),Z3764⟩,⟨(R Z991 u28 28),Z2223,(R u121 (R u107 Z3028 107) 121),Z3922⟩⟩,⟨⟨⟨Z161,Z4055,Z161,Z161⟩,Z1487,(R u107 Z2427 107),Z3382⟩,⟨⟨(R Z515 u43 43),Z4147,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1765,Z2642,Z3616⟩,⟨Z771,Z2011,(R u56 Z2815 56),Z3824⟩,⟨Z1056,Z2266,(R u57 Z3123 57),Z3944⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1588,Z2471,Z3433⟩,⟨Z599,Z1847,Z2675,Z3661⟩,⟨Z810,(R u57 Z2070 57),(R (R u56 Z2883 56) u64 64),Z3873⟩,⟨(R u7 Z1141 7),Z2330,Z3211,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3988,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u56 Z1202 56),Z2361,Z3297⟩,⟨⟨(R u71 Z363 71),Z4102,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3503⟩,⟨(R u74 Z685 74),(R u101 Z1898 101),(R u101 Z2738 101),Z3752⟩,⟨(R u27 Z935 27),(R u74 Z2152 74),(R u121 Z2937 121),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4008 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u90 Z1431 90) 92),Z2385,Z3325⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4126 u60 60),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1734,Z2615,Z3578⟩,⟨(R u71 Z745 71),(R u101 Z1938 101),Z2796,Z3780⟩,⟨(R Z996 u28 28),Z2241,(R u92 Z3085 92),Z3928⟩⟩,⟨⟨⟨Z188,Z4060,Z188,Z188⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2439,Z3388⟩,⟨⟨Z553,Z4152,Z553,Z553⟩,Z1814,Z2646,Z3620⟩,⟨Z777,(R u56 Z2027 56),Z2832,Z3829⟩,⟨(R Z1075 u69 69),(R u37 Z2278 37),(R Z3179 u64 64),Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1600 u91 91),Z2483,Z3439⟩,⟨Z611,Z1865,Z2682,Z3668⟩,⟨(R u1 Z823 1),(R u121 Z2096 121),(R u57 Z2915 57),Z3877⟩,⟨(R u71 Z1161 71),Z2336,(R (R Z3234 u31 31) u64 64),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3974,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),Z2343,Z3247⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2488,Z3452⟩,⟨Z635,Z1870,Z2693,Z3696⟩,⟨Z868,Z2117,(R u57 Z2920 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1233 u120 120),Z2369,Z3309⟩,⟨⟨(R u71 Z370 71),Z4108,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2560,Z3512⟩,⟨Z705,(R u37 Z1906 37),(R u56 Z2754 56),Z3757⟩,⟨(R Z968 u91 91),(R u107 Z2209 107),(R u57 Z2954 57),Z3910⟩⟩,⟨⟨⟨Z141,(R Z4015 u22 22),Z141,Z141⟩,(R u92 (R u90 Z1436 90) 92),(R u107 Z2409 107),Z3339⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4131,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1754,Z2623,Z3599⟩,⟨Z758,(R u37 (R u7 Z1971 7) 37),(R Z2802 u120 120),Z3787⟩,⟨(R (R Z1044 u5 5) u22 22),(R u107 Z2255 107),(R u57 Z3106 57),Z3935⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4066,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R Z1521 u22 22) u26 26),Z2457,Z3403⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z4159 u60 60),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,Z1839,(R u56 Z2653 56),Z3651⟩,⟨Z794,Z2033,(R Z2856 u120 120),Z3835⟩,⟨(R (R Z1123 u82 82) u94 94),(R u101 Z2307 101),(R Z3184 u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2348,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z338 7),Z4093,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1639 92),(R u57 Z2499 57),Z3469⟩,⟨(R Z651 u69 69),(R u37 Z1880 37),(R u37 Z2703 37),Z3712⟩,⟨(R u27 Z919 27),Z2138,(R u57 Z2924 57),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4001 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1254 57),Z2373,(R Z3316 u120 120)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4113,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1723,Z2567,Z3521⟩,⟨(R u7 Z720 7),(R u37 Z1911 37),(R u56 Z2765 56),Z3761⟩,⟨Z974,(R u107 Z2220 107),(R u57 (R u27 Z3014 27) 57),Z3919⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,(R Z1469 u31 31),(R u107 Z2415 107),Z3359⟩,⟨⟨Z494,(R Z4137 u60 60),Z494,Z494⟩,Z1761,Z2633,Z3613⟩,⟨Z768,(R u101 (R u71 Z1997 71) 101),(R u56 Z2810 56),Z3808⟩,⟨Z1051,Z2260,(R u57 Z3116 57),Z3939⟩⟩,⟨⟨⟨Z290,Z4070,Z290,Z290⟩,Z1581,(R Z2461 u64 64),Z3427⟩,⟨⟨(R u92 (R u74 Z575 74) 92),(R Z4166 u60 60),(R u92 (R u74 Z575 74) 92),(R u92 (R u74 Z575 74) 92)⟩,Z1844,(R u56 Z2660 56),Z3656⟩,⟨Z804,(R Z2060 u120 120),(R u56 Z2869 56),Z3861⟩,⟨(R (R Z1128 u82 82) u94 94),(R u101 Z2320 101),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1199,Z2356,Z3293⟩,⟨⟨(R u7 Z344 7),Z4099,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1651 92),(R u121 Z2523 121),Z3485⟩,⟨(R Z678 u10 10),(R u101 Z1891 101),(R u101 Z2729 101),Z3743⟩,⟨(R u27 Z926 27),(R Z2142 u10 10),(R u57 Z2928 57),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4005 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u27 Z1364 27) u28 28) u31 31),Z2379,Z3321⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4119,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1728,(R (R Z2592 u82 82) u122 122),Z3574⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),Z2784,Z3775⟩,⟨(R Z992 u28 28),Z2234,(R u121 Z3036 121),Z3925⟩⟩,⟨⟨⟨Z163,Z4056,Z163,Z163⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2432,Z3384⟩,⟨⟨(R Z540 u91 91),Z4148,(R Z540 u91 91),(R Z540 u91 91)⟩,(R Z1787 u43 43),Z2643,Z3617⟩,⟨Z774,Z2022,Z2817,Z3826⟩,⟨Z1058,Z2267,(R u57 Z3124 57),Z3945⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4076 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1589,Z2472,Z3434⟩,⟨Z602,Z1850,Z2676,Z3663⟩,⟨Z811,(R u57 Z2074 57),(R (R u56 Z2884 56) u64 64),Z3874⟩,⟨(R u7 Z1145 7),Z2332,Z3225,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3989,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1209,Z2362,Z3300⟩,⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2537,Z3505⟩,⟨(R u74 Z689 74),(R u101 Z1899 101),(R u101 Z2742 101),Z3753⟩,⟨Z940,Z2154,(R u121 Z2942 121),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u90 Z1432 90) 92),Z2392,Z3327⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4127 u60 60),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1735,Z2616,Z3579⟩,⟨(R u71 Z746 71),(R u101 Z1939 101),Z2797,Z3782⟩,⟨(R u92 Z1001 92),(R u107 Z2250 107),(R u92 Z3096 92),Z3929⟩⟩,⟨⟨⟨Z191,(R Z4062 u60 60),Z191,Z191⟩,Z1503,Z2440,Z3390⟩,⟨⟨Z555,Z4153,Z555,Z555⟩,Z1818,Z2647,Z3632⟩,⟨Z778,(R u56 Z2028 56),Z2843,Z3830⟩,⟨Z1105,(R u37 Z2285 37),(R Z3180 u64 64),Z3949⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4080,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1604 u91 91),Z2484,Z3443⟩,⟨(R Z621 u5 5),Z1866,Z2683,Z3670⟩,⟨Z833,(R u121 Z2100 121),(R u57 Z2916 57),Z3878⟩,⟨(R u71 Z1163 71),Z2339,(R (R Z3235 u31 31) u64 64),Z3969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
