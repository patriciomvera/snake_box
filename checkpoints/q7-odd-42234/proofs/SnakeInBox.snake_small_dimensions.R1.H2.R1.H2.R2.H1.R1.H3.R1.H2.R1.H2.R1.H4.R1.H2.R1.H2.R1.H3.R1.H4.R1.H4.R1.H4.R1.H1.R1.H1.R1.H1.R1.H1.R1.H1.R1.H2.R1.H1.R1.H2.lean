import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2477597 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007735) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 819217) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 4353854987594686316566)) (node (node (lf 1695879) (lf 563017031415988284) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 138550679928886) (lf 129204361732267) (lf 129204361732267)) (lf 105015911309471) (lf 139103053766861)) (node (node (lf 84023517546404981246148614) (lf 3211543) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 139653681234026) (lf 1466419) (lf 1466419)) (lf 97926681115943859833552900) (lf 56631493189671)) (node (node (lf 10805813397) (lf 15436128358) (lf 10805813397) (lf 10805813397)) (lf 66524279136309) (lf 5302214727) (lf 1941613))) (node (node (node (lf 172037) (lf 8121131109) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 105563317338136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557187741) (lf 48933972287513)) (node (node (lf 1812111379) (lf 572024230805094462) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 119859653066816) (lf 7315267629) (lf 7315267629)) (lf 2398355985748246003744) (lf 8523603999)) (node (node (lf 88520954929301) (lf 3178809) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 98531217785703672605851654) (lf 1071984270166999206)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 5436465225) (lf 139104127639757))) (node (node (node (lf 1122313) (lf 7986798679) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 116559507521576) (lf 57727649128487) (lf 57727649128487)) (lf 9298023808194401697948) (lf 122610379350227)) (node (node (lf 29138736029715) (lf 141304358969537) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 14227783764) (lf 7449485359) (lf 7449485359)) (lf 141300197728433) (lf 51683221241936)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 120410282221763) (lf 7047258185)) (node (node (lf 4362346521) (lf 819207) (lf 4362346521) (lf 4362346521)) (lf 101716973658265) (lf 14698586323) (lf 69826438324327))) (node (node (node (lf 1417349) (lf 140754200232120) (lf 1417349) (lf 1417349)) (node (lf 97318121808009) (lf 12080414772) (lf 97318121808009) (lf 97318121808009)) (lf 69823216705591) (lf 1810525)) (node (node (lf 117110136348821) (lf 3211529) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 126458467762266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15235326147) (lf 15772475619)) (node (node (lf 837756402579759250) (lf 12214902838) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091763) (lf 7315628109) (lf 59930564976683)) (node (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 119311307530389) (lf 7449976881)))) (node (node (node (node (lf 1204357) (lf 1007715) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 15704342545) (lf 810740302977712260) (lf 810740302977712260)) (lf 68723570860077) (lf 66526426882133)) (node (node (lf 927837191354318982) (lf 141304224653533) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833775) (lf 1135028616763703500)) (node (node (lf 711652314142883974) (lf 3277083) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187603) (lf 954875284410613892) (lf 4353927054535982366758)) (node (node (lf 14832345237) (lf 16644087928) (lf 14832345237) (lf 14832345237)) (lf 31339772715033) (lf 14027448523) (lf 7315742765))) (node (node (node (lf 1220741) (lf 8389566549) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 119856968712216) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021045) (lf 8120901657)) (node (node (lf 5570224147) (lf 4686022498755334094910) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 136352327729216) (lf 11879686315) (lf 11879686315)) (lf 292766964886405152) (lf 69825364418639)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286613) (lf 126457663250566) (lf 1908841)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 663625) (lf 130307833036972))) (node (node (node (lf 79791760605864921497911300) (lf 545000433883349080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174995301750325284) (lf 126455112319016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1564735) (lf 121510733439131)) (node (node (lf 46732801155093) (lf 141304291852480) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 128657088397396) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545760) (lf 51682952740896)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 6936804533563976614036) (lf 129206509461699) (lf 57731139051561)) (node (node (lf 106113677893785) (lf 15704342535) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 14698569875) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 8389615723) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 138550545711156) (lf 128105521225897) (lf 128105521225897)) (lf 69823216672799) (lf 6241869853)) (node (node (lf 7822230220957885309060) (lf 3244301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 139652607492186) (lf 3288703017) (lf 3288703017)) (lf 14161633475) (lf 15772442787)) (node (node (lf 981886983952621714) (lf 12885991488) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841255) (lf 15906480331) (lf 130307900334283)) (node (node (lf 15235113123) (lf 12482723857) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 119311307415701) (lf 7315529777)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 16912449553) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311925) (lf 5973401625)) (node (node (lf 401425) (lf 140754468831452) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588751548574) (lf 1135028616360984732)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 47833655337027) (lf 131407277777095)) (node (node (lf 2214846487) (lf 17046741118) (lf 2214846487) (lf 2214846487)) (lf 35737953542169) (lf 13893198023) (lf 8389501029))) (node (node (node (lf 73735) (lf 7852433461) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 136349643374616) (lf 127005875298467) (lf 127005875298467)) (lf 106115557138589) (lf 14564360344)) (node (node (lf 14161191059) (lf 140203773386943) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 704584) (lf 11879686309) (lf 11879686309)) (lf 141300197744829) (lf 139652943790286)) (node (node (lf 119307817394325) (lf 3227975) (lf 119307817394325) (lf 119307817394325)) (lf 4279914871868140961812) (lf 3837319124235667931144) (lf 57731273498665)) (node (node (lf 14966841503) (lf 589831) (lf 14966841503) (lf 14966841503)) (lf 106115288719513) (lf 1728595) (lf 8523735147))) (node (node (node (lf 237585) (lf 545000433077911608) (lf 237585) (lf 237585)) (node (lf 3837174995301750308872) (lf 139649252048936) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956091) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 3195139) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14630469718) (lf 12819243183) (lf 12819243183)) (lf 1597507) (lf 7181475939)) (node (node (lf 120407194837147) (lf 1187973) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 864779649611399312) (lf 16912449543) (lf 864779649611399312) (lf 864779649611399312)) (lf 9150449853405433594024) (lf 51132995510293) (lf 140203773485231))) (node (node (node (lf 647185) (lf 8523833435) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 12214403126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 6241820749)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (node (lf 97318524526761) (lf 16912449636) (lf 97318524526761) (lf 97318524526761)) (lf 55530236715075) (lf 4280131071041755430980)) (node (node (lf 4093911069) (lf 14228168788) (lf 4093911069) (lf 4093911069)) (lf 855785096552530070) (lf 14832738501) (lf 131407411962027)) (node (node (lf 55528088969251) (lf 589841) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221098) (lf 972894631594852500) (lf 60480387940400)))) (node (node (node (node (lf 1597603) (lf 1859763) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 92369177608216) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 5973385289)) (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 139650460008506) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1581121) (lf 6376054863)) (node (node (lf 3246879176145877778452) (lf 3195179) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12550856883) (lf 56630687899719) (lf 131407143526567)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 16040714439) (lf 8389500973))) (node (node (node (lf 1122439) (lf 8121147447) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 100066832859176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 139100905971885) (lf 4501428942933745877066)) (node (node (lf 12013756563) (lf 1153061708313116862) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 15704342600) (lf 15906218149) (lf 15906218149)) (lf 141300197744817) (lf 6376104025)) (node (node (lf 6789122479188201341064) (lf 3309923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 12175328519692063703115) (lf 66527500755017)) (node (node (lf 4362346527) (lf 704519) (lf 4362346527) (lf 4362346527)) (lf 136901614297241) (lf 5704933395) (lf 7449927759))) (node (node (node (lf 1286289) (lf 141303956054201) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 12080185396) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956079) (lf 999920078253867162)) (node (node (lf 117110136283283) (lf 3293443) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 16643981398) (lf 16040452267) (lf 16040452267)) (lf 3615931174303144902723) (lf 6913024067)) (node (node (lf 102815008776339) (lf 11275378728) (lf 102815008776339) (lf 102815008776339)) (lf 4353710855362368127014) (lf 6241787981) (lf 136355080093864)) (node (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 4501284810151336230938) (lf 4280040988602572242964) (lf 1144045712696983726))) (node (node (node (lf 1433745) (lf 8255135803) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 12214632502) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 8389369885)) (node (node (lf 47832446984211) (lf 3195157) (lf 47832446984211) (lf 47832446984211)) (node (lf 797232803100295312) (lf 138553901154406) (lf 797232803100295312) (lf 797232803100295312)) (lf 55530505183301) (lf 4280131069392286416932)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 55528894308389) (lf 704529) (lf 55528894308389) (lf 55528894308389)) (lf 855786745484361882) (lf 3468384250458863616022) (lf 1007733))))) (node (node (node (node (node (lf 155655) (lf 974947) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 1187940) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504365) (lf 1777753)) (node (node (lf 1433759) (lf 563017030879117372) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 139650191573046) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866551) (lf 139103053766813)) (node (node (lf 100615582834835) (lf 3227927) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 138555109113976) (lf 3691421747) (lf 3691421747)) (lf 117111747289283) (lf 4353927054535982596166)) (node (node (lf 12684894365) (lf 15704342533) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 6375989319) (lf 7315742821))) (node (node (node (lf 303109) (lf 8121131093) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 10201137176) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472891) (lf 66526426865689)) (node (node (lf 3422724115) (lf 572024230804963390) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 12885721152) (lf 4094009381) (lf 4094009381)) (lf 292768064666533936) (lf 52232909938767)) (node (node (lf 84122774184073) (lf 3211577) (lf 84122774184073) (lf 84122774184073)) (lf 6863008549520194945170) (lf 127007486173379) (lf 1044962122311188646)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 94300641405253634983526424) (lf 663631) (lf 139104127639725))) (node (node (node (lf 40134926082057) (lf 7986798647) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 11274993704) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808194401632412) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 141304224751809) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 141300197728417) (lf 423388948413939744)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 129206375243971) (lf 7047258153)) (node (node (lf 87045020344130017658339344) (lf 1106020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614280873) (lf 14295916739) (lf 69826438324303))) (node (node (node (lf 1679493) (lf 136904768684216) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 126455917625396) (lf 128104984289445) (lf 128104984289445)) (lf 69823216705583) (lf 6241869909)) (node (node (lf 6641530511650192507012) (lf 3227913) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 13624729795) (lf 15504007363)) (node (node (lf 981871590655615122) (lf 12482723845) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107957927) (lf 14027432139) (lf 131407546245347)) (node (node (lf 12013854883) (lf 12080783412) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 121510330785941) (lf 7449944145)))) (node (node (node (node (lf 1335429) (lf 1007699) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 15704662122) (lf 810742502000967812) (lf 810742502000967812)) (lf 68723570860061) (lf 48934106603545)) (node (node (lf 1187857) (lf 141304224653501) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 12482953274) (lf 129204361715875) (lf 129204361715875)) (lf 140200551833759) (lf 995415378645057692)) (node (node (lf 819738705199775878) (lf 3178785) (lf 819738705199775878) (lf 819738705199775878)) (lf 3959873587) (lf 116561924366468) (lf 131407277777123)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 66524279136297) (lf 14027448519) (lf 68726792478821))) (node (node (node (lf 1351813) (lf 8389566517) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 10201366552) (lf 127005875314855) (lf 127005875314855)) (lf 139100906021037) (lf 66526426767385)) (node (node (lf 10134659219) (lf 141304358887647) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 138551351017536) (lf 11611234469) (lf 11611234469)) (lf 106115691421881) (lf 69825364418591)) (node (node (lf 119307280507017) (lf 3178821) (lf 119307280507017) (lf 119307280507017)) (lf 31339638464533) (lf 44535120453701) (lf 7047274597)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 114912791199888) (lf 138554371571884))) (node (node (node (lf 6198790635083801870468) (lf 545000433883349048) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837138962656239321096) (lf 128654135607336) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356244535) (lf 121510733373595)) (node (node (lf 46732801187861) (lf 141304157634752) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595480224) (lf 50583441113120)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 129207314800843) (lf 8121032777)) (node (node (lf 725166411895472272) (lf 15704580202) (lf 725166411895472272) (lf 725166411895472272)) (lf 136902151184537) (lf 981901281160872082) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 8389615707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 139650057355316) (lf 128104984289417) (lf 128104984289417)) (lf 96111964126363120197550110) (lf 68725718605909)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (node (lf 4362477613) (lf 15435874404) (lf 4362477613) (lf 4362477613)) (lf 15235375299) (lf 1053968771877191842)) (node (node (lf 1286173) (lf 589829) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 14027432133) (lf 130307900334251)) (node (node (lf 8338730055520019054755) (lf 12483436602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 121510330671253) (lf 60480388137040)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 16912621692) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 66526426882121)) (node (node (lf 663569) (lf 140754468831420) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371810785588751483038) (lf 1826911)) (node (node (lf 18143619768329) (lf 3211559) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 56629748359235) (lf 131407277777063)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 66524816023605) (lf 14966972619) (lf 7315693645))) (node (node (node (lf 188423) (lf 8523817079) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472885) (lf 16644776088)) (node (node (lf 10403111059) (lf 140754603065566) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 14630469704) (lf 12685025453) (lf 12685025453)) (lf 106115691389089) (lf 122610177917086)) (node (node (lf 119307280490633) (lf 3342663) (lf 119307280490633) (lf 119307280490633)) (lf 4279896855820162596884) (lf 3837319128084159971336) (lf 8121032807)) (node (node (lf 8191210140627843104918) (lf 1105992) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184567) (lf 5839167571) (lf 7449960527))) (node (node (node (lf 368657) (lf 544999333566283832) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 100067638165556) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211759) (lf 120410684874907)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 819286) (lf 16040468655) (lf 16040468655)) (lf 4765294659) (lf 6778806339)) (node (node (lf 102814874558611) (lf 10200743941) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 1053962173398221003) (lf 136904835915945)) (node (node (lf 1335331) (lf 16912539772) (lf 1335331) (lf 1335331)) (lf 9150449853405433495704) (lf 4280059004650550607940) (lf 140203773452495))) (node (node (node (lf 385055) (lf 8523833403) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 116560447045686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 8389369941)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 17046683748) (lf 106114751783085) (lf 106114751783085)) (lf 46734412128323) (lf 4280131071041755430948)) (node (node (lf 6241394717) (lf 704517) (lf 6241394717) (lf 6241394717)) (lf 828762948696850582) (lf 15906480325) (lf 131407411765419)) (node (node (lf 55528894275619) (lf 1187912) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221082) (lf 990909030104334484) (lf 60480119504944)))) (node (node (node (node (lf 873787397950718084) (lf 1728691) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 98966247473176) (lf 56628003266595) (lf 56628003266595)) (lf 95509714830349899919622172) (lf 8120901717)) (node (node (lf 1712273) (lf 69826975227999) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 12885491776) (lf 1417261) (lf 1417261)) (lf 35738356260897) (lf 8523604055)) (node (node (lf 3246879172297385738248) (lf 3309867) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12282388643) (lf 56630687883331) (lf 127008828350631)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 16040845519) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 8523800679) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139100905971869) (lf 4501428942933745877018)) (node (node (lf 14161240211) (lf 140203706269886) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 16643981384) (lf 15906349229) (lf 15906349229)) (lf 141300197744801) (lf 6376103969)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740181) (lf 113813212455107) (lf 66527500754985)) (node (node (lf 35736342732825) (lf 1106006) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703145) (lf 6107619411) (lf 7449927727))) (node (node (node (lf 1417361) (lf 136904835801273) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 116560312827956) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956063) (lf 999920078253801626)) (node (node (lf 99516339658901) (lf 3326211) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 16912449622) (lf 12819226791) (lf 12819226791)) (lf 13356277955) (lf 6913024035)) (node (node (lf 120407194820755) (lf 12080021509) (lf 120407194820755) (lf 120407194820755)) (lf 4353710855362368126998) (lf 7315529805) (lf 16644907176)) (node (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 4501275802401721630746) (lf 4280059004650550493204) (lf 1076488969238724782))) (node (node (node (lf 1695889) (lf 2072701) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 126456051843126) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117039) (lf 121510733455565)) (node (node (lf 47832447049751) (lf 3227925) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544912) (lf 139653412798566) (lf 864788446912544912) (lf 864788446912544912)) (lf 55531042054213) (lf 4280131071041755185188)) (node (node (lf 10537361557) (lf 819205) (lf 10537361557) (lf 10537361557)) (lf 35737953558581) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 55528894341157) (lf 1187926) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 4353854988144777773078) (lf 958563))))) (node (node (node (node (node (lf 548883) (lf 974931) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 15435874321) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504349) (lf 5973401685)) (node (node (lf 1695903) (lf 4612235521360850026556) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 105565599039546) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866543) (lf 139103053717709)) (node (node (lf 100615985504407) (lf 3277079) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (lf 112163408068740) (lf 4353927054535982596134)) (node (node (lf 14832378013) (lf 15704563818) (lf 14832378013) (lf 14832378013)) (lf 35737953558553) (lf 7449731143) (lf 8389501035))) (node (node (node (lf 565253) (lf 8121131061) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 116558433779736) (lf 127004935774371) (lf 127004935774371)) (lf 103916399665325) (lf 8120901705)) (node (node (lf 5570207763) (lf 572024230268092478) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 126456722931776) (lf 7315234853) (lf 7315234853)) (lf 292768064666533920) (lf 69825364451415)) (node (node (lf 101715094462613) (lf 3309885) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 113263053914246) (lf 1071984270166769830)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 94300641436780481776779288) (lf 5436448841) (lf 138554371817676))) (node (node (node (lf 79790579942186610048679940) (lf 7986667575) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 119858042454056) (lf 26940786647049) (lf 26940786647049)) (lf 9298010295745849426076) (lf 122610379350171)) (node (node (lf 46732801122323) (lf 141304291885304) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 14227898452) (lf 7449468971) (lf 7449468971)) (lf 7121298999747529801888) (lf 51683221241888)) (node (node (lf 50031738724379) (lf 57349) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 129207314784459) (lf 66527500738633)) (node (node (lf 106113677910173) (lf 15435874311) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280857) (lf 14295916691) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 1153058409375531192) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 128654940913716) (lf 128105521160357) (lf 128105521160357)) (lf 69823216705567) (lf 6241869901)) (node (node (lf 7822122132367603810436) (lf 3178765) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 136354072559706) (lf 3288719401) (lf 3288719401)) (lf 14161600707) (lf 15504007331)) (node (node (lf 981886983952629915) (lf 12483338298) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091751) (lf 13758980293) (lf 131407546245323)) (node (node (lf 15235080355) (lf 12214255633) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 121510599237829) (lf 7449944113)))) (node (node (node (node (lf 1597573) (lf 1007667) (lf 1597573) (lf 1597573)) (node (lf 810742502202318980) (lf 16643981329) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738221977645) (lf 5973401673)) (node (node (lf 139273) (lf 141304224522429) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 7084410014100092207262) (lf 1135028616763703452)) (node (node (lf 819742003801809030) (lf 3211553) (lf 819742003801809030) (lf 819742003801809030)) (lf 3691405347) (lf 1630279) (lf 128108608643271)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136281) (lf 14966989007) (lf 68726792478797))) (node (node (node (lf 1613957) (lf 7852564565) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 126454038577176) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 136903762026649)) (node (node (lf 10403094675) (lf 141304358887615) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 139650862661696) (lf 12684992683) (lf 12684992683)) (lf 106115691421873) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3227973) (lf 119309428007063) (lf 119309428007063)) (lf 2213861519564692815892) (lf 3837319128084159971396) (lf 66527500755045)) (node (node (lf 12819095703) (lf 12885426183) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 14027440272) (lf 1957999))) (node (node (node (lf 684626317392527492) (lf 545000433883217976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3837174991453258285064) (lf 136350717116456) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356244527) (lf 122610245066955)) (node (node (lf 83418980732527781374738436) (lf 3162371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 9445602264933327044768) (lf 1859683)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 129207314768067) (lf 8121032745)) (node (node (lf 864779649745649808) (lf 16643981319) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614182553) (lf 1744981) (lf 131407411994799))) (node (node (node (lf 253969) (lf 8389615675) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405495) (lf 68725718605901)) (node (node (lf 30238247673875) (lf 3293453) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362477609) (lf 15704342628) (lf 4362477609) (lf 4362477609)) (lf 8338874188302428700867) (lf 57731139018789)) (node (node (lf 2214830107) (lf 1089608) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 14832771277) (lf 130307900137643)) (node (node (lf 1351717) (lf 12885426193) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 990910679573217476) (lf 60480388137008)))) (node (node (node (node (lf 1335443) (lf 4501537042519412064306) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 17046683665) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 48934106505241)) (node (node (lf 1187977) (lf 140754468700348) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9371810785588483047582) (lf 6376087639)) (node (node (lf 48930482233367) (lf 3309863) (lf 48930482233367) (lf 48930482233367)) (lf 12148170915) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 6375612447) (lf 1105937) (lf 6375612447) (lf 6375612447)) (lf 31339638497305) (lf 16040714443) (lf 7315693613))) (node (node (node (lf 319495) (lf 8121147495) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 139648178307096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139101174472877) (lf 136354006204568)) (node (node (lf 12013723795) (lf 140754603065534) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 819272) (lf 15906250925) (lf 15906250925)) (lf 141300197744825) (lf 139652943790238)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (lf 4279914870218672078868) (lf 3837319128084159954952) (lf 7047274569)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 6107603027) (lf 7449960495))) (node (node (node (lf 630801) (lf 141303956185305) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 102266661453876) (lf 101716168335525) (lf 101716168335525)) (lf 35738356211743) (lf 999920078253867210)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 15435874390) (lf 11745452199) (lf 11745452199)) (lf 6644359235) (lf 6778806307)) (node (node (lf 120407060603027) (lf 10201636888) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 1679437) (lf 16644907238)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 1531963) (lf 3394597273064513765396) (lf 140203773452463))) (node (node (node (lf 9961593105864873607174) (lf 8255266907) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 12214517814) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 6241820701)) (node (node (lf 47832447000599) (lf 3260687) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 128658296356966) (lf 106114751783081) (lf 106114751783081)) (lf 55531042021443) (lf 3984965149814424109092)) (node (node (lf 4093878293) (lf 1089622) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 15906611405) (lf 129207851638955)) (node (node (lf 29140078370853) (lf 14227767313) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 990910679573102740) (lf 59380607877168)))) (node (node (node (node (lf 1089541) (lf 15168323762) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 100065759117336) (lf 56628540137507) (lf 56628540137507)) (lf 106115557187765) (lf 5973385241)) (node (node (lf 1204243) (lf 69826438225983) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 116561118134336) (lf 3288703013) (lf 3288703013)) (lf 35738356162593) (lf 6376054815)) (node (node (lf 3246879176145877778440) (lf 3178801) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12282388627) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 3468267126628559306774) (lf 11274616839) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023593) (lf 8781650092566125297862) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 8523800663) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (lf 7084401006900703232156) (lf 4501428942933745811482)) (node (node (lf 7748434236364146507923) (lf 141304359002361) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 16912449608) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115557171361) (lf 6376071201)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 2214830105) (lf 14630469639) (lf 2214830105) (lf 2214830105)) (lf 106115288703129) (lf 5839151171) (lf 8523735119))) (node (node (node (lf 1679505) (lf 140754200363224) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 12080300084) (lf 128105521160359) (lf 128105521160359)) (lf 34638576148527) (lf 990912328639266970)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 17046683734) (lf 16040452263) (lf 16040452263)) (lf 13624713411) (lf 7181459491)) (node (node (lf 120409073901723) (lf 12080685108) (lf 120409073901723) (lf 120409073901723)) (lf 4353683833214512447510) (lf 6241755205) (lf 1925227)) (node (node (lf 12013838499) (lf 11274616849) (lf 12013838499) (lf 12013838499)) (lf 105016045559987) (lf 121510599237843) (lf 1144045712696787118))) (node (node (node (lf 1302663) (lf 563017031416119388) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 128655075131446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117023) (lf 139103053766869)) (node (node (lf 84022336846697872777953286) (lf 3277077) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864788446912512144) (lf 136355146301546) (lf 864788446912512144) (lf 864788446912512144)) (lf 55531042086981) (lf 1892455)) (node (node (lf 12684861595) (lf 1089636) (lf 12684861595) (lf 12684861595)) (lf 31339772813353) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 88253503491431971867082756) (lf 14630469649) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026805) (lf 4353827965996922093590) (lf 958547))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 974899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 774711505958748292) (lf 15436226662) (lf 774711505958748292) (lf 774711505958748292)) (lf 68723570860085) (lf 48934106603593)) (node (node (lf 1695919) (lf 563013732344234044) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 12482838586) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866527) (lf 139103053717661)) (node (node (lf 100615985488019) (lf 3195163) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 139654889193596) (lf 3557187619) (lf 3557187619)) (lf 116561454579844) (lf 4353900032388126785574)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 66524816023607) (lf 7449862223) (lf 7315742797))) (node (node (node (lf 1122437) (lf 8389566565) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 10201251864) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 5973286937)) (node (node (lf 1812127763) (lf 572022031244836926) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 128655746220096) (lf 7315365933) (lf 7315365933)) (lf 292768064398032928) (lf 52232909938719)) (node (node (lf 119307280507029) (lf 3277119) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286629) (lf 126457193447558) (lf 1071983720075411622)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 106115288719541) (lf 663629) (lf 138554371817644))) (node (node (node (lf 79791760533807327459983364) (lf 2039929) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 11275108392) (lf 31338833158153) (lf 31338833158153)) (lf 9298023808193998979228) (lf 121510733439179)) (node (node (lf 29139004497941) (lf 141304291885248) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 9445602264933595545776) (lf 51683221176352)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 120410416439491) (lf 66527500738601)) (node (node (lf 106113677910169) (lf 15436144742) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 14698569923) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 8523849851) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 136351522422836) (lf 128104447385737) (lf 128104447385737)) (lf 69823216672815) (lf 8389369947)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477615) (lf 138553095848026) (lf 4362477615) (lf 4362477615)) (lf 15235342531) (lf 15772442819)) (node (node (lf 981886983818403986) (lf 12885426181) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 14832738507) (lf 131407546245291)) (node (node (lf 12013887651) (lf 12215001142) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 121510599237781) (lf 7449747505)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 8120901719)) (node (node (lf 270353) (lf 139104127525053) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 12483067962) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751548590) (lf 1135028616763637916)) (node (node (lf 819742003734659206) (lf 3277089) (lf 819742003734659206) (lf 819742003734659206)) (lf 3691405331) (lf 43435608825923) (lf 128108608643239)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 35737953542185) (lf 16040730831) (lf 68726792478765))) (node (node (node (lf 1105927) (lf 7852564533) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138605) (lf 16644776148)) (node (node (lf 12013707411) (lf 141304358756543) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 14227767368) (lf 15906218155) (lf 15906218155)) (lf 106115691421857) (lf 140202699612319)) (node (node (lf 88520954912905) (lf 3162439) (lf 88520954912905) (lf 88520954912905)) (lf 4279914871868140961828) (lf 3246987285079943315464) (lf 57731273498697)) (node (node (lf 14966579351) (lf 12886007872) (lf 14966579351) (lf 14966579351)) (lf 106115288719529) (lf 14027423888) (lf 7449960551))) (node (node (node (lf 756683911430455428) (lf 4464643554372395663416) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3837174995301750325256) (lf 138549740404776) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356244511) (lf 122610245066907)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 9445602263833815416992) (lf 6913040483)) (node (node (lf 102815008792731) (lf 1089553) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 981897982156300482) (lf 7047028777)) (node (node (lf 864779649745617040) (lf 16644104312) (lf 864779649745617040) (lf 864779649745617040)) (lf 7084382990303170461848) (lf 46734814781461) (lf 140203773485263))) (node (node (node (lf 385041) (lf 8523833451) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 3162383) (lf 47830433718291) (lf 47830433718291)) (node (lf 91880723694654925561987088) (lf 16643981412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1613893) (lf 59930162274341)) (node (node (lf 2214830101) (lf 14227767301) (lf 2214830101) (lf 2214830101)) (lf 855785096552530086) (lf 15906513101) (lf 131407411962059)) (node (node (lf 29139809902627) (lf 12886089792) (lf 29139809902627) (lf 29139809902627)) (lf 102816351084699) (lf 990910679573217428) (lf 495455339618631728)))) (node (node (node (node (lf 1597587) (lf 1859795) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 66526426882073)) (node (node (lf 1319057) (lf 139104060407996) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9371806279240076607646) (lf 8523604059)) (node (node (lf 18143619751945) (lf 3162411) (lf 18143619751945) (lf 18143619751945)) (lf 12148170899) (lf 56630151028807) (lf 131407143526599)) (node (node (lf 4228112411) (lf 1187975) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 14966972615) (lf 8389501005))) (node (node (node (lf 581639) (lf 8121147479) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139101174472861) (lf 1794139)) (node (node (lf 14161207443) (lf 140754602934462) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 15435874376) (lf 12684992677) (lf 12684992677)) (lf 106115691323553) (lf 139652943691934)) (node (node (lf 119307817394313) (lf 3318163) (lf 119307817394313) (lf 119307817394313)) (lf 4279914871868140847124) (lf 1663051) (lf 7047274537)) (node (node (lf 2214846489) (lf 14228185172) (lf 2214846489) (lf 2214846489)) (lf 136901614297257) (lf 5704933443) (lf 8523735143))) (node (node (node (lf 9887797121271134814212) (lf 141303956185273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 105565196386356) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956087) (lf 8191345281055680184474)) (node (node (lf 117108525670547) (lf 3260675) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15704342614) (lf 12819226795) (lf 12819226795)) (lf 6644392003) (lf 7181492323)) (node (node (lf 120409073885339) (lf 11274616837) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930775) (lf 5436448837) (lf 15638249640)) (node (node (lf 6644080675) (lf 17046757502) (lf 6644080675) (lf 6644080675)) (lf 4501284810151336230954) (lf 4280059004650550607892) (lf 1144045712696983758))) (node (node (node (lf 1302673) (lf 8255266875) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 119858981978166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 8389369933)) (node (node (lf 47830836371475) (lf 3326223) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 46734412161093) (lf 4280113054993776934948)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 855784546461073558) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 55528357437477) (lf 14228267092) (lf 55528357437477) (lf 55528357437477)) (lf 846779546229620890) (lf 4353854988144777773126) (lf 974965)))) (node (node (node (node (lf 73733) (lf 8389599349) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 102264782405656) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187757) (lf 66526426865737)) (node (node (lf 1543675923) (lf 572024230805094494) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 12885606464) (lf 4094042157) (lf 4094042157)) (lf 35737953509409) (lf 8523604047)) (node (node (lf 3246879176145877762056) (lf 3211569) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12550824099) (lf 98530627489893313900199942) (lf 1071984270166999238)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 1712209) (lf 110016824868412175078228012))) (node (node (node (lf 1630343) (lf 8523800631) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 11274879016) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697964) (lf 4501428942383386017818)) (node (node (lf 1220629) (lf 141304359002305) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 17046683720) (lf 1433647) (lf 1433647)) (lf 141300197728441) (lf 6241787937)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 129206509478091) (lf 8121032805)) (node (node (lf 4362346525) (lf 14630838362) (lf 4362346525) (lf 4362346525)) (lf 136902151184565) (lf 5839151123) (lf 8523735087))) (node (node (node (lf 1286277) (lf 140754200363192) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 119858847760436) (lf 128104447402121) (lf 128104447402121)) (lf 34638576148511) (lf 999919527894007962)) (node (node (lf 117110136316053) (lf 3178761) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 14630551642) (lf 16040583343) (lf 16040583343)) (lf 14161584323) (lf 106993846205060452603936802)) (node (node (lf 120409073868947) (lf 12214255621) (lf 120409073868947) (lf 120409073868947)) (lf 4353710855362368028694) (lf 7315497029) (lf 59930565173291)) (node (node (lf 15235063971) (lf 11275477032) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 119311307530437) (lf 1144045712428351662))) (node (node (node (lf 1433735) (lf 563017031416119356) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 136351656640566) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309487) (lf 121510733455517)) (node (node (lf 84023517438318590189256710) (lf 3162391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864788446778294416) (lf 138554169589866) (lf 864788446778294416) (lf 864788446778294416)) (lf 97926681079912863791333380) (lf 61029808365607)) (node (node (lf 14832345243) (lf 15435874309) (lf 14832345243) (lf 14832345243)) (lf 31339772813337) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 95119098552483) (lf 14630920282) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026797) (lf 4353854988144777674774) (lf 958515))))))
set_option maxRecDepth 524288 in
private def p2477597 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23da298cc3501d625cc07a895f0a621bec5ba895b17ae0de41c883950fd2259a5ebc95f17ce2dd637d8c11075a307c4c58b7518a6259c60c8479185d2dd66088bc305b6008400f811f036a070461589668df720343fc802300422f744b386fb12b60e4419946fb97ba259c4a68947003a30445e18311075a307c4c588bd131e21cc438886f12c625dc4c1842917ae152c1a6834b03b22dcc639881d07362d7c4ab815f01aa08145ba453192e603d44af8c3501d631f429886fa990b101c1ec453186f2008c010853112b60e444b388c31832262c4b1882b18b30c1462c4c838b521b22298cc1117861124641839b12ae08ac4bf896b0a32009400f85310e5e25ea641c967118230a44c74c518ea6314263ecc3501d625cc07a895f18fa31cc4b383b310be1ca4012801f17d932062248c2898fb257c61981c112ce230c46083b31316263c60c883d0d36258c6408c7d12b532060118bbd90562ef263fc8190ef131f6460898f17f231ee22488a298f325fc5ef897a987b00940108c3c9837009401085d5004600843308673131622541fd8433183530f64618c3d13151f1641d87c498ef0eb44314c75986a31ce010801f0382047a638c429112d31be0af83f898db10cc44a4c6b9066228a3e2c7c5113d31a641d8c678f6e227a632c2ed0495318e17684a698c31a6c4534be792b6203401187f917cd317e410897a97bf00940118bde98bb20dc4244c5b88f22fe262cc4070669314e1bc83910736256c4ab8bc30456217c628c97f1082314a621c69518851bee62886fb12cd315e3db8c558d9e1c0a629c729041e08ac4bf896b12f6146436787068df70de437d895b072a1fa63f489569793304c4b747e99792217a37dc0250046007c5e1820f10be1ca45e48957049625ac4bd85350fd21bd637a87fb0df52f263948025003e30245e4897e98a30de4012801f07220e6c4ad8957178608ac42f897f0e522f2260cc46d1831313e1158720989b0c6424183f298970bb41284c498fa622ca623c73912d5311616d80889887199c3624c41875a21822bfc57f113d30fe1df8860987b19cc2ea4c019802256a61dc7b7114130e61fd84a4986f0c2c1ac4c358c4e25aa619c021003e047a2edc8391849161e4518587114117562ea87fd0bb5241e4a18906986320944264c2f931e21cc4b14c2d8632108c1f94c2b8766230c42f894d08660c445e1834b099e096415882f898531a6c41e88a2984f153432e4c25903e2132611c7bd113d308621983a70991307e436886712c6120c4c74c1d88520fca60dc32d12b5306618c8370982f20dc4264c158d4a228a126c24d12ad304e01280210b661762608c311075a0dc2607c401110130362a5865e9817140c2f64c098ea6301e1e4885e980b0c041994c03877e217a600c02300422ffe181833297fb11cc5a84bfb8d2e228a5fcc311074e0dc25fbc43500d52fd618883a906e52fce461886097e31bdc4bd4bdd9182230c5ee4bef8bb225ba5f6c96b17d716a429a4be980462f9e010833297cb0f0c4314be38666256a5f0c66711012f7e36786f697bb263c433898a97b7230c5ecc3b310bd0cde4188332865b0cb43ff833697af25344a3848108fe02225eac8bf11212f4e4618bd1876621825e7c479131d2f3628e85f70b0e1c0a5e5c50d0bed24c6479893f12612f264b585190a612f1e42085bb0d4614742fb4bc58866133a5e1c311075a0dca5e0c8bf177f10cc4494bbd860a101c1974bbb905a13ec37b4bb98d9e1bca5dbc0df078a230c44686870d0a0d4c0358205009e04f40a081a103992ed60c5868f0ace15d43be4bb390ea16d440a4b9b8ace2e6a5d3c599174d2ec63ea859901112ebe147877e975b208c4244bab844a1d4c3914ba9906622825d3c2df01112e96372801a968f20ac5a34ba38ad20abc0354ba185120fe25cfc5690cb92e7610c8704973715a44484b9990360f9432c4b9784fe0fd25cac6e510392e4e3c186f0972303ec07c8b8f843a087c5a0cb41000d2e3605f85d6816b02d440e4b8b8b8a20725c4c18b07e52e1e1f981b10cb12e160af8658970713ec3a086f0970303d41ad4b7f84320d625bec0f50bf52dee2ba877696f31d9c455889296ef1b8440e4b5b800e07ec5ad4b7580d61a0432e8b738b92171c00d4b718d0201aa5b7c42d16a92db618f832100352dae3bc877f057615a40354b6991e22d9e02b88d391a6239a5b2c7af0e092d8e1c98b32919b23340034b618dce15343be4b5f8dce1ba400d4b5d800e2d6e02b88cd128223925acc8bd11652d5e1c38b3296ab1e8c3d0806a96a7152c356865496a30c4c20e83f2969f20941974b4d8e66212259ac81916692d2e41f846111412d263c88b47882221fa5a2c8410e052d0e2a384ec968301d4468894311e12cfe4788074967b0e1c4254b3b86162052429c4e109ba1dda428c8530fee214259cc2250e452cde399883510952cd6115872296672084598c73f10952cbe411884c965b206c2e185c501be006c595c201069d2ca606f85f0964f0e4c5374b2594de2c8e1ce8a389643183c3128ab0963f2c74537839314a52c761c0838714ad2c6e58c8aef0e562bda58cc73f0e662baa58bc60f15a52c4e5898b158c36183c5604b1395962c463028ad8961f2124586c82110462b12585c161001201aa584c029015a05ec0b0807700d5) (ReplayFast.packedGroup 6 0x34266618a0f03da026404b80951a1227bc68589e303f2277c1e4827710aa1d4c2668a071076210c50b847913cd342e1df89fb0132025c422883d13ce285c23c88c1099934266808cc3141e07b450587831a12342c4ef8d0f9a0e27ca686c3ad06220d2a685cd0313ce21144fd4d098f0627cc68389df0ea6281c3d78cd29a0f0bb4682c5a90fe9340e04c8095076e09da680c74113e533fe410883519fd330e3018cc299ff1cb44244cfd93f631d663a89f299f333e467dc73f10a133e641c89e7106a281c1bc839d13be026404a822b04d933de22484610996108c4f54cf58f821c12661c1ed198627ea679c3a110a133c61bc884c9987208404c8095106e33c44ef88490e52330c13b4cf1904233be3a3884899cf21a46734ced8b7a2332671c3010622338c4f34ceb88960d6a674c66109de17ca673c78b10fd33962db85b916b9338e2258b8099c321dc59d4cdf87f60d2a66ec8bd1121336e07a811c99b3208436887830e7e1bc20ddc1bb018e0462468c94311a12da65b4807499af1a4c3624cd58a1a17f2151c2a3053a12a2669c5a90fd533460dc8455094d32d604c809707260e0465a89ee999f031c1984ccd83821b22665c3fd09492d3e1c9830507fa2d3a472c8e500ad33260fc8bba998f0fec4404cc5880e2202661c379182d330613a822b13cd32fe2d98cbd8192175a65dc745195932e61cf884c919f11241f848cd919e233265bc5190bed32d64f38cb388f21332658c0c9066132be3c2887c97072e0c4f94cad89f61bc2655c81d09d232643238890995311444524ca7900e1fdc06481f9072a0cca652c78b0de124d64a08934888313742b28508887f1104032843e86cf07641b3834e9947170432c4ca190ce220264fc22b04e92fde21b8bf6993b0ebc1b74c9b95de1d0455d4c999736153a64bc5710a1132566498a3f0e862ad2649c74f0e82291a648cad30e562b52647cc8f133e28fc04487350fa62922647c74f1366022439b87d3156d323655f874915e5322e21b889499132244449843516e1321e1ca8043023d31f63978731147d2dc63418b7098e711e445b4c6588660d324a3c94d128e1f543e9808898b3184c62e4c5188961292623c871114530f64128393182d30d6307884c980b21c45eb4c0185ee09da5ffc87311452fd641c884a97e320dc4254bef8d2a1b125f6c50d0e4d2f8e3a88850979f083c1ac4bc988c230a2493c603109914c622b88a0849b1d344254101820220243fc8025004609343948bf0849b261c080824d06f2249a126c101130e14c44a9824d101a1fe401180211792314c5f14b2d878a217a126c101101a1fe4011802117c6261c08087f9049a215c42a880b0a62254c075894d128e0094010801d12e625ac30685d912de037c09e8bcf009d093612689870202249e40587f90a62254c012802110c6180c49349458dc21c7a493c62d17dd09364c38101101a1fe42988953004600841e28be28203261c126810106f2009400f885f10c21ca43018bec820309344c38101124e25145ff895a928b2154596492786f214c44a980eb10c618b44b78973106220a44ad898b117a230c4c7896717ea30a2080c24d130e04041bc80eb004600844a2892712ce230c4c58c0112be306462c896298030df45e78956924f1ca41c78926928b0de4600410192b609341bc8987180204044a2837918021ca40758023003e30144af8bc3041e314463289568203261c126837912b63004080894592ce21541bc853112a603ac4a68947003a2f3c4b5804f027a037c4b78619187904064c3824d06f2256c600853101d600044a28499180a257c0808c1111fe233c49083a3047a2154298895301d625344a3801d009e04fc09e818103460732602c7290706249e4938956980314c44a988631793180c5e48972976f115c1ac424d930e2edc4ad824d17ff20bc4bd424d930e25cc298895318e62f24600895f17fe2edc4ad80230042218c602872901d6008c00f8373041e0932600cbb718012ffe2988953176e256c011802107722ffc4af4bd7907e311a5dbc53112a62f5c5db8c530c5a30d263cc457185131d628c870698bf180c4304bb797ae1fdc4b9853112a603ac5db862d12de20a44c588bd1186263c4b3869b17ea228a5dbcbd7165b30d42988953078a03ac4a68947003a037c09e804f165a25ec5db85ee98370f144314bb7904e2edc4c54bd78a62254c5eb896718ea317c61f853112a618b460d896e98eb2f5c4b389730a62254c1e280eb129a251c00e8c751792218c5e7804f027a037c61e896e97af31d44b98bd70a62254c1e28863179318b45e44c7592e631ce306896a98bf180c629c3c510c1311e22b88a2986b25bc416897a97eb112422b8c1112bd09365e7824c97af1ca4011801f179e312c4ab4bcf8e52249e3a98c788a6303ac61a8531130e25cc07a895f124e0e841cc839f12ae256c4b38c5f17f22f3c5eb8bf4924f25cc2988987186a311c3fc8c1688d701d423588f5127a249a623c97301ea257c2988987186a03ac63a8967188e263c23c8bf912b6209460b4c4792ce305c412895b19022fe2617c451114530ae21c8892983f20dc36b873317cf14643814bdd873230c25ebc22b12fe311c5bac833109123de47f8941121515fe419884c8afb15f42bf48dd862610741a547e98e96214237dc07511ba)) (q (ReplayFast.packedGroup 6 0x58c6aa80151b9e20725d2c64902be2e9440e4dd59baa283a6ecc61b1099375e40d854d16c20fbc32f4dd58626278c18c8dd513cd374e02d8059111a374c18c831313ce278c22388c1141e375641c83811666280a6e9c88d048e01ec02e80590d221a3c2e088bb103a2e9400b815f0cbe0fe43b98550974b01ec03c899712a22e945af87da9ba3282c43488809b9f1dc41494dcd812e02541e2862d1b55372e0f686f29b931e4450142479b8a1a4c33082469b8f16ec5be4247848e1b026e2c9fb0c1a27ca6e1c86b110137063c888869b7f21ac43e4dbd96fa276a6ddc8c10132025c23c8db9876613326dbc9db01be0ef40a04cc590da33126dac5c1103936ce1c385da981f21b46074db18f2221f26d7c7df0eed36b618983f29b57037c0a04da988da27aa6d3c411105622026d2c75313bd32ce04c8097117e32ca6d1c7af1b431b5c3814d9f8b5218943604d9d860a0ff41974d9b86060cba6ccc50d1a81365e22487ed1b2b1eb445a4d9381b20d426c8c62513e5363e312884c997318a465c4d8d9ac620726c5c82f03f22ee26c4c1f90ded361e3b883f89b0b186c5d64d3b90de34ea498c93100e92d36411861b1699360e06483329b0318646bfc5a90d811886064862109f617526bec303102935ee4168d7983f20cba6bbc2ed094535d627d86f49ae707e437a4d718d9e20526b7c6e10eed35b604c809706f20e1c5e289ee9ad7208c3118cb89ad3017402c86909acf04e43184d6593e632de4208cb69ac7005400b86ea9ac308644ef4d5f83821b126aec8410b6632da5d2c99712a21b8c5d24d5b83f20cca6acc04303f2312a5bec84516f9355e176824e997f181465f4d4d8c1635326aac07700b2354e05d81629aa301dc4cb80b70211353e02c89510162039a6a6c831197d32ae03d807900b622d44598893112235341ef829103ce07a465587769a9b01ec02e877b0ef2190c275854e9a970bb43f64d4989f6174a6a3c3fb065d35163c586f29a8716cc2e94d418f5a1c0a69fc099012a0edc64f4d3d8cc2330a69dc7b1113d34e62e481609a6f19f432a4d359a5e27ca699ca0b047e34c63688d2c9a5f282c11f86d10e8234b63c186f29a571eb44594d298766279a684c3b706e518d630180bf0c6a276c68489f7105a128625089fa9a13180c3168a0f13f627cc41088370e8a2122660c67310f918d668486351a023302693c3c310bd335e413887c998716cc2eb4cc194161b4411f8a13104e1bca427c099012a0de41c68cc08c6b213c3018cc319ae283c31a88bf13de0e7c67d46358222213c6618cd7112a179c31a4d258616347e2d9881499af017402d88bd0f52224a661c84f19ae347c66188949a4708c43934d2184621c8a661c05d00b2330a68fc111109e335c03d807700ba01644a888950bce039400b80b1015a154435b865e9a3707046414d178b6a345633185d699af213c02e805b00b2335c3d48cc3112d335e42781110c0601ec02e805b00b2254468a8a0f11861ea44f78897038219842f380e5002e02c4056855119ae197a68ac8211a1208fc50586d10e7e1bca67cc5510cbd330e2f3868a909f282c3018cc3141e33e43c58a131a2a0d1c1a18d0f109d34566618a0f07f602fc11f8d1499f3330c50783fb017e08fc67c8d1593c60e641964cf99042282c36883470686343c379484f904210cc4f7839f19f2213a687c099012a1ca43a3827713bd32ee4108cba9a131e0c5054cc394161e0c1fd8cc3017e3424417882d13c627dc1a383430866179c68789ee9a2311446144d0f838227cc3018d111a1e277a688c099012a017402d827710aa1ea44484d0b8aa21972684c23f14161b4468086f299cf1f043814cc39416091450946ed8d36227a122c82719cd090e2d986730bad08fe50586d10c0607b46618a0f1a12090c4f786ed1a16277c0fc89e3047e0c4c1a7834b017e0fec2148a1313f634444ed839b1a3603ac07a824513cd344641386030c5a27dc250cd1113e508fe36881ed1a16277c0fc89e313de180c4f5823f017e27ec25089db0c5a27dc4f9882d1a2316cc671c4fb0bb112864f789df13d608fc05f89fb03da180c1cd8d1b19c603ac07a834b13ce0fec122c371089207041cd811f048a1282687c0430736047a11fc1ed012e02541a7835306020c441fd89e70706112c1ad835901d608fc09c84a10382276a376c24313de34246618a0f06f234544f183ad078a279c4ed86ed13d6112c1858d1106b51bb66618a0f1416342412189ef1a2a278c1e289db075a279c1e189df0f060de40f6831313f603d468d80bf06a2345c3768d0e9a3b34144f94d1b8c0634660e081189a2f282c3c186d10852284c41387430de1345642d837903da026404a81f913be0edc1e6827113ce276c107830306ba344607a89fa8487330c507824307920efc4ef81f913c5090e6848cc3141e07b450586d11a16277c3a18a0b1986283c121885f1182285c3c187b117d71fac123c5a913e5090e50581ed0da2330c5078d091a16277c0fc89e311ba27ac43b8099012e215426784cd08661124509878b13e6090c3d88a1708f2279c185824706b208fc68242478c06091c1c489db0c5a27dc27d8bea84871124688824313ce11e44508a1684870c2c1ac82430fd9344e185835a9a2308fc3f64d0b813202541368277041e1ca43a98b65140d) (ReplayFast.packedGroup 6 0x3c0e4608f029dfb211c5898efc9e0722d445b859b035e0222780c5bb15853bfe40785fc9dfb0ebc77b831906de08ac77dcac71df31ccc7194ef790422b1277ac0eb06e91e9e1fc83f102fa2daa3d2c7a500d21e9a6c6c0bb1b1924be4a0892e9de71b3c41d87b70e093bc6115836e9ddf1d0c6a54b4b96962284776c45114dd3bae775883f108a2b72775ca75107a2a0a774c837107229d2773cafb107a2b52772c23106ed3b8e03380650f513b862e0867d112a328c248c655057605f45cd806a891f1244041848e9dbf11a435588a29a431b946904edd81ea18542fe4d53863220741f883f70902354a76dc2d905253b66343868500d535ae4198d6a9daf12fc258836e9dab019c034843c9da706c42494ed18b521ebc39a87850fd53b3e3028d429d9b0d3c1a5818701c93b2e23b810506e13b264218ec78dae2052762ca9308022a9a761c6cf1959388e2198e229d831b5c3824ebf86163af622583589d7713ec5594eb9905a174a75bc30b1d6b210c5bf4eb39aaa2ada622c03d18893ac624288b49d5f00a401685f09d5b2a245438a8d0c3216d46a44eab860a0c0c5364ea9906220bc5624ea7939e0222752c0191c493a8e2dd88149d43196432d84e90aa13a7e36786d115e93a760be865c99c321146704e9b83f21bca477c94111dd3a6618288149d2f13742a84e958a323a4e34a8e849d2302fc08d4e8f835222da746c029005a17ca745c60917593a2645d88b308e6232a743c821109139d65af8a0f140620844fd88370c1e212439f8a0e9c2320dc6c24d6580ea03f447a893d120932d6182832e996722fc1bc8cb51966279a697c48306ed2d7e6978a0713f638445af867d048e280c39586cf13ee21046b28a17117a39d473d87029acb16cc302869b1ac93a1642085f69c9f1cac7274e838c922072740c8c3178a278a73fc303170139f643386ec9cef219c43e4e578f0235a617687f496bf284c1238d2f140e35a473a87b7142e2d7c4f588c113de19846078827140535a66978a0713f627cc28c86611ad2395c503873513e5395e4208993012e0254045894d0e121c0c40786d913e618342d48e1d1cee17f434c89db01d62e4472b813e9cf714644f94e798e561bc26b4ca130cc235a440587fd1b9221f26b4cd2f140e35a44f9873513f614642d4862d13b6180c42086611cef14cc2fe81130d9539d63d687b71166285a71cc31906ed34be7088d2f0cfa27ec3308a0313ee20b43028e078b6635244f94d2f9c0e34bc3708e1113f6091c02c805d0cc21a442e0881d1c721b844cb807b13e6149438f87c91ce6285a71cc05b00ba153432f8e390f56375a739c69b1c3939c64148db09cdf0fbc40e4e07940639b4509879100b601743d589f30e5234bc3708e1100f201644a889970b521a442e08e2d1c0d39b64f98a0313f63844330867d13ee39ae30685b31bf134d634d8d809a5f38445058d2f0e52280c4f986d10f0634d433e8e6993ee35564168cac9a6b1e0c3308d55142534be6978d3510b9399e3088d5e9cbf0c6440e4d35941634bc72f8a130f0a21a44fd86611a6a2d7c46089eb13de399620088829cc71a6c69d4e61905221f272fc9fb10ba22f469ace5d142d34be69a8a1313e6280c4138d2e9cbb1a6c3d8886f107a227a72dc3c50c6134d6708867d13ee34d45014e598e9e341a72bc3b913cd34d64168d349cab07042524e5390e62d2a728c5a90c32393e27d852c9c9b23044304e4b879e218a724c7750cbd391e4338da69c8b03641a64e4399fe281a703c81d0eee1de42a681e71c0d390643788a09c7f1dd41fb4e3d8eea0fe271dc7b70f62281c3708a0a9c7301dc02c8e37817205825a6c835169938d63e488b29c6720d44244e318d9e38be3c88cac9c5b1eb43f54e2b878e1312714ca0f10421cfc4fd88370c1e2122713c62510913896191881c9c4710a42464d298e522faa67bc099012e112467b8d29099933de04c809719ed38862dd8d709c3f1cac41d8c569c3b18346bf4e1b8d2e311a70ccdcd13c5385e3d688a09c2b11241b74e138c562142708c9ff0cc227cc4fd8def8c1a37ba707c60d1c1b1464705c5a90a593826189881c9c0f2db41484e058e96187c5d64e0390e237f2700c317103937fe438889e9bfb1a5c44f4dfb88a222826fcc82d1a912f1604c8097077e2f126fbc0150032172a6b6c6d10de532d61bc8cb51ada278a479c8f300e937d628c85fc9be71d2c4244df1889222a26f7c6951afd37b62dd85fa9bd70c4440e4de98f82227a6f3c4611145379641086f29bc711241ad484f8742213c4ef4de1917e31ca6edc8450bf537464228ba58b761a542fd4b5f80ba01643478a13174a11cc4f782470cc2265c02e805912a21a442e08b5f103a2db418983eb13c6197c208882b0a9a37425afc81900b2017434885c11426091c330899712a2376c5af815f1406197c41387910eea0fdc1fd88869bb719846ed4ddf802e057c67c4ddb9406282c6e9c7851aab21a466b4ba5848e017402c8dd31aaa22f44608a13117627bc34786911bb6377c40c8ba507e5377e50587850b82198440e83131bba278a6edc5c11426091c330899712a2376c1f88b6d0626375c4f187811bbb104441588869bb7265c4a887710ece20746eb8b6c9bab207c6e7c869195d35566e9824700f201dc02d8059117637541f883f3174a))) (q (q (ReplayFast.packedGroup 6 0x269e4d7801a9347269c00d499f93a6006a4cdc9cf0035265e4eb801a932b272c00d49439366006a4a0c9a3003524fe4cd801a927b271c00d49399386006a49bc99f003524a64d5801a923326fc00d4917932e006a488c995003501fe03f801a80fb01f400d403f807e006a01ec03d003500e601c801a805f00bc00d40818102006a01dc03b0035001e494800691b324dc46c4075927a01d246dc93d11b5235e49e88d691ab24fc46a4903927e244247fc93f120523ee49f88fa91c724fc47148f99286246247ac94311f123ae4a0891691d3250447f46df92721b7a03ac8f500e9015e474805691b723ac02b400791b6001a46cc8d9000d235e46b800691ab23540034baf8dd22eba5d9c6d117653bfe4208efe9ef71e4466b4ec38e5e3b0a121c82904852f364208bcc972300cc5c84b8f806a2e3a6c6c0b91b1938c639a8e309bbf17246ef4b49904e2d227a2c82b1e893d2641f8f489dbf20fc76f4f7990563d3a76ec8451db939f641e8e7c83770e440dd436786360d9a654c873195132ae45e8caa979321cc5e44c1f8f5e307a779c83310953b963958ef29d970c6c7724d8b87623b2a662c82b198930761898c1c987b1cc46c54bb18c1e30f20e1c03f176103fe01980fe819b023c0e1402180420332177c09105dd07f601181fc81fb00cc07e4221806a088228fc0370a3d148601b852089ff009427f4501804a14025d5c6e51755011e00f8046808b007c0224049803e0122794c2ab1e513dde4618f2e9ee70efc46e4d3f81323dca5e2c8c31789325e3a98d3e8b5b00b464b409b813616b2292c03f0a49149e01f85268a5300fc2944507805a141a027c039009d16be04d85ae8b57026c2d540e38052038a072c02901c9039e01480e685f3026417c42fd81320bf217fc09905fd073e04b81ce809700e402541d1812e0742026c0390099072e04b81ca974f00fc5d3410980760422086c03b0219042e01d810a847300f411c4235807a08d2087c03b021d03a601480e885f7026417d420d805608320e6c097039908ee01e823a846f00f411b4509805a1422282c02d0a09142e016850a841700ac10542078056081a104c02b04113c1e04b8f069e5700a47954e978aca3a5a220c02d08813dd6100820505253dce15482fa9ee31a5470e8aae9edf0c647784f6d83820e442524f6b83161a447b4c069088d3d964338c809ec7152c32a4e278e7e21225b9c54b0ef902ee71380bb08da29cc2398acf107e26dc4fb846f08e202247b28acd1ec611244db89f712e22284720887115922b0c37087cb16e53d9e102806a9ec726dc4fb89710f5a1ec456486e116e62b0c4388f6296e7152c3bb877f175e2d541f68b730d0619727b2c0bb08e62b3c4338f6388923d82798c62910a1389e5638aaf1c4e2b1405d8f310e5611cc56787b719a5389e05d8e2715963bdc239846d14e62b2c567883f155e2c4c6f94f178a961b843e587769c4f02ec2398acf11862b342368a73107e219c7138753136e27dc23784710112112455788a10f5a1ec478b8ac90a1a16442cb86e115821dfc3bb860d0d360fb414387ab0bee15d42dd865b15853d866148ac09c4f389c5624f5f8a961672713cac71ebe2b2c05d8ef708da29cc2398acf155e1cb441f8e269ebf2b1c05d846d14e611cc567883f0892230c56687b71ebb219c4504f5b830a1a2a7a6c6a5113d23c61078f2291cf1db432e47c38c522f723c7c17909911e364338f4f0f8601d4478894311ce3d343c7878d00ad3d6640c8720817702ec557874115893d5e0bf83f29eab06ac1f94f538f021fb27a8c28707e123be47780749dfb0abc1494da18a32368205dc0bb15963bdc77e4f4f8cf210644404f4d90fe21f420c84170cee015a7a5c2cb05920d627a4c4691e8f1a844514f45818e106419848ed80ae24dc4764f438d4a3c3e2dd85f69dfb3bf453988391c4e2aba6a0c86918af1e1443f4c078cce2b0a5b6c4ef0a5902ee5b680bb180d2db605d8efd14e62b044228aaf0ea62b14563851916da315c5674b6d8a321b3c4228d41116902ee77e8a731582211446088c3159e2b3473e88c1159e2b045578efd14e621141e489b712e21eb43db87b1158e2b243a986e10e3e1c84286820f045208947878a5b1e4628945b680ba9e470c0c42280f51e452db64608acf0d3618344fb897108422dac1f1881d0b6217da05dc6e10b5226dc4fb897101761b8429184e301121ddc0e38781098a0b8c3fa40bb96da006c1f980bb10393c3e20e8313069a20742728f0e9e8316a479e4f3f8d2e34ea79ec7910fd53cee1fd8f089e73219c43f4f378d9e2b12468c8d1000d3cd63338dce91a70bbc02b88d3123d31fe63f83f0925b24fc4964f33817e0cc2798c7810f222b34797c42311253cb63c18ac89e5702b40bd80e69e53076c1054f2783c607841f84f0f96da3c3c00d4f2586063c8e1bf835c8d7f1afc3fa4f2190d6199c43e4f1f81ea289278ec3fb10fd3c6e15583f09e331eb445d4f178f5a1ec44a28ac89e2b210c10e86db0e093c4e14783f09e230c4c1f84f0f815a0fca786c4ef0ded3c2e1c08b329e0f067c0bc81ca9dff3bfc3814f039626212277ec3af06320dbc1158ac71dfa2b143978aae9dfb0c641d78c1906de083c1158ac71dfa2b2c4fb89b7044e3c0c7838ace9e131e4443f4f079de62b12782c25b0999) (ReplayFast.packedGroup 6 0x2b145208ac1159a3b0c54e892b0c06184482d8a24925f224444a843716a924ae56185bb12e227dc2fb85fb1fb614340758f5b14e5044e7f09045148e2bcc569811315bd13fe27f892b125e233436d85209acb118c6b248ff91fe23ca089c6050b76198c50089c10bf61b144518fdb01d606d40c8846308a229e45519047076613341ca811310be0dd4171872920a7083c12750459fc2414c8228a5114861814331899d13ba16d42fd86c511463f6c0c8846308a228e48238a3d20c30ecc088905f8c62218282ec31b046d411682286030c0a3b0c30e8a9f144e416e1e58860a08b3f8442388f720893d6e1d983711032206c18d831d1f2241645fb88951eb6132282ccb9b09da15cc2b88890a09f1bd4330878111213a661828333196a032c06283fb0806235444a80570cc2413a47bc5b50cc617dc2fd86c102023a620a4c191028a052406688f701f93a662bd85b51d32001e36a86d30d9e00dc2e98cc309f603140034e998b6a3a6282bc0cd20ab236c4874581806e1604003c521000e24ca822c1f915ba27e44dc8ec30cc62a7c7ed88a314ea119423183b32089414e7f08ae9137a27f45228ad11d8618142d99053072a2acc2fb88a30a2a11942318075121e16a46c086c90cea0332829cec3154216cc0fc86050bf63f6c44f80eb14ee0ecc42f83750e52083c12482e3099a06d43f386c8a0a319c4827c4fd0ba515fe45b857ea09b297c34a8a5ca0932b0c34a8ac08aff2c4c7f0900f206a15fc5658a4d15de2b9456c8a67152a3b0c554830503f228344e6900720920de41d88d83146115fe80788331fc22c4c678857ea01f2c1456e900f1c222b3a2bfcb13206a15fc5658a4d139a28345778ae5152a2b645338ec320922aa2825c90b0199412641e8ec30cc607e4451846508c641168228395208f16d433186c10d8a15f403a890f019a05b431d50458d8a06d4264904387f632d22bfc57f2086291c4198e26a08720cc1cb8a5b2083298481fc7471b0940f681e839d072628da81eca3d072e295a81dd03b07160e5c529503b946e0e0451c5039872e213281bd0351dd93b0e1fe8ec2a06b21cc4388a8ca06721cc7764fe19fc240c634b869b15a13f8656e869515d13bb67768fe0a05f0a043bd502d8cce2b92815c743147940a614787a6a04f21344258b170e8e405a812c987139a283451886c50d8206f40db90238b4e168c5b45021901621a42fd8a2f01ea29f280fc99b134e36cc4d1501d81c210c41a6501b81ea17fa7fccff91469406653e878b14f1405e3128a3ea02b212441988391505404e0d58162a023199c574500f95e61d1c528500d834a072a805c2d905ba07aa804c22f0e4d401e53f8a951fb62c12802c0870b26400e3bf8c2d05214006436886915253ffe2cb859309d93ff65168ed114453fee0d7810c9ff3287c7ed8a1c9fef2a4c7ed8a7c8b1b163404d4ff590d621a45714cf58dae20ec67a4ff38cce2b8a7f8cfe11dda3f6c41d8a7a9fdf11442308a6e9ddb228c7ed8eec9fcb3f947f6cb010f162bca7f5cfdb1fd334ec53e4fe7835605827f2cb011fba2bca7f1c6351405329674f8ca49fc32a145eb8a6c9fbf265449c8fdd8da21bc27edc83f1bcd3f662d480430a653f5e2cd87df1fab020c35b4fd3805600a41a746b58dd20c5440e46b18d6a02143584fd1810201f435b4fcf90da219c54c4fcd8b861b9c40e4fcb835e04227e4c80b0bf53e567d18f949f8f06bc0874fc58dc61c7a7e1c7430e9a2bba7e0c315103a077c1a54fbf869a0d4c18a8206809f02540274fbd809e05027ddc30b04220d727dccfb714720e1450c4fb787360e0c50e4fb58f0a1e445764fb39312283c0354fb181ba17bc0c685c502d13ebe004800b06453eb63148a2a9f5728a407a8a769f4f00640f3854f0efd274e7d289d31f4e21f27d4cf810d1e17b27c0c5f1031217b25c5c3171715091e123867b1f013e9e43f84070cce297a7d2c86b10da2a327d1c60f0c52289a7d0c60f00353e7e33389189f3b13742818f869eff005418b8f7e9f3721b46628f9990fa1e445304f978eb61c827cacad90c2228c27c9ca5d0c1e299a7c8c323007600f41ba4f8f8cba3e1c7c6c06702c13e2e015802906a53e2601f803d0e4d3e1e3bb8c2d0f552fc63a68bf09f0b286c1dc8a529f0707e45de4f818c8619fc616806a9eff03647bec34f069a0adc1034f298b8215342a286431b7f14142f649d393a636fc5464ec3860a0e3c6bc4e3188960e0c2514d3f8a9a13b2616c777055e1dfa5d9c84313ad2dfe0e0839b0951275e185844b07062dfa4e9c6671519273e3088b7c939707dc5dc46bf8d7e12a24e3c82d1765270e4168ec28487181412149bf905238c24ddc6071ab926de40f8ef2803725d400d49ab92e226aa4d3c969134d268e4b089a2933f26344cf499b9312266a4cbc991132d26564c28994928725b44a1494192ba250249fc955127d24f64c0893c927325f449c493792b224da494c965125124664bc8918936711b4616408992a2022248bc951122d24464a789108073009c01c402f929200ba4d7c02b1e51252e1668d3e809f009c027404b804e012a026c0270099011e0468046808b02340224049811a0122023c031008d01160188044809300c4024408992960222009c013011100460088088801f003c044401b9376006a4d5c9b70035)) (q (ReplayFast.packedGroup 6 0x44e49786810d06044a851cb551125427e1ea909f1d3942862c98e96a13f19f444a889105760f5402c89fb087a33dc6144e9d8cfa225444882bb0b823a347708e9d030e01ac5cd865d213b02b47f34e9d8576170433e8e8d0be615cc282806b09ba3a7284dc7b11ca5426633a867116cd425e1cb8dd88b9f203c2e786f6a12b0e5c42590938ea22aba848c31d1039423e3db8e52a11b03ac08c4d5b8192356a845c6630b6a32f2844c5a90c4e1b0265ec61d197930be6178a3ca10f40ec42550858b521ec43f55083940a27145b4508196fe38c451a83b91505363e6c78ab2a0ff0334365507d8cca41ee2d286c0a0f30bb45bf5077843233d283aca8317662ab2839c6610d8141c62d4906f95360ecc538506d8b522ae2834c8a31fb611445408bd91555419e44888931736416a831cd811561416e0c5868aa0b316cc2fb50478c0a183455750378cc63602813c2ed071e128a807c46106b533be2cc8524986b2ae44b689f3029504065828a5115ba0e5c61a40a79fc21ac449583d5014e04045788cef15e53fe617287f299df25f450188a308a22a8c4bcc14b126334ec57641018d620f540538101126229a435fcb030d7e293a498c93115b2290c35f8a5c926324c451b8a671f2633ba498c92b126225e452286bf15c93a66232846316d127fe40c837092f30c1475149318da224c44ef8959149a292c0a5903d204d24c676189310d7e2aa2498c6d10d7e235e4c48a0f02962bf235fc397204d04067f0810112ea2b7456d8a4313f629747618a9f029634ec56b410182022ba44bc8a4513fe297c5738ec31542052c69d8ae28af7008446b88fc820324ac08086030af629a45278b070c223b0c2bf8fdb150115ee301857b0c22286c807893114d515ee30185bb125618442bd8a51114624c4228857e8af70c144958e990af61afc40a4e999d8615fc498c92b07aa40dc47b8ff88aff21841d983b914410406495810108923a64224857f185229aa2bfc5bb060a20542bf893114a115fe3688c810afd40fe316900f8772218235fc6d111ee1afa080c92b020229ac5348c2913c625742288a57029634ec5324ff781d60dc2080c92b0202294452789df12b23ab64518451147a052c69d8a4a926325644ef86d11496052c6888a3c820324ac0808e99060a16ec49888149d3330a458349318da230a42bf48f78c5a416a35fca2f13b625540a54101860a16ec495881503f204045838ec308c22aac54083b310c2217c3168729157a28cc2d483950086094436482e3036a133227fc991142e2c040a58aac833316a429941018da21b4c36785bb125617dc2fd819909aa040427f857f9322285c580814b0af73b0c55644ff9c3a13fa080c5bb0bf617dc368892b0cc219a4080857b1322285c5808a83125e112c556457b87aa118481b8ff712c2279c0a5410189aa066436986cf02022afc27fc03708c6227c2c289310a411356049808f0d910406330850d006e1b443a485150202264450b8b01125e224444a8aad0f020fec1c782ed0d7d040636a86d30d9e1b347618463113e1eb40808981140e3a7c0a58aa482030664423810101d613544f68075167e16a448788d10d9203bc06644d59d9633dc1d9837110360c7474688951f1241645fb416d8da220520a5c92f0d0e1a14089cb5517ee224a053c0a70892052c0898a8f15122a343318eac8227044c824821102da2c4c82684ff0d2a2b6481c8a4284232b4c34a8ade82db41348348211060a11242d9869512ee26f44fe8a4515ce07e40b64113822621e443b8ac3148a297c5738ad115c6181426a8b5905be1f243e78ae1029211f42458aa1176629da0a4c9ff0026003c00889188227044c589814915de291c81c8a6082932c4c0a48a4114b640e4565414982922b64521903914b905260a48a37207e299a0a4c14909ff291426ad03915c905262d9866309aa29343628bb1204e2f742fd863b0702052226ad03911ed044e08984d5158a181456944d58c0641a45208ac114b61844512886107963b0c54e411382262b145308ad315be16cc18285f7102a198c36089c112f613542bd85d70ba60314295855709fd044e0898a4115862b0452d8acd03f23b0c54e847914e60df465a83fb112a19847b841138226084656885b520c5044e22485b3022625dc4de89fd148a297c57381f9060a05b65ac857f1d8605b455085d308f213d41088a768aff1b3c3688ae10f922b8a089c1130cc616cc2e984fb14b108461be835904223a620b6c661112222543c083fb0df2174419a414b9fc205b4495814b1146403a0b6cfe1153240d4451414b9fc224ac0a588a3159d052e4958fe10296228c56e414b9256052c4518ae88297052c4518af28297181408988a314d5044e42388f6814f15fc45b8fe102262a645458a890c0a20f454685b5206a198c4f489a90bee17ec36086c51146227c2bd8191059601d4484863b0322029c0b6814a8227044c8329067208e41ae567883d1581411e82390698c0a1864558506795d220f4568506595e620f45695047900a411c831c66320c3174c27d8ab0a08f201441e86630ba6411627d8abe9eb70ee442f411392563f840898a6b1eb6297a2c0c6cf0daa16027adca5b14ba18142da866313c226842fd86c511463f6c0c8846308a2294c823906114ad24ae439887915d1044e7f08113159e) (q (ReplayFast.packedGroup 6 0x2fa465a90b706623e0c0f788ed11b602fc47e850f0c061ae43c6862900420014052881500061b7a3c6cacb0b8217ba36fc9b70e761b7c297c78d113d143e87d830517d242dc46d88fd080e0cc405f8b6708c611946128acb139a170459f869f0be613bc55d85a121fa030402190f70a1e14ba87ec021014a027c2fd8ad8a1f7283461290f98c4a27c287bccb5216e07bc5ae40a1860a42dc19888db014224240a650f583261b12162c8a1060a101c16283d6a1e7031419a50f183de16da2dcc5b9018a175a877d0e5000d1f1635487c4a1cb19cc66249278d3e249a27fc8ef09fe2cfa053c61b1849001e053800721ca29aa84ec67d112222542e0909d0921439653490e510e6437c45150ed8dc21c9a875c7b714c543a63d88a64a1cf1eb472950e590e6278c4ae845114ae044c53287b1113e437e34d8a5c89ff239427988d086531b5436988d0800f13fc0038a4f160e0ca451990df1556438e22890d4a1bf359458180c9072a0c1486f8330a1c3426465e85b78b6e16e446850df8192187443983fb21ba11242308a81076613240da8c871579359630e8bdc865707841484329949e0cac1bc837d072e2c0c194811110e628444e8830510c22b6c301869b0b662af457881f9066a03142fb85fb0a2a30a4671c4651ac90ca6527832b072e2c0c1bc832910c22b6c30185b3157a338c578432b90e60cac555845121bb30a456d432b949e0cac0fc8af0865732d45278dd906562c0a86dc873185135b607585fa86570fec4398adb0d36228c1e584990222112423084c709922a04171857f17b204a43948375041e0922003c4ff014e001c43988771602294450b899102262ab41c78991142e044c55683fd060a35ec5794007800e29446b6838f06562ab286ccaad21ab0ff47b650cf8b662b72865c60515b93676556844b150535b6528832b155a36740fc8af28657294450b899119163224579878116aa07e464a8d6d1601001e003832b21722932863c69b215942e6523861b0b9a1cfc587432b8656001c1cb838f15523d2c85c889ea17b42b456c50b9941e26246458c8916aa3ece3d88afc9e971a6c56c432b800e3d2c1958dd91f65413e046809104a13ece85c844908ca1184231904f217a227c3de904f141a27344778fb314fd42f653f8a0d139a1a7c4778fb3941a283c4c48987060a1afc85b8cb5066623941fd80c90aaa28c41d884c9098e07247d982b5191142e66148ad8a16b13ec3a485d3101e2eea827c1f91bb22bba279c5b709e6174a7a5c007209e1a6c85a48ff860a0cc406289cd141a03fe1ad8f4b11fe03fa85ac5cd1626213456c504f914611446ec8aa8924f15f4360432b9bb22932003c305124e42d41bc837d071e0e54003904f217a1a6c4fd897515a60cac85c8c88a17b4354493904f065642f485c90c6a17b224c44884350cc22dc44b6897512fa34f62d986191a910cae0fc832b218e2b4c44886051a79413e827889f0d3627ec56981f921731e046458c950dea1bcc27d86d112da2d5455c504f9126224421a8b5f16e20024005800d0dda006a003ca6f0afe217c54f860315361a6c2d9872912ce20542fb8515154607e427d904f000d42d649390bd219642d485c869b217627ec4ba8c8b16aa433a85cd0b921ab33dc45150b9a172410c44a50b9a1aa228c2248fdb0cc2223c85c86050b6632f486084c921a306d436250b9914611247ed90b8a16b42f41ea90d1124e432c85a90d4a1af25a45aa90bea16b32d41fd83fd216a225286ad0431125432e0fc90cb218e224c448843516be25f45b850cb83f2432c869c69b15a5434602c805b16be10f444a50cf8f622b5a866c7b71549432e45190c988a22a8a863c97d1406322c5aa90c58f622bb285fc7b1154d42f644f869b217e22847298449217a33dc85c90baa1871b4456b50b9860a32d419983fb0192225485c90c187960ecc50e50bf913e1a6c49381f915a542e626382b5217142f64508451153d322e3418c8aa177224c448843516be42e64ba8b70a16f100c0fa8cb4a16b1e04341896916aa2a9c55186d103f242ce3a186f2924f249c858c69b148542be5aa8c2f8dd20a143bc4927913e30bc4ac89df0f62249a856c5b30bf541a61fe81b9094925e607a8a18924f044c52546bf860a1014065833089ff029c35f887310ee29445838acf0cfa225427f83fb071e25e235fc0a720d2249c35f50ab834a132a770c013001e00f2483c043049d23e648388f904fa0f6c050814c9d5b010c29a4927924e29445678b050cfa0e5c44a83fb12f342a45794927924e2b2c84a8a40924f3ab44938397071e2aa446b8aef03f23f0c69849279d5a19f444a889107f6170474689270d263b848548a02924f3ab433e889507f60f544518451124e42a42e0867d1d1a280c4bc50a983f232d2493c67d112a224415d85c1155210f40c389270bdd427621b8bf7173615cc32e909d0be53ab633e85c11d1a277c24886931d59427e198884d017e180c2f75069814e427c5839069214b1a6c56d506995e22b345278ec320d20df41ca8a81146618b42bf5069949e2b347618aab15b62f2454088f714660ecc55e804320d21ca4614844903f2410c26382e304a1427e1ea909f142e3a74567509fa13e429452050a78d362b02248c8951122124432c50a5958a25c44fb81f91d862a743a18d311592) (ReplayFast.packedGroup 6 0xe5c559830507aa170433e8e8d0bda17bc6518655017e05ec056816109ba1594198808500ee0fec2a88b55112d0b0e81c90b0806b10141618035149a290430d867517ba21cc44f89dd1146118c232899d0f7a01d4487861b08a203345d687e30d9100d601a907f072a21cc451846308ca227c6b28987139a28343de88fe806b00d48254b11819a408c364403590e6227c451846308ca3f6c1829097130e273450680350f7a2cfc84c840303ea2b642d98335018a338a161c69b0586290a47fcb3f216e42622bec50d0a650b0e35c82c2880b21cc1ea902d080a3f6c8038a39212e29ca202c405149a290430d857c880b101483f83950d3e1a84182861d0192405c6b28987139a29fc72987bf20822cfa202c6df080a024c0478a0d0c361b2a202c69b0d3e1a8484b8987139a29fc230837d1ca623fc1fe840508061efc47790231216033458886caa05b40b483d909520fe0e5443988a308c6359485b861d0222409283dd07b212b29346b28a40a0f741ec83fc7c31595333e1828405199d41ee1ca869f0d4221cc182861d0192405c83d88a11aca261c4e687bf0b7242dc35f833303de13fa83dc0c9072a1a7c1828d65130e27348079041997a43c4199502da05a293485c8a4099c7338c2fd502da05a4104825cacb072e1d347795041806a1354439889f11460d5481c89cd0f7a16e467190bca05b2c4c16150178126023c36542c3a0723d2a01ac61b1621001e003803505860f54530879113a53fe63df8ff8a01f11942318b3e858b168428a8532858700d400383d51f9e29ac1628a5b058627844d0895b1f36198433b867921be3f6c4518a53089211942318451207e295c1d98a611e120fec20484c916ce3c1c59f8ca30af2069435b45858616403a2bfc451124d0b0e01a8a67000e0f547e78a6b146e0b0c1d0857e858727844d0895b058619dc33c90df1fb6228c44f846508c63e4c52e858516ce3d862048c078f3221fa2bed03b10990b0e4f089a112b6220443e8c0f0812102c86f88a308ca118c7c982c2858b301c53382c50afa228a603d041146d249e2008e549237278c0078013002225022bec69f0d4219cc43e8881081610244f089a112b61e5c5b38b3f0ab71efc45042c588a2295c2308a5307661124339888107f613240da867314ba1a6c30286c48587249c477857d1216156c83f40a18c1e2b7201ac035000e0b14161839506fa00d400380a1123601cc53b903f1451246e1618397000e00d43af47618ce6301a3afd02d19890b0e01a800705860b160398a44858700d40a68006832f135449386c511de05bc825414d80e6101c8548ade8143439456180738cce331201ad0ef006a2944567807306fa0e5c1ca8a83160a40fc51a4073a1de00d456785c114a218dc0038197159e05345828407060a0cc405f83d51f9e3de450a89d5131e331443f86610cee17bc56e862d146a030487b85bd216e23b448d8cb503de0c141ec83d7014201cc3af8814832f43bc01a8007159e29442e0814d160a18dc20383d51f9e33147bc887f0cee065a13ec19b0d322cfa0cbc661142a27544c78305196a42dc19881ef11da02fc48d85ef0be62b7431684ef146a2afc06090f70b7a144413e83db032e028213ec2c304fa1d7c3b084d8829b33143308407159e0c1484f4035a1de001c1ea8fcf006a05341624909802224da162d0b1114505361ea8fcf1ec205341bc8397072a0b1445148db8022266a162c69b1e961e34430414d8c6e228c001c69b12e627e466286a1080e42dc33b8f79060a0b1446d8003121205341ec4f45a1f6228c34d8973198a1ae4162884d13990b1634f86a1198a19dc85b8b67058a2cfa36fd095159500d61ea80071f9e1194231803514863de44ce89dd121a1b7c59f4c5f8cee41ea36fc95713ba101c662887f0cee1b7a486c69b184524068588407198a21fc33b889f1ef242c44ce895713ba290c2c286df8f322d9a2c2c901167e1614054c5ff0bee02a407e457f8c523092297d017184900d687783d5000e3f3c01a8379121a3d1462f8461072a14bc7f788f7143914be22886df0afe18b43c6852f1445415e19a9057004114be34d895313b211442318465080e33147bc887f0cee1e645b3852e9e8b00d41ca8f45158143f63c88bb8a0af027c2df85fa8afb2d9c2be8b3e9e8b1a6c22889f512de1b7c2318465080e33147bc887f0cee1e645b38c23167d243600383d51f9e43bc01a8397121a26de56c89a58c1a2aea486c00707aa3f3c877803511fb0f547e783971e9611442318465060a101c6628f790cee0e541cb8a0d139a261c55d852f11ea2d9c87e88eb83ea0cd2297c90d167e0334052c5a10d9100d622884610a1e00d430180a513da2f444f240a58a1e00d43018305080e0cc405f80a50c4e2abc2e085ef0cc2331201ac03513f2093e34d84d4806b114423084490c6e02942978033006200d44d689a5023a0ecc0da84cd10be0b8c394824e8a5f101c1828f45216e32d45f4846308ca331433b80a107b62fa47a2867711ca23bc34f88eb03de14bc13e40a58c6e02923c6c62d144d15f634f89270afa19dc82b86c8814b101c65a81ef060a0cc485b8be908c611946628f7910fe19dc05088e511b623ac47e8021014a20541ed875f8ebe09f236fc9ad136a23dc4cc450f88c611941828407198a3de4330867721f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7247aca51142e2dfc2549081146a06d47de475f8a3217fa2afc8c3155a0ff41828a51071e0cc405f82ed16fe12a48408a35036a18b43af44f785da17bc3168b7f1469100e2d3855f0fd505362da85d28203000c08040058a220012054c8e9119a144405440358b8219f42f7400389ee000c0a68003006a100a35cc5650cb9100e4398c29148500d6001803509ee42c4201450f8b5228fa201c451147a118451c83b3198a118451c844910f621cc1ea86610cce29142e08959113e34ec3d687b714962924370881d063a0c6c2878f90800713dc001840321ca429c5ff452f872a32c2201c4030d363314232c6731581100e4398f79080e331443f86770ce625bc4fa89b50f32308c74c400389ee21ec0038003118d0cd62e08fe0800b16f42fb4003806a13dc0028fe100060cd4662869b137227e434f86a110e619dc33c88a1080e21cc3df8b3f10fe1e643c8897b16cd0cd634d878d0b8226e4662869b0cf227e434f8335201d000e34b8873072a000c66283950d361a7c33b86b90d7630cc4fc89b91b1e403a002c4f7000a100c03989bc880721cc44f87bd114613dc002887307aa33147bc89d30cee199c3cc897713fa3a62002c035000e13dc2978004819b024c811400590e63f6c8608005006e00c44cc862d10c61ca44d889b90b521834299400590e6001406643358cc219dc2f78973017e100c5b340cd880e21fc03ac79115a5001624c88731fb643044518d3b113e1ef43db87ad08c6119400286030c5a21544ec8a2f145a01d437089050e3e1434054400590e603347bc8004819b27c430684d4800b218c394846308ca17342038305201e23bc37d88f5121624cc066860d156a07e43c883350de6203c00240cd8b9a03340fc9056819b033455a452f8c6e13dc47c89b909ee18dc29748f98c2214bc01b80330bfd14be1ca88731146227c7c18d3b0f7a28041ca8bbd03de42dc20383050662118c23288731ef223e480744f7806a001c27b8a4f216214ba300c13d027e06040e6452f9186240451e44f7806a001c29784f7159a180455590a5120311445ff4601a14a12644c58a1113a221cc451889f08ca118c3de8075121e2af430c8b11019a2b6a2c3c10706e113de46184f70b0e1a6c5848a9e8b0f21cc451889f08ca118c22887bd153a27b44d68a9b11de18644858a9f019b16a43648601019913de1ca8873060a240445188a10b0e1a843df90b7199e2fa486a8a9d13da26b454d861d11de2394811874f09ed24062288a9d12ce27b44d68a9b0c3a16a43a78b110d3e2402588c74f0b521874439889f0f7a24068078d8f09ef13dc75648eb8d9a2052297c52f11d62b9c5888697131628444e885cd10e62b6c2dd890115792c4634b898b1422274443988a3113e1ef48078abd1622363e1ca8ccf216e2d9a588c62720f923ae4758b0988a226961fe902691d7001c01a88c311d617344398aa112ce27b44d68697153e2a6c2dd89018c1a425c58848eb800e23ac01a41b7836e2da2475c8c311d621cc451869721c62a82475c8c310e6114455089ed135a1a5c44f87bd201e2a6c313869713da259c1ca8ccf216e41f45b3452f8a5e23ac480498d8b523ab2480c87321b923ae2978873114200d443983d50f5a23ac2e0867d1d1a228c61486930f1a195465185ef0bda159426e87e301ba034c584816100b6021403e90af1d2d23f67f3865c91d7001c01a88c310e643546148a9e8a5f00d429780068ebf013c0a04403860a100c475452f88a2118443983d50a5e1a6c54f88c315b514be2e0889f0f5a14bc33d8b5f0cfe19f44c68a8100d634ec3db8aff15f21b8440e8c2d063a0c6c2a6899e8a5f227c3d685c11d1a14bc5558eed1a761edc5538aa50dc241fc40e831d063640e44d346df83561ada297c7ad0b82230c5408d3b0f6e2bfc57c86e1103a0c7418d899f0a1f15347c780a7a05a195201ac035014e14bc0538ad9134a029c01a8a4d0a1e21cc7a588a30b9a23f2287c50f0a5f4394565450f949a143c3af414da1ca2902053c0a7006a0e5c8588399070221cc451846308ca290c3078900814f00d42978035014e1b7c01a814d0d2e363c287c8731ef21734439850f1e8905362e688731146143c0a650558cea032c66150258b924242803cafd0da22bba7cbc6c50d82064406685a720a9359630686018b5238740b986c88a430c6c161c6e9103900d601a85cd10e60f54161889f0f5a35945268b03130e26244e68a0d200e34ec3db8afd15ee3e5c8128ae515b216ec84b89a5162100160108005013e14843004b1190e6228c44f87bd201e23d41828b11080607d482b50978cd2051431d4b1188ca118c03a890f08a22c42812c6e10b8219f483f881d063a0c6c81c8f889f2f0f544399007113e1edc57b8d3b15fa262452687ad1f2e41fc5728395199e42dc0888f9510e6228c4e68a0d113e1ef4807898708c62d9c3329024a12b1d3c756507f8dc2170433e881d0caa0c7418d854d1f113e5e35886e10b82207418e831b1f1215343bf8c2d052208cc7cb4bed841e2fb283dc1ab0179412e3f1865c9acb3594521860f109241063a58a3ea07340142a686b7205b06ac32e4d65872e0932671c0cd00ea243a5eec6c90ab21b1247fc2330e4d1f8e0bd80ad01c50b0e1618f4a880b05ec2f942c3806a0b0c3128abd0c4a180c34b90b10d26) (ReplayFast.packedGroup 6 0x44de3398e70a26b20a4899c673181d44c62088886a25b13f427a8b5c9a170024005800d1a22267c685896910363a344b888290ce600340058009181e24a418989410822449686888869a17206c74689710012002c0068d11133e20a43398d0b11822644433887d21a31e444be4d0b90363a344b8800900160034688899f21a20fec685895d0ce620a4189896510da2202685c81b1d1a25c4004800b001a34444cf90d107f625844ba832506460f941ee9125132222dc68586930796446449f5125905219cc6504d0b92c2206c746897112ea00a4013800d00c6002445b88b50d263f1c2cd911912aa04e40e380890d661f4468550d192c225d40148027001a002c004911d12820c8c868899108e622dc45a86931f8e166c88c8955079604e426381c705a6022288ec3bf1f1543464ba869b12c2002c0048325064644644aa83cb21a2043c0d084710991446630285b316f9434634d86730c0a00a401383cb21a204e2688cd112232230c88d8894a233344488e899112ea00340058009224a44644a051258d3620f4189903312c9446688e899112ea206c74689710c0a34444b085b30d3625a45be895500be00a4013800d001600241bd9125123244a489681390276216444a83fb223144b640d8fc7021e069c32c5129903607340cf91110cb144964388c789a2325d488e89910632259443991251a2225a2892c81b1d1a230c5e88631118622443c083b3223a264418c896510e6206c74689710016002400689750d3620f42d9830110322544030805f00c625b48908b0b224a196448c8663225225f44e389c3225a26544c0852501121f3447f512f996e24f2896c087060200340058009138e270c4ca898122571f2c8015129801200340058919224f14dc31c512590361ac435b91238b261972890c029004e071c0828138a23b206c746806100be22f444a911d06220c6421e8de1076611e45e888b50b3618c489081050252022416984cca24300a4013837502720b740e38088a23b22f444a83fb12ea206c74689710c0a16cc02f800d001600244b0911b12d2447419c831307ba250445b837b1f8e444488c911f96fa24fa88cc831060200a4013800d0016002409c83cd126e35e44be4339a236017c006800b00123ebc19c910f223224fa88ec8bd112a446c40d800d00160024349869516b222dc48c83dd05be19640d4848ca237002c004843308460c8a88cc9611f5e3e2c219896912ca112c180800d0016002400d9117870a44564228b80a227068c45b510f917a00a40138009221e3f1c09c9111834a0732887cb59116e0b7c24681ad034604e2886c69b2065442e3d78b44a2130f14883c0df0699441642085fca1f7210487d51038a323b72880c51b0a3a2d0287fc439087601aa87dc5190e7b1cf438350f7885610b476c806b0ae62242878ce9d0cfa2254448842b085a15cc03550ef82ae197247cc5b30c1623e286fc0f5146943761f982ad07f143066d683f705ae3bf285ec82708220e3c0fc90b6a1731b3440b902da05a1bc26c7c82f1b1d42de37990b190220cba857c3ad17860dbc0558481021138561d683ab1f292d6e24183f0926707cc5ad46fb89160422295c83b1dca22841078e148a3f209c20b879d10fd066e367872b10761edc0cd8702858f0eb41b7419b90ce1edc41d889f0b0614ac01b88a1058e066c39586cf0f22209c5c986fb12661bc42c184d30d36147a295c7b70e561b3c3c888270fd614ac37842c7858e3b92854c3bd11b9427e37186e5132914462de85110bf9424611583b704e542060608309066141fe2088391104e0cb419780c70182204418386f30dee1e6c3ce84f116b92d9636b8b64a007206480150578022004c01d5039805200b42fa502d89de17b2813c0eb2159408e049808d0a6a27c231dc5b50c75403e3db8b929f7b0acc17c4f9385ce128a7c7c39119613de615d843c9e8b136c2824f0989c6164429241958c2a06526c7c1f91a61333e44f8d3b0f6e2bd2611c0bf0bb12e4e04980910fe52dfe82781f914012c4669d8afc93a700dc01985fc93a313f43c98d7293331b445c9490f872e0e3c554490b87fa35da482c781112d23e606485d888c718340cac5190e06203c2fb4007800e02a4535887313c226844ad81950d421a7c231855b11f1118e34f86a110e627844d0895b08c623e647788f59ec21b6c47286770f2e21f236dc679081622020cac0a914d621cc0ca88a2836f16a4313908918be1b2433c81b6832b02a45358873113e02a45358007134227843de887312b63d847cd86770cf23a62003c0a914d6001c53481951186437c35fc90114ad14be1cd81c1094d084e36d82130e0913de26e81ef8aca14120cac0a914ce3e4c0548a370e9a2122080c7e30be502a61ea800301523f3c2038f0915e502a60018007160e040452888c3155a0bb41c783fd060a0cc405f852f14a2230c556838f07fa32d40f78305066202fc85b80a909ee2b3c35f80c5032913fe28c852c832b29441768a1513aa263c25484a3032a1aec2268add0d3213fa27bca51066a13dc33e8fe08abf238c02b40a994a2230c55682ed071e0ff41828331017e02a4297c60311e902a64618aad0abe2b3c52882ed0152360455f40a994a20e3c1fe8cb503de0c1419880c50a5e1afc85b8a1513aa263c33888e51c6212a40dc8abf0152)) (q (ReplayFast.packedGroup 6 0x34257899f06922584259899b1072462440f91868967230445a44af869222fc45a895100123f1c4b084af23122624005800d231a25041bf8955161622fc8c5895918120de4013802b08f608ec25b826c895f25841a4895112ea00247e388bf0d2600340059197133646542d888b508f611f404486ad0b963e8488f8029004e12bc44a85dd027a12cc09d44af8052009c25784ab0271465e0058009001a46344a0830312ea22fc02f8063116a112423d847d01121ab488a895511ee2c2c34584af112946564b089510692002c004800d231a25044128839060622fc19c881d116a1b34239847b08fa259404486ad12ea246443c8ea292a30d244a88960a3230e041bf898912aa23dc4b8913712f925464a888b2a2e718144ba4951801600240068951128222fc460899f133620ac41c9189230d43d634e90f4984b03ec2fd4951867200a4015834f06a2465425588b8869325844a8834923222574006800b001245cc4cd8fa110720034005800923124634612899ea32b0ce4014802b069e12fc1a8519192c20034005800912a20d248b9899b10720e044129187909645de39f897ca2e711f4006800b0012230445b8693035e06944ba8b0b139e24fa797c7431b1d2c2e0148027079604e21a4c96112a23cbc2d887fd101611f40418085001a002c00488b7117e267c585893d04760d244be4b0b801a018c3e489850aa21e145854f2f801a002c00486af22ed0d2640287fd001a002c00488c11336464c4ac83491e1625021a4c3390052009c01583bb06921304136495192c225443e88985001a002400587d5127a018c23d82d900c225f437587a9232a461c8b98f2f1335461e4b0895105b21f5400687d1010e261400586eb232a46448c39196a3230ce4006800b001221a443b899f232224a28cbc97d001a0024005893d12c2465c76389ab0b821aca763c843105a3b1a8cbc3391039465619c85b11039464e421838b04994646239918f88460fc28c6c339005200ac2198350a3130ce41bc83812311462e19c837906fa46267e9895ca30f003400580090616461c2398928a2fb11cc45b5177923216ec4ba495181121f3c4c2800b0fa60034004893d0b2a166c4b0806100be018c4be87a912a226244609173116e45dc2398160a2e72304006800b001222dc2398965061621dc7648827105e267c5df895c92a302243e78985001a002c004897d0f061f4c49e806300c21ea44b082930b2a166c4a8917d1e5f46244b0800d001600248c3917310d221dc4cf8f2f1251461e19c800d001600248c35189867200340058009117e267c4349173230f0c2c181892912ba461620e83f0a2fb2084006800b0012202c2d888b7117e267c585c87d001a002c00486610caa3e7a4a8c0890f9e018c03087d3001a002c4be8985001224f42ca859b12c2254402f847312ca2c2c185887722e645de2d8800d0016002432f89190b76006a8b9c8211d910ce68b98338a2ab0b4c17c506988921a4c45d4f8b889e41a219cc00d0016002419c899b1f16268c1888941104a45548be88489f17003400580090672266c41c8f8b22ed460e3de86a9114d156625381710945155e2ab85591a8546060ba84a502e605bc661417582ee05d4661513d83e6235288dc7ad114d43461f182909f170d54868800d0016002419c899b06f244f41c089a712ba446c7c550d1801a002c00483391336267c868892906260c644a0896110720e048bb516f85ea0b82868c86d21a2003400580090672266c40f916f10f945fe3ea8088a2fb002c004800d0672266c8bdc837003545e6113847506e945de006800b00120ce44cd8b3312f945d64d18451063224a289ec00d0016002419c899b07260e1c89e5173801a002c00483391336206c01680290c06186c2f889aaa2e30a343bc516f903645b6006800b001219843398e8d135504560da80eb0052009c3018115027625528b5c745128545a64398dfaa2cf06c40d583f4a2cb06b409c5113a222444c0e6516380be00a40138d0aa2c31d4c847893ca2bf210c1ac515d85da14ba8adc1f9129e252400e89d1229e2eea8acc6d30daa23328abc061004e00ac1398277059e0bea8aac00d001600244be874112850cde0fc8336a2a708644218704a2a30f34430514f8da61b545ae514d85da38c28a5c0c910620cc2885c5190dae442a305c60b16f93abe0fc8743216d342e0a0813d0342073219cc9750012002c0068eaf133e342c19c91498cc238744b6513d93460c444ae513b8b7632da88ec3690e4d3ebe29287268673206c006800b00121a4c34d86951322246445e8b59116e44ec16f8339090e0fac7d7808886732d6445e88b705be206c4a8806100be018c19c848b01122c2c7d7c5950cbd0ce645e88b71f5e2d6416f881b091a0ce404281a911261f6c3b2865e9f5f11cc23c8faf06724472757cd0b0cc225d440d805f001a002c031800910f61a4475786030c5a25b449f897d104e44f4349869b132236c4006800b001221b449485a9228a25a48a3c1c10d95451623988c1116d44f668586612279450e39791418d9e2d1628c8b44a27f1eb473e513d92da38744ba513b9036003403186930d36264445988b70f921f4c3ea8551011206a432f4d118a323f62685c81b001a002c0048e8d12e234444cf86731a160c4418c8941198a259289cc6731101) (q (ReplayFast.packedGroup 6 0xce4006800b00123bc449b874722f62eb28d7c089001a002c004844908f226448d6cc29003546ae0448339106a20cc4c0899108f23bc28d3c655234b166c3bb51a18f9e1ab445d519985a20bea8bbc40710fd305e1c9884a8c13182460b51579076001a8a4c2db046d446e09481ca9d1b23048ab49858c9a153a120c86d10fd045623c89908113003400580090112266c08a8603048225868bb8850832f16cc8814115822a258441c898901130024006800b0112257419c802900560d3c1e18937078a24fc1a883fb032e41e44b441158012002c006808912ba258408a830b125226144cf87ff101a0ce4014802b06a212bc6634985867200a4015827d88520d4208ac08912ba065c4b48961067200a4006800b001200ac08a844b12520d44214899f005a12bc4b8882912fa0fec6e04115822a0906044895d06720de47e94115811225740cb8969067200a4006800b001200ac08a8989069e0d441e283fb1caa24fa08ac96106b60d64044895d032e25a419c802900560d441fd84a5094604541208850811309f44b0819712d202244c88457235509f60cb805f130a00a413e8955004e25841818975108a25a41bd80891322115c1ad80eb1d1a04e24c2c60312ea065c4b48961108a0dec006800b001246648a489750112264434d819712d2258422b884504fa2554181837b001a002c004862d079a216c4b88937106216cc1ac82191302446c39086cd0dc220544378984a29325d40448991032e25a44b08457108a0c0c1bd8bcea2270bb4887c5a90fe502260cb832500120034005910f1252469c889897504fa25544b0830312d20dec0148027229204ec09c86030c5a21641e6897112da24dc8d08089133e104418191a48113211402f8063225e22542248485090e1a2c1ac80890d5a086445987d3130146860cb832500120034005910f1252469c889802904fa25540139149027204ec1e689370c5a25c44b0896906060dec1fd91a4a25f25c42d9800d0016002445a88b70d2646848bf912ea3430ce4030805f0016018c04186af03561a2c1fc88910ece0a4a8a4d1a7001225d4192819700c2017c0878fc7035a45248cf88b6a2270ce4030805f039a068c0cf91a1222546ae4b08975108a09f44aa8303032e25a41bd805f0052009c1ad80eb1d1a04ea0fac40d03ea0cba8d4c40d065e0a7425151a792c225d4422800d001600244cd860f032e25a441291a69d1b06d40e681a3033e3a32887c96112ea211413e8955032e25a41bd800d0016002488789ab2352180c3169198a3530024006800b221e26ac4ba91ab1336209430791a8a35709f44aa819700be00a40138009005a22f4889813b021e3f1c0d688b6a353065c4b4896112ea21148d3c37b1099443e13e895512ea065c4b48bb113120ff44b083d506060dec02f800d00160024872899f221e0f3449b91a59af625f2746c19712d225841bd8339001a002c00484a519960fec74651a390e21a5c5eb51a187e6467e45e844699d70c0c1bd8ceaa33b0a341fc519b90ea20522afc55f00894666618899aa2ff1f4c8bf519785be12528cac28d090a0fe28c8c29307ed4636422830306f6115407d835a84830b8c107802700561ca4120827112b11aa635485150bed332e1bd844b199545ce3d88e40a29325844228303032e25a41bd8339001a002c00480eb021e069c1ad81ad08963a361f98928996306840874b0b8ea6218a1a4c86b1b4d09f64b08303032e25a41bd800d001600241a4899f096e09f44d544b7882220ac658427d92c2065c4b484b708aa114c004800b001a0d244cf841110560dec016860312ea09f44b645dd8d32029213ec0f5108a0c0c4a78949003a4204197835d0a220754468827d167e145480d44b7832e25a4004800b001a0d244cf841103822584259c37b09490d26004800d0016006c4b0800d00160024422861101ea0d244d5911f174a24621a4c96101ea18440cb896903820dec0648118832f1774004800b001a065c4cf8b0b13120d244c88961096e12cc49f89750c223a3225bc00b0012003425b801aa073032419b44b78c06108c4618e8d12aa18b44b884b712d93a3634d883f001a002c00480f5231226ac88f8ded1231065e0058009001a2c2c4c489610692264441f887b032e26ac01686030c5a25d449f80f50d3640e474685b10bf540e64ba869b229100b602f802d0052018c2f890390b821a3a0cbd173032d462e30c8942832f002c004800d032e24fc4b083491322006c8c4c69b2231065e0058009001a00ac2ee8b0b13123dcc4a0882b069226444338961107e12644a481110ce625d42d9869b1e9230a423381970bad461e3c88cc0a2db20ac43f4b0b8bba0ce4014802b1616257420e83509f3f08d43934c07882e301a257c00d001600242578f9ea23f00b4014908b8cfa39ae2e085f2961725841c08825069226448bb8ef292a320c484545dd92c20d244c8896510e611846148974896f22543308e6b12f912ce014802700120f2c0a0813d038e043a257c00d00160024339916d0b8226aa1a4c961067200a4006800b001200ac1a48951095e267c2598449115e11cc23d847d011212dc4ae834f09560d4225bc009001a002c356891912ea16ec422859712ca21b4185882b232212dc4ca88eb200912de185881506b21b3436b820f0e4e2602259c0090016) (ReplayFast.packedGroup 6 0x24ce355845b114d160e34d86c0889f13f427a893283e317f42c185fa82eb07dc0f88b5c811316cc2ec81f9005613d4199832d10220c240ba86f311aa0a9c02b402d875e11b47b7402b83e60c1c199402788f200761d78374801b03d408c400b81920cda004c01d001a002c004918b003a003400580091356003400580091f4225d40158027131100ae301800d001600247d0802d1311009e30180890c2225541dc9162803b25f4044800d001600240158027003a25541dc83b5089d12be37087cd22e100760448027005625f4006800b001200744ae83ad0752113a030c7c911690076004800d001625f400e8981005612bc0308009001a002c4be91ab126e1d0c6ac8942929f069c08449498d4a34ea030c061133521963a190bc895f0024006800b12fa0224013802b134e0ecc1d7844f933624dc3a38850866f1d2419b4061a2d6214200ec02712fa0224006800b001200741db8060822b10340fd832c80c703ac1bb401d801a002c004897d00c20074006800b001224dc0318969004e02241d683b9128212bc49f401d92ea21044be800d0016002449b873100c625a40138089135604541d6894103f225b428c801d133e447c48c85bb0d2a17da00ec00d0012002c0448027077224fc1d6894112fa253c4a4801d20fd06760a3844f033912be0e080c9190e250a19cc82f1d8504564be800d00160024030406392fa009c044800d001600241d9806199fe266a02fc2dd1169009e015800d001600242578729004e21444cd40298b7600a2013c4af12da009c015897d01120ce4006800b00123f4c4a0882f00be26ac08a802d12ea2154031886500c230641b8896508f202a441e899080c30224030800902120db404181a105f21332432c089067200241b783730a5711dc0844063801a002c0048e8c80bf002c004800d1fa62504394805f126e25f427d8729066e35cc06580c50f2a456a02fc97d09f617340058009001a3f4c4a0882f00be018c8d5893d0d9e14ac2d489bf0de2267c3c088910d1642ec28c8e4e866f07e419b8811177512be4b089890012002c0068027236a267c0448fd3128225f44b8893700563e0c4948c1908da01844ac898106720dbc11982f910ca23044c88867095e3dea432c05f10ca13340d0911a92e300340058009235624f44acc52b10bd009e0058009001a009c4a140298d4a17ea013c00d00160024013899b12fa00ac749402780160024006808912fa44944b8882d0052009c65f8991211a25548b1895912ea25b409c84fb020a44bc4cf86731d9d44be4b88fd312fa0ce4030805f00c622f4897843d112622543c087a90d16270c4c08b7722fe1904459512f917a0224241912ea11b32fc4c8800b001200347e98941011244944b8896900560ce406481c1235e42341b851af8112112424190d512c932fe89289710052009c4ba8cbf12aa458c4ac813901d6431a65fc9750d3644944b8800d001600247e9894112fa20b44b4802b0192070465f86750d920464006800900163f4c4a0808900560ce407580f306e211240e08949003a3db4253840d05ce0332892c00d001600244b491af224a264408a893f12ea070434d86c90b52250a892c00d0012002c8d78115127e25d47e9894112d200ac892899f117a447c42f89190b761a544b6872912fa00340058009196e26048d58d59126d44964be882f082212bc89251b7890622d260ac871182946be00680090016266c4b0c02b12c13a4e3a2885092b3022419c805f025207340d1837080570034005800906f200ac4d58e9313363f4c4a08959072625a24acc00d0016002401589ab1d26266c4be895919fe24f24acc379001a002c004802b13563a4c4cd8fd312820e5c4ac808906723bc423c91ae9d270de4006800b00123f4c4a08115127e0e541c88959134e3a368d5893d0a5625d40058009001a25b428c8e8d133e447c48c85bb1d253a364be8089033612bc4c88e1d08f246ca295c97d001a002c00488c31182267c0cd8990805b02245e888c300590456044805f0052009c81f862d028204f40d0802d11860732015c37912fa022419c800d0016002408a89891fa625047468991005624fc1ca839112b2269c8d5893d1dca1edc107852b06de21cc236892880573a344c88089001a002c00491bf089200ac236896510e646b28d7c991011211b44b28873235d00ae0058009001a0de47e989410112017c014802712d20e3c4ac91b7005546fe1bc808906720dc407590c712e93a360058009001a0de408a89891fa625047468969071e0e444ac8955235624f48e091bf12854706044805f0052009c245802b06da073409c402b80c2009c015919904d946fe044833906e203ac4ba85b3224314648824e8d86f204544c48089067211e4460837101d63a348908975236642b4420898122fe22d2746c08906f20ce423c836f06e223040058009001a3f4c4a0805f127e0e544ac8e8d04b613348dec1a1039546ee460885ea37319cc6a151b786da04e40d181cca36b230c42f4e8d86f23a3442f51b38d2622da863c83d218d3f4e19c8fd2a36319cc72351ab8112009c01590918ea6424208ac37912fa02240308027005633fc4c091b1022a2564115826d04e60b4439482fb23562eb208ad1b112fa0224006800b00121d1c1ce8bad134e20cc08a51b1811225f467f898106f2)))) (q (q (ReplayFast.packedGroup 6 0x2a2a2e5c20f14061d4c503872920ae2d7c42a805b00ba1ea43d5889504b2280c3a98a070d9e27cc42d872900f201ec5ac88b50b9639a411d801903c61ba40f0877f130a2072734c05b00b211e4241843c8b971e0403c807700b610a4711822306220a441a785cb0dce245c06c8e688b971dfc40e84e90162178432685caa0af1b3c3d68705205321044fd4fd3869e02c45d14fd1813202541388fa190b609b2175c2eb16d13e4603c807700f616c42e085f70d2a0522004c00921e13e2600490f69ecf002487f4f4d8012415a798c0092145052e004814a8923002424841138012044a644c00919113b860048ee09db3002484e492f801224ba766c009205101fe004807e848f0024123407d801201f201dc009007502060048080807b002401e403f801200fa6acc0091f112fde0048ed88f4f00243d34ba380123b325b8c00917ed2dbe0048b7096d700245d1406b801201aa5aac00916d504560048b54809300245b7402b819207040158115023e43844708048997f062c0bf83f492ab206c2f988f701c512fe004803d007e20644aa8723127a24e465f8943097e22546ac899b117a006c4cb8e958a32387a6acc009007a00fc40c89550e4624f449c8e950c0633fa25fc009103632fc25f8e930be6250c01e803f10322554391893d1d2a245c0c3833d16aa038c4ca862d0036307c4cd49559d2a32fc25f881b12aa18b442a8e93112a17cc0c38d5892ab266c39489551d2b32fc25f881b0bda3a4e2b985049d1b16ec74a4e4f8e6a442a4aac60312a935ae4388f4c9ab30cf40714cbf928619f448c86611bde006a25fc01b097e250a5aec6110d8912fe25f867d1232264634a89618cc2387225fc8191122225c25f89a7132224645ae88bd132e25c44b088710d2e22925aec897112212fc4d3899b16ba180c399895499330ab48684ba985660bea399c009103200f401f87290e662ea25aec81b16ba17ba4c8c00900fa225c4c88891103226fc45e88ab13363e247d0893d0e6625525aec3fb060202fc19e8941104a0e4c19849bf80123f4225fc009086612c425f84231f21264640d8659173226060be816092c3115c8ba495590a245ec424881f104a267c4a088cf0622269c1c389a2919f002401e803b130226fc004898112c222fc4cb88c3086601fc4d188cf125225545ae8c871322225c4cb8c9921ce1de264cc009133601fc040891710321b841a68939127a1f7c0c488210ef6464c2b38f67126d321e155829092e300244b84b5d92c222fc461899b1346265c219898110660d2c1a98819001200f401f8b5d135636145a6872917531c8c49e4b5d81be24fc49c838d1665264684d899492ab258445f89971186266c0cb89551271233e4c08961117e265c461899b08660c4c46e834d001220cc03e8917119e225c0c48b5d089246b40048833122e1fe4438891916e219f410289ab126e186c4c84b5d80120c4c60e83f102c60aac5b848cf8626065c46787b1132926064b088c313360de41dd83bd126e24fc3a68f3092c325842198c6d1126065c15a85750f512556410895492c310cc44a8009007a00ec4c08961137f0c441b94961801210cc4c084cf122e2584851807d007a00e44d188930aea1ea415c826d06a624dc0e5813101be30fc4d5899b1626208c41c8991871621324c0c379077e0e9c4cd89a3127220e45994961801210cc48b806512ea133c1df83bb074e266c49b89a310721d346368ed912c125d62198185112925b60c281ca92d305fc0b1496587022fd24aac73f0f4a3bcc004899510de1ec45d48449106600f401d837906ea268c2308457070224a44d389410626108c46741978012245c3d18b550876065c4cd896512d2265c4aa8975134e1a1c0c489ab069a0d446b58207078224fa4b4c00912ca24e40cb899b1042245c5aa843b007a00fc4c0889512d2269c4b68b37127a262637087c90e4d260600489651272065c4cd873f122e2d5421d8687031226ac1a6861b12fb0de442849758012245c5aa843b032e266c4b2889512d2269c4b68939132e20cc599496d86f20e7c1a680db127d25a645f895492cb00240cb899b122e2d5421d89390622268c41c8965112a25b44aa896892e31eb43db8f89127925b618889a3107222fc4b4cb57134d259600489390e7e245c5aa868712c326ac30d8b0e832f002448b8b55087624e43d1878100fe02040cb88bd112a1a1c5b88189135632644ac831320061f2449e895d8d9e1cac6aa894292b30d341a883c3040d065e004803b007a2f0c4d1891716aa10ec3d1807d00fe00e44cb8955092a269c17d8457032e25641a6834b02f6081c60e827522c224a24acc3c50786257449f419780121e8c48b8b5512aa269c4cb803b007a2f0c4d1843b00fe020440d8313032e24a419d83c5127e256444a8b711232326434b90030f5a32a24acc88910b217bc00d91891355065e0048997103600ec01e8bc31346115c3d1807f09320bec48b8b55087600e44ac8889032e036c19f893f04da25768ae8936832f002401d803d1786268c01c8fbf04ea21543a985ef027a24f44a1801b1356065c49f4959887622544308687030a06246b34955801210ec4cb807d007a00ec03f895513362f0c1df88c3112a06140c484c9069a0c4c24b49559272208439f88331f422122467c00900fe265477e88cf1c81) (ReplayFast.packedGroup 6 0xf8c6de523593be1d0c919c7810de548c63d88eeea43b279c5098867230331e44fd50e796be08fc02c80170a9a19543bf865d1cde3f9a6dec81d122f17242e3891698c3026404a827703b209d24c9c27704ea0764105494d98c227ea045c9e7107e022c5ab8a0e811748c44fb89e713f61a6c2d986051b7a48c44fb89fb0c0a16cc34d882d047a279c22b808b129a04444f985a90e8213ec4c985d30d9214d424f80450f2a426447049938b52181434d89930116460436490e70a6a14b40dc80450a2a237c90e88ef0f7e1fca918c9f30b5227ec306923113b618b41e691e4a4631a6c666522f8ea608ec136522d815e2072915c0bf0662037c4f152298f0a352a913c07b00ba17042e285c30a9e2ebc48b4eff8a323bfa912c7df0ef1488e42487451405488643388a2a43f025c04a8059028204fc05580e6a43b264c045894d05d70b9c175505d86e241741ba521b9052350a90cc0bf027136a644c8099012e325c1d980071b52133290bc49503c20fe290acbc30929484e2e3881c8d5703cc35585faa4230ebc7784b858b922e12907c74f1897010c1cd8c4aa41b21b4200887ea4171ec48b452098a9a19526f9c8331be5481e148877ea40b1cfc7794d979b2e128a8ffc07900ee01ec64b8fd113ce388c1078f231235478e393871f04ba1d6a65dc23f0f5a1de414791e28c6b313c4ef423f847e283c31a89f7140627cc8ff8a070dc2282c36687831975127e24f8d04a40720844265201869e02ac5d151ff8c6a27dc11f8a0f0c36280c11f8cff141d390e1bb825d06e131763d78c548c6b01748f98c5d142639b440b85f3140617b431a823f141e180c7214d919b22212262ece7518b947de0af83f69c871b847214e6190320ebc1b84dc981a618ca62ece61102e31742f689f70ce6372262ec23f141e207c30189f30e9631744fd4e3f8cce05226e4c23f141e207c6e78a0b1b921b9c3748917047e283c40f8819102e01e403b807b10fa221c435886d07f605244f5815f1c7e1972730c4e100ba1412680c7851cc108fe11f8a028ec720a466044ab8f02270a11fcd0109562d7c40b805d047e278c8f9876313ee17cc7f180d90dd21b9c48b4763a3fe1d8c509879123eb281c71dc9c313e51d8e11f89e309562d7c40b8097012a01e403b805b00f601745e291f7112222543d487690ec610a437486e7032e38ec50b8b59116a12341d686b30cba02cc056813923ea18c271dc23f13c62d7c8fb8895085227ac5e289ef13f647fc50388411c7645a28fbc9fb23fe281c4208b5f117a285c34d91f6a3ff12ac5af805d0dc23f8c8fa89f7105a34ca11fc4ab0d9a20bc11f86e123fd34b642c885504ed08fe505823f1a5947fe4fd8a0710820c9425586cd00b61ba410589f30a3248049018a130f2247fa901cb5f112222f470f8a16a403281c28c86e900b60c94105884109561b343c091ff987a277c7e8820f0e0d47f64488a12a3eb205c8f985f289572d7c40b805d095647d2652c7910de12e0e4138ca48957280c41686cd09562e0a8fdc4e10a1147e64168741235d47de71d8d3b113e282c43991f913d512ae50184ab0f221e0c5098a0b117a1b8450b8a0723ee387a8fcc6e1140e20ec37486e7122e206440b807900ee01ec44f88a710e211240a4815f1c7a19728fbce7b13f547c622b88a6a3df1cd46694d298ce639da5f5c15f0cb912ae42e8b5f17d6284c44887810956285c71d8d2897d712ac50b8e3b14062174394879117d512ae2558a1310c2280c3c891f113c60efc1e183c513de277c4ed82ed23de1eb445a84490a5d47c650184ab142621841bc885d0e522d7c40b805d23e2277c1db83c9079a279c4f789db060612dc8fac9f70bda47ce2708504a3e31e4441386cd1d3547be50183bf078627bc77789de895721845af807900ee016c02e889511221ea43b188b509560eb471144ab96be2254430889100b601743d48763116a12ac4f7844914061e041fd837900f201dc03d891b105e3abc4ef83cd1eda276a8f6c4e11d2547ae2668473088947a618183051b52279a8f3cf27046902d605b80b4a3cb025c04a807723c1478e18c8fcd103a171448b51e1828204fc055810ea3bf037c2f751dd8336284a8edc46d23b205ec5a851d9874e0d328ebc437022947561db885e9e2310a478841ef90a607ba8e9c37322920dc28e8c83b1c81473e0c485ad239b005c07251cb851e1df28e2c34f0696061c8e251c986260d2c8e3c425084e01aa8e2c2bb00d5405639f9014a3870c7c19089a2a3831d4c5f24bf190422fc2809c3f902fa404a8dfc615196d46be3c18caca35b1b8453c819b14f546ae2e485c71345462e2ba818b00d545fe1899106a2f7045421d889498bf428c37b45a184521c820b8cc5f0d821b142d0817116d145d623e88b6a2e322fc8b5c7d508f622d28b1c8c1181145864f38011001e004c4d1515b862a0c4c801912f8ad21eaa892c02500461bd2891c0d901c2058a88fc5c12246328a88dc60521c1442e05b8fcaa1ff276c0088013001e24fa87bc303108a20bc6b850f186060dec1ac50e78b4e19c42c150e1837e19d436250d190360dbc1b990bb835a0422858c18701c5428e3fd90b0a13b296465b8a5ca11b1ebc532507f916e3f2c1bb5057930a21141ac835b043203d45164eb7946e298c5298a57176629524c2cad51d6e)) (q (ReplayFast.packedGroup 6 0x25402d85db13ce08ac23c83af242209b4188831b0415176e50986270116285c48b85da909f1d044278e129a1f27bc3e1c39f1c2506664f9874113e616a4107823f0116285c68787270a1a1c840cc89e7122e189c29987c3008636945074d0f8116285c4f987ad0f92282c678c5a9192f1e0c3f5419993e6022c50b8cf1141e36ec64b89ef13be1d240cc87ad222506664f98cf1141e325c4ef80430e92189c107823f0e4e14340cc4cb583f2022c50b8f83196a284c1fd88bf1129340e03c807700f60c4418c891b1d8627aa67dc479193933c60458a1719e227cc3a28e1299e30de41d0839f0732277c4f789e308f20c447784c618f061fb248bc38507120e344f789df22c6283a3e1c62919f5195e39f88211a6118d633a88e481530774105408b80f601e403b8635123602a4507883310421f0c4ed8d910c6a02a4507808b13de016c394874713be0f1c6308d0e8c6b02a450788331042022c4f7863513ee195c91189f28caf025c04a86030c5236da31ac0a9141e186c41088330c6a284c04589ef0132025c48b841d0cae219c2248c2913f5245e31a8a130152283c30d88331042245c4f38d031091245e0548a0f1042219c339808b13de226404c809700f201dc1aa8497122e0de466384c4922f02a4507861b1066480a32bccf1098918d60548a0f0cae27dc30d86348caf022c4f784331132026404b807900ee195c1de910722fe131418884968caf02a450789db0c5218d641988211c4d02a604589ef0152209c4178e81142502a631a89f716be022c4f7805b00b2017432b89171a5232ec6ad88c31a66284c3d580e313f620f40548e7c997717d42f785c30a0902a63d88a0b00f601e403b891b11320f2c43191e50ea602a465d89ea9a67022c4f788c314261e444fd83bf1186284c4338099012e34cc64084c49a67230c50988671e39245e4f9808b13de27ec48b8bc5077e284c6a387411a65351e4338099012e32042664d338c6a27dc4fd8d330cae022c4f78917178a284c34d89f300f201dc03d8d610a4a39f43d68e1d0b86439c71f49178c6a27dc4fd883d0c5a276c32b808b13de08fc04c809700f201dc03d891b122e14346b08c0913be07e41ca8da913ce03d4181835d041e1c8c42d8d47099d35864fd808b13de08fc4618855142644fc38f49178c6a27dc4fd869b0cae27cc04589ef047e01e403b807b122e230c42a8a131c3a1d0473e86671a661eb40a4871f0b82439c29249178c6a27dc31689db0c06195c4f9808b13de30244ef87491fb1195e31a89f716be022c4f7823f00ba281c36789171b7e195c00b85c50a0a48b42f94657940e20ec4fd89f30c1a14646b08f910cad358604c8097178a0efc5098f650999195e31680770212281c41d89fb13b6226403d86b716be026404b807900b6016402e891b01c617cc282801909ba082c6b083b3183213344f5816123d221cc32b88150b7605226b0ca0700f2279c11d8f231fa235826dfc08b13de18d44fb891716be016402e8d291b7e14142e18d5b0bdd36fe2fa8d5b91ee30fc0714d29802e17146df4cf7802e038a48bc08b13de230c8ee4635905a18d450987911a5118d631a8a07011627bc4618c0913be01ec03c8077178a246c41688990132025c48b84cf084627ac91b8006922f07e4416837907660f2c4f389db0606360a31ac82d011627bc03c807700f6066c5098bc51236245c1bc83b307920f2c31a4917811627bc0cd8a13118633dc3db883b0132025c267842313d61d7e43988a08c6b279c4ef89db0606356a045c9fb13e6022c4ed869b1b8a346a045c83d0116245c31a87ad113238643af8a07192e46043d88a0b244e27dc91a8a13248b219c89b52359132126404589170f5a18d441e8e190ebe281c64b91811b8a0ee43d88a0b244e27dc2d9869b047e01e403b881d248a17ec0758c11092610a491a524593ee025c04a8d4f204e04e2913c23f1b9a001c91389eaa48720f434d90588ebf022c31a83b9107a1a6c6e2875f13ee26ec4f9475f812e0254316813f13e603ac3af4635941e20844198635140e1cb46c84635941e20cc41089170f5a022c31a8d90814b1a7c052524191c2011a913d227103918d611f87290e8e18d248bc08b122e340e394805b24821cfc5079243140e1cc44ef83b71a063186630820aa4871cfc5078c970e86277a920c729013202549208a0f0e8e1cb44ef8a070752327a920c9f30e5e1d245038c9713bd245e48b9237907a27ea48bc917246d25363678704922f253422889eb0116112418c823f103a27ec18c8899047e01e403b805b00f61a6c73e889f142621c443781491416245c14783f91e22194c5d787df192e08c491fc20d03d548f62e08148a4770c4416352398cc61b1291bca0f1042364291ac23f103a016c02c834b040e076414783731aa603ac2e089f713f6431e30290c6a43b0764103518180f201dc03d8319062227ac48d8f53905e001a6dec79511c92e7641f86cf0e622e72045c08b13be1d0c04589df05da36f490e8e6d13ce0e0c22b84a307f63d4c44b4e19905a20bc70c89f69b7b279c6de8809230136f603b807900f6279c8d18149243a1eb444c8499092a08fc3d88a0b246a460443989eb1e220c4c1478dbca46b487473689e70116277c41f8079113201dc11f807b123620bc00381f913d648d43bc8897051e) (q (ReplayFast.packedGroup 6 0x218c04b89df0ea647d204bc0951c52022c50b805b118227bc17688bd142601740cc89db078a218c39480991a3902560458a171c52016c45e8a1313ee19cc46089ef0132282c03c807700f644c448d405b80f601e403b836b1236016c5098e2916be282c0cc89db00ba025481f88f710c2279c63a89ef06f20c0c208922a812b016c5098e2900ba01ec03c807706d6246c04c8a0b0332276c4fb921f0ce60f2c89889ee80bb38a4505819913b6180c31689f70ce6381c4fd405b9c522d7c44a83fb00b208fc40e8099141606644ed807900ee01ec1b5891b00b617844308379079a3abc4ef405b80f601e403b836b123638a45af889507f6026450584a113be07e43a1805b06f242da02dc36b0942016c0458a171c522d7c448805d0f52016411f881d112a06644ed8097012a01dc42f8139016e1d5c0878e6900c112860458a171c522d7c4488059047e207444a819913b6025c04a8077079a218442f81390b9602dc0878e6906dd0dae02c8e29013206644ed83c51b9a2cb44fb872913e60dac1a781ed1ae90dae714819913b6314c4f98dcd13ee13ec3018059047e20742d88a0b184502667148b5f0f0202643c891fc813338a40458a17117a128202cce2916be016404c833d06d61e0444b84a18f22284a1b5c059062627ac0458a171c52282c0cc89db06d6314c45e88c1142648344f7436b80b2026405f819913b638a46e689f71416180c25040a989c6400a04cc19913b638a402c83c5062e0dac04b809500ee043c09c40598116285c7148b5f0332276c03c807700b601ec48d8cb5117a22443c0805913de23dc1e589f710be1ca44f984fb1ae6277c0548caa80b332d47148b5f0116285c45e889511221e0403d807900ee246c1b5805b00b2017424c843d063e0f74105809913be30f450380610f5132d6714808b142e284c65a88c113de1e446814cb5942638a40cc89db0116285c3c88d0313de0f2c65a4d0380f601e403b891b06d6279c1808a0b00b60dec2088d0313d60c7c10580991af2277a04cce290332276c04c809500f20f3491782769a07282c906436b9c52282c0cc89db0116285c04c809500b636ec1dc831106360c744f7820b1a9e0dac1368d0313bd353e714819913b6025c04a8059027e04e431680e68bc317846a74d4783b6081a63ac097012a01dc2f78c75027534ce43691769a5b02fc1a94d29851e1de267ec0df06a132d604c809700b601648f584ce98eb17140874c5184460dba507c44b1a25282e0cc89db1042386450749e380f201dc03d86730cce48f44fb491788e622d20ccc199140e1b3c5058a130f221cac41386f109de43f40f6823f122e31444f788cb16be31d440e89e313be33f42f68cb499fb026404a8d2c93c707e44f183110626279c5d989ea98eb0664503872b1416284c3c8882721fa1b3c378891718a2232c4fd8b5f13de07b4088807900ee01ec67e891b187a277c694820f10821b3c63a4cfd9082026404a8cfd13be0f0c136820f18e933f62d881c105da0e6c67e83ad13ce440c4f94cfd90360d2c1fd84a8996b38ec4fb4c51922e06645038a0b14261cac413808b142e230462849178332281c5058a130e56209c48b8c51941e18a471949178332281c3678a0b14261e4439588270de243f40f6811100f201dc03d8b5f122e246c61e89df196a34a248bc199140e282c50987910e56209c87e81ed18a227bc67e89df1a660eb44f38219122e27ca699c1991a631d5c42f4cfd8e561b3c04c8095078609b465ad029041e33f2628c1ed104e026404b83bf1ee6133c4f583fb0481282e0cc8a070e56022c50b8e6d1416283c45e8891196a2f1462889ee996b1e040cc8a070d9e04440458a1700f201dc03d891b105e30f45dc86f113be07b46558d29076e32d2694c05900ba3f444f984fb13ee32ec69480e2996b279c0cc8a07047e01e411d825d03c6217440e86030b6227ec07a8e7b220932ae04c809510be21842e5826c98a307040458a171cda22f4448889519560fec21489eb196a31444f34cb58116285c0cc8111047e0c441d68c41103a217c6a88bc30b961d5a655c8bd022208fc1bc885f10c232ac4f7839107360e144f189df13ce172c5e183111aa22072655c07900ee01ec6dd843313ce0dfc48d4bc5917e31b2505c199140e18a467f4199833227ca3e1c0f50bb70c0c1ae4199833239d40458a17047e016c02e87410b52176c50787c313de245c4ef8753178a32ac50987ab196a282c3688d0f13ee34c4716871e9a6301ec29285c309b617b47f185f29a1f209c7174cb5847e01ec3e487770e3e32ce27185249957176c50781990e821f0c4f7891713be1d4c73a808b142e08fc02d805d117a225442e885f11221ea43e480610e4209548ff89fa978b022c50b87810f221e0c5098a0b0f9232aa48bc39b109f010c6ab47c38bb6283c3a0808b142e213c239891713d61e443e18a12909f213c4ef808b142e230404c809700f201dc03d8061099a282c1df8d8f1235245e2ed8a0f109e277c0458a171b76279c48b88c11cea026404b847313d61f0c509882710da32d44f183bf1e3a133a427c08b22c6285a3e1c08b142e176c5078dbb13ce245c73a807900ee01ec5e291631236277c4178cb48bb71d040458a170bb61f0c4f78cb31c251f0e3a087c28bb71d046878847109e1d6c0458a170132) (ReplayFast.packedGroup 6 0x10e47b3842917ee159c81a8a891532395430d927d24fe1b9c45b88b51252166c3e8800f171a41ea93fc77d0eee0b64148527d80b2224c935926d08722fdc93ccdf70d69395602c8e27112610a4935926d206a2a6421c8bf715123d9c2b38433150a0fec330844924de0b7c3e787c9152249d424581ad035229b493c86e9062a1df46438e550c37180c30d861d152a49ee6298a1e9cab202c3fc85d7017e0d3c1bc8e55143e0f141e08a95232628ea93cc80b0ff23aec3be881710321b9c49480bd017e034450f861d0bad49d602c8011001e004c4944e2780b249ac93683d5125621e471384391ece223c5fb8567158649d4572927b24de1f2493c526f8eee49bc3bd527b90f224ac0309279969a2b8293ac05924d649b449588791c4e10e444784331ece159c5fb8ac324ea22dc030869315c22b4493bc6051aba2aca93ac05915420f548cc92750efa1ddc16c8c9906563aec3e787c9190e00540088ae1091629dc5d98a45078609b41a7886102662e8a93ac05907aa205c40c86e90dce1b8448c8ae11d761dec16f87cf001e122c0d681a914ee08ec05e8bb3068e0d0c0688a4524e70134136526f8dd23aee16b82909c4f016443c926b24da3cc43438ac31126062456f87810cc2202c9378a771c4e2b9493988610c063aec75c527390f20efc1e283c3154228a4522927188964572713c8010ff2186c713526f90120c441a8834d03da0ea41d68a4515ca1d346f2526d80b21a043418f671e6149ae02c917b112149a602c84291e6222540c4834ca4cf016446181128e7b086439e507b9032205c0d7907aa4cb1644271854ea4c700642a48292a4c31d4c390525f802e042292ec7d5117547760d391dca4b71a8459f5259836206a432c525782ae0fda59ec38d14a520e641c8b3ca4ab3f745325253835a02f2928c9c314b1493e41f889ea49b06e4066524b8c32174a923c803248d49261128272a48f1d04652523d8ce6374a91bc66b1ced48d6433889ea45f1534292522d8a323152915c86910f9489e6e78a64a44729541858a52a43f159c2a852038c0a480634a86c0a3ff2a8c8c38a9ca3fb2a3c0fc8a3aa3f30dec1c78a38a3eb06b424651eb8cbe19540bf8160a3d3019434851e58f222a3a8eec0b302c147461c2844b124d39463a08e50a39701640078f4c8b571b3c2d5508d8d9e39e263ed08d14c516ae63e87028b130a241f845638ac6197c32a817f0ada1a422b1c5890ac616aa8c1c60523031cac705c51909f6382a8bcc4410cbe19540bf85710d2145de113836e9a3303241c88d18a27f061c22351318b6643da886c3b707f2078411b510190f243da87ec1af1fa1439e107894ca16f122485750b58f9e22ca857c7d11169427e61e8a4ea12f0b7c3ed508586fe4452841c339149d40e602c80110026003c4cf50339da22bb2814c7810eee3ed2810cd0f156d406e1688274a01306b45d350058cc632f27f5cad31f4e290a7f1c6731fb71e446ee4fd185ba308e02c8c229f931d8443e4fa78f2230f247ac86d11e93abe4178eae9f2308f47c84ee1872a40e2740c4991dc1000e19280029c3320ec7404b838eba2e0a6e2c37f1c31339e3958dc48fb320ec67347d780b205ec035468d8fae021c3ec46898d12019c3464f9789aa3e5a7cec74119a53abe1c78eae9f2322640034f6590d23402652c8271949343e3a08d0e82eb008c0ba444f8046113a231c84108c53d8601b91009dc320f488640039132000a761c82d21693a064378de89cff20048104e7b90e63faa73ac82f216d0656420819491f320c447c4e6d863242ba671c08f19c539a62708f9c9c7f21147e44e3b90323e9a719c97f210538be1ea9032969721cc5a54e299066227a355c83d0d552ede41f8bb69c33211473f44b7872212da2eec60d0bb9381e41e91828d5320f43544c079056301a4b2c82512c937364138dc09b8b209c87e41f5871e07d236dc86d0db527463a189d09b7f21b47b045cf905a173a65ec8311979272e43c9096858b183416245818e62272a26bc4d70b0136ee2cd90049b6f211480d4ce78dae339a6d4c6d123f136963e091d0982b20f460a4029907a00a2304c8230c1116e641885b89b371b948044d9190e63f6a6c1c6e9239535e61d7917896b70c645ad432b85aa0caa64cc1e71931321e0ed8c869ac31b8484f4d5b80b2004400780131279355e3c8920c9aa30e3c7c14d4f80b200440078013134d34761c78d7a9a0701641158753189e070c391494f8166253a65ac059001e004c0088d58995729341158af698eb0ee41da8a43106e2932622c0591889308e0088ee096bf108c44a4b39874e11e41b74a1783820032509c82b0822282e1bd8d9a940f08648784a038d2e32a202cc059140527ee18f881c93ef230c44849f38d2e27be33386c093d71ebc3f549e790b604ea4f1c31909060dba4efc8311b05276e1888ba3240200548e945e18e9e42122e5c86718f102564368094894321b443e436b8802453211fc0df03330f041a7409981be18ca04bc52516710256415917681170eec1a5407b8c5a0f34431407983c608d203bc1e3103901763db8e7c80b7230447b405980f601e403b819913b638a402e8dcd1236022c50b805b118227bc45e8a1301320164505823f2262278c40e405d8116285c714805b117a284c02e80990332276c4fb8095078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b36517839f154d4b1e34a89cea40b21dc43a8a8ca4074344111803ca087224c44886851ecd3ec63319202993b08ac23c8027193a041440c8b350386313a681c2ad0529048e1bc8e151f620dcc8e587270a46006c0848ab10e421ca42c8836f08f22a7c0918ad91a062d645218adb05da40a46824123953e0de41c9839d14ba290c10081eb12960d3c091826c9f63206418e831b196a1c9c291801a9c2b122492e4b759186052a5a7c82710fd2cde3c18ad68e7308041a5434395a60ce4521407586862b6c40f85c115a201d4790428b851600421a1d2c7108e206c569873f169e0d0c54f873908660d4406f85e3178a2b747ca8b748e730d0c54f8b4f15a64b1c2e08ad10e722a2c43c85c50b86006c40d85b1102e29741828b3706f20e641cb8381144e290c53a8d8b044632741b981eb08f22b74419816d15ae052c1428ed7097212ec5fb826d112e04ac7d88114966f1ce452e8343153e2d3c56992c70b8a170c00d881b102e481456e88bf02962b5c59b8ad522e238540f582251e5e290a70ac295086a2cc6157889286872d3c569873f108e17142e1801b208629749668b31106a3ba456a823110a2385406f90d106864b5270ac81b1c2a0d3a966c81b25a12cc69638b3115a5410e1c98bfb8e7e4b225a7c739151607b496b8a5d17f62d3c54f4bfba5ae4b1c39c8a8b0b8a170c00d8bfb17ee10d415c81ff112622fc9674bfba5ae2b4c39f92c70e722a2c5fd9043112a22fc966504394ba07b48214bfb8e722a2c96b8a5d0b8a170c00d81d90b822b4443c881b072e0e045218a75193a11e456e883308922fea96bc5c50b86006c40d820304022fdc52192d7153e2f142198add25b20de41d09107144d4b66569873f258e3bca96bc5c50b86006c1008a4303b22b4c39f92c7108e206c40b839d1666214459b8ee915aa4b541a0836f0eb6402296ac81b1f2a385488352d39036080c21c8350a5a30de41cf834f01be289a967cadd1066001a966cef315b94b2e3ea88b4a5932c8442847398e724b1e4108ad2a5870fdc0d481628843108420f806aa55f10b4897c42b00d5404e40b8baf0ef2012415d912e8e73170c40b90130e521ce456a92af19df1c846778722a55f1ce456a85c50b86006c1128a430ea22ac239cc7391561404e95788470b8a170c00d85c11036212c4288833106a3ba456e8ad509063b2c11890132586472c0828f94a587205c3e988bb0b2e1c9a809c483051249748098b5a98af104462b52afa55e29d41c092c314b94abe1bc85c50b86006c40d92af14ba0e5c1c98a43153e088c962c46d06dd4abe1bc85c50b86006c40d92c506e60dbc868846d01be2a7c957839d14854b161bc81d904462374521839d153d4b0e1bc8387071a2a7c513841d22fd4b0641e9168a57f058c03581a908564af614183f0a5770de442552b9904e20ac53052b7916a22dc16c859b001d1cee1f68eba8e5b1cb4523873b15d51cb639687471491475e3318ae480b301648eb518b80b2462a8e2c0592389472602c91c8a2f701648bd400980b200227c4c0591f113d9e02c8f669e9b01647a64f3180b23cc20a5c0590295124602c8490a1af016486b4e9d80b23a72089c0590225322602c8c889db3016476c492f80b224ba766c0591d99004602c8010801f0164007401380b2004a5fbc05917ed1e9e02c87a6991f01646474b7180b22dc25b7c05916dd070e02c81c296d701645b5404b80b2012a026c05900992e9e02c8ba680d701640354b5580b22d5208ac0590229012602c8048a56b0fdc1f88969835225a2959c0591846003c0098011007e1c92958c0590cfe19ec03552af9036170c2e2834f040200ea956c0df03060614883881b0bdd4aae1cf861710a135163688d44a5530adc105527380b249ca840c39121014a9e02c8f6711264a9615c835091b7016400988da9d4f016435686af1d4d0c1e4688b67060e07d2951c8b51fa20dda950c817253f15cc2ba85f2a53b1fdc3fc8c3aa53720ac0014bf5870e207c5fa52999086368a8e3c059238d4a5e0c58442a52b0aec15c8352a527036c1de8fbea5231b8c3728936a51f016408a8778a51b0164216842b07c201ac5b785450cb5242602c80131211402602c83730e464024390528b82fe47727aac1b11ea936264178d88a51320643918fc5250f0b7411a5285863a00545e183ad01563df2941c60d196d49a641d88a6a16719ec32e4e55997217242e3899f10ce265a713c80b0d362df265cccb9160e21ac5744cb990ce21c4573461b80b249ac72a888f022a1e8c0bf81890c360c4c93483f706a21dac3b3828f03da081c4ac83bb07820954132878119721c8458d4cb9901220043fc86f315de2a8c65c8a2a8c370164713926b1caa2a3c08a8189111e1e0440487f90c360c541a881ed040242cc51d461b9c4e2a3c30d8741150d186e02c8e2724d6395408a926d206a2a6494287d1116a0b6c3d18ebb0aea1a1c544861b151e06244478781250e2a544ac88190efe49944c49282a50f20043fc8848a50b0164713926b1caa0454936903515322a3c0c487a3111e1e044049285116a22cc0d892750b2636ec80186e112b20d4454a8b1b03da3792942c0591c4e49ac72a81150d0e2a24936903515322a3c3c087c925072a44940c9c3150d49f64058b7c9cab0164713926b24da198440587f91126) (ReplayFast.packedGroup 6 0x2aac8ae8a32a797048c4208af6a79319cc56253c78d5a196a3eccaed15a62bac55a85190fb14f1695c8fe4a72f4e5c7738adca78721249e0c81f10422bc29dfc86710de2bfa9dec3bd220d35164138d44a72b40f44284e8782463a1a9c2c31f270617045ca911f07c2225c9c284ef272a1a4c2c98d8327771ca49dcd3b127494ede1e18738a74b4e9455e53b1a7364ec49dacee7199d4ece1e1834aa7632bcc4138fe4a72b4e0c2e08019272a1952852d0a5160d4ebe9d6819b21a54eb634d8ad4a75729445798afb1f4e29aa9d4c51915ad4e8e9d18adca74f2bec56a8e5d15e94e9656d8aff1c9e2be27fecffd145d4e8e55f8afb237e28d2773c83b1dcd4e8674f8aed0dae2baa9cfcaff15e22b343c19352a197432c567539d960e2bfc67a8af8a737219c4348b00a7332bf49bd8acaa72f210477353958a7a1412050c0a116094e4e3d88e7ca723225c448842311914e3e57f865715e14e361a58351078203924fdc6e513f54e2e5818aff19b22bc29c4cac515923364565538795b22b4c66c8ad6a70b1ab418f93830b82195440e853d23e54e0e00c8506a703209c4148ac4a6ff4dfc302861114494dfe560861d144d4df65608ad726f719cc7b25379a6f221144218ad4a6f329d44208a7aa6ef0f8444b537580321d5428386e51b694dce56c85191b454dc65348a6714ca296c3398dd496c72d8c581536f968e21f43398a9ca6db048c53f884515b14da69b48a66a6d717042834b6382462aac5b18af0a6d3048c5298a61163a2cca9b3c42d00d525c64b887b70f62358449e536586f20e041b99160a6c70c4c3f15361971e0d629afc19b1271495e8e39256a6bb06b40d383f8a6b7069c059810ea6b3019c0348444a6af20ac0034dd982463762904c5c724114c9e0089326a6ab2dbc21a8683136611b40ae84c709960ec40e5427d862609f29a9c82d0de14d462e0911f1d2e19729a7c8251e6617ca9a6cd430ba616d4568534b80d610bc9705249840249229a4c5671b054d1e3e488baa68b3c8453b534390320d3a9a0c74b1a0d3ba610283528abf06fc0e0855e8247048c774533f8f223c82926d24d094d4c0e3ad87249fb30b6c11a4837900a1fdc6a4462b863a0c6c25f4123906e18ac521874d02463f6452e52fd9e5e2b4a97ac1ab06320fe47aa82ad05253f661cb92c89c273f645194835863601f2315c835106e18ac56a4cfb8912122c00947e98be23e04071462b8fd24bd441b822b25fa2b0403a862b063a0c6c18c801b15162ac4981852309b633ec98c848924ba384c51383b506ea1acc99986610cfa331456d53338be6049c2f64e138e96384a67dd2f525fa20dc1158ab10e9633ea981d2f525fa20dc115862b10322ac43a587270fa61f5498c8cfb99f6289c709c3991c2533ee1da93388c5720dc97a92fd04564ccc67d8a9f07264c0c371801b15a62ac43a288510c56289c1da810325bd4c0e3f4883726054cce3f48837158201d45ca52fd824620dc52e47e9906e048c52e92f5106e1fa41bc839307324bf41158a9f144e11e40139339260a4cca99ec1e91df94cee86a8a2c8fd320dc558861f0fd14ce62459337820a0dd299ac78501294cce40088b5117e2b4c89b8adaa6632654997c7831f394ca630f8a22a64b4c94994532d875e4b7a419c46d07e5048e419883702462b7298fd31f14a14cae3c18eeea63f28d41d0931ea65306c42cd82df264f003c0098996a64b166c0d882df00214c8e23b8c4506220e9c23a91cb06e54c7e98f8abea6431f343e591ca9207240c02b531f8ea2384a98ec54d24fd4c6e18883a91de14c66009800f0022006a98bc31107524b7a29dc53b0b3a15ac27649058cc2241298ac0bf02314c4e0c480e4a62309d413982b105f54c3e3e788baa61b0c441d49176a6172e8c072930980ca081a97fcc0f15154bee15882f88247048c41b883515aa289c188884726124bfc54f84792422290c1d092faa6132ac43a28ad2a5ff20dc0918a27073e211c97dcf9510a14be62c585249a2b18cc2f74123862220dc1d592f525f24bf497d8105260a4c1c7a68d15010208c437287210e4e1ca42cb8ab102464bfc981d30315814bfe30f88509a2b4bec08292f906220eac97a92fd260e3d3498286e30a464bfc39380bf01be0db445d88371582211c40287f70d5a2c4c68a8ad0a60f08cc244836ea5ff4bf437192f525f60414982872704564bfa982c7d30faa472a97fc3ab062200647be52fba5fa4be41d58311106e0dcc96f8231007a1b8c97f92fb260701d440e52fb908e4bea980c8cb11654bfe06f92ff108e18ba97fd2f525fa0c441d592df06e2122c62d804f01b6073409f52fd906a20dc56a52f9906a20dc97c8ad4a5f7013c317813ca5f30344081831107560dcc115801506223df297bc13902f2073297ac833106e2b72979c48311754bc60f181dd04e11b7e32e86df0ca94bbe2d9883d10294bb616782f8a5d715d446192eb0996131c0c283cb00d60abc78383f4a5d715d415a806b197e0b3417c52e98792131c26482f7030a01aa973c77b0eee07a414852e587623062971c47d11694b8606d834ca5bf08ac1b9442f886210bc03552dba5b6196296ec5c119464b6e32a815725b3151403552d78b8e172449e52d58eae2cb2968c5bb139d3d462158f50a59f4b3c510838714394b3e1cf838d14dd)) (q (ReplayFast.packedGroup 6 0x528ca52859b0026141aa52c7770ef6205c1f6865ca9470b7c429807ea93b195432d881707da1df27b1c5c91ec6003a7c6c1a900fa172432c41efa9464e0c3868f8d281a5104a4e8017001e166c0f7549da7061c347c6940d0b8213dc32e816100ce01948f9927e83df07bca4e8504a9471c3416f81ef29355286412882114c1527e5778b051606066c57b51fb94f20e345154f8d88824f9ca4d8f8d287219546dd859b23f65276034926e9f1b11047c680130cba142440b806924fd526e16f902f24dd52664218b26a92f2e14a338654a92b003c2c98beb8b922faa99aca9515fa4cd4581549381a617baa48c9b71091364e18b8d92a91f2c045838abf1da22beaa46d48d159a20c4534548d905620a452d548b8246500458254898b5e1672a43c7dd1969521654a8b051f222932874d0e914d54cd699a8a66a9071edc548498594ea2614521521b8c0a19cc90d548181b2035c21f82bd00d551fe545929b14b951f653490d5146551ee091884aa8f3208c40f8acca8ef2b245608aaf1c9e2b1aa3aca9f1536393c552547382464e62a38d39727dd51be4188006a8d7298c52c8ed114c9512e583883b15f127de043848c8e1b4e0c4fb85c10e1a4d440af83eb28ce1954a25847328d1512e4fb85c10e1a4e0c9a8815f28ce19541f0889707d65034277946b2896125403f84e11b6951b65408abd15f2293c87dc21921f5512e39484852876004ca25546b89061704a34c81d09c226faa33ce9709ba0202386c9f7281a17043868897112212c427b8655115e514c2495463900e048c1ec8a948e1b27dc3869462a8cb0c441a75463a8821a4c277941b08921ca4a2f88a3280d51860039455a57251528fed1fd14a9517e3fb8fe5107a2b4c56d8ad71f6a3f7266cca93151e336454a54518b82514432d545d950229a456d8dc51465516e541838114d5516688a8adaa8af0e9c7be545595e220bc5345453810e1adaa28d3e10bdd513e551890115e5513626d8524a88702cc084470d93ee17049c184ef0e524d440d494430d261ab44588c450e1a004c007944ba072265449c878b104e3f72386c1a927c213bc394848908f61c3426d84e10e4e4e94a24cfb52742511c41386f0a88f2ad45768aeb1c9e2b4a386c07f01721c342f78d8d0c0618b442d87531efa511a841ca9715e22aac8418a68a88f2d8ca238a9715e2420c55554479f6a51245478a3b260721945424b6394b2295c68d8a1a8e1b02e49b68b63171617bc6c6870d0c664c0c28293f328892d8e9b48b1d288e2d8ca24cfb50129511e5478b33152951161e0834ca88727dca20c5c1287f13dc32a543d84120af2a16c65d02be26fa7cfc7531f3d27de4fb84410a0e171c270865d28530fac40e54279336265466c8938a78f26549c2c9390f163f7a593c21916c92c7658e8a7f06f62aa258ecb1d164d27de22093e7270613bca139385278e124ca1e8f8d2872195434989f7285e1124a0f942ca7fb0c4463253c788824f9ca1d8f8d2852196a9c2c44127ce4e1439493c727fa50f6220865d0cb6171c2e489bea78f1104a1d84ef1f1a4f1aa1dc6ad0caa50e62e385c901014f1e9e3865d0cb6004c0078c452072205c458899512721c9c5c14f8d8026003c7c68508a73f2bc457f86d1273d50de5798acf286b2c0455f8b070da2343aa19c981112d50c6416882315dd50bea17887310de2a4aa17ca9910ee2c02a16c8a315e62c0466c8b04a83f048ca0f8b04a857048c57b883b160950a64578890a84f020c2209383282e4ff432e542595fe508e52794219e5e29a2785cb051e1629aa9f0c0ad27c1507e41e8ad8a83b29e456991151455506e8008a9710ee2bfa9ccd39916055066059810927c20502a0bc5c70b9201faa08c3fb28073ed443f53ff900e20ec5638a4915d6298c7708a2ca7fb141c28580171f194fce033806908854e1626d8506a7074e149c1940d00224ffc9fe938527065034008848526a20f8444b85c11d2e1954349831f08fe112427793f3172a50449e2d41327361ca4a0188a327895056551841114c1504e9f48a8310862beaa08cb95276e1d5aa01c8a3160d4fce9fe938527065034008848526a20f8444b85c11d2e1954349847f08de11249cd940327e54ff69c29383281a4ff4008540fa81e207c4158a66a81f2c0c4128a68a81b06c40d48ca2a8170bb45515409918e2182a03caf3160e209c7f24f0b82462bcc7858a82a80b20bc37b53f79f6a4fdc578540391465006091883f14fd4ff69fe93ff8dd24fb29fec0832706006400a935102c2019c28253fb851207aa9fcc485090e00429fbc78315fd4fd688c8a30a7e72c145abc12315e62ab45ab8a82a77f2bac6d28aec9fcb3f94583539ba7364efa9f8cfcf10e62a5a9f7c8a311421edc9d653ed85be0b5c3bc53eb903e20a456553bfa77e2c1a9f4c83b107e29ea9c0d38115e220b456653e7836206a432d53e58916122400853e3a7c63d4e54b8af11ea629a29f1d2b9000e2a64547819b15214f860bd8160936f2c844db53df824621229c2c085270a4e0c00c80150a0a019c0b0911ea7bb0c1464253db95ee2aec57e8e4f15b14f6653193d794ba29947278a5880ef01dc39353d594922a4455289a514c54f4e09e813f0302039a99dca91154a4cec53153cb82464f2c56c530188f24c029e8c42f279f0e9c1a553cd949e) (q (ReplayFast.packedGroup 6 0x32d46cd8d5888833f94a52952b0881557e4178330888311043aa53f5815600ea9bacad915964fd453f4cd988962a72220c44119b21d52785c877226133667f294a5287e1a4c0f784ef26ea141c44b9351112205f44648e370eb610cc9088f0b280233629bacfe5294a50fc0f786ad1d2e1974a908507112e00d44488bd502fa18cc4558e37278a14143ad9375103a08a40348ed5052e0f04170826326853f969b58fe4aabb0eec1a7553d958a54f4566555b8eee0b643be555987020e6450e5557951e394c53c4fe59fca11043aa55558f6e2a446c88a7aa6bf003c81c8d5b00224d7c99355538ef655460438290aa9f1f44817554daa4e01faaa5c1ff03d5552604187deaa8f221c440886d23c9543e3e882810ef1542e0ad807c906b0c7441a54b18f220252220cf170dc2110427b850529f61ddc85980670f9a06ac9e2516fa2de4d1aa21cc2f00d545be3708f1700c21abc45589890ef20b5465a44418dc23c5c2d68509088201a43be80a7051649fa7f2c4ef1fca1704394916e9e9b3d34113836f06ee0ed4a2154738faa08a4393516f962651cc7454fe583de1d6ca58916f09de1ca4283944126a254e434981ab0c0614143aa806723ba38dca87950b1fc95516102834aaa872bbc7ee8afcaa83066c53c550b8e52522c9e1950aaa7f0bd42635369963a4da2a9ec19b158d45bea58850709de1ca4a2086ad0a4a51a428287550faa08a403488b51b36232c14b916eaa770c545ca5539a8824d44a8a85eeaa6f165474b4cd99cf63362a9ad44126a217bc35793e0aa672bcc4108b04aa632bbca97c82f14cd54b6542845714d954ae27b80a6aa532a5453f8d911609549e374828b0ef1549637482850ef9548e5568a9f27e21bb2a90c6552a2a1972a8fcadb15f2488e65b8abc9d573aac911551d90360ddc1b783ab2215546e56b94b3185154661b8836f007608b48e55517a6a200d4a8ac1ab27c1544e28d85f6aa23543c3ac83a929aa09641ba550f903a1c3c1bb550d95de2bf45c18b02aa172a546c88a7eaa1308cc1bb4f4d801e3d346118376aa0f28c430e8acaaa032a5c2308a80996305047bf8cb102793f96a558fe4a193432454754fb89ee14142b88654a9672a4c2288aa6a95307e453454a58cfa16b2a34c6ad0d5e52aca5c53c5801e0582762d3b91102374c762538b91424e1e3db87b115e90da66c08a9a83df0da4a5993870b8e52a427084db09ba006400b938b03de15c433084ef294a17ac2f2867d256216bc9fb950127364f1400994fb0d1a4e942ce887d28d20c4c95c54fb9cbe3e7c40e859b29f54f1672f82df05b611bc39388c70eae4f141328860a78b112435c949d278a0f84349865eaa0b0efc1a655018b8e540ca8054fb87d6197aa63c31329f5527616b82d10579464623f831923214e2e1b494b30b8e4e1ca5484db09ba07bc2b8866109de529433e85af0eaa54149c5538789c213742e3877d27da214c1f6865f0362531a745d38928624e1ca4e8e8b13322bf2a82c48500261ab43e9859ca94f2bbc57e86d1294d540e24286ad00255406a14865ea9ff29e41c08a60a9fb0a1c3be54a9836252a2861d0c315a54e2e9cd938aa9f70c7c10454c190321ba4a6054f98d5a1f3c7af43dd88e6121417e83dd10391ae618986b8a9ef4fb414387790efa152c3ef54f58f5e352a1eec3e907ba0af2a79c019264a36ec0d88012a9e3190c3bb859b0fbd53be73e8a8aa9db00e413654eb918230faa74ca95198a299aa73c34b06a60c5c07253258b8e4c92a72c81d0d6a0c5c03e5325802e1534992546f95322b3ca378a6aa9c72b3c5358cbd146953865588ad71da22b52a6fca89159e000c52d529d959e4a7456354dd998a489aa6dc35106960eac07254d981921752a6bc18903160d42a5ec085297953561d49464a9a7373c54954d1951603d450f54cf8a324a62a66c2df11654f46412882314b54ca618893d08c47188c99454cb9046350aa64ca41144a457454e54b5875651921b4c1ef06d252d40d88643293652cc42994c78b36004aa62ca971532479473b4b73850a00443748b72a8af0c44a2b54c3880e100452b54c1817a01f29dcca8f2707303c5514b178ae24e0c285436983de15c47a28729294a170433e8b17296a1a4c0d886b7010e166c24b84ef23e620741b4872727714e2ea5593f710fa4e2a9c1c5c109ee4e0c28254bf84561c9aa5ec087092d2c5e0f794a50cfa17942e0857109de1ca4a5a81b1115e22c4356944d188a52dc58b94bd00261412a5ec8610912141400b801909c22074393832307861d5aa5dca9715022aac57c8bb3149d2c5e35681b129562c5ca5cd039278f004c008800f278d2c5e244936d162d52de3668727274152d6a5285c103de52cc00b84dd264952ce0f794b18ae21412a57c31b063a020258bd3f72956529c42486f1162d52b63078adaa9574f045778827160552a604281a91d2e197aa53caef194a2c0aa52c1ef294715c4285549d958a2eb45775383802e4c9632f870d82fe06a40b046b9a38e0d420f7c1ef270617043868897085610b41f086b900d51c36a51938303de5274a53870d281a1a4c2e0844909ee529432e87ad0b364c941f6903910ce1df43708d5b107622a2a51c1ef293a1c3445894a2a94f07bc38682df294713dca52549da8824e0e0f7870d270611049f38beb293a) (ReplayFast.packedGroup 6 0x4654a4a426584460dbc13281ea90974da44255427a84e1d52b02c6550cb215940ab806aac0729f422b8aa6abdf00ec01e837907020dd44d15427888207bca138f17095e57bc18f828f002258060ae83f8abdf509c370936b088257bcaff8507097e2072af7d427088212bc3708f1726d61d6439494550a0e13dc28290b317d6029c3be899b128200f401d83ef024657baaffc321103957f678b81ef0a4a45ba6c4c6d11b11509e9b584410a0e4d440af89fb284d57ee2cb859b0e4d509e2779426a7630c7c37293b1045e0042afcc42b112d57de40e95f5863e5442af9c3032be33cbc51c510395f62afc56e8a83220628d29b2c25905c12cce4cd8941007a00ec03f8939010201f49b28b32abdf4d9442554a9a952293aaf6c941127257ae49b95e99e5e2652af2ca4d15de299c7978afcaa2301fc040807d290d4fee3d88b06a78f2a9422b8a7aa17321a462b8aa49e37559453a48dd851e0fe23acc44103de0c4c28387590ae217ac95891c71e361ae23acc5070b82110418981ef0e521d6446e85e910aa216c27b850529f60d3c40e8beb014e01a40ef8207128601fc49c8081003626fc3a98d5b108222d47efc5190f5a315246ec4410a0e1704638831309de1ca42f780d911ba20745ca86e11272267c3c888271fbd237628385c10bde0364220875903de13dca7d90b9137e1d6427784410a0e31c42e081ef29f61a4c27b90b91b0623729dfca791546115c9df48dda7361ca43ab9407078608049c388dd118e3104a09889ea1731a4c2e085ef01b2477c18986ad103a4fec85c8943127a24fc00d89a31b6f189c28c8db6a17331c43948d83274a4fdca23882721711d662208c710a0e170418981ef278e180c2f484f70a0a2fac034875916ee579401d807f133e0a4ca8883f1083a407aaf2c5c12bc9579e189841d27791d6630183130e521d64af3820113363a1c49c55e78eb2066431953c78a0e17042f781ef088231c43aa872901b253ec27b80a7295613bcaf2803f00fe267c04086b722de4f1aaf2c3131729307e60f8994abc34e849fb93810de25782af1c673159157869fb8aeb148e2a8ca7a8aec9b0b048c6c255dfa74a523caeed3871cf957565638af52b463d929fdcc11075a55f4a8c53b1a7f60042981c7772ab61f7a220c44126065294448889711864ec476a8504a763110498194a51122215444b8f670aca141c2e0952100694d6686493bea60756ec22081ef0a0e4ec43a984f70a0a019c03485712baa4d64ae888550c5a216c98184c709920be404181caa6075154aee8eeb000e2a3c51d8a9723ca4c0c52a55dd89ee019c2b8959d0b8207bc1b891dd2165576e51c8a7914a657667978a7cabaf001cac28a8f14763cbc52a55d589ee141403385712b3a1d4c2e095d10bd2216c5ca8f7caaa755f40844fd5810e3f529d8c5072b7613dc282806700d215c4aa953afa80e4e949d793b0aaa7170432a865d014e3f5c7f386b7002a554c6c655d385221deaae8c5c12b9f54842f7535f80fe020403e935eab9b2be45788a4f1502572e3db8b9cab93066c54755c795e23f7457f55c584660dbaae1ca39134a29ba9abcb0715324d5c53555c18b8254849a88e97010a4f82adecaa714fa2bd45d98a4a9b5f556c8d38daea0eb2a6457d907514a156ee22081ef2b7a13dc282850700ce15c42e0959d2a4220742f7870b2b7556f60f784412b7a141aadfc76f103956f62e084f70a0a53ec033857121661abc35695211fce4f142f78d8d0fa256ee42a88b4ab732a3c8fe8ce7152156de3c895b5904e4832ad9ca4715462ecc53c55b186220eb4a32881d03be3df2ad7cbb322c156b66628a62ab572a1c5488a8b1c9e2a4aad4caa5089629ea8dcd5a7152e2a248dc8a8aab4f411c558861915815696ad18ac688cb119456d55a38ce62be2ad0c3b906e1567e1a8834b078a0392acec81b0cba029c71b4dd59baa2652acdcfcf110156667e7888129862a6452a8e471509565e44094c314aa369c5424e0d95f22b6c7068abc8f1f530c3c78a54ab2b506c76293a4ab2704148e55591a8363b12315c62b1039563e448889716e22322ac6c8731202433444f558b950e114454d55879146561ca5955899846472c1ba55878f8255fa5facbf5160939ee73d8d3b15252fd65fa8b06a32729448c98a82ab0b2a4c0018a64ab0702cc01d4d9d9b3a2a62ac0ca970ce62a22abfca9108a22a92abec1af2af93d2e7a58b04aafb069c32d50cfa19e2b3aaaad555113d55ee582881f160d55e6a91916929df53bc54b557782f238daabac0dd0bdd469e2a591a6aae70a04179c2f3057946962a591a4aae31a6c545556f86220ea41a5556d82fa38da5facaad17ea2a0aab5cfd106e909ee40583d904f6112c2de8a9ea7532bd455c906d275214b2ab4c6590cba1ab474b556795aa2df4516550796fa28ba150c7f305421faa311ca25148241e454e4617aa0e188c5608617144930c63b982850cb60544035478f88222a1222fc17d0f1d117645584ca87b7048c618427b87b20f6c225845d08be09ec4b389ad168126165458a75153e112c4c2556594e232dc53d5563958e2b049418aaeaac3558454454799036402ca0b53eba7d651e45815561880e296a481ca95149a2bdc5548bb314fd11069b5844083fb240c0fe4cd999b229caa05d40b148d54ae1858a7e9fcb)))) (q (q (ReplayFast.packedGroup 6 0x7bca6d553584ba190c429877b050e1102a6dc44128fe437419089bea9970ab417054a7950e28fc55b8a7113ae2a6a745c2d905aa1c9a60bc12f0989212e35686af2596004a22ec45d09b61384a53884b1626305c27787291d15529e09193cb283e4db475394a58faa23faa47c2d52c252e5e2158b969097305c12e84ef0e5219f4a538123136e212a77bcb0315fa374c5774c1784ba15c460b850a9ddb50c477b8aca982f117412e864309c2556c8d280130d5e507c0d28b610d2619840f78729256219f414382ad055223142658fcd0b120c445fa93f11dd91626a558589160629a460b8aaa8b1352acacc445d84ba07bc220845d294a15c42848645256251fc86e832109de1ca42c4547f863e0a0c1fc458980fe51a44df445d84ba07bc22086430cc213bcb06845d10320c843be899b050e006c95889ab1626532a22ec64507f20a1c95885ac84bb162400b85c709ba138422e825d0ca94df6394875726fa30447cf546b8772554aa24c16127c226040328958a73f587c5344b638c5a477a22ec8970cba029c40e83e5130109762c484dd09c21d6422e85c7002e07bc12e8b630d5a1abc00995691fce019c27787290a1654d43018855259651247064b6384ba162426e84e10eb211747ea8b62a5774fdc95d4b63a8361a4c73f8b63273e1d4c9da9436a73f1ca400c8017291e4e04277939f27ee506c285937d00ce01a418882071e3a536a5b1c4dd0b8e005c5b15453a8aa4df4a03ca97160e2b6c9d4c83d000d4df6a2a93f726fa4d5ca3f93932b094df640186f120c939fe2cd87dc96c713bc394865d014e5484a9c8fe71302216c032961d280e3efca2f94552bad09762c484dd0b8e19740ab80a70d2613843ac845d03de13bc394825d2222514c35680132c2e2d8c3a995a71c1a39fc704946a9cff569c7068e7f10d24ea273fd5a71c1a4e049fb936e96c7138426d93f72b4e1d5c02787d525961c9c42a8857103a08cc8f0830106262d8cb0f96191cfe4df2b0fcacd149e2bc47708a32ac334e049b7561789c2136c27787290a064fdc40e806b06264eeca2a875327421bc4a2354e1a8ea2a9a783c4e109b6006427787291cbe585a12ec58909ba171c32e80a70d2613843ac845d03de13bc39494530d5a230400992cb04ba1d5c05d95a71c1a53842d995d51d0a146455a8b831571097646088b505b2140c02d875708423c1c12e54538b1213742e380a709c21d6422e94532c314aee57f8abd25762bc2b0cc6930b8e004c2cd9618ac3b1d4c9d7561989c2397ca47c4e109b600647cf948eac2f3e7c9d742cd862610741df82cca843508457855439dd6583a92ad54324a94eee13f8757103a0f94a6382bd05a64eeaaa1cfdd1ae6292a166c3f1059a131aa19cab914962994564800b145d23f603388fc88bb162426e85c708ba1952425d3f729564f0caa1445d8b1213742e380171096117432e80a728652126a55884888bb212c2c484e109ba171c0f780a70eb2585c356801308ba232c965875488bb171c26e80a70d5a004c00c80170cba3f9c032829702f226043ad825d84ba0bd422e56178b12137427087592b0f13bca5587291093507c4db88492c31097617a84c504ba0b82a48d587113d212e2c484dd0b8e138405384db2c2e162426e85c70cba055ca48912f18e213843ac81ef09de225c211884b15fa2c145778abb27131e0c95dc7b11f39212e9c494310eb61d54394812310964aec7b7484b8246212ab0dca5b03f22902b0ccafd15de1e0caa1512f912e140c8974d1994ca2b245538d19145d585e35680130eaa5856a39875aac270b3c15e54918b1213742708759292158468e383f0a92313bca5593f70e5252440919542a92313bca5593f70e525244aa142f3883e0bcab07cd3b24e50bce13f82f2ac0b29fc22b8aa8abfb2f5c53c542d83f235129b2c27f26ca0af2592cb25284f0e1c1c58a3ca7770b3c393536b846a57ea939caa718bb2f5c53e47598b8e029c8d3955b002516269b594fb0b1250b4a13936b08821d640f7869321422fac32e80a702ae0f949398f77112222f442a8857103a444436689bf172a07941b787290a0e504c277803521624784020938527763174405886f157e4a0c56e47d98fb22bca9ddcad5156e16a4306853498bb333c55f8add15e6146462e538595ea2c0455c8ad7270e2f9a939c4410b124daca1690a10cba0f940ab80a7284e1d64afe8b95270a1ab4008881d03be079428385050eae01a4223805b05ea0f24939538588824dac2c4942d214219741f287592bfa2e5434984ef27754af653e8ad7223228ba2c4d42d26d611043ac81ef112e1624a4b9605063e4af22c4c4ef21422fac053960f0d5a4e1418f85890021583e85080a70d2657f418f8f2707e20a240f480110b2e166c393948fa72e4e6c667948eabfb42845f584ef270b1ca44ca8941133e20ac9c2542da6d650fcb07942726d611040f7960d2bfa10b4215889100d622f42b2942cabfb07bc220960d2c1e57f40f784412c1a4dac27b8beb2c161b849af560fa6d6225ca1f81ef08823c4cb0795fdabfa581c49e801b09de1ca47078942ac1f07bc2208f1326d613dc5f5865d26be1b84737ce6f0ef958366c1865111b938f640c86511c793c4e18f8f12a44b0c841f1807f2449582e32e960987ce1df246ec31f11b9581e357832102be) (ReplayFast.packedGroup 6 0x1df292bc31324ae01aab29c15d21ba54da766c6e9063e3b32b28c32123d14b7695892dcac9f4df4035564d808e0942b25c08f0122129a484c00f12114d9eb228f5126cd59267b388968db71b6c74c564587e60fc40ab96449a7f1b9c69f4217842e1f1c4a656478ac21bc2b22c28700d5590e5b792daac8315142bb4d478556351ab1fc4fd0f361bc2b1ed32306e158ee1ce839f143158e606c8e6aac6f3d843815635a0da1faab19ccd3157558c62288da481df03bc7b0562f820600eab16c0db06a52ca62e08b28820354dc9588100ac5729641c08a70ac53296c1c08a72ac4f172440e561387120d729bec5c126f946ae8d58e0113454df6070937cac0b055432c55c7872e0e8450d55919146227c3db93c696232c445824833863220caac3d605160954de9588ca2a97352e455e55358aa22faaa5cc673155d5256a4a8b848a131424a1d547f87d6151c32f545f890211fc00851f7864247da9ddc54d09da1ddc2cc9302a6fb4ac42f9534b8b8e196432a81570a8201aa923c66110f947a60af8b8521ba0fcc32f92b10316159c34851c3877a4d2a46dc00f11b53f6e2e385c900f93d4e40d83f89cdf0c648e140998bda02642f945ada1ba4ac2284c547010111762a38012888301a48f4425d9b5a0fdc16b829283df0adc223402784ba15c47ed802708ba142c33e867f0b821d4c27b866103de13bc394865f088247742849347116e22ec9fb885711821eb438983750b5a1fec7378a4f15e23bbc5554e6f994a291c5478aa306d629e22d6d3f72b22571a284cfdb004e1d4c027825d0ae2142c33f85c109ee117432f844123ba17ac2f28505002e05840cf813b010602148f980191e8a19f4958866103de13bc284885316c21eb415682a92b32231c43083790b5a3bacad892468b5b584c852947f104e434c57945098ea61ca43ee945f1f3e4df4ad88f5288833f6c013825d0ae2142c2e091f309ee117432f8505003219f495885eb1e8a1d4c33081ef09de1ca47378e5f2776548c9fb8f9f109251543e9939b10fa571a013c25d0ae254d40f78fdb08ba14249a388bb2a6e1c2c38987d3116e497412e85710b5a110400b80190b8e004c14c865f02a2069c035881d11961d6c17b802706462fd6102842f057916b6a5584ef0e5221242d685c10cbe0574a5c4b33a072375446d48498b8e004c0ae865e8a130974284867d294516262d48ab08a133f6c22e825d0ae219840f787290a12110400b85c709ba197c0bf816100d6067ca0f958710a62d843d682ad055223143ad84cb0b124c6cabc8bf48a1313dc28485c11fb6117412e8571283e07bc95885eb2a4613bc32f815f1092206427086e51665212639494fd10914d669ac8af29fb73f6ca51825c8a1309742b885090b8e11748bc548fa91e08dab12cac117ce2abab11cfef1b393b065218ad515ae29d410c8ec0ac43206c32490dcac3b01fc3ed561182462bdc4218a7eab7716a4557559b901221bc9c25103a19e440a912d1c70626567a8a0ca41043229ca7edc45d04ba19840f784ef0e52170433f85eb256219f43aa9225116e22ec42b88c10f5a566cadd801709ba197c0b0808501061f6c5b082ad05560d4ca2a8fdb15b62af457c914115e13f6e9dc8fdb0d9e32927edcaa51fb6298aacdc45d04ba15c491281ef11761eb433e92b10bd61704394952328aa13bc27b91f30cbe39bc72f937927ee4e843788ab515a62f9c57553af840a0d3a912c45d04ba19f433f85c109de1ca49128441002e1374270865f02c2021498193aea44b097433e81ef09de1ca49d792b1244a0a1c5b04da18d1a149c2ce93270022356c98c93871b41548e35c831305565842a3fd59b2af25874a914da1928636844ca52258cfa4ac491288190dd243740af935ea44b53f4143864b0a9651fc86e922507e9587e3128ab8ac3b100454c5619855a1df2593d41315f629445808b271505575e21083f488bb09742b8953508b95656520916f95922b147978a5a9e0f418c560484f95722bd46ae8ac88c832a1c5448d5d1521117612e85710a163c1c356944d0d5e07bc22e825d0c8a190434985710cc213bc39485e50cfe17acaca875322de14148f9804f002e004c425881d0faa230439388ff2222083c16a8fc70276575ca0d884f2c2e209c7625617957a2b6c7dbcaab29de28ca427ca47156a2a8c5158fb7109d575e9fb831307ea51541fd9255110e2bc2acacf0704ba4ac42f585e508ba1abc35681ef0c8a190c32085710cc2585cadd801700321384009881d0eae553caca83c3040a0d4c1fd93a5288e209caeb5595a8aa0c8c1db8e4d2b29585e86e881929fa437418994550a0a004c13f83f507f6575e9fb888727493c1e12e85711e0e54d633e850aa9b751bcaeb94539d52296c4168a609913230c6444f0784ba15c42858fd504ba15c47a2845d0c8213bc39485eb2562536c00c84e12a6a1d4cb0b8e7f1f3e3c1cad89452ac2f097495894db08ba54d43a9804f09c217ac2f2869303de13bc4298b61234a1eb414382ad05521adc0d781a502765664463886106f2491c6208eeb2c2755e456e8abf155a583651a94ef8c1a346a923d247160e2bcc5358a511f062a62923d4ef20ca20f456d9247156153bea2a800729dd56662658857098954d612e92b10cc21ca49cb8fd72a6a4e849d293851ba61f62a6dc25d0c8a)) (q (ReplayFast.packedGroup 6 0x3649d792b0aec334fc7218528aebf22dc45989f7212d56cead98a8eaebb555c5795759a70e1ebc58053858d6a4d7a163c3110eaa0eb48dc85c1270a2074bac87a51ac6009c9be975b0dd607940ef8bc3058e519424580df02115d6e188881d1c8613ac67d928b18215d6618885c10d6a3f34a7d975910aa17c406c93f5007a2f0abacc8b7116642dc3e79746a70b5d6439493a527424e5c3ec938503362afc56e87af17cd5d6618883ad0b821ad4b998fcd29f64d7cb1c80d925620814a3257579c9e292aba9cac92ea62ababaacd4b15355d4e7278ac0aea356f4549574f8c064412ba6c03b17855d2e9fa8f7cae932a2c9168a86ae8f122c7e891cb17855726ae48a98a3731ca48dc8af11c1a2b32ba1cd4b1555383656d8605157a13ec706551986220eb49f28c11058e54640ec810513b5589646088b711661f3cb7a51ff960e42949f88c66a37346e48ff8a93151248f454751ffa37247fc819d033156947fe3aa9731230e46e49fb93a128364e0439491ff19825d128ffc8c12e7e22cc9bc87ad198258928dcd73127021d548ff8a89150e2a3c27d91b8a3ff4e048c391ff27924ee446088b7116611ec23e87cf2dbf003cb6f51ffa7025d0c8ff57459aae2a72ba1c8c1116e22cc23d847d0f9e003c00880132df6250c4e189aaa30f4e048c38af2ae83230445b88b308f611f43e79274a3ff1e44906886d23fd5cfe4608c72a30f21b48c38aceae63569c0cd8ab52e622b12b9ecaed1cba2b4ab9dd733075a4b542e485c713b643440ec935eae7321cc40a4cb181be0f143168cb0ae6f28fc54d833914b134b627d8bbb1a5a1762b3ad67506955cd60ec803ca7072a3c9e49382ae670eb435a83112b6220748e986e727e937a641d96691bd15cc656990d31ab9275e54e89d715111f0655c87c1157d529e5f394a693af29cc4eb8a40ae5f170433e8490ae4b5c942f8572d86fa299a945c6552516197ab95d3eb15963304581537395ee4f2c9b9554b8446552c6818b308c8f2dbc32387a32a49542e904950b0cb15b0606596c0ae5303e41ad572788f611f446d5725a7c2197ab91c5950aa15c8656b9115145d5c7e0e08a2eae3b19f4b66561d8b92171ca1c961cae372c4c77693de942f2a145368a8b142e287ab8ccee3112d27de04289f69e9b122445d4e43810a005c2a381610cbd30c60be806a84cb1f3c13281150eca196c0a8817d1e9a22b444a42658fa21f3c4488897115a3b5472191cb007630c41324b0f82462c3ab8bca7314a632f450e5715917e044ab89d6492e2315143bb56478aba591ab87ca610d9e298ab86c81716de191c616570b840a55bab84c5990b2a13b40405707810a020c3ed54dd85760d42781c1231e05534ea6e94d2ae0b152c6165301a60222eab69c8b705be5b4ab81c54b1f0d5c06547840115455bfeac481050622390a221cb55055a110ab7ec1a3035a04fa6d8cdb127715bee00780110f2224e2b7cc3bb04020d4ab7bcaeb15225694250c79109412dee2a28b7aadeb11ec23e9038ade7019c2ba8d38ade3121c03e96518b925942b77c19f02f24f12b76c5670cbd5bae6518e6b03524f82b74c3210b595a4e2a59692adcf30f45265441962e5102b72c69d171d5b8e502964513e15b86560923d15b55b7e008801312715b66b6c8ab48b5b19142d656dd802e1542b6dd5e315fd5b665758ac51aba2b4ab6bcac7158248b45574cf9a78a004c67c56d5891222d2b69c48b20715b462428ecd00fd0906a618240ad9f5104b66c5c10cb24f842f947598dce15343ac4e49902e057c72491f6a6fb01949be56cb910e21fc43695809a7f171c69f52ff95b6119497f8a9ead93121c9fc80132d8f003c4d556c5915e1cec32f56c3850e5abc5b08996ad83031422756bf96fa29fab5ec67d0b82225444884291ece15cc2b496bbaa4239aab5ac6cf2d695ae608a86832d6f012444a56b59772113c37856b18bde5ac4b3156b38fc617bab58c7e326a15abe14391f6ad5b1a049578892ad572dbc44482f7098d5aa6439889ead4f057c04056a58a9a01fab51c2b7056609b2b50c545255d5a7e08a8896ad3b2a948b48a90ad3716543ef5329877610cc3408b6f040a0bdcb38932906960c5411d82db05aa131c44482bcad3310cc1a58353062a10cc44b87a1022a1e8c47380d52a42153446748e782ae239c92b54e7877610cc33e8b6f0d060814a735695ad2a225ab4bc313085231c4b4ad44501b60452936d26d24d55a4e61692dcad234a54958568f8f3a4ac2b46c42f09895a2e0c0818306995a260cd8accad0f066c56d5685840e077c0ed9654ad070c7c1fb50ab836242aab40c2d707e559fe0138576acfb1f8c7354d398caa34e432d567b84fe0fc2b3cd3511cd559de2d98a72aceb07b45dd5673802a0392b38c3bb040a09b2b37cd632bfd59b6470965eacd7240454f56698d362ac26f4cde91571599e6e98af498a30c6c62846bf8d7e2952b22c093011a27e428c85328db70c6423684212c89102620486da8f3719dc3cd8e76accb1eb48b44ce58baa174c0658ce4acc717042f6479d884a0814189834a88131e742048f38acc302042a84d2d83da34b298ec0190dce4c720ffc1ff050a0af2b2fc0450a695976373854d1859596e6078aa4acb315146c15657831201aa929c673135547a619091e924a6003ab2ad2570a8a) (q (ReplayFast.packedGroup 6 0x3a7433e88550bde328c2f6817b004e0454ae045b795162a7c86a8a2684cb2a2c5f38a8682275e3c16387550fb22d6445e88b705be11243d687290eae044c1328eab2ebe12348fa818f034606a4bd086610d063cc43868ea90b6e2b1c5758ad51a7a2ada2dbcea907f616dc1e68b73151e2a8c86a8a2a96e74de4ad396d71a923db4aa585b3144d16de75488610c6204442db8ea92b4e2ad45628ad30a3216a466180bf1ace010429945b787f64de4ad3823d0d9e2dcc6a4954b0b6625cc4dc8ab109f616a437b81f30b6e59b2aa5d06129db1b3c8c0896b13e229c41bd972924a33e4c78a96369a932a6c8c08a9e96e74de4b6b470dab4e298c52d8a6114ba460452c42658eaa0b1c45e8b590e1a12444488895102e206c2e485c71daa0aec13287a88e1b1d541db82c7117a22dc2458b5905be1a045b78b73212e5e5c2ca870d0cbe205c40d954b2c392dce5b7868305be1f3c99281151e622dcc611800f17520adca7641138eaa1d5c3ec95a72f1e0b1c45e88b716b21eb43948de119120f24089847d26f21e0443093a1212e18c42ca978d2de619845b7888f2f2e0bdc15c870d099e197c09b85b104da083c9288ea90e0a2b1c5758d49156d49465318a5b24a22982bd1ca9f153a353451057a1917a2d6444887650cb55e7e5518f2f14795e767978a92af372b4c52e8a431e5e2b5abccca610f062992bcbcd8d2f215e565308a371dde295abc9d0d521fd359e6b38860af23005c2e497230cbd5e3e3ec82c70eaa22f445b8b5924da425c2ca978d0d025e2c7b3978f265255bcbaf578f858e1d543ec88bd24da2d6445b90970b2a5e34bc592d5281a5d7c1d689daaf1b22f445b88911dc65892bc5c68116de3d9cbc4c2b911255dfe557883114b15dee26794bd034631124aad77f12aa5deabc3ca6b14a23b8451a578595462a3c5308af321c628aabc1ca6b157e2b3c51a84fb29b1382e5438a592b16288c86a8a9a8fb31d5416387291c162a3c57987d915a621cc93390c91851382e3aa9397058e382c5488afb275a2adcac6922d9912230c0898781270e3e72705d5a7272e1d5416387292f06382c27fd5a70f6e48b4b6b978109f616a427f916915155e0e36793971912230c08987812eb25e0c56e8be7157d5e0e7ce9781950e59a4b54577f800e2a42bbeca512eef3cbc5804955aeee001c4aa8a8914762a1c50f84fb1dc2204c75c577b951e29845798ea900055de655f90cf1bf15dde417882d14b55d26bbb93292e921f62994c3c31912230c63694e726522dbc629813325295ddea0992672e922a3c57990d32eeb21cc6335749ab4e504cba48e0b95ba2afc7058aceae931edcba497418f6e2d2ab92cf9d157d5906b209648a45b1edc54d922d153d58969f38d38a81b322446183bf191610cc6368b6f25aa4e1615c92952c4a0d2a934ca8b1532398c54952318f0648c28dcc7b725813fbe5568a9f219a3fbc34d9268858f0b1c57c875515d6209c3c8938515221ca455b85a923721e444608e2d11654e161638af915222bac9c294b114c54e161638af915d61e4457d940d0e521d5c9c28ab7270e334aa20caf928822a42b12c0af01c9453e062914ea8835694662540d858e455a8dcd20d1549455e57c8ac710525bda7efca3f2eae290a760d3791d813cce51c8dc514313a3e1be8395143934ce8998a5692ab29548ab8a6a858f1ca46998af1157a2b6c420922d058e34cc5348e8f15021d54a2a91b912aa2a5c1828fdf15560dec1fe85c10f5a22cc45d8855281a2c5c79985f09fbf58949d24e8f9a662af456d884115e21ca49168d33237225543d687af11762bfc244848b281a40e433d93250a9616bc293859c9a671d548dc8955058e51546998a611fbe4ee4a20866110aa328c74796cea8832a3c2e093b9012a19843c080270bd93f7e54797250ea934ce3aa91b912aa0b1ca2a879128824de47ef8a8b1a6629727efc7292eea29b45438a550a325d045428fdf082222eca0686611b995036a0696ceae835d0494c8a92aeeb1e441209725918222dc23e97752d9d51063c887552372255416394552e7e51041208a8aa8835cfc39488412ede2a1c91685c10f5a1ebc45988bb15262154244848b24ea51042a5972492ab25545788abd160e3a5456d4955858e2554ae4977715e65d8caab57778f22066c04a8a6a92ab25545798ad32ec639f24aac75523721d5c1db95c9058e5154bb795c928aa2554bbac6611f3525562e08ca32d9e029c23b815102b6069c27b83710bda21544aa5773801e24e2bb8d45527065154ba2879125025dbe3c88240ae8b5d14544576d86fa3e0abb5d29b14c15da673b92baaecb1edc58357638f6e2bcaaa4c0852a91529e2ba87aaa93739c45794de9a91e526c1bb4cd7a94e3b02163d1b90b821d543ab83c31bd25d8c16385ed2dd6215445b42c7a3720b1c3ab875507865d8cbb293f728361ca4330976919ae4e92bb4cab514f22b4ca678aecaecf01f4040807f19f15a8e18a8fc1103a0794b5157638b825d8abb2c7550b821ad41e1937d275e5d8403e899f010201fc49c89292d9a5bec413886d248d37a63ab82c723721ca4a09938528364e843ec9765270e37a45f39686aecb2afc56e975917cd4e163aa83c30b824e14bb1c4f729f6009c32a85030f5617ac94a53858eaa0f0c2e0937d2ec24e149d7d639062e) (ReplayFast.packedGroup 6 0x54e62e09538ab373b9cacd5471913251c295fd30d257d059e00a816697e30e745f857298c4e346aa8bc3212a2d4bd633e92f48abf023c2af52eb83624baa447c88f1eed4a4e2189292842f20ec10b54998e6e5262a60c6e729815bfe0918e1a92eb109c4ba536190820d6c07d80f926c100ae1c8802a8113304c04444d5908a347a0b8c4d502e133964188ce4a7173b9c9c5427b902609ea97bd3e125ed5ad641796b4aa7354e42f654639002518ab7dc8452e51239e473806aab372264acd51e982be47a2abcc8992af15b4641e8c66ad9721ecb6553b59062330a95fc3c12dfd42e644c93b4a00320ac85c4ec5a0023b120b3d2bf02cd4dbe415936eabeb20f448649358c0a24d2a8bc8192be9315e4348c5684bb0c4c12e5419834e5062843c123210d4bd6a8b94788abf007c2af40778dca01da809c28f20254bae04192f4911f223c97552a780d24a9a949c0652525317e4178c5ea02b208480a50c1862643027c8c3251f212cbe0918b2e9f374ae47cd4e058246381222cc83b08b13e3e4188f8eac7f004cb7d473185be5d1a166c46f0599085e3988216ab83209cb1f5051905a4142a91c0692a4517ae2f595c09f1b06c47c654f38dce53caa60c817298159c609193c2acc7210c39e5237905248da944c0192511389e3088e26926720f4499424d82460932740c3d51d01588e3e896d0ac0f0bdcb38557f8dfa5d62a81d60717094c969929208a7bb21b49ee53b78362540a8edc315276d37664118dd89a471b946914e8d8c1a3a32859c5c12165161641f858492eb0c448ed44bb897625d2426c12310992eb60918bacaaef0f54b11556d89325eb2a3cc67d2cc52c761928b1ca7fb205ca3c53f1874e4ff29f7c5970a49498e0439262a39f17ac8e7535987ca55b292dc89927e1462e0cf95769dcf226477350558576462a10dcb6711ca2cfc10d88cc93af023c04884a8926b20c482a47c798a2088c24493108a731a740dc86c484371eec10d870489b3239449a88cd0a3613645e6853888b311643e388a692ab122c67c475fa132496a27fc7b710761d7a250c4a112aa499c4eb9359272e13fc548957f10e64fba27fc7b709fe434cb548a8ead3b1a6c8f8535993ae4d624aac9d712aa128446197a7270e4e5cb4e84a112aa275c46197a7270e4e5ca70916915162a4c7278a86af4f2b74bd2cafb16025e867278abeaf0f11442db577bac3a1962ab3d56714f558c654897af1515562ea76889702fa10f2a76c5690f514ffe4168cc2a6b3432c5935251a4a22a3a934cac12303397456444ff8e5613fa593cb27159d396e553932f153525564eb84a1022625545ec96f71eb6217c42e83b71cb6224424888951036172415d8ed5087a4e5c0be946f1d420214043849302120ddc8c0820f152228ec549873719e9396e3308e5aa3034e5c00397a51062298c52b963114c9396e301978529b64ffcbc1495592aa396a86cca3521b229aa72dc4a10226217442f8891112a0aec3d497b31cb63b524aac9d70226255459694132f4e536a593caf315ba2bec8c08abe92ab128434089d702262554693940d1ece224c3c09413285e32549ac8b27270e22847ce958aa10b504c9d3926928265d645a58af30e562c9a4aac66113ae504c250811328a64214a76885d0c062552b55d78715e553b65b78c89056a0ae43408b7107925aacbbd826ea10b275c089978510ba180cbc19387210a4946549932f150d42169c397b713af128408988bd10be275c93683bf075a5d7a4ebc4a1117a275c08982c79eb60b1a6a4c9a51431275e2508113117a2174301885f06f22d6445b82df08921eb4bde9267091a063c0d497a10d063cc41fd9085079a3adc4eb8c951d564de49ea8d4924a235dc5214d499a922a8a928cd7729da291a842d4531d564de492885b714aa42145365251a8a63aac9bc85b724a25ee45375251a10a286c7068a56a10b2fa48429729145a28844ec8a2b0d9e1cac92845b78b6e2972bdfca9d14b6435451257bd8942044c45e885d10be5eccbaf4d7b95da35ec52549d7a6f2275c56357bb953e288452b8dc514dd5ee652990d514393c7e78f8ac0af6f504c5a557b58e6a1cdc51f4da588ae3692676c5bf19d9584e10c9612af5f5ebc549470d91821c32bd9c3cb0c615ec656a8a430e6e3b02bd7c69b1c31452e1bf914aaf5b445c1c28a1aaf5707b41a9545987fa5162bd4d55b190e1df2bd3c3cd10bd5e9654e8acf14b6438c512579793ee22eabc7c18503655e36510844b14395d1666c8a73153a28941c28a9d124e2892b7bc3ad10bd51661828f8e80170e540054e0d8896383288bc37b06fe2882706c30b222d128625093828fb3383457844a189421f641bc83bf079256e49c091ff0ce63e6cadc51ff958a296c7c18a408fb347fc25088c10fb149c69388a32894312849c1caf11c1a2b32940c38508960c2ca2c4e0d95f21cac70644a1a7024e0c9c096f72e8a12848f2928089435d14339938109415d169c09744ad1321b466055478822551aae4cddd14a947fe9c091ff2dee2be28ffd3972b9247fab36ce7d15a55726ae49187ae62461ab2dd689158958de15b806aa1a30c442e485c721a25cd45d1561d815a05ec072554ba14a34f64dd8abc97cf303c54e4b739522596c57c47d98226217a386c85f07960b1e318885c82271d5416381130b82))))) (q (q (q (ReplayFast.packedGroup 6 0x4344bc5881d2b6222546b1818701c93c2e45e96f72fa24afc24492229d8f16cc3498605213934f669e8a5d24da2b5cbe48ad29a7b16cc9bc8d3d24da3c2c96a90e514de2a9c551830b10ee3b1a872c6050b66439453e8a7914721cac3c194f4a1cb2df45d98a189e170f0c42f87291e1620b48724f0b8c0a26ec78589f112d62ae418588771b465edc28e90ad17222d9269ec9bb14b134ce25086af0d5a1a4c69e8d3315b629a481c88410b661814ba34d3389421a4c69e882925fe128435786ad0d262104bb88d32ad1320a4b448c0f0f224f22bb8c5b30c0a44d46a79747891235b46084d33905234cab65c31d021134f6b658d3d15b54a069408a32ad974de441492ff105221b42d9881506163c2a86dc6bf14d50ca6abb832915b6436c583432990520ca4bde556389421a4c09b8a9d1582296c42097b92ac62b3445e926d2ea5558e5628a9d0802209c3c896ca826f04dca20cacb15b25d1c57b869313762aea77ac73516890ca64dd8a9b12022afa09bd7470d2604dc4018ef515aa2a44a209563154a0ca4b7dc90115f50ca6ab186ad0d5e22f46ad832915d5244e3c087f4865325fc55289c510060afc40883250daa3a7c3e890b7116a29ec224837b2df64f54194823d1226088487854419dea5102b9cc8092da22c1ab63d5a72db158c657893c91989558e93393a0aa4b2a4cbc69274a8b32b5cbc693189deb1b3c3498ef515a61b3c872c9bb15693bd64078cad8d26558a09bd747026e2b1c56a8a91106216cc1828cad15f64e5cb9c4cad8d5a1abc6ad8cad118211ec45a87d115ea2b1c26c8aea995b2a443498aa5195a347e57d9397120132b656a86af0d5a2b1c5488aa528b228b48728af9117a356c302832515d6136457a90b70fa229ec45a844b188a0b449ea83cd10be2adc39485a909f650140f6952489b336a455b4137ae8e1a4c26c8137272e32b4545977515b932b609b8cad153232bc9339630995f2a643db8e7d152d32b665685b3106204dc9cb8305195e20c4b634cafa4ce5eca656c137272e1a4c5449775159d04de35686af118204dc9bc8841076611e45e89319116a3f44169836f06ea133418e81291f9504de35786ad0d265dc409b97c115152216549941b152e560465741378d5a1abcbb8883111821a4c77a83cb026e4c6423d88b505a61f4426383fb110a32245698c910f0232b4558488595ae21dc4188adb08ca1e144424137879620c42d98d1f236a1d5c91183cb1c9a180c8da872919121e04460832508f65f1417a88b5026e3f441368e8503da14645dc8ab4a44726ec5f44d1f8b66181468f9222af1b11ec8574ef591821abc3568693064a3bd49338c8b201a5f143ed88b508f25e3498c57c59912499c460847b116a0b4c26684cb07922dc421a9055041a15a49fe865d1b1a2602bc6d0ff2232458277ad37f1dea2b6c2328cc49deb20c446085b321ca40e4b7a88b51fa21f4457f8ce1150242b41d98ef4aee32304311847b116a1eb4562872b2dad5b1e1828d1f2f9e2c1a7c7ca35136b2df45414623801e004cb6344d9ae8e13643fb8807272e210435686af15162b0454f83fd0c465e3497f4623953e3e3c56044d9ae8e5f14ba386230d2613644da958d15b926d6ac689bb157d1366ba386232ee21a4c35686af136a136456d8a9f2f1b22f498c8ad319225e3453a90b72fab2b5cbe4d02715615e3645e93191766290c1e695a7156216a427d940503da409c56b87d1116a3114168952584da010429a50278f5e4cba26cc4d913762a6a26cc63709b134f62d986052a3d13662d984d907721f6445e8f5b2b4e1d5c65b8be90912089c813837497d3003c00980111285136669e88bd17d247e426c916114f228e44d28c3d08921e0c45a87d12b79136688d8605060a112c5d996fb13ba255c4ce8a4722621cac43b84d897d30f3442f95a70e523c2c5f4875d2db20dec22583052df6446c4dd896b13e226c426cc5b320a20ff4418830506620cbcb6081f303f61362785c9bb14e12fa6418830517d22bb443b84d497d326ec7858ab8936b5d1cbb886af0d5a188c3498be913693e3e7c78a2697d322f41928be9153e16dc98c8449089622d453a87d12fa25e6a5f4c8bd17d228846a7911914de5f4485b979f154d2fa645e8be92fa25f24a2c8a2a97d34dfc5f4837b1d530e4450e4be990620c145f494590b662764bc68a1d1d0a0c1428e851b26c126d655594591465188e34986232b1a2b3a311d771159a1a4c3118111117a1abc3568ea9158a56ec29497c71592549444887a1022a142c0b58d3f136a42dc00796c7802226aa4dacac1136a25bc54e8a732ac60ff418285bd0b7e15ee1bd8a0b066207cc2bd55258d5e1ab434086830c862dbc28581152a9e549469f96c6af8f1cac3d78c968c4722f454e83fd064a5f1cbe88622afa71ebc56457d1876e417abe7c87325dd5f361fe8f8eaf9713ec92a57c987fa0c147c7833914315f1e66c97beaf8b2a2c320ca890c0a1a4c3205771864a5dc2be1c01700320c8abb8c87b2ee15f064dd8a86af7b21ec2328c0f153d5ee64808ace9a3f21b4182882b1a3d5ede2de8814af6750bc40a57af9062032c33a85d6af5b20c4828975916ce426406585d6aeb31e540fd8bb8ae8f128457b8ad9157614645658e5115dd00ae418802a811320c4044545990625162204c8270811) (ReplayFast.packedGroup 6 0x211c02f89d3008e2bcc575897b138228045698aa321a65d8c1288a470e6e18142d985f704261474302893308b2227c7b08b3f101a16e40fa909884a32b4c30285b3140225ec57590c70bee03ac28e851b09b229e418c83b706e203de22488a6808f274c184939728a6011c5528a9f155a259c4d689ed219a094451e872b0c0a1a6c2d98e850a361474bac89d12f5a5ebc86382170426015c59f80f711a909460238a9f154a274c3028309155a1a6c2d98e850a361474423825100bd0c1e395975884a327b44b390c71dca03ac5c8820f195a29ba023c9d306120f54a29804712e627e44dc8ad515ba1b3c39587b704a23e743c087930f2a332430c84fb0b521cac3678bbb1ca214d40f9851319ca198433a9099112e239447083fb119a420402242519562011e4e98309272e0f54a298bcd0c0a23e4524838f0e86011c27d81f918be3b0c6ba83fb1209011e5248afb0d36446c3028a05138a25fc023408983721b22023c74305da07e41c785b313a2022412885f7018a032402388df11c2456418384d3280923e657d869b0c0a27144bf939728a608f455b85a90e8213ec2d988f90bb214d400280c5008a237c8ac88cd03e62eea5e6c9d30612514c423805f179a387c34d89bb0e562f7c73c89dd071e2dfa73ccee5041e431c07586050b661a6c742851b0a3a113c26c8e79005628e450c831907720dca73cc38f05da07e42d9872b0c0a113c4e880892f5a09440649240979b274c1849453108e2f3402f4e1fa3062afa5e6c6050e561b3c2d98bdf2dc62f348c18abf218e387c77280eb0a36083c5c88a71195b0c6468449d386124e5c5638ac5159e1cac3db96d689b30c0c22b837b26c10c261ea884700be22f423596b9288e0f54423805f117a11acb5c830914ba298c63e914314b107c60e080f50c0a16cc42086f1001a182c0f8894d09ea030cb72430987aa211c02f88bd08d65ae43c08309153e2a9455387af22862a6a184c3092faa2b52184d47728a60c22227c03700664412184d3a10612136457a43098c0a16ccbd78c13117a210461e8e790e56274c27d86f3089e19842e8889507f627c455c8a3f2d6a00ac5b283091446083c19883cd06f6278c538444f8b725b8c227446bad5a22421ead453108e017c1ea8a6314b62984534819b14d611ac87a90db230e246a235c673244d0f56a29884700be0f54656846b270532b66569382a363436c87a9195a072461e2438fe2995b211c02f8cad15464f248ab8fb51bb9455e86d8dc19b823f8cb6f90f5a1ea0c840af91949fc7057446e91389b8312149fc848700265dca656d453195a3f8c55295a51b8144e604186af221a5bc2898c485090e353a7f1c7910d9e339c73c8fe3153e26b44f686050ce65b04661510d8a9a2122656c84700be2a745628b4910d22b2486d8caca1eb1f4414696230dce43962a6877e995b2b1c5a488691592202c39587910d9e39e42778caca1b71ab48d0854b0f9e2ebca1c943b0cbe1104a5390af87da1dea656cac1158e2104423805f1c8e32b445d96510f5a1f4438186230a1a057469f88dd1355391e24296c888d742bca9e867308d6391c551446b8ce611ac7238aa488d711acb4350af959e2ab457986731b8310446e0509d8882529a235c6050ce6219c23590f5185141d61908f5521ba44fc05e47c586320dc4886837688d7219c8d887c5135a27b46148e7d059644c42354fef86e20ddc1db82369d93228c44f84490f5a3b32763c6e7242534f654f8e4715b534ce9cd8acf160e3fb46604d018106057432c865f0ace3dac220869107ee06248f48d010aa200641494d018a9a0a3c03e4caf95822a745668a730b962b3a5b9d68715a52ceeaa08a80910b596c567484f8d9e2cea320c86d10e62c1a250c19b15450ca67068a30826f190c5b788892a9d017ea2081370652017c531884f22ad017e320884f00be12846578a8a8943213c02f939709421a4c442884f230d221658397652d51017e42784a10d261ab435788c116e6017ca928a970eba20a4442484fa652503202fc05f118253ac5b9884f28b22b6c23288771a01213e30188c10b66547c41485b310da26ec5388be906163b2423d90af109d017e46083bf08f248ec02f958896e72304311847b116a1f44ba94641894229747638a5a8653128434981370652200c3208ac715222a94b7d8a630ff634f4ad18b728c8334cc3204eb3917a49aa699c3290d9e200c25081371a661a4ca274d33ae1e34cc69ec8bd24da4e82699c6cf158a2bc455187fb1012100489c4d1faa0e29f2194c4a10d2604dc1948a91154a347c5638a63154a2a4425086930d5a1abc6ad8d33091248ec16e88b5117a5a2457c4d3395aa16cc3028a6314f62df489a8a2d15f222f49368b2d15ea2bac39487831d650ca6194864195161904250432989421a4c09b95631a664e5c1948d3d2cd62b7269ecd3309423f5476993971a7a304407585b3272e1a4c30285fa865304dcab18d33272e12843498329213a2b72785ca3d293229ba194c329026e558c6998fef237241d2194c1370942558c6998f0b06524e5cba487352e822afa84ec8732b213c2e9cb8d3d8d26436a194cd33272e128434983289a67128434986ad0d5e34cc45e8d3d1e1622f452e9319213a12249864f0b8d261ab435788bd1a7a3b1c785909da4da0c441d692d513b6)) (q (ReplayFast.packedGroup 6 0x1a34b7041f1a1ea408486d91b922724c62093c0f7158207c4232812715b620a46e78ad683e303dc56a812715ae2b7454f8ac1108e017c0238ad3192220b40f88da514e907c63c184290dae0c4c1d68dcb0695049e07b8add15aa011c423805f16e607c48f886e7024d07c637491a4824f006c2e487a681ef08e4423805f008e03dc34693f71b42049c5638a9d158a2b2473c8a40824f368411c884700be011c07b868d024e48549c085d127ee4e84189860513b60f1420a81f093b717444ed9033244e0fec1a581ed19cd489e9c085d1110e40ca227c8690ec510568198c1313b6373c2d9872b089e2a9c5178a09149629f4209841516fa3bbc34c869d0f762cfcae08b66a0672aac57f8a4f1cf31ebc77745d194f2291ca4c8aec83e34e040f88af515f256946e741f1a7024fdc7618e7927421cacaf085d103e13b0e5758aa3148e2bb439b94f49cf34e041218e790b6618142eb89dbadb619cc3d78aab1dde293a093cda10472211c02f804701ee1a343d28313075a120c4f18c111d86005400c81e103b207941b39519103a0fe48e489db0d5a14f4324812725e6218c2c7967e9d87011c423805f01ee120c60880eb075a278c6d082390d1a0c4c7be8237017e0b7497986931d86210473c4ec38c0a42b2121c24315e136866d08ec298a3120c6284ec3847251da6d0c5b3008e0f0c11c884700be03dc346938127420c4c7618da12b4e0d3405f85d72b4652e439596749d87211c02f8047047203dc346938127ee0fec8198ec3242b575457c41f183e21ebc4438afea19b2e149a5899483e3221c302872b182607c2761c9c31d8648f455c41f1955628445408a33070a07c2819d3f7219a2bc26d0caeb20662bc2346c313085222f444988951dc62dbcbc582af23ee567a07bc239272e03dc442939b0d1a50d4579468da70e1bb207bc0f70472211c02f8047062610a48ed868d242a39bc6388da10f022bec5568a512afe3bba737c0150d062dbc101959e9b4303dc023884700be10a411c8015272e0c4c6388ee32b3e076c7888cd588924902346c0f7008e211c02f842923b608e4346939706260eb47e0834b0b62080c0ed81d916de495c78883f7178631c42b4945f0c9e03ac2b792250b3a181466a40f7847203dc4734d2f9a5e2bea473c8850c0a4e8447340f78472211c02f8047062610a46d08d6301ee39bc0ab959f1a8e3c442249226a4831a6c9095227a44a18149d397b5164e566c6145225953a2b145678ac92462290207bc2391b421bac423805f008e10a49cb8313276608145b7934b0d263f547ba97a71e224e1c07b4da1908e017c02383132c4e211c02f8047085208e41898da11cde055cacf8207057231c43248e08a42b4efc5795213a70e229a737c31304ba0fdc03480651a8e48926d0c84700be10a418993b3040a2dbc737825d18e215cc2b4815d0ade368432a9213137d3686423805f02ba4e5c2e3941725ae193c49c872b1b4146c60af88171c92490432f4309913e219c1845157890225760838c1086132aac1848a808473211c02f8047062608e487a8ec7204246c48ab90db237244e4007963f0c4625746ad51b9a1ea00449fc8fe2a04322f49364239908e017c02382390d9a205c37386e90f4e221430288e69b5f351c10382b723ed239e44287d9164e5cc48108aea8f4f0c4c21487a72d5e3d4401e807f00fa00ec90a47a796de31c43d088e68473211c02f8047062636bc14791a5118e46e40f592272e7608e416d82dd0f4d489e442884700be0c4c1e1834f017e489a442c885158d489e12187d8a373211c02f80471b5e46944639381051e0804101973b2d0a495c3c094a70ad22ebc7eb865b02ba465c78983fb23723ce44438673159d46e6ae68b06a34b0a3c00a831308523c448ed83f702ae0454acf94f72d0936be423805f008e0c4c8dc91f1244e46941a58351078a58741fb8dad050e0a3424a8daf010a01f47c687df01aa2dec03551a5a38e10942a28daf26be17240af8b9f0cbe46949815227908e017c1899227040e351c15c82b729ee0fc2913c84700be0c4c1e182051b5e4d7c2e4815f173e595491391a50d6e4c0c7aa92418a8a471a5cfc7ab294e2e7a913c15f0b920c4c96d96510cbe0f7c2a29657069936be2a685c71b5e1eaca5385732412029c909cfff0d6d36be2e3854d1b5e4eecaad94f122f147c618991b9085247c413e834b078a587440e8ec7183a1724a0b807d092947c618991b923e2081c15c94f71ea147c62148313078608141a68b6f2d2e31c4b0e87a111ce30742e394171f1a12528dcd0251d8e00f4ba651058d5e5bc2866c673110d3b0e55e8e4f15fd39e61218af89cdf471c035815704b9387e5f589969a5f2c04541949914a133268ae8a5098bf43d48d08fe326312f7e32583f4979b1cd488749d3a1ea46847f18d5a920b308c00991cb22c239bc69748f98efe50e4b6246aba1ea46847f18d4e89b3437414944d3882241e2173c45305ce129a1eac5a907a912a618c836e87ab0bac3f94309960e42948f842518d5e121c45b421794820bb46828aae83eb19e433b82ea81df10442544047908e017c1849397008e298c52e8a5b14c229ac2d9860521d61a6c742851b0a3a18142d9872b12b627848638ee501d6083c5c88a53063232b41b98a371f0a085c10986ab01dd011e184939728a6) (q (ReplayFast.packedGroup 6 0x4824ad2c5251fca1f34311932720724914b6f4b99808e2e64977c6e11b4a1a046ef89969b4b011c5c2899697332e6411c804716de588440e9517063e0c0434186811bbe4bbc95795cd01ce397c330804f0a165694b6b87150e22138c424865f010609fc9ad81cd05c20ad44498855027657849e48da52e6249a45674da5af323694bd156d796de588411c84ed0c962e5cb4ec7dd1f3d56965cc8239008e2dbcb10881d2a2e4bbca638e5f0d024abcae696d725122124286827f2b4a1c843d682d3057a1e04b4e55a584fe569c33082cf057a1e04b4e95a5159e5c963d88ac8ab4b5b243d895a4ad932ae47288aecad3b5a7451e8a5715463cbc553569d9dd65e6cb70969d2e4a5b22b00c721045e0784b0092b29733011c9b38b8525de026c5cc881b0b8e149428395112c121f747a9956327fa194c72d8f1119cd58263938fe503c258025ccc04f170a011c72f881d09221964b04830106262e6442a815726b6215c0738897027a1e049e4d3c92bc25cc43d88aceabc32a9c7dc95e0ae631ec4b5553c9ab2a4f247dc95e12d5621bcbcd8c792dc108e634092af16de1a0c08a828704715bee52e96e5997a289ab71ce5d14f95ae654e8a9f155a29bc8c48a20ac13207432a86592d72545a9b3d6e310364d9c3d08545112e582432d56e3903a590c5cc87a3112d5b061db8f6ea5df011c97786e1132e377c3408b84932f1b943718d61132e24e49c48942a5df011c3a996c10d062dbcb108e5f103a0c0418f832106265a146eb92ef2daf2dbc271864b0e3e2e5c3ee52ef808e1d4c42482290e421eb46e58da528a63bacb7096c925de2b04b4e8acea5df5b5c368932f2e4a2ac443792eeadc329c47ce8a789b4b3bac6d296c90f065b5e56b969d16015b26569969d15e55b165628ad315e6434c82c4dd7822a375ab60c753170a5ab42e386550cb25ae6271815d2d5f1c8c7e8871ead5b1d4c2928bab2d095a5e2e380192412525ab44c5950b221c7ab43c7210b321c8ab42c525007a1c8ab40c487090a44c4b6f9039121259de3c88eee9d5355b47544a07890e1214224891b226224146ad8a07121159ae5798a51001628d2656d077239632b283bc3b720ed599e1818de2acb758741fb5657a78e28cab13c5410aed12862509220ac4750348fb831f00fd427e57c8af1213e29a2af8cd4b14914006531900115e931be1908c6eabc350cc57655d5a38e0f8482a85690cb557361898dad07e2055c0af8d472b3d570656795a5aef22bcaad1c2b904153d4eab18f530cb107be041808705b23f441fc83f104e2055c0f7559b95ba54f6541953d14d5558e5c2828904fe4d2c03f553f879254faaa7d31917d2356c7278994aa971d5c42e5541901a21bc5648d7b14c932b618c83b7195a31141b8553d9b8a28d2a92d67714e9547e7278a7c96e72dcc56a514b8606452a9e3ca2d033628aa250d3c708ae1282a8cc4a115492cee5418b3b14f5541ea7b815d2ca2237403e54f78106021488645ab908616aaa7ad3f71d8553c60428d00a8ef298c5358a6903362982a2ccfcf10fd513e03380650f5551064c189c914122da24e0c97b138228045b449df86fe277aa1ad72515e51e2e1fd878a911f230c4478b5ea81b5a041fb47c18f822ad26aecbd714712e765528d5d14dd1f0655b87c1147e2e7453853c994de288451e8aa314ae3b861818ee0a77f2b345198a6915e2293c0058abca7772a8c6e98aa68f174e044408f392db61e2c9e442c3863e0b0a25bca79145612dc530538395d6599c57c535f8c32189c51244b7860612da9aad1b9154d13fe22884fea61b4c345e15329950e444c51d530d988a304297fcc2326214b5e275865ca57f2a1cb948a1ea48321cc634523daf6a29243a78ab6a45b0a4c1fa521f8cbe487c32c5021a0422bca913cf2f14d5488e55c9113149548567778a3ea3e3291c8898ab4a3735c7c83686c8a34b19542ce86810b5d45de61e8a4aa2833cbc52450db95725ca45175077863211fc8bb462194ca2ae43108a2ea0670dec1c18a36a0435df45354e7994a657c453e4e5b912e15dc9574dcb9cb62a8a6d2ca790f0629f26d0d213278e484c70c96029abb28f483b8aa699eb0adc1064ce78572083266ad78315e52f7e1698274973f0aec2234b2785762e7a4edc5730a15239eb5c846a8fb32234957854517d5113e01d803d06e508e65ef94fc808f211c02f804704722b0422788c108e622dc34682510d5a119456d8f6528b1113e11c8ad315ba2b540239687245a2ac220ac44928e10b367ba8d468473011c423805f04723dcc20e83bf082a230423991bb059a131c13192fa8473011c423805f04721054346844f158e02ec52d8ac5159a3e9c520444fa7ee230423988b70d261f6457a844f15f11f6630293f71aba1f642278ab88d1b11cc460842316be1a042e8d2e9111d105611c88e7008e211c02f88c316be32245b782b526aa08e420a8ac701762b145648acf22821cac67a4415808e211c02f88c316be32245b782b50472181459388c316be4e5c20a83c919aa223a20ac8c308464e5c66a84c68473011c423805f24ce08e44608473116e436c87a825113a61a4c91186228473011c933888504721814593805d248a2baa11cc8852a962be20f8c54b28721972093cd81156d03de9cb889e808f211c02f804701ee049c56981f115ae) (ReplayFast.packedGroup 6 0x1e2e179878b0075339e29184ec8f1750e4ae6881d28fe020201dc0470076205c37094231b4a057c298d6ed1bbd00ee1798531007611c42378010807700ec02382f30a620c7c00c801519ce4e6cab19437257614947f2872702ba07843c583f699cf011c8c887530a620c7c00c801500760bcc1478ce72b4a05741fb90130e2607ac15b820d2baa5952673c31f008e382468080112762339c257519185e614c418f80190076011c5d384711a024ff40238ba702ba11c4a2f831f08920a3c1fb919127ce41543be5191808e3bac00c8545238e404c3d685250e46083c94688a110ce2a0455590f114d134067048d008a630bcc023853108e211bc8d294868a63011c8d285310b8e1724a88453185e650a40238e0905e614c48d295630076197c32c856708823dac2a8919109c657dcb4e51a5807647a42e385c900fa46928f4c04700760bcc8f4815d02be0fb4ad29209213a2d828f4c04700760bcc32f86590ace153484e869127da06248f4807d2b4914c601d82f3008e2e9c298912925de53c62e385c91d054bbe0ae80471c1253c432f84e32a2d14c60ae94f700fa17242984ba7ad5e31145d387208a63011c70486590cbe3dac2b3854d0d223a0c0c48321281a47a201dc04725de0bcc22480472b9a00ec00c831f28be2e547758dd72ac614c43a9804f0a4a3f94393847102ba06b40d181e107ee0fec2168429255e039c340865b1736215409d95e12d723ee4ba6959a8a630bcc023803b063e2e546eb95630e423114238815d0a61558e16f87dc8a63011c179803b063e2e546eb945f1dd6112410781e107ee10a4298928d955a29ac8788a828a633bac8b9853114f9375e18f928d0c8e0a3c44b83f702ae045201dd5cd2ac6375c40d85c7282e00eca88803d00fa499c473849510ae0dca6ebd5cd2ac6207472f83eb0cb2197c3418dd72a22138cb4e82df2bef0b6c3934dd787d2499c6eb928f00fa465aae6c5c92bfd558e74185c7103a36241f586830cbe375c2719128a8d74e04ad382430bae176427d94b88487090c5694f53821607440d94e83807a00fc3914d898caa19640ae96af09c600fa285cf6b07e90bce023850b17325944a1182f31ea63624a35831f298e3a0c1f954c7a7364be4a1b546ba846011ca1c951122f22d0e2918b42a847265c02353fd8a4a44a27a9cf53008e142c5cc82f327ee4e04330973aa793490c95d8dd32e793d4e17980470a162e64b289507213a58da5ccc88f0b1f230c60442f38a16011c5c28da505e62e64ba495111ea6196c0ab858ea6df508c578458f93ce1e94a8b939b286e141c97c8f2707e20a0c035858b8aee163c2c58726a5f31e2c95d51e79562397455c4f53810e1654b44853d0b22348c3a9842123ce1c9a179c50b13ce4be43d282f30b8e2e1404d85251ea5490e9218ac8a5f30bcc28589e7170a541c8d2c5c72b4a011a179c50b170a011c32a865902ba4694a4382f32bed490e9218ad685e7558c4f3934b09c6107c9fe83f1298e1e9417951a58cb2057428589e7170a5b5c02349e791862d7a285c04713ce142c40c86e30dca02040af9651170a43745b7453194ca2a9cb0190f08a17279c02385310cc2362428593812e81142e0238d89010e02143408b6f0a16588440e831f0642545cb84852308ba46926c4cf1704724272298c9e7008e2e145cc97490102141c6c487a50a624dbc97c85910aee471c9e4536fa86e4aec9cd804717561e2cae64531808e279c5cc943725761e949cd97490a0e2e1404095170a624be42c885770cb6055c03582830f160fc2298d43725764fdc9cd804728d63bac298936f21d15d4e6ba8ab88a6357f42988dcaae93021c04285c708ba19526c4c04713ce2e645c295170102141cba492f90b22396c32d8d8908524f268ed95cc9b13021477181cd0f023cac6c487530e2a013cbb1889510aa215c0a084a92bc24f2477595412e8e0c0cafe8a82ae8f2964874932eabfb29d434d8fe8aa8329841818a789b135a1c1128f27046232541fd888b10be0de4aa08acf157e29ac5808a5115e613ec6c455419dd63b8c3c0974721d2435caa095fd2e9a3abc52555fda1a657f2ba4cb8513ce02040238bab2e9210a4ae6574993ce02145c280471732545c040946b021e5d245d5804f0a0e5d4c3d687130b2a163c32d8e5b02ae3cac3c081cd2ec6225442a813b27925e5418196e0aec710ac1f3923eaea7279c0428b85008e2e64a8b808128d6043c77597491756013c3938f2707f64abc216853d039a039c2ce856f1122215409d95e12d723ee4ba6966b959e2afcb358a6aae9b1ec4ba3546b8462348c765836f0b2a51aaba4c047170a279c0408bab009e141c5cc80852d0e5a2438f8d211e4e196c3d6858f1dd6043c1fd8429085a396c79581cd1116359c1bc90212e8f372cb988e7908ae55044505731a1a624c25cccb850f964824766808093cf011c5cc9651132e2e644f3909d0cc24e04b989741a7ee5ceebb49436ae63594402395072c6f12bc00995a4a2531c8c38f82dd0fb9279e4f3852509c6171c32a49e781362e64b9887a527ee594446380471ea6171c9a58e5f103a19640328301062644a40ae935b1e56004c9fe804f25124f244f38d66a7fb1d4c11487229ea7011ca8b95110a0e2074b0487dd1ea6558c9fe81570ca60fc42bb9636ae63594402395072daf)))) (q (q (ReplayFast.packedGroup 6 0x19262c58f6b2a6911ae02382f30dc21b94371881908d6192423683b32b8a113c0af84d88c93011c324875308d60bcc37086e50dc600ec7ea89bf292a36bc3308f73234a32242118efd23ed1926235804705e61b8437286e3103200ec35b8fd5137e165c2cd815f292a1c9426c8235079230248da84b108824bba235c04705e61e2c4cb87530e1e3f6c94286e100763f54ad394950cc2489423590651bae5de2235c2f31032011c37089970dca00ec7ea86610ea61c3c9428693234a2dbc21591f71dfa11ac42b8373020659ac91295a71262192490c80c92e8e299290cca23271228ba7edc04705e6265c0af86e10dca206401d8fd51fb542766878a789fb7125426c4c2797362faa3c5c03b0f16165c35b478b808e0bcc37086e50dc6206440b803b184e021c2cd80810e4a057ca4a84d90cc2125411583651b5e217c463888d0f15309e6138c452ac61c92613cc2725661c9403f82d518dd309e73f82d918de01fa593c08300fa0c8426c42f380762c9c0ae81b105e623747ed803b164e06c40ae82f311ba011c6138b9924322074190909d137d486601d8b27184e397c77582f3008e06c45cc815d16a206940d780850d264be4286852509c6029c3308441294e1ddc3d6925724314be601d8b272b4e309c72f8eeb0362057417988dd008e2e645a8948d035e020c349871f0e461eb411a80bb25f201f41908c6f017a1dcc05f80a70cc24f2491a8cc315b94f266618adaa5f31534a1a84eca433013cad3948d20ea48d45668adb277e330c1e59218a4af02ec0168eeb20ea48d45788e51157941d656e8da59c3a2afa179c03b164e06c40ae8083184e011c6d284d910360bca6d2c0850032149492b42f3808e309c01d8b2703622e640d2808305e6531c8b3959905520a4a179c03b164e011c04181b102ba1364a8b8c27173202145a891290a1a138cad380a70cc24f241794b278076011c6d28b270b8e17244df90130d6d2c9e6138da524ce00ec0238b2720ea404c0085075808e00ec6138da524ce51fc5938e09291a41d43119327207219ccb1f8e76a0eb499c59387532bf6397c11a4da5984e00ec02390751732279c236846f0c8a521c73f8da50b2e3e7c65750758076011c97c881b0b8e1724327951120ea57ec0f094c707ed4be602389fb008e550c3d280270ea6309c01d95a52a22057ca1b939b0d6e3f5497c95fb106608d2ad2cb430d6d550e023803b28ff32bc35b5423848a2c1a90bcaab08ae2a02657c5970b361c7a613c03b008e485cae68c2700320c7c5ca864f20ea020c0d888dd0fba1494b044c27ab9a00ec61385c7137d309e0238caf2b9a485c01d86931cbe51fc041815d036201f47758c270fba550c7cf850d09c6569c053866128465702613c239184d550e72f803b242e3bac023869322521434ad3942315ba433c2fb5423ac1e21bcb648ac89e0f2bcc3a08abe995f485c01d8047195e206c2e3864f1e0e41d404181b107f223740f087dd1f5d41d6008828907f20b7c2928d9a9e0f32bc2e485c7137e00ea657c04713f6011c7049217007632bc394875328462c9c783815d20ea01f484ec54d014e42743bb80270e2234faa3fc6b700752c9e25787cd051a1dfc328854d164e588a783cd4f196a40e448487ad2c7e352a657d21700761adca1180471c1200ec0ae81b120ea3a0c2a680a71ed60fcc18c88c710ba180c2a680a70cc21a4c7758caf28fe143482c8f06a0eb06bc0d89074a8ff153469f9435a946029aa14c8810f225052a11c03b1faa4e6c0238e09242e00ec349948725d6550c17944d989b20fe2167c2d3059e1c829fecaf31b522afa9d8c2d505b21c8290bc03b008e021cafd85970b361c7c3a99217103a397c03c5217810e021440d94390c9e08c490b52ef852647da946ca6115a629e46e28a2aa4af0c7c00c8015010611c43ee9608a3d33514ba951918f622ae2862d0c515e53da67978a3e9d4335642a68f869a671e44757453182be14c45c24cd59ed63a842c5c0671ed10bcea468d328077011c01d80870b16205c37186e50dc202040af8b850cbe159c179862188821a44149818b23ed0bce01d858b102e011c37286e30102057c32f85910b2a2e142b386610dc22064043808505e611245b792af23ee3bf41558f7708d612543c587530e1e215cad3928506e6040c66a86211baf20f4bcd4621ab4e1924912862121d243140648a21145e48c450c4621ae623904310478b8e4a0db41b2822b017a0d2c43180bf0c061926a2992250bae16ccbcd458b80760bcc22480470f16006418f8dd7232211b494690130a0e1e94a6391e91ee6080c0ec81db07ee495c32986490b1547a677591e9286d404e2a59012a51b1e2c18f8b95008d47a68d291732db546969fb939b291a50dc43e92baa323375c3c5803b010e02141798047092a08c46ef96870ea64e04809939b27ee50dc9128cc12575404e3e58bae9baf1e2c18f881d1bae279c3248da49baf0bcc3c58047063e20746eb803b010e0214224849504625a1c39487531bbe404c1f683e10c9207ac44a889710ae1e0415c87a9041a15bc8c887ad0b3a143491291a5157e2c0457984fb0da24d4a8d2c7b12d914646a1a9191100641ac41e90652cea2ac28c8d2252e622284404886f2cea2ae2809cda50cb5377e2ca85911a45369618f868116de4abc680c28307ed) (ReplayFast.packedGroup 6 0xfc41fc87a51fbe511c8e386510aee13bc5c192ee9a2709942e08c6f1d3a335e6b1881d171602bc05c8c850cc2506c9d293d9191f20acacb4c858b8255a4735493d9a9628fa2a3d5ab274a48f4ade87850a8e29246a58aa48a8f4de491e8cd684cb23048ba826522d61a34009800f184600442a3803f13111a363568c488a8f2304132916b22c61a348ba805b001e43fc48492b722c24c6442280f50712151c45a844908e6344c93a4547801e00440099039132a1e143d685471d061ca46698be88a8f004400780130e165b7c6018f2f128109963469175118217042a386cd127a021c356914518e622dc459811308921eb43e78595180646eca0d865f0792050cbd88c8f28da3aac1328a91190a298a132ceab27ae4de46428264927b24f42a391751182003cbc68d62a4531e1466950b590fe1e1480c8ad71db343ec525493da2ea23042e0893d0d5a4514914493d8a8e230402d9175127a3b64916868d0eae300c7ef4ed9802242d2346c8c10d1a3b6285ac0130dd524f62a3917500b6230437486e72f1a020449f893d256e4c644d190b511661a4c6db8942a16b1b9c37489390e5623040a5899f0f221eb466989428a8f45d446085c1103a151c00a831f216a00443569229916616548f550b5918245d42a390b50b82207418f8e9d062a016c98250b5af1a004435690b48a8f170440e91751182151c05c922926161ab488f88b30cf65e42985c5c1118245d42a3881d017248a41908e9d1716016c0079305a45a3f7a97cc7a5004d48a6bc6800f181b1ab46064547a2ea170491486ad0102151c8a291eaa453170440e917500b6230495b92292f1a004c6ad801b25f2308c01c8937079246ecb6f87290d9e2fa45a287ad116a11cc19190032c0e151427b964ea5f3458402d90ff0026006c07a88430602584a688c6110e6e344295bd17511825cfc23c83b3116a3f2cab55229a2ea016c914922d0026553a916c3c9118211eca9f82f5116e13340c1900ca453170440e88c10eae300c191868d1fbf511c9fb92291fbe2922914d229187a4f5a914caf51e5e298a8bac8c10d5e45d22d0c7cd0b413f763e597029fb71494b574ef184560edc8048ef09e572a1451d8a9324522a5a721ca870e9e28ea6d7d68909c65aba66ac9db004d1e2e9858f7c8c932a245438a8f152613ec7ee46218f9a1dfa121c65f0caa05fc7214217808e00ec10b80850d5e121c0ae8251228a4d1c45e965104860c7c5ca83f307f216c41fd8cd503b60784213923b1ea60f141a780bf28d62b2456682451589090e0ae84870d5e020c042910509b2171c189865919aa110491642178076011c121821706aa0c642418daf0f16005c0af862118de0fcc35692b7120a22f498390f5075a19226d7c4830dca3b2c118930513c61c8442b88b48f1700ec121821709060c641aa80470f163f6c3568905260e215c965478b8486085c1aa803b008e1e2c35689050faa01fc119850b8dc61c82121c03b008e2304239868d228a4b2c42580610d5a188c008800f132a4dec81c42178076011c10b86930d5a142c3a992571e56005c190815f001e36bca06848521ea4b2c1fd88bd10ae19241a780bf01a247a41219617048a4bbe86d8aa6a4af006400885250faa366a795c03b042e043c023850b0ea6013c39486ad0d263cac24290f5282e01fc96586e3117a215442b8e0927a64efcaf08f6b23d32a74557972914493dae9fb93811a8250546d491e9147e07e452c4f2b8026308c31196df17d200fc4c48da91329142e01d82170d5a011c432850b002e003c3ea84851b9b31bc16a89978a4a1c92432c6e5063e00449fc87d52c01142e01d82170d5a011c28588bd10ca1214965450b8076085c08786ad008e21943ea8485282e01fc7e288b50dc6138c39093b11c1208a4027850b1b9a265a285c50b0cb937360ab8f2b1bae44447b5486580264accb6f8be91d061eb49978d60842f00ec0238e4b0c4237343948753009e3f6c372831f00221f4c624901316b222ec42a885727024fdc08795a710ca12dc977813f174607640ed872707ee14341fd82171c2635045764217a4ae085c54e52efad16073292bc047202600ec3e9831f0dca2e8c0f681d90e4e14348f48e12896f4fdc9c0804f27a612da432d3f72702013c0ab83e1039a04fcb0e834d096f4efcaf08865158a12dc5514865a4ae2a74520886514b5495e9158da929713f6e02386210076392c7ed86e30e1635844d5808116b240e49298f649fb71884023803b1c963f6c0098cb52dbe2fa43d687c926613f6e01d80470fa650e40408b4316b245e2310c0470076392c00a85c902be2e14007865f0fa6152c29e8b590c41392e242925c9b9b1e2c00880470dca00ec3e9871f2b4e143445d968703c207641128b5920265a2418f8e4b103a16c47ed865b07ee19841fd9257078a0d3c05f8dcd04862b126e6d46b1b9a2b3292bcc9527ee4e048d2c8871c27293c7098abc9fb7055c1f0959e9c971e2c00880470dca00ec3e9810f2d0e089402781e116b25a24624831f132e392c0ab8f2b1bae07347b5c8590271392e32d8f6b07ed375e0ab8f2b039a04ea4cbc6311c951e2e01d804708d61b8c6b0803f007a01fc04096df0e4a1eb4997894288d73a0c1798ba724ba004a179c7d30a461c7a01dc04700760bcc37186e50dc211ac0ae81b1164d)) (q (ReplayFast.packedGroup 6 0x3aac2248a0706f248345458a6d1702287a7a0c1130b820f0c503808303524c44a9b96a30475281e4fb848d188a406a37cc01b117a099435686af115e22ac37c862d16523d045038a57150a1704662866125af17b48a2c4f72ba13d063168af9207252ec1e6886315e22af42d497c715fe3ca4ae8867f25624444140825f23c10a0614082f105c1318eadc886d18c6112c9ea8b492b65318e53d8a791f4e28e2503cc63165218b434985c11e5251547a08a8b140e2a1a7a0c62d1e5248342e087812c7e1e448149527205e1b9c49c92b12925318e63195aa965318b42e091df01be0f14b488b2898c74fdc3d28b2928aa4832594c62d078a2ca40138862940f387433095ce8df3006c13288bd0d26318c37c8927a28a2a5a37cd2b70df22a2c5488a6d150e36dc50f46f98df256d451546f9a3a20d821b5c82715a50d860e08a7114ea16a430a86c883df07bcad986cf104e1e4437c41ef94922a441b58a7a803709940f7836100363a7449390b7076e217c08986ad0d5e40e461191cb24ea5b7c5e188272edd006e1b0909f03de094447390f5003622dc45a91a113a61a4c3d690ff17d24c640cac7350329006e0f785c1058643d41288361213e112450388b325ba1f3c7ef8905001e43fc009891b1b8a006a503c6930d5a24146ad90ff263236dc5f4492786c2427c0f782650b823a745038927116e22cc22487ad0fa212340d486592502198496b8aa515362a8c3958f40a5af51549dc87911e55249e74e8361213e07bc13286ad0d5e249c45a87d124ea40e48b08d4f23a243fa493c361213e112474e8265140e249c940ca9728fa2aaa493c69304ca249c631caa514422a7c54d8db714dd249e0f788b104ca1abc246836113ee311416b82d1009a318c5039281124e4ade3c88b82924f013474e8a0728aa0d840f7892710be09b439481ed04160ae4a8786cd0de62e0a493c04d1d3a281ca2a836103de216c13881ed04160ae4a8786cd124e2e0c39586f2a5033a74a2a85c11e521dec3c08e250bda19847d09215952e2aac8a2d28115013e867958d31950a025452b4c638b821ba4a93881d048e389497881dd1f4217b2503ce9d06c207bc1e18d2710c21ca408986ad0d5e14a48a288b50f5a1f4481c8be92c7e334a1b0c1ef140e0d5485b836104a2120c8d0890486c317040f78a072e6642dc81f82651d3a0d8445b91a10d5e49d481c8d4f121243fca61907886c35ccc85b848b18c622cc08987cf10be003c1b095bf23d5318e24584490d5a49d46a797931235281e0f782651a62094447390f518c64adc3948a07116a468435587ad12120bb48878be8940f318c0f78d3111ce099450392151165281e3569379140d318e0f78d3121ea239c128826525aa318c45a91a10d561eb481c89091b8258fc7774c63a1ea094490a8c63116548563d687cf2d01318e22486ad226243fc4848fb90382318a698c265242a34c295bc85d10be18b41e74d319a6218b4aa54d31879e34c290ac26503de485445b88b523421abc3e88d4f1ab62424ad79274a42b09944fb852903de09942e0875710ba451445993250fa253ec24691f52dd653940d485e7298145162e086b504ca1abc458848d05ae451490a922d89ee38943bd52159a7e58e403f5145a562190c12385e70ef6206415c94dca0ff2424189881d0d9a43ea37cd20d15161be45364f2b84825722712c4f723da1dfa0f7c2650b8207bc35688b711665cbc3d685950caa19849588e2509064fdc7958fdf20fd427e3169150a0ff53849d28ddd27b13f7e1e1879c9e575cbc9c193f729c23b0691e93a11d822d1490a8ab49c4b07bc356972f04ca170445985950cbe050c45b87ad08925d7c08996f710be0edc91e8f2b274a4f749ec41ef83de1f6c45986af0026003c008954e991f123445881a90cbe487c00b801909d638925c1ca2b14f22a3c7068ad2924f28b456a8a911c1a29ea37cca3b21f62a1a328cec51106209cb804547a3da009a0f7c08304ca17040f788b3116a12142448c451d3a506c2a3862d22a2314c3288eb70bd652ec2f68661191d151e1688489090a11242e08547103a249c1328e9d274a41fcad586f91705151e242848905a2249c74e86cd04ca1a4cad5922d0a8e56f43d7947519af28b4b948ab6924f3a7413285c119ad1be6ade87af28ea28b47dc892683df1be40f74d13801251e237cc62d10ba45443ab465190ba170401a92f90be107be2e081ef103a099404187ad05be3f4416982d91a26352c45b8fcb0a52194418c8c1106ea0edc91e8f2b27ee5154120909e8ca301342e0881d1a9622dc13293a51fbe41fc189831f27b201fc3d294470df2009c3f484ed10b6194413692a907e91be66a593f7274220ac02685c104e207b410592a900ca0fd407186450be613bc37c507f9a964e9402693f70f4a511c41391450786349c1368027040a0cfc9588e6a9fbf2e0c1898fde970748f49d295ab0a8e56f43c294750dae57c20f7c0830f5a0b7c7e882d305b2344c6a587a504ca22dc40c907f1706013404d922d0b5a0fc41fc865103de349cb3f91c683df0b4c16f81ef2162009c735522da74a511c413804d27ee206404185c1228a0f0c13681df040a01fca2492b125ad4516ad593a504ca09025c1c09b1705352e2e0867d2d7a225400490b10be52e0e91e88190d9a1a4c2a393a50b5a) (q (ReplayFast.packedGroup 6 0x1cd470941ef803622f49d281078b8204640f78521003622f44838265044e041c1db8859075a082421f86990d261ab435788ab1e52574433092b10cf6091c40c86e723e620d42f8800f015637a43c08d311bba286cb948a588d33006c45e8119075a51542e08521076e082491e8859044e241c1aa82650d3213bca7d8e6924121eb433087692a8e41c479e8aa28ed35c3c6528a608d331a6413285c1003622f408c8907087e17c43f487e3204a197c3b787690eea22ec15e848905f9041e0f782270b820464290801b117a241c13289eb10c6041c35688af11561bec29497330f8e13dc2f28e690cba20d44a7831d23a51f1e21f9455041234fc41a831d23a60dbc0558e6b0cc24ac4a4787811f41041e00d81190b8222f40f78907044e27ac431852104ca1f1c2c39733020201a403285af2ec2149ca7c8835063a40948e9928b020e1dbc7a691ca906b24dc49c893f128224a44d3839b1f05161e00d81190b8222f4483822713d6218c3e385210b0e0c449d78fcd089d1f1e2e094fb0bca48222c3c2650232006c2e088bd120e089c4f5804d0f8e040403480650b5e5d8429394f9140e2f7c41a858700f9281e245848925fd27ae3ab86fb0225089e2e0801b117a0464483862d0772218c3ab81130d5a1abc45788ab1e525624ae8822705024ac2483c355090643d416191a1140d09161c78a188203170408041ef84ca006ca708119117a17049fb87a503de18b459483b910c6241c9ec41ef84ca006ca708119117a17040f793d9048a0edc37d89eb25e6120c18c966f2e0e04241b849eb8036099445e94e103de4f649fb941b168d1bee35686af115e5624113837506de0c747e5424588224fdca7a9001048a45da0f7c1190b820c441d6881d1ac607bc0f2803d09d61bec11384e126fa26b4bad968f0ca926b635686af00251bee11b82dd2292474c7e588ba83df0eb41888bc30df60dba08cc01b117a07bc08c89ad0b8243d416189eb047640e24d6c01b117a04649d246f989b653ea355c82b18ad08ee2e08b52823307bc00d88bd04ca170408c94e105861aac45788ad135a44c208cc1ef003622f413285c1023218b411d90f5058627ac61986f9079a478462f8b538d5a1f3c4d6c54b2d26197c37396a68df3006c45e81ef02322ca4132823b0b820b0c606841126f248f463186f915d634cc52446f9917a170416189eb21ea3fac4d687910df230f451f49ad9b82291c8d08219089243c237cc5190b821e444d689090df22d4a606c9eb21ea1704606891b0dce1ab43e7969298bf003c0098038986707340c081850bdd27ae0429138935b1b3cb31423b96524fdc9ec8411047627ac57a423b96524f643d293f70c5a170411d83cd10c6241e01385ed0df319846ee423ba7ee3faca7a8c3d2eae28fa08cd37903de006c45e82650b82013437c811921ea0b0c11d89ad1866298c5168ad514f6274c7548906986743d49bc8ec12ada30cc5118ab114b203d4181835b089246847f18be898673b04ab690f51866286c51587911bba19845a9913921fd30ce87a8c3318be2b4c52e84870f22377498c866116a530ce9bc80f518661e446e095411bc64682619c0f50c4e070439a90f51d860c0c6ee8c3306b619842248b532a063f8c009802f122207d2761c62703821cd44d0895b13c207d2606d0f5220a250448d815f18193b0687a8a5314f21e446ee866116a6281e89c8904935b17041898fdf07862074958931110aa151c2f64119803622f49fb811912fe27145028a2d15aa2adc57581c10c4e0f863a081f58b52177436486cb1a0a1a740fa4119803622f49fb9379135a0464ab693d908220f8455c89eb90d245b21f0c7350b5227ac5178ad70c4e1cd41818e4f19a603d48dc87ad20d20d6a08cc01b135a1be49bc81ef1fbe4ac41e188bd27ee01342e083e114462ac455c8ab503820e1430880f50f5e1cac08c8b650fda02fc10782e30bde215413a43e1917a4fdc5038e4f07c228ba503ced115ad0f8631387351fbe4ac47278cd30f5a46e434990cd2a6e22ec1f091da935b29c4a8f8a748df34de40f7801b117a3ee491e8a07135a318c37c8a2d15aa298c4e9890781ea599a37cc01b247a22f437c89071432290c5238a3f146e03d43c8830306b6334c2248f18920f0bb4760890714b23e9c55a4ec194363e9c51549078432241a631ca5314f228e43c890bc8df343d435686af1b82241498c8be90df224224d6c01b117a281ca2a826527b24e849fb8ec3200210444d68c3d10d242d451f4a0783de006c45e85c10626207450390f505863f348828ec118c6356a760c6ad23620202631c905263241fc5f44a07803648f445e93f7140e29246838ab6940f4fdc36689ad0f5e3b024d6ca7d15ae3b6455c46f98d9e43ea0f7c1ef0df2044c3168863079a006c13288bd16523adca5d8c63154a2a8c7d38a3c92cf1cac65241ef803622f413281ef24291a662e0953725625aca0f7c26503de2a8c13281ef154a2a6c39a8a8514de2a7c51089ed135a259c41387911b6e334c34e86990f7623bc47a41ef8036013437c88bd04ca170495b81ef140e22ec3d68f2b28aa090454891ef150d3cae45d811307862f7c041970726221ad411d4bdf9176044c5c091a10b2a197c6c691ea97034bfc7e88bde940f4adc9bc81130b823d04a2a8a07035219643308f2a940f) (ReplayFast.packedGroup 6 0x1abc35686930202006c42b88af115616b4959881927620fd41fd888715b6387455e47198b8217b432292b10be2006c13287190ea60f0c42e87e9115e5ba238cc3cf06761094a0689428df71abc356801b04ca18b442c885b0b0f09043ea894284833ac4959410786261ae421282ab07ed0406080801b04ca170427b85870c5a17942f480a7020e1954356944d0482217c74e92f88483013437d92570d2622f442a93f72d5e585c40c8f7d28aa090490692be820f170408084f70036161c2f2862d13f6525ca1d944d020d161e4308863117a4be2083c5c1003627ec27b82650bca2fac4a187d5090a01fc42588551f890406080801b06c609942e08587009a256c5ef81070ea62c2c42f8b53117a020ca0d93f7262230343d68719103a485432886610be619643f1833f04ee0b8c5c18aa315361d043f64b8397061fb43a08a711562288c7068a86981b22ec0d4921f0cbe249e2718fc4820f161c080836304ca170408394790bda506c9fb8661181a249c1328650942f020c45d81a9243e197c00c86e309c63e7a083cc9512b6161c080836304ca170430181070be65bac05f88b7117622f43d693f7242a285c6698a9a942f3ee45c18827241a285a083c10104ca0d8c2c386610cfa4fdc0838c0da83619445554107820e2a045279271152d041e9fb810696a7099400d836317be1704b66867f0cf62d4a5efc7d32f2d2d4e67c87d524ba22cc16d88550e4a2e9c503c6e30a49256e13285870d2604042e0895b28f2281c2f6495b84ca006c2c3804d0d5a1abc37d92570d2604044ad937d1efe3f9c4a1807f16a622f4b5e4b5380361b8c3ea82650b822f7c42a92cb05b61c9c2718b5297bf1b8c2e08daf16a71974503c66113ff4fdca0d86512c2d256e00d86ad0d5e495c349836304ca17044ad800f140e3a7496593f708924a044ff8d30940f099445e945527ee27fc120ca8504822aaa4ffd3f728aa585c86d824118ae29524adc943064601fc3b7c6e3103904062c381010ede099400d804d0d5a1abc37d85c113f6256c7048f7f0dc601fc4a1495b86c63fec35786ad003609942e0895b0642057c00780bd281a1f5424280d7116a43748cf495b8b82006c4fd82090c061abc13289430faa1214965807f117a21543718daf1f8a4ec4167850d12b6412c2f9495ba8aa1e949fb8c950cc24ac415e83fb2349250e35786ad0d26281a3b7c5c110c217b445785ad06420c4c3f446fb8ea6217c45592ff04524984235c7250dc64fba080c3630b0e01343b7846b0b82006c4fd8265192a04047048f7f0dc635849488943134e24e41eec2ed0b521e0c3fa41018b82006c4fd836304ca04044d088bd10aa256c1ee458786c6006c13285c10c5a161c5858f810d5e013c88891e087bb22f43d28e4b04121bec24388ad07ba4acc37180808df74fdc37d49a18036392c2e0868d04a222dc9fc85312dbe004c48495e9123511ae00d8e4b04ca17043a9885f117a4c44112895b007a11ac37182f30cfe36224adc5c1002e0c840af96f1021a2e142f380bc88d700f4371846b090e05747a9476f8b0e006c2e08b0b28f217b4330876f1c123dfc37186e512ab35844cf8dd312711dbe2e085ed0cc23254a3c826527ee1fa4b288449279a4eec6ee8a5d1342256c4f08a1b14b2070431381f48b0f0d8c00d82650b8218b45948b0b28f24fdc02785872dfa1bee45d87ad0a1d161e61991e086c7006c2e089eb06c61b843e48b77204a397c6ac854d200630b485b92b1117a39a4b5d43638b0e006c2e086fb09ee1dbc1b186ad0d5e51344aa80670cf642ccae893c510b220d24aac50523e652944d6436389ee1be4a7d86e3048633ec40e88b706c6215c391476f89ee170400d89eb06aa397c37191f329f619ec35686af17d601fc48246fb875a0edc1dc801b04ca1bec3b788590d1a20d44aa86930d5e281a4aac01b106a1a342e08101116e01a403289548edf170400d89eb041251e42f685f10fd219ec3f1831d01561dbc35686af001e1f1e24495088edf005c13285c1243e021c14c82fd0f4a520237dc3ad07720d5400d848306321bec42c868d04a220d448246fb8b8251e42f687e90b5a59422c3c5c10036161c37d89eb04ca1dbc27b85eb0f8e17949a88655014e50ec4a78b53289a217cb5788af13fd1f1e431803525f11dbe2e0801b0b0e1bec02682650ede1f1c35686af16a6217c45788ab2b1208cc7ac95c496a71abc356869310aa20d4503d0ff1a9e5ca45f4483589124b2a3e3c5c1003627ac1328e15106a217c45e87a5120e0bf43e3831126fa3dfcbad844e8f8f10fc49f81008edf006c2e088630be21f1c3b786ad0d5e3f2c98687e893d70c6c5ca493f853250f2287cc952c6a1fac3f6979528163cbc287490784564c4241ac01b04ca1d4c42a868d116e3a744598cfb27ca122c39896d3001e20d23e3c01b0b82218c7c085f10ede1fa4188975b172a113a3b7c31d204a02ac3b4c70f06e51bee2418e5f06321b941b89307129e13622c3c01b04ca1704316903f16522c2c43188bd28aa1e9401385ed0cc2161ca6990828d3338543e98713267233e22c3c01b0b82120c72f83190b5a1c2c45d42279556293c54b890b14d107be1fe84a28233253c1bb4107a836194200dc107003622f40f78adb157a183457c85190232089c34c83b70df6161a34ccaf9157a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x136c0e1952101321c8484582292bca1bee64a967088d7006c349872908d6161e330867d0a6326dcb38850b9576387456c446b8e52006c4db846b05e7006c75386ad0d5e0bca235c6ad0d5e495c057801b08d61b8c2a3953900fe3724735446b815e11ac00d86ad0b821d6c3d29473004e149427196ba88d702bc00d961507c317049f784db09c6548484540af87c202ba13fc6ad0d5e32d2128c6e31686004a057c27f015e1704128802709ee34dc3d24251815e006c3ad827f1c961704128846b0cc219f474487d31dee14c490f815d24ae142a235c01b136e09fc72580af0e52170432a8659170a05742c38e890fa611aa2c3c509103a1b943859661117615a49bb4509863e12fa128c27f1c96006c2e0801700321b8c5a1884900261504128848702ba196426c95370cfa0c4c465842105ee1bea13fc6ad015e006c3ad827f289a009c2a38e9328e626b213fc0af003626dc35786ad0e5209fc75382f39d0e5b7a13fc01b0d5e1ab492b85c1090a4b2c13f82f300fe057c6428dc90bd90bce00d85c1090a4b2c13f8099015e1d6c11487d5136e163439486e328e6138c32e815705e6207472d83ef0f020b8417185090a1f52849ef45099a0a2aea179c7a5119615dc21082f526ca01aa13fd2b10cf619f4322827f2bae232a057c5c1015e142472594fb09ee0bca284c0af09de006c35686af21422194a2696af0dc647b42878beb00fe24e44cd92b30e7e22ac448946888bb213477b40af815e1174725835525e6120c18c87d32ca62412235c8db29564f7a22ec0af1c96006c2e0846b0cfa5cbca3c8659211619545c28099117e18cc0ae8135026611742c396890dca14222c3c8652dbe246c97f95ea88d7006c4db80af1c96170474487d30a6211ac239871901322d44330815d0b0d1c66057801b136e11ac2e08e890fa61eb49fb8e4b0e3219640ae8be911b65b7c3a28cd28e3311cc2e080af00363a243e985311c961984958867b083e161c0ae95d7243e197c86e82a909c64a2437dc6510c661fa2328c1c71c55161e43280131665142e6ea903888d7006c74487d31c96232c128916111b640e46d98d4e84832c7c42640af8d5e1ab412080af06aa24143ea823308d61c82120c2410a1622fc5af450b848211cc35686af10ca4fdc132c01b0b821abc3568e6b0bda18cc09a813101a609947538be925665b7c3a285a91c59099603f86e31b5e2074167865d26b21312120c4730d5a1abc43292b10cf619142d695d710320c8413f89ad2d0902be00d824128f2422c3198135015d090600d89b70d5a1abc43288cb04821f544d6800f203e40e2057c01b0c661704057867d013219f435686af10ca006c2e085f301a604cc132824111622e0442542658b1a22ac959807f0dc636bc3908e5b04521e0464a826515522a8c5538a3d14ae07e432b42658a160994410952e84cb142c2c386d104c9161e57e8ab92682292a285caef156a4d04523426584ca293451c942717f50d8e5778d9f15690996379908703f2299a057c6ad0d5e219446582410faa3a9c4d693191a9e003cb6f8c5f25fe2fc449b402fa516154490f806723b9006e00d82650b820d8c01786e10f92142c2c386ad0d5e02bc65a944d1d1638943bc45878f921b849a38bdf264a14944c4871f00ee0b6c7cf40af805e142c00d85c116ee1f2437086ad0d5e091c92b8cb50be6548405796a48a17006c1f0c5c116ee1f2437082c321ea0c8411d8d59135a4432080c6ad0d5e3f6a017c3e1005e04041b1801b0b82194428586f929f6005c00c86e3103a4a241e183228a170404017865107c213dc1b1801b04ca1ab4357944d2d5e143c8f993512ba2019c42c93c50faa142a1f0c02f09ee040400d85c10ca20f8472594fb05e71b8c179884887c30404017865107c2170400d89fb09ee1ab4357944d0a1e2fac2c3465190ae009c00487a48b0f2174b5788ab0dc600f4392450f8cf619f48f987a5004e5aba1f0c5c1003627ec017810104ca18b442c885b0bca1a341288587292d0cee3a087ea805f00bc0808363003609942e083e128f217b42f893f70f4a1984958833b16520f34069843f0a1e2e540f381dd057a0bf4043808324ad143e191881d0dc6269c4a1899e867717041f085ed0cf617c47c0802f02020d8c00d82650a1e2f7c19d87e90fc6005c90f433b8b820cec06c881d172a1b8cbb3450f8b820f842f6866128f200bc132869313fd0f86017810106c6006c132862d10b2216c3468e9d27ee142c3ea83e10cc2143c35796eb116d143e8b093191a9e43fc70692748a171a3445988b50d5e123416d846b174d0f86a0d8651242900be2e0801b13f604041b182650df6392c01794790bda17c49fb866107c22ca41e680d3192a268411a88570a162aac55e8d07149d142e9dd850f1bba1eb4285894087c3170437d802f0bda17c4330826528f24fdc080836300360f841e187e928aa5944224945d2f7648ac38c4887837e129238ccddd14c90f864fd83cf1c1203643718954805f006c72585c113f6040413286030c5a216434682512e5e22cc29896df00264c646a78be921fe4fdc81c8947122200bc0e083e08df7170400d89fb02020d8c13286fb28f217b42f893f70cc21c6459483cd01a6221c42593b712b6267a425c84b2bd9256e35693b72262250e6ee8940910f5154322866127ee) (ReplayFast.packedGroup 6 0x208439f93de84772c6c9ef415b903a025e37186e500fd006e00d815b04762a5404b86610cfa2c0c4368954812f025c00d815b15ee2bbc1218abb15b2091c3d69142848f091c2e086590a0306a445d42438036056c577823b152a091c12185010e162c0c330886d0f2252ac43e423b82b6091c121801b25ba43d411d86d910cb461c46d470b8b824824a7d96cc8df71d149ef415b82b6091c385824300361bec9e0415b8e16207c432801b02b6503a432c24704864b7487a823b0db2465237dc5c10cfa4824a7d809884771f3c2a58baf0475161e2e0967d0cb1056e04b82470226090c2e0867d0cb2161c32a85010a8a0544a85815b00d60454374889707f60acc15b84f7103a148473585ed0602078c58f80e302664d3c1388eb68db319f43d195f88abb157429645018b8219f4b8e920929f5091e00d86fb1576025c57b8ad9136e1a4c321801b0df62aec2d4809715ee1cd41218ea721ea2a5456c8519048e204c5818a0d130e26dc9e586930b821734296850109de299c4b080988a0321b418286d90b52331433c86770e6a14642968dbf012a015c3c8892d0a011b6636c97b6902722fc0a5470b803626dc77c801b136e025c2888ab68c871ff465b4247803626dc04b86ad0a524f2c12185c10df62aec7538af715b243d43e885190e6a16a454a85330a5a13bc69f870b119642dc481823d102602649588643048e40bc10286e920aa364c4cd481394fe0c2c554844b160628344c38a67281e331458e86770cf236fc5b388e106b603d4022470b8cfa170484594791a7e5484319854501a6037403f811528851bee00d89b7012e1a4c58d86fb27be1ff44108ab525062b4a383c3ab06e11bee55b8aeb104214463a593de8a1f146407a8edd0a223bfc40788130b7e1ee4383911508aa2e3a121c243012e006c9ed4243803626dc121867d0a1d0f8602781388483503c1204243803617041218655012e13dc1f046f987ce2dac44b450f812e143a2c3c8bf2e5d143e58d967084ff037c1a94241936e0902121c693012e006c58d858704861abc04b801b0a1e4d44144827e88d7224444a96bd05333b8c7bc427f963626dc13f42899b1a2604b8c8fe684cb0aeca7642438036025c58d86930b0e006c04b8b1b136e143c277824329564f7ca8642438036025c14c826508d6143c27086eb05122c6c4db8f110485143e04b801b0b820f861f093da88d71abc35689ad00221baa1f0c099163626dc28742f39f12225214cc6af0d5a4edc24293f91d4e356c98c800f183e2fa213fd67127b5099600d8097163626dc2e0881d0626090e28793da815f056c90f4097812e02bc2e08243268e4c94a7d93472dd61f2445993470dc2006c958867d2e0a14c4465825588fa32d2121c6ad0d5e495c04b86e10f92091c13f80af00361704121852507c2005c2a688fd1d41090eb0a96ae812f0bcc13280af003617044db846b0cc24ac433d867d2956025c27b86f929f62c5c8f9865f0e46006412188b724ba5bbc14c88cb1dee1bec3d2822b04aa10bc4324097803611ac33e94ab015e19ec958867f0cc226dc17982650b8224443e987d51dee33e4385847d0df61e9417b80972e46006437184e305321c8c1158bf510c9025e945865f2dde056c4a0809709da1c7400e886507765a32432c8652ce11c2e00d93f71dee52aca0d870b1d8a250a4d0c74b15692446235867d256219841798265015e24424adc8bb17be256c3718ba6932f40f4426495b917612345ef82db132d251e45d8947091208ac95985910e49251e2468bdf0e31244645d88b3003617043d28531119611f425884b5097209449598911128e47ac04086e52d11251e00a8f7f127d24463d294ab2836251cb4488190dca551414c82bd03da24444aacaef1ef62c0a4a3c7a5295617048f58015275e0a6415e81ed266a2446a69938e90cb251c426446b803626dc1798265015e170432a84f701322194b7588bb0f5a11ac64a80af04ca0bcc00d89b70b82195427b809910ca1964b7588b711965b340ad89411221025e4a0809700f9251eb15874529fd250e39f8af084ab0bdc2628255057924462e08e6b0bda20743f18135193a04cc48849418dc61b9403e4911864607740f1827290cb170432a84f70cb2006cb9788bf21165c74ac580ad010a01a42a880190dc6138c40e8323166a212e64a93952bc91c2e9ef887d16051a66ba18a4e85e7006c179867d0e5219844db94ab27be3bda298c7d524ba22cc23d88ca85e71704132865509ee006c39480af136e0bcc23587ad2dd622ea235d4ab27ee4f7cb1942f380361704132865509ee026432c80af2e5e51e484588bf2d9e5bac31980ad026a05ecac58085117601a438586991d4a1542132c01b136e1ab4349846b04ca198433e8531192a0bcc38cc7d504521c841eeca070e490996235801b136e1ab43579257015e170438c86e30a4a0bcc3ea807f07ba1c949fb8c45045208cc45a8c9526da232c13285eb0bde18cc42593c315de2c0c5268a9514fe5db4533484b877a3dfa179c6af0d5a006c7538be92dbe1d1417943dd803602bc97a86330d5a1c64371852508d61abc92b87d500fe45c439280d3045208cc642804f192a4d6c0aa911102720de44258abb15fa2bbc52683dd1551212e64a89b710a11c66235801b136e1abc35680af0b820404b5789ad1b5e)) (q (ReplayFast.packedGroup 6 0x246c1c086088203006c080813702de569c113416f8036011c0b78061117a1b843e890f50d5e1ab411988ff0e42215c2929025260e1534b2e89ff2ab6529cace4227844e006c349810121ea04dc023816f00c2230445e864f0c5e21b489a86731ce22a8a317ca8b2b02387454342278c9e040409b801b008e0c8c0b78061117a230487a869315b62aac54b8a81149e211422583830c5e05bc00d804700c222f419188c10dc21f4487a86af0d5a366cb578227282e33547008d3f1fc9193e08081370036011c191816f00c222f446090f515122a745668a410c9e2cf452d838f1f062b12327c01b026e011c080816f00c2230454e8323148243d454488bd159a10048a68a7286471b843a985a082df006c02386e10fa21ab41914137826e040487a801b02de017c322cb1316362eb209bc10121ea006c0b7805f026e5c5415fd3eb16263bea0b7c01b020204dcb8a93eb08f6126458990f50c9e2b2c581867302de08cca7483112a3a2dda0b7c01b159619cc56c85b3139a0afc349936d14fe42b45be86c10d8a03ec2d18ce302de175a09bc1371636191408090f5003604dc02f874d96262eb2322c10121ea006c09b805f16262e82285d133160504de08086e10fa21ab409b88cb00c20c8e16d82d7131248bc3bf413782021b8419181370e5216847e18a4c826f006c191810115522c4c09b810104661f4487684658a1a006c2858aca826f006c56586e10d2629fc8708137149a51cc286850a826f43d454a844b0fa20afc4d2846514ce04dc936450b95de394455d4465889627344c382ed134a45341c18cd114ce0ffcb8980cd1cad0c8e08086e100362c4c3e88323104621349ef87290b424ec43908997284e1dfc119822f0a9a46aa191c3230036040478186e10e521d342d08a408203006c0808465008e23048b544658202006c232850b00be19149cc450b8036142c5608465169a2b52222c4c7099a108421782bb03061112322c8bf08f6108c32288948f8f006c5d0450b88ca006c58986930a1614464118ef91c0a2ada285cac7155e14643e34465803604048b893eb0a16119456b450b803604048b893990a22142c7084511820245c400d93eb16262b2c2888aae97432b1c67f8ac4906b2a24ba28acc82031ab400d8101008e260441a4b8fa0562a8a4c0c269192920d60808835154e2bb400d82171526011c3568ab904d2292c176898114ca34143c093f7117a2244449843916dd260617683fd071e3e0c2518aff089222f496548358036569c080801b008e1ab410b8981106a1a4c5c74b978da233825c7cb3d0faa09a45b28b8f15a636a45584b8f971e2a6c55184fb105a26625c7cb8f270220b445e8ab5148e502c53c8d050f02224c1fd8e30971f21dc5c78a4714f20e0c225830b108a16cc40a835920b21b345f64b8f971e36a45384b8f8da216cc6704b8386162daa5b2cb65150d2dae4228814906b09a45c188bd106a2daa5c1cb8314b22ad454d8a87147e354455e4b8396ca36a4b188a6096d72dac52c8b819ed22ad25b5cb6b2f3e295a5b5cb651b5229845238a79089626925b2cda9151d260600d8101008e1ab45648ac50f06260259ec3ad06224c1a4c0ca9d155e16a413487199ad2290214cc84521e109a63a987188203040458d810100360a6402f848515962bdc56c8afd27962c4c349826888cb11946e78ada8f8f3a143fe8ef88533040400d815b96262e0a080c01b0c9e2aa4080815b152a1a4c14c936d062208cc244836f075628c4b948aba85332bf457786d1159650c456c85b310ee2c4c3498d2514fe35b414c464f8a160f42317c50d20b1142e39486ad0e961d3438c8a3e87a3006c58993df0647006c776429986221f1a0adc7d5090a0c4c45a864f119630740af815a84d316cc742851b0a3a28344c390ad16ca03ac1078b911c7229fa080c01b16262dac0808b9700bd040600d86ad0d260404330850b04d21ca438c8c9484d3514c781410196d6006c08088cb106a4dc458e937128362c4c9fb83db2e5504065b5810104d222bc14bc89505322242080c6ad0e321abc92b94170faa2dac00d86930202013c317881d0dc61494392823307a20a5c8f08b80852f07340c1971882031ab43579257282e1f5440c8981020208cc00b832284d31ab43579257282e1f545b5801b0eb608a44c082690452207404b86e3112e3b542a8865d02aa10f417894ca84d31d6c11487d50d263b8c888826905c20abc14b42698eb61ca43178b1304d209ac98391e1167a4dd24c0c8190e4e149427180170cba56744c0971896d7006c5b587d516262e3a5b5c48500362c4c45a88cb0c8a2dac9ed8b9796322cf2322cb6f0c8a2e5a327c81b0c9e2e84a0b4b8fa7b62e0e58d8b0e96d72dac24286ad1706005c6e64b838d5a1abc92b941716d61c64027801b0c5e1a4c03f80970e4236bc119865d021e375c5c0cc952e362aec554972914612dae394801b2e362d4e55d8afd15de36a45654b3da7a24f7a4aac9550cbd2cce1498b5a963f121c45d4b178e5a51ea116c489045a0c6c1bb4a0793c22dfc4ee49ff80ce01947c387ab0a9a55324b0d559167a286a4aac59109c6487a280d7070a010586033854100fa0582496c4852cf521a64349402922333b447a4903ac923d9c95241e983d2207247ecaff0da22bc2385c73f14c1091e76a88968487) (q (ReplayFast.packedGroup 6 0x554220929702c252bc2ce80810a7a192c348818912b202f4075836d02061c943a993bf245634620b0c00f243e05848f541558f4a006c10b86590caa4f840b080810a7a055403586af2b6210fc24846af8036085c0238753128d124617e893e82c3003c0b0855088cb006c02f821701ce506c1948047005e04048bc825103862304246852512aa1644a5793e123d61954945801508824a5c4ac849107720edc23293bf198a2982248c05f0036011c1b9871b204911969fb938106f20ee41db943324564efa194ca8f1ce22a5a132d3811d8a2b320e1c05f0036011c017810111761eb43e980b881cf0ca400d805f008e04045ac87c9117a22dc232881b0b8e172403e826501ce2dbc21c8e6e81cf006c02f804702022d643e488bd116e0ca424587ad22ea11942e485c700fa070c5d5821724a2372c0278817034606b42248eab052e5e6c34180e71ace0de41e7813b10b61c8c107849114f20a645304491af3639e44228ebc88cb040402f88bd116e0ca40d4848b22ea112400d804716b21f243d68c49042e00bc2488c8f243e19845b786832f16005c21c959f11260c043c083d1ab4e0cec9288dcb08ca18c442e88610e521d4c1bc941d105a0f4491188770da2205441b8ab1108a29c2232c3c5165a0d4c3948753017e119441691f08a17444c5234465ab4e11946618ad288cb569c2eb83d18b663e74558433b958a56ec19d8aae8653006c02f804702022d643e487ad117a312401780b88387006c02f804702022d643e488bd189222dc0e181a912aa171c29242659122225413293e684ab057490f4239ab5a2be20b7c441294e4c7202fc01b0d5e05bc1e8805f0f921b8411c854b2e0a1dfc19584650e4d08e6357816f0202006c1e8805f0dc22a54565802f04aa2aa411c93eb0a1508e63708255155208ec53f934711b606a40d193250f922a5456c82390a8a0ca44118a66865353947b3970d2e2604540c680db0651208e53f8aa926da1b8458e830b1d7a083c7d74255a68e1f2412a47d98f762422311c1e1046908ee9a387c90dc2122c65a4239a7ce5c3432f416f8d5e00bc080801b02de08e443287cf0a962ebca1c943b0cbe11040ab815f00d6208c4cd42398fb2236ca7b848704722c7a0b7c6af005e040411d862302dd208e3738b7a8c470d5424191a12a0e24120b7c23b0d5e04040b787cf1d1105be0b7848708e6006c11d802f162640e48b08db3226105be11d81010d5e541c00d802f11f2274c8d0816e84771abc311882304751f663e787d9116508e60ae88dd047201f43b88c6e847308e49b3423b82021abc00d8b13005e23e411d47d98a962ebca1c943b2c862224143877a8c4700bc080801b132e1f3c723862329ee057446e88e700fa2e143ec8e490471265e080802f00362c7c45d88b30c46152c5d794392876197c44490ae91f34d1c3e486e1090e22cc65a854b20265c1447c4981957a4cbc578495b8dca3df24a3c8bb091619144a3943a929b156492645579726304c3f687eb0aae0baa484c21f12991c1e18881050e0d1f1e5b28a928e9b070451140b9801e02e22afc55f0a691abe00d8b5307a309a41e846458dca0894b4342bf9f8641045264269857e326a113cacb1d0e2b1205cc01300222fa499896de805f0404041801b044e011c3ea821724ba0b6c4848087017200bc29289888173006c0238083010e495ca0b402f810e006c11380470faa040492e82db0106085c484802f243e020c9f080870faa49744598b59091211ec92b826912b6260403f804f10ae02e497b8f7d106a4efc7b595e08a63186436542bf8e7e2682113c01b044e14c415f805f21ea4e6215fc2bf0a62191215fc2270a62006c15f46ad8d3a3092298c227020214c2288c3871645089e00d8b13044e1ab4357851100bd1abe11386af15ee1d3439a8aba8e9b43d457e937315751abe1138b190d5a006c3a6464580361912356c01b1596089c58987c6844f006c5899171044e1ab455186af15511ab600d87d50202497416d80831c96242411382d711662c4c3568aef132e193c57e8da91575193e2e4864e932f021c041925700fd1ab624486ac87ff592c1758b6707fe128a484c0170dc618bc393473390ee05b2356c6ad14f21abe39f8bac8d5b0e1c6ec464f8dc21de494788892c0918be2e384e323d5089e080925d091245c400d8b1315962a7453983871dda213209bc2ed2c99040600d86ad0d5e040431189ad1846003c008803f026e011c4c489952dbe20b4113903924a6373a113c6af0d5a040400889ad001e00fc09b801b008e5b7c6118989132a089c6a788cf22c6246c7978908844f04dc45e86ad0d5e040400889ad001e00fc00d80471846262410b803923964c6424c822717860a5c8e58c231786246c24c800f0c4619843418d4d2222039c87f83b90271089e24c8137117a04044d686af0d5a003c0088c23007e006c0238989132a085c24688b50f5a2fa499796de826f040435686af1d4e04dc6ad801b02df2d34311413782023a9c00d86ad0d5e00444d6800f007e308c4c481372072494c00780111ba904de7538137135a1abc356800f0022006c31193190c0a472c0b788ab11624a8c3998bac82df1abc356801b0c464c6430292b30e522eb209bc9ad0d5e1ab4753801b0c464c648b081371a9e0e1c30441378022003c00d8623119e) (ReplayFast.packedGroup 6 0x3096437887115c5307e44f88a1183e1a5c5504c1f88ae580c79f8a7698270c7c6804c0d8b521b1a5fad54500d52fc601a867d20952fb607a88450c222e9237dcf2115d1176669f8d992cb901065798acf0082176458246f98f2636f22ecc61f105e1bea020c6f9087e2bcc7838acf105e28544ea898f0b522fb429a8afb008235d45dd87930f2a203cbd7914f0bb10106020882f142a27544c781ed03f207cc0fd8a5121222a0c5f886f1101e5ebc2ec9051229d2fc650a89d5131e1e043c88793160e33943309099112e23841fd914b00892fb6567882f142a27544c786fd0d9e4234bac804717761e4c57481f30cc633925efc7812119143e42186150a1d2eae7468ae88a130c842844ba38c5a437c56e45178a26145c5a04ba1958a198c56f4b578ec22b9c3318acc96a741548214b4d8ea6217a59ec6e116471d4c7784b1f961608ac96f875302564c4258ed3f71e412c664168d2c96232a2c5368a551e46287a50bd6890aa127fe0d786b2805f3bb45658aef15b22a540178afc93a74054b6249ad84ea09cc17b820a9343206440d84ec933722fc23e84c8919f03444674997a7d62b94581933f15dd26565658ad923ae330a359c6b300361ada4c0c89312cb15d434549478b6a16cc568493f84020c54219938c926308a417a82749213094c3914905885e3ba403548f996e62b72473cb03175a2b3243bc017021d21a655f8e4f15f52196567884b95d2198c7f0907480134df4070806700123d9c42c834c90730efc80e483781c20f1431692ad028120d656e8fe11375208e7468adc8e3710cc46188928df3186456746af8d5e2c2c02346af876e0f24357803b155a0f0c5358a8306062b3c1e68a352f9a2a62357c3c3079a2ba45358a3512a22b3a348cfb115d1143e39a850e859b2a0c5568a35070a03d416686911c1a2a62348ca35038210a401d867d112e1a4434c83c319911a66189834d2392038415c806a8d2300ec214867d112e170451a8573262a17ca166c4491b3a0c4c7888c1d085200ec0ab815f0cfa17046a586f9112e195408a82af1faa1ea41668573069621642f6468d903252fa32bc1e7103238ec3bc85690efd158e2088d76896f2a3404a8a5e8923078c40d88192d0e1c843e68765014e00420c9c8ab115a06ca0c8c19303220d6a196cb2127bd0286349801b29162c4405086930036522c196849100361a4ca458d3b08d5124600d8d85159d0286349801b29160284196c73f096d0286349832d0142006ca458fe90036522c248838d070239ec69d8a2f2bce2992248c01b28f61fe441090c51c51028600d9533003602849ef432d865a1a4c00d948b092236845824491865a1a4c00d948b1b4212421f2d39b2c1d0cb6349801b0ac60f941964563a91612de4988af287cb522c39f8b10865b1a4c00d948b16220cb4776801b29160f943498d3b0923006c5ab446b9592361457e43e587ca29f221fcacf208a2bca196c32d087e006c464867d08d510fe5818a81155652ac4a1883887cb2bf441c8aa6865b1a4c00d948b065a2c1c69d8afe865b006c46485c10d2619f4b5e82f327222254a3c908b0f020fec9578603017e2e6c053865d17d60f941f38fd504a226fc372832d03da07ac112884a865b09a421f948b065a0f44b1a443f94f22bbc4b28a6087a3195c69d8b04865b43a458e832c86770e14518423b856a0aec26541618fa23d320aad347091208ea080c483116d039e009800f0022265205cca3d0742288202fc7d5116500be2d987328037006c02f8217005e040402380b901ce05840aa4329a3fe2a220b0c6e1268e08ec245854b1e2e5bcc7ee415581ce006c9c0805f0202011c05c87c91166230410b9347264a1b84017815523ea123429281a313121c7c3a9885510ae3e7c03c804f027e00540f081d9106a1de45d187811d564e7c3398fa082ab006c10b80470d1a23045ef40b98036017c07380b922ea04040aa88b7008e22cc9fb87ad035202140b086610cb2205c2e385c906765ab464a843e82c3006c02f80470202055445980e727ee02e43d6821722ea02149c0941b03860ca41e888170b8e1724b568c9502c10f4600d805f042e02e40808155116e06a432c80e722ea110494b8085243e006402388b327ee122c3d696e12836070c194830b089200bc64783d1040e11963a98d26887f19cc34c4265a9ae567a0aac1550f5a039c02f80b922ea006c10b843f04ca560221fc01b00be039c9fb81550f5a02e48ba82172836070c19482659b964fdc9c0920d13022bfa0e1d381087d05866e593f70d3258d4200886882ab017c05c9175010a039c00d8047020222ec24581ad02aa205c40d85c70b925ab4292804f0e4e1c7cb9a885510ae5bf45d184b682ab22ec24580850036011c50b8c0c8173055402f801b008e00bc0808c4911661eb405c41558036017c10b802f0386230424688ad01ce011c0808155102e16c440d85c70b9232d404082311bbe5a1c930885510ae013c1b9816108820a5494b81eb041a3efc05f86612b4e4e042eb826482c3196cb1281792831055600d805f042e00bc0e188c1091a22b40738047020245e412881610cc219540aa8ddf27c90586073805f27ee006c9c082172836058421fc87d1599058600d805f008e00bc073810122f209442b195a727ee085c0e188c1091a22b49c084651a46)))) (q (q (ReplayFast.packedGroup 6 0x125473f85971f82113c7e2939724265e9a611ca2d1a362ada60fc72b0e092fa618983f7035221643eb85c30b82448c74985f48faf17b42f785730fad26ae1418c7112720c4c214806900ca0abc34c896910b21704a3c91f310390a0e49c88bd1186229c1898429173a4ad44d58bf7050e0aac141834b06a2267c1d685e3103a00243718fe1274e436c60f97a115b926ae13281db0556269c0728958927310a444a89ab1272006c5cec67d007526ae2148893112a15d41898015134e3cc403590c1015a4a9a4d3c0650312256249cc429112622542ba8313256a0abc5fb806b04ca06240ed8958914f0c4c21483c522fe0d2c1a6821701b603444b482ab00d6229c44985751129229e1898429078a0d34068834b22fe085c06d896903b6267c155806b118622f445389391fc23bac4d38083052604542a186e70eee1eb444f88a510e2330a4d3c31302c6503424a8dac933f020403f807d001d25a61898429133d24e645e83c5085245fc10b8ae9159e198c189834d017e2b7486593ff15e5229e45e8429078a45fc10b88a710c924de2d48fb0914f0c4c21483c5069a036c1a5917f042e034449b82ab00d6076c22788bd1fc2351c83b82930dce0454b4a85430eee1eb449c8dad089222964538801114924e64b4870702c524de18984291e220fdc2408162801322f44618429155a00241e2917f042e2a7455086630d2e0da2004c8c3117a2ab4510893700122a8434b887112721984638897113460eb453789a7107e019c0328ee301c21ae47648206934f230c45e8aad107e21c434b90d7113d268e189842906960d347bf8d4701c2267e9618f1092e30c4c21483c323b655141a6869901b203843d090c102c6020c0d482931e21002621488c3117a2ab45108937062619f42e08c7100120f0c1a6869901b21e844cf4009918622f45568a21126e19f463885c106262e3c4b8885900123dfc08a899f934e53824b8c67d18e2170446188bd155a10a401a947901b203842b989a70d3204541d68b9c9273230c45e8aad14421a5c8448a9a926f085c54e8aa10d2e3a2454d492999de1394391460b9562288c557860b14e1246e45e83bf0e3610cc5e2891b117a4b5248dc91b099222dc0c2900c923711f423d896d099e0ad417c4919904e4cfa46dc69712011d7e55a878315711c267968ac4807f5b7c00788db10421d7c01f93de8db30ad417d41498f425c42073c5b5197900fe00788db0e7e5b7a01cc8410e11004e4388e10801f003c5f440118b8219f436c92da801f4c640078d5b0e6a0044993869b0f6e2d1440496d08023003c6ad931900363a340a4400f8022003c00985a9007e308c49c8741007224dc3a996ad0e4a35843d68c96807300440078013007e24e498c8c2300722464993801b1312052407386952e52353c00d814926320044007801323963cbc5f6891b18b6268a48cc0390022003c00993190d3625c4b948d4f107a1a6c44f88a71cfa21cc224899f173224a201cc0110026003c76289ab21fe00e448c9326807308f401c8eb11235246698c869b12313ac60098011001e00fc49c8c2313123ac201cc0130022003c01c91cb261a32c248cc0110026003c76289ab263220f44b88e5d1cfa227c6b0899f10e212fc6da89189d8b004400780130b524c642e68fb11232006c01d932712521a6c41e89712d513b0e23c83749d831a545be4ebd8d2a26ea3afc75f17d13ac679780e69d5307e4124475f8c1a4c62365c065050e4a3a14fc62527bd02960528457094a129c14f82e70b521b243af86ca9d4f2a047538a4f155628cc583845722b93a9e6b688c722a135b66b68ada9d4b2b3c3398b06829b33940a68ae69d432f1438d89659dc62592744c66321113a1e34b90889cdf0c441df923b17f208c46cd4e5b8d2e3602724c5a90e863ab2723d2870e4538ee40c91c70d721f5c1fb940d0ed64cf271cca8315ba2b3c3058a349047208c5744e138c4e384a718d05503161b9c2b884dd2c3201aa70fc7591c3d38b64fe801b142938a64358e289c571a6c34a8e299506006c53b4e0394f62a0ca0987b71c05384e2d491469c231a94b684e0d8b7646fa6f4c5710d1d378e032868e9bb31c7c3d692349baf1b847044dd5960e373634b8ae69b93357c5124dc1ae3e2a9a6b6cd6d146536fe4138f208bff20f42ff4d6d955635b45404dbd8dca250404b8081256536ce8088b069b432b6c3338ad09b3b205c2e394f1046233ba6cdcf7d01561e2a6ccc311075a3f54769923b182208c4ba580171f9536362c989fe9b132c1c8528d909b0b205c2e385c91d0608946774d6d960e42947138bd699b7010c0e08cda9ac72a045738d5197da2b6a4dfc5c128ce26fc03e949728a1269e189881d172a1b8c4d34d3394e62b3c8d18ac29a632b4c4168ac09a5b1a9482c4d25a19e006c4a34d1989f64d32680c3f707e206a48cb4cb588920fc467f4947996a251c5604cff9b3a55dca964cfba0322a0267ccc3729a20d7a676cfab15a1339655e84fb15e1332627d874926a5330e53b8457154132d64a38f00993b3f8444f4c9b944e357c54f4c8faaee30da642c83f1141067e86e913f07e5060e0c1819f039931be34b8a7698c7583c939883f14de29b43d88ca88a134abc28483f298bf503424a4b4b969654b44504c5794a6287453790e314d9307ea099387183e) (ReplayFast.packedGroup 6 0x37945d0836281031d4c256407f877602040bc85730aea321c22284330696080403e85c30bda01fc04c84ad9186300a03fc3bb0866441c03f4445810205e42b98575190e0eec25f841d1802006411282010dca08fc0f587a50ece498440e85c12406013413684c1095a3e540308444990f03642e285f29803020403e85c316ee1e925f4d323263511162228e82897f02041dd834d0696036410084bf00f901fe3a9863280fb01f403f47159fc22afc6d98e1d15b912fe04085c30edd1116134967082f30eec80e842f17e902060408179190e1e92040c179190e0eec8da84451dc602043d489050572037c60087a8888b0eec2b98ee30f52241415c80df1c4905e6188831307761ca43a984450ae612fc0bc8ee3120a17ac06f91cf178a3a0c6ac88212a664314aab417997d205e225fc5730a0a1e943d58e6902f21c4c06f804d2c0d11163a98445010315d425f407f810201fc01f45538f4a0eec38a871104da0bd48ad44bf90360262222c753062e0c44189831510360eec21784450f4a3b8c3d484bf120a0bdc06f804d2c0e1c5438989a11e563cb42a994e701313cb604294bd03961312795c81b1032006c45f85531ffe22ca222c42f0ea60c5c18a83bb02f2038406f811500d6013417b960704521c5401e89a10a9200fc22288c508fa4d1c80684c4888b133c0d184449d072c145728a7f152a2b643528d909ab33e8c9ef4c8782f20cfc18a80e1022a037c06c86e107763a0c7128c871ab138962b98d5980d630060268c00990f1b842d0881b00d215a48ad84ed0e3a013413941798dc205e471285a1190e4a7c6ac4e25903617142e1955d04023a0a6acc3bb252a1eaa643c17907764a54370811500b21e845fb8c6506a65be434c881b062e12fc64385f309b6389439187cb04a63f440e2818d035213120bcc3bb252a3cac0bc8d591026045402c87a117ee4fc41a9818d0d32098c26281a9092d356679583bb252a1b84a5387ab1ab215cc3e585f3007e2e2c40d85c32aba080403e4f2b87764a5437080870f9a08a479594a70f5615cc2f985c31f5d3cae94a86e10f422fdc632881b0e4e3d142f941798ea63cac1dd803f0f96356408a8059097631940bc96f91b5a0c5c25f8549200535661dd92950dc2529c3d5915b0ae655742f982010b8a170c6ac4f2b87764a540e281c7022a2414a5385731e5318cc2fa4f1982a21972265c42108e2132a781cae90cc616d42e68abf087e492a780cacb0cd62b9277fc87310f22b7477ec01b15a13bee36784d49def289c5218ab11582002c5694edd91822f6276ccadb15a236841a48a5c9d8b2b7c3a18a449d63293c7908a449d13138400c80690ae649fa736c4f70caa029c35991a70ae63f7271dd52126c61972708c6971e920b2c0b84d5b955a006c5504d4f86561dfa3a2c745053d326e95896ba8597227c16588a2992f1d4c0014beb950629d47758d6a9797292c1db8a7c9357122c01f499f9542291419c8ade92e327dc45a859b116d24e65fb85e325a5229e1df8bf283b715cc2f6400988520c4c49c81db002a005c00485c501b20d344ac885900d214142f8425d810e1252004c99f089224e400487a703b6005445e88c3114e0c4c2148beb2c3a02c406a80ab07ee097464b806b022a31c42b3856d103a1dc437e8fe10d624e5c9bf8947135625c48ab930d1796167212ec31308520fdc12e8065192f01a4157868b18e12fae3d381db002a0c4c214895900d20194345890280131e9c0ed8939117a230c45383130852002454f8add15aa2b4c4d580d917160d3437083c315ae48c452149ab95a23f844d549b5875a0d324d5d37f1582198c64d428388923052004c939117a1e9c7f081db1186229c18984290012267c224828315d228d42dd81c10c2226ac91c8ace9357184406c834d075a26d23d3c1db002e005449c88bd118600ec2e08b9d170a2facb1c87a72141267e0ed8015062610a460e80ad2a462562141cfe10626267c4d583ad069a0a0c73649ab982a28a4561918914ed267e00b8015062603646c9834d12b20eb403482b90556041c6808159092a021c2a7877b1cba113e5178ae325a229f2141c313182a28a45618ae1231229dc1d6836d262e0d2c1a68d472cb5076e49c88bd114e0c4c214828318e2076c10b8009089e0d2c1a680e52c3a019c77183f71b5a1dac3b3828f0eda351c4cf89ab090232b472f84e50d6252224d5c449042e25c45688a751347468c56e49719fc2251c9bf8f8f12e22b0c5398f1f005125c64b88c1514ed25c68c48c151451113e49c81db042e0a0c63888bd1186229c189842907860eb442b844f06a2567cb0e806700ca3b8c1fb940d1b5a38ec3b3828f046a1124390910312e228b456a8ac7231229ea4b8cfe10f831edc452444f862610a415c8d47040e3c441fb8d0112d200640ef81a900ce3b8c24a877f010e153a0edc9ab050631c422781db192e24e46388781117a229c6a787a90ae651e42f689711fc2205c2d885c31346215c64a8c7719de4e8c9c38cd30f81353e08a87a101c232ea64bc31308520b540f08efd12b22fa6070811483b724e4461894b114e0c4c214885910aa0d2c34c804d03b6351c3d0829305aa09d2227c93913560a0c63888bd11860c4c2148f1107ee11240d48be9069a1a6489187a10ad215cc2e0865528f21a4c7ea86b710aa)) (q (ReplayFast.packedGroup 6 0x1ceeb4581ca8e3b0a3cb4147158dca08bc80587208aa728d43d88a2e885f4dac01f43d1946a488451942f58572081a137ccaf2d5d08a651a8a290052289a113c81b1fa5070e37087c91a9e2622099c6e1010e1f2c903403d807a01fc1dd87530c62218a06ad5bb13e502ae34b8abe81172bcc34b8ade807b00bc03f8781289e4e0401e83fb085e415420e856901161d4c60188c109624c6c77580d51fc232e438a88a30156540206ac7530dc256746c2881c811700f420e83fb00fe00bc3c0808b16260352097d12512f5035606a8445160503563c0801b27025162045c41d07f64e040458ac3159a21ac43f408b81164e0406a80ab160503569c0861f157a02ae7d2887e811709a40558269011502ae4048fa515e22b346729352807b0eec05580d1007a01f418a873881170354473403d807a02ac272808b067e2dda090d5bb0d81035646784451595022e01e852317d2138c27280ab005e01fc1dd808b0f5a1f243e687110e3a3bac01f827304de04cc17b8be5294e029c7f08cb90241022e1dd803d01561b8404587210696138c29180190dc200bc1dd83130efe30b480183d10aa60bd460b408b807a138c00c822901160c4c801403d8156034403f89db0dc20eec06a87cb04b21c9c112803d0a9226841a540d58156034403f802f13b61b841dd80d50e3e1c9c39487530452089412f803d025e00fcb7e8d3f08fa180c11388e719722c3c39d40d597d202ac03f802f13b61e043d687650f921f3401f86e1077603541a5881b1342539206ac1c701a202fc9c086e10776080419f807d103a3b1c2d88e551dd6231426280d50e46095cb7e860316ae175c0e140d588921d4c06a48c584c624220a8c47107e102ae37083bb06a602ac0e3815104b211ae3e587cd007d054605581c7077600bca2789050ad24a54a5396f900fe054404387cb0a46165c8ad807d2b4e3d8c4ac8445132d0546b7c83bb007e11ac17a8323098e2314359934681570eec017944f120a15a41a99295294e1b840a882f504c6094c13087212d0e04e43d687c917d200fcabe80aa919f111439d42598e3e0964393473b95de3c04738446b8dc20f44310803e82a30eec26296f902a20d321e8cebb05ae0c06238803e82a31b8418983112b3a3aec3bf87ad0f9202ae77580aa81ab228406a4121913e03565828acf1c0a2afa055ccb9193a1c52017c3bb086602ac0a8802f0f4204543d181c901b6470c1a996f927e20c4c18b807d01aa22fc444818d0242131439d81a9092e05a42a6862082430bd41318261190e069c09c40d5899e132417a826304c24594643402f877602ac0a88081086601fc06a88bf02420d349f8881b005d048606a88bf077602ac0a88081086601fc06d80d1127e0484a45846b005e206c6c2834b2b4e3f840f6844515de0f4457e402fab4e522c40e830106261114017464f8e3e5c24894446b80fe10cc04080ab0776054406a88bf01b6034449f872900fa0484a4595a70c9e206c2e3834b1fc207b42358b0f07a22bba327c0ab0776054440e80ab00fe02041dd815101aa22fc06d80d1127e0c4c18095a70e520484a458b0f005d04be114825b0ca200fa090c3bb062208ac98b931b17d2207407590092b4e50e43948b0f160a2b640148ae481ab0eec0558151086601fc09780d5062208ac98b931b27e255bc0909009071b098c267412f803625945e240d5815610cc1dd8ee301aa0c4c6368575120a01ac17b84cf098e04bc0e394bd188a581a06ac3bb086603541a5415190321b8c37288cf18c9035615c81510f5102ae21983bb015603541c6452b8e425a1c3ee438d810201fc055843307760e341a9834d2df24fc440c831318da01f42ba94e7120a06142678ee305ea098c1298c870e46266c2868e8326da185c4e9438d815601fc9898c6c81ab0c5c632834b01aa0ae403581518aea31b2055c151262e4c6c9f880ab0a55054645f808100fe10cc1dd81510c9e3bb47ca834d06260e34741464f817e26520a8c151111222fc040843310f601fc1dd864f06a60d2cb0e881b0cb25a64050464f8572080412c864f19cf17242e3807c8c9f222443d8ce70caa53b42a6876d0eca193c0cb4ce79faa0284370881d2bf60c5c01f807d0a9a029a4caceed0c2e0e344ca4c018cc629da1c6d0151f5a339a1b1d035113d054644488bf010210cc03f83bb0c2e507c1b186e1022a16841c68353069a5be49f88313062e065c64381c5031a06a40a884c51d06094c391850d13a50e3603f808106c61b842d08115117e507c44483bb02f603540c08c0110360c541898311067e065c08596990d623f84741838d206a321c63d81b299cf47ec4264c878dc200fc6d7912a98030d8c08a80d502f61b8403f8081117e185c21983bb0696207410094f1032e139438f87230ece08ac1fb8e83088b09a4587436386c610cc03f83bb08890e3651a8a8315ba2b3c1c68608888b3b8c9c287a886c722fc2b985690f4211141b188191036339c25f436380d2111404387a10c8a0a4c2b4806700fe020444488bf07761e0463280e501564cb41b1444580fe1e842b4806900ce22fc4448781088912fe40c8315062e5442222cbe90102507c30b83bb009a49244988293007e0d8c40c881b062644a4053850d13a63a0a1b1c43318ca0d2cb0e80e503da0fdc058881d2a421b347f08e8304d2) (q (ReplayFast.packedGroup 6 0x3cf634b8ac29c032b04565810f1592380472e8ace9c032b2c087801b27023a84a294dfb81d600a266ec7191595336645e8c2f916e22d44aed70711cf166c359484f9fc222a2398c6971c311c665608aaf008e2b0c7468ac6821f043c9c042f986260c5c93f84dd00f90a461e292e0832f132426782d105f1043e398819728a600247b3926b15123cc414881970e62514c9358f671e6206140c488930f46043c1df8fbf099e098c693410f832e1cc4a298f6711262b1455787412b761e0454e8719032e1cc4a298f6724d63cc40c483c3069a349c4308311021e2b02148c18929ae0d4c18883bf07860f1466c94c8832f1cc43fb884f28a6239c561895d11ce2b0c45e8acf11862a74398884f28a600245448f67155e2b143a095bb0fee1e048b487ad0e321e8c00486e10ea616848ed871f052253c43bf8e0109c6065a4aec0091512230c54e88bd159e5924b328b6f0dc25c34b2e8c2f1c0201f2473c8e711862a7445e8acf0fee514c00489011511213e45e8acf0fee1fe40238ac715861edc473889e8e63514c9c087a11bf6011c56187f900121c6c398895d1482213c56786971fe1213e3fc88bd1122349c449884f1a6125763988a7327021e8438d8a9d00122a246fd8bb3158d1cc69c087a10e620024188881d0e362a745448dfb008e3cf43d08069117a2e6c6fb927e8e634e043d0871b153a00245448dfb00d21b9c374807d1e7a337445e8567216e4b9c3e7873112ba00fa79ecacf08a24a72796c01909d249fa6fdd3810f421fdca2980090e362a2454e8dfb0a8a2e6c56188bd11ce5ee26fdc7a10e362a740048a890dc21fdc3fc87770f5a1f246fd8ace8fff1ffc3fc83d89c831fdc7204f2bac4650340f38f1b864201f2781c597035e00fa780c3b5266d3a0e00c86e519dd1bee37d8b069cab483c556425d810a097271cc31307ed38965ab887c9c37205c702c7790b2a1df2701c7790efe15a42a74dc98b221dfa2fec5f70bfa1a547d54da58ae217c26ccc47f2339357e06e818b0bdd09261768743049134ce31683cb10c533968898aac9347268c5b68be58ea618c45f24b6d875a434400495b11b325dea4edca6b001228d430e85cd13460eb418889db21a220745ca95b10dc61b846cc8d9b2c3a487c6088b1f810a021c24949db955a070430e8fe10d89268e6928add1c720b347f04835957e2bec4d18acf008e20d24d3c66315d1268e56e8abf15f61cd42d4862d13462bec28c860d16d9268e56e94791755266e5f68ae8932b2cd496f48e7917a1a5c567410f8ea64de41e1860310aa49b4935861b109e476c7988189134e06143438353062e18c44a38267027203ac0878fc7035a22dc7f085fa909f19843a980091ece1a1442782112d8d213e4a3875326f2239c5578a87156e29c4416884e91cf1d4c4738ac7126e2b82473d18313a51f6642187d88f83246455a4369957a2ad40cd8ab68437239c57440e7842e1a2410d88bd0f8200243308fe1128e0da49bf94e3132a039c6e48a9c81cf3f844ef96e5107a35ac60a844901ce0d5422b85a681cf32f407383b71ede1edc5164995a6fe286c6af8a5686d30da410b8689043622f47f087c10cc2268c4cd899515a1266e70e899b1535268e53a8e1d14e1266e5598a7123462afa2d1c3f707e206a424a436986d2085c344821b117a1f04330831920ee268c4e993971fc2168c9cb875d1fc22b4456e8875199d168e4cd85a315c1266e4dd8ab312922afa1b4c2170d12086c45e87c10cc20da418c907713a6266c4d1c3cd163d266e7f093971336418c93b89bb157e1edc6b5499b95c22b542d1cdef156d0da610b8689043622f43e085a3042e1a2410d88bd11120da453b8a7d1c062fac3a986e10f5a1ddc38f856724c90da610b866104361a2445e8fe106d22b4470e8ab286d3085c33087c104361a2445e8fe1132a0da48d18da4932b268c54f490994362fb452f45a7953e29bc88c8a208b4734cc54e40e794ee294c0738a1c843733944ed821704362b8456a8937156d086ead38217128e24244ed899b0f821a2400486611b0227c44d8896b15662a6c538977f14b22ac41db885f156a1ca488d8fb10b4614e42d386cf0b72174c27a97591082086a484c9db13361f0410b86890012198467289092b4e251c418899514c520c61aa9379079a0c0c41889f1136225ac55b8ab315362ac48d1837b157e446c42f8ab50e5246347d886c50b4e168c1758d590fb2126c06687951b2d20c64188d1915a626ec575490993b6266c3e082170d1200243308e05121232f42da8aa11c262aca702cd8114453566a89936096f32de48b34ce58ea62d3442e83cd0c61305e18f8c039bee2e525f4cee31125277e52f8cbd1451276e10b866113a72abc5618def1581266e10b9049042e1a240048661209a20c44a395a70422174c27d8ab30d2a2ac24cbcab3127f384c51449099436295c7098a5891cf254451a47c1842e1a242118f7711861e042ba92e91812112423684732826239c4848ae90f6e1f045598f9d0115242605d82170d12230c6048f770aea108c974844908e611b4a0988e72b4e3f842da94130012085c78d8909127e265652c89bb14b924fe2da8303106220544388f0292131b3cb6c48e795c2386c57d45d18842230c2e840d781ae01f2467c30313bd23169048b8500f9035656780d51585) (ReplayFast.packedGroup 6 0x21a66ae8f2f1a7620fc53c48358f4e19f42e0801b14d621a42f6803526a21f8c57988351e5e294241ac3cd161620d2434c01b0fb619f42e0862d10aa2b7455f8e4f15f627ec5c242ff85fe006ca178217173a18b4612819510de21a456e4195960228bc56b8af515724e1c34d8194973b0bfc00d939b285e2e7400482170b8217b401a84ef26a21f8c6a583cd161620d44378aed15ae2bd474a8ab89a97309c40487f91a962bb452581f90e861bda6a5c7f910de294457987830e864952689caa710de2ab2613ca6510de29aa612c2ff003650bc10b85c127362e7400496b105fe006ca1782170b824e6c4fd87db173a21545c2c32100fa1b8c40e864f09b6519cb4b80a704dd193e03e86e30b82006c845864f09c638ea190c5c10036057c1908b85223e3f5435b925909b11f6e00d8b9d042e344c44a862d255e309c6a542ff9fa2309417f88bd21961f6c02f86931cae2b8c55090cf0ea6435c42e8a290c06070436485a91565395e7e882ff10ea30948658aa71cae22f43ed805f0d26436a72bcfd1184a0bfc45e87db1cae432c43a8aa7116a1eb485d90d7879a2d3272bcfd1184a0bfc45e90cb00122034224848321ae21d45328a7d154e2b5c576837b2e422ae483687411f622b2484f8a4b05da128c1fd8e571125435e7e88c2505fe22f43ed805f09061a4c5718ad114ee433c5a68753079a217467686031c7d017e45b8c4900be121c01f50cf948a00247faca5f1e5e2b7a17fcff505fe2bfa418cebd15ad1f6e3ed8c2515ea3f4445e80b314fa432c553800914ca2bb48668a4b0fb6309457a8fd1117a02cc53e90cf1592432c571883115ad433e7e8800914ca30948658aa706f6260c50488bd15da4334525909f145e2b5c2878ab8a19b0bb410c873706f63aa23edcfd110ea309445e80b314ee1f6c57050cb917a2d7c7bb84730aea1742418c87514fa3f440048a65184a22f440586630c0a1a54418844ea17b0fdca0682928fb72b445598735299d02ce18c8483020222d42cd97070fb64a8c16c8b5b07f210b40598162984b3094580887515d142ee55c8f411495425e84b8aaea13b200c41f8a71213a2a0285ad49b160d42be22b84a2a12f3d04520420d841a33d4bc45087aa322aaa591c81b102e2c8a841d657146909168418a21048a286a841d083072a0e4451e508394ae0e6c51b4d49a1aa352217fc87515cd0b8617081eb05620bfa3e8c7cf0fa200fa83fcaab1466384c55e5075844a49824b2c29712ca40e26cfcd9f14c1269e4d38ace9cb7198c72d502f958e40bc83a507baada445c52b5075945a2b848028a62a0e3436454c5069ae52289a82dcaad107a2a7a828c52509c600648018fcc91ff1b8416b88ff19661882826c6e100c21f2471a81b10d6625c46dd85971a45412e28a852c8e670c1439950458c4e287a820caeb10822b4a7e5c37106de3f2c00a8236a07b00fc082847720b940e64498ed51e9940be57085b5158d40ae55985b5155d407e53a85bb14ed406e56e85bb15d1404e2da8eb989f6186475c400b94a628e45398a1d001629c2805cad314f228ac6e38adea0030204a6f4ee195be291452f8a291dc22b0a7f5ca5b153a3fac5204ff78d2e364277bcef714b93fc604080069fd70ce45444fe99542114454640bd817a01f24a0d07b1281315e62b8a829fcf20bc40a421b84362b3a7f1c8b5036222ca7eeca99060a29aa7edca3d146e28ec8718a189fa75aac5674fd1a40a2a4c43c8ae29f8f020440a4faf94fa2a9c8d18ae287c30f843184fa395aa1a945704b358ea62cd248bc8c1122d3bb6189842904fa0fdc056817b12d1367e52c8da914b5308645b847d007d183e18883711842068439d439986f240ec81e8a37073228647d1801b14a2048c4128eed000e28ec18c8a430d36183c4238ef9149257146c592e506de00fc0818231252257bc6cf86612e921d6c6574fa3948a048c51b882514861a547d783191476001c7d18a4f0cce367e6cf8a3e9f47048c4128eed117e378445a859b0d66071c7d14faf948a290c0918a37104a3bb47d74fc391ce22d27d7c60f02463fdc5d24fa3899a132409188251dda0acc8aa92ed1f4622d45284fa3824620947768003095228ea776c47908da29440018a3a9c8f1eb47ae4d7fa47642ec5e14d31951e2a1c7248a3a987f391c38f42f9862a0be25f4c3c12c59260639b915281030204776460793022252087c43b17d10206087882d156a043c6988607105a0204579801b04222e846bf4081a702043c41694530012020486487f9185234c2040c10f1a6220b4a29938111863e8c56f801315d6020461f810f105a4e04a2984331a6218c49498e5d1e622bb27d1d2671cba2bb27d0c2ed08a214ba7c4ca5d209a1a6c00d8a6a9eff1fe4b6841e383c6300a7bccb571baa36027b7cc2315493dae34b960e8e9b1d3454d4f698c6231da7b1d09716b206c43594f5997da28ca7a6c89120b6224a7a2c315062e01f279fc0db07560d32586c01b0d15043e586810f28a53806b0e834c821f043c79f8acf15961ff47008aaf00362b0c9af8a25158218c434a8c771e8938060878f3f159e006c5618acb165a2b0445e8aaf19bb2d5c6f7410f9c022a7466e8acb021e1ca43a98aaf0e12341c5204f4596fa29ca7a0c74f22253cfe7008a9d1596043c56487b10fee45a469d8a89042e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cbcbc04437a0ca20f49c48ab0868f0c8400d8346867b142c53e42478222006c0ca803b06f20f2c1e683b9078a33fc123833d155a2a64528890b14d50cf641f8a6d2b863e12123c081000e123ca37404b80960654023801b00760cf42f589eb048e10dc0279025103a1d4c115807d166a5a1c27186de8bd70654025833d0772011c00d803b102e206c2e385c900fa08c41b9836f020a16346ef8b1f2bf6230c64596248b1b1494ab18fe4848f0cf40258195008e006c01d89eb086e20741888246886f0ee400d88190dc609ec081837106e63e3438782db236a124a123c33d032a011c02583b9003600ec8128437236a091c32a8caf0dbd091e1238096886f0cf40ca804713d6409403e881d00960ee400d803b19aa2d0c2c68855112a0a5c5b88437173656722c6d3d313fe19648c59418852b0a545444551955a29446838abe867b06540258047067a435c17f801b00760c8446183468a7b2a3c9c48a868a1729e49c48a70867b006c77581950076020419e8c89118632543c08c6d045d0cf600d819500760bfc1a3833c891f45cc54943479dd633fc122433d803606540408b0114a22afc3a78af3087e2662122d1732a35012e0ca804700962f94122801b032a0c8419e922526fe32541a38aa3218a142a1a3d219068e4e24525434789f6392219eca9b156a2ae49188a3e86432b3c9fe8b008097091402585c9032a011c00d803b0642195419e8346887b3fac705937f243213ec7248fda867b18c419e8435876e2c2a1a3c693032a006c01d8cff20e20bfc6314321848a006c0ca803b0096005c02382472e4615442c8833d0ea61c941158320867b536cb35883d1ded0c860ca801b00760bfc67f85b72a7a1a6c63142478ad2091a14acacf14e65c947294245809617240ca8047003600ec0408c8911863024771889518da2dc45cd865d2b3a477440e80e500173aac7e9800b000e2a4c5b28a88801720fc00540e587661da45ec400b801629e2025c195008e006c01d8081009632244618c090f0231b407287291dee59ac41e822f9fe21922072c195008e09ec117801b0076012c6448ee32b3a20742e3807d1186225421a8c0918da33d40408bd90e2a3bac14a81eb041e001c588404b832a011c13d822f003600ec02580e51dc6225c0be865b0cba442c2e38fd500fa39fc7698ecb1dd641d4a6d40e58036065401d804b008e09ec117959d103a0394aa982450b8e536c03e8eeb1d964f9c249427b8dc61b9403e40e5832a011c3a9801b0076567440e824529e2191411287dd24c1012e1178195008e006c01d82e101ca5674025826f04f50b860338ee32c91012e1178195008e006c01d959d009609ee03e85c70edd012e117801b032a00ecace80e5008e012c44a834d06a2215c0ec8e8280970654072822f2aa606540238019003600ecace8b9525a601ac28386e5009607449bf8b6d048a3bac67f8d03134609cc2bb888b2bfa359c1bc834103d6083c67c4273813616340428d38848b006c0418fd51a7108be0ca8047003600ec13988971912091404b80670a823b54072807d097e08bc137c3c3165508be00d8195008e091404b853d0a8201f43728273112e00ec6448ed5097e4dfc5ca86530c9a019c17f8b6d1dd6123c7a9803f276208bc13d82e0848b09cc44b83fb003632240ca804700761d4c13783212f0a536c1229799100e3fac3c18d7a864309cc4488857032a011c3a988970036322401d82ff064109be139889110ae065402387530e52225c00d8c8900760bfc1378321ac9210ec2a0853d01ca01f425f895b069e2e540ec90d12b4e14943938eeb04f71eb45a589a284e70654023801b0f0215a404b87290ea61ea477182bb112a215c9c288c304df065400d803b01025e14b358feb2f96382a04bc097124e36f450b40978b2a1f74b918083012e36ba0cac67d0b8209bc13d908b2a4209cc44b856928f218b40ca87e3064226fa0cac27b28f218b4026826f1d3a215433e8273112e170484595210ad21ea415c8859056a09dc461801b2c7247147e08d0d0c9e3bac67f8d2f22e60652139c27b28f218b4026867d0b8209bc84595211d3a216442a88c30036222c14483472c72592419e8541103a01f40f28b9504e635fc84243478cfa1704a9087e3137e3b54190d11f2db90a260c382b7068e10f213dc26f0cfa4d442e084f7014e1954144867d0b8209bc2f5803509ee195474e80a70d66165c2cd88c300362c7c2bc869326a218b44a7885910aa050c19082ff195e3f1440c91ed1b7a0dc444b809d07f609ec5808ad718f229f213dc01b0c0618dc17f8c631c5a2a6456e8f8f04f62a0a190c26f1d3a230c00d832084df19f400d89e704de0c865538aad1cba2a7a137c32100362c0417f8ad70d3642e433e85c10f4e18b42f6935102ba00d40698321003627ec6b0807d292e397c26d8fd504de39fc7cf47a78642006c58087a7106a5c7c3018ad720da1a6c36448358cfa1704b5843218f4e19f4434862d106a422c4df867d002a0c824dfc0e321625c6241ac7db10d2215441a867d0b82006c17f935102be057427b86550d263f543598e7f0b2e42e44fd8fc500f921a641a867d0b820bfc2f6886909ee195434990b890d319f42e085ed26a205743d3815f106a1ec400d82ff13f6525c4df86930dc6136c72f826f0ea621a451b932b14c1) (ReplayFast.packedGroup 6 0x334cbaa40b5816a042a5a1cab314464b1c5384b35a6f2559cab285fb196e03d45114b2b877e23040cb4a179f72288451e838914dd282e31894ea93b72ecc54f49bf97163f3403e49a39f4a21f24cdc6a514ea115c54f49999506266c51a496d810238924b4ccff28e1252e5488ae111b62a92493c69714511936267864d0991242e0c4813890d319cc6c048359d161882403cdf3150d1fa6812852100f91f762a587cb1a9e5a1a3d3c54b02651e2e8228a868edf429457c976515b62af4b9c8ef48c8319047e78a96863f0c7c78d476983122fdc33e80d9055625a23b1c8930e2b15d426484c7030a0ad403541c38dc230b40e146df886600bc44946b7978a15d4449465390320dcc0f291d28c9f036c9f8464d85a24bea324c0df178a0ef4821929517ed191606e867f0bdd18be0278cb08c3b037ca5a45eb8c5a218a2e4c4f70b91172e3338e768b9339a474987768b1b0bfc66744c1897e10ac0248bf7112112fe44a86871e6112e606e85f4892f10ec7df413f86e204fc09e96fd01ba073221ec62d001619f401a80dd2d3d10de0fc882f14150f7637087c900c238d48268fe3090a10bc3598593175d0dae3168860868f22f442e431788621312178c1b1174d0b3e0818756852b20dc31680df1a1509ee55c8b4515ad09c61b58ada84cb2bcc4138b0684b323e4129d5dd2f49040e04b801b0016038eaef88f8812f00ac005801b05fe1d4c01d8103009a038c69383c324924fdc3d288c71262082c1298277012e0fec20e825904ca2bfc540909b152d09967758b4f21a629e4547846124410966580942315e5025e04b83171c89025e12282052562170400d807d012e099473584db0caa39fc12c4265a562170407085e900d62d0c04d962684a7170400d82f709824ac4122852b04a60d2c6c98353097e025c71d42459032391413d420b993e12e498d40e3805600ec026875301c60f24098822b0ea600ac081803b009a038c1e48131041e002c00d820b04ee07b41228b0115e62c1c7838d44848b006c775800b05fe0a54138824504ca1d048f342659dd64314869889e848b09143d88d452cd909167758a2f15ae29f413287c2841700ac081801b1dd61d4c01d804d01c60f240988225041e002c9fb8c0912620b8c17b84c10526082c122829595fe429469d42458036002c9fb820b04e20914132c26506fe28bc9c9878c84e343a473e8a5c848b4ac400d8eeb04ca09145178e630f19099653e939314e9091618183590bb6118407a94d115ae47dc69d807d0d264d2a105cabf1e0e3412098ce831359038e015803b009a1d4c00582ff04ca3a0c0ca801b1ada3a0c02693f7048a09c44d792a9041601940718819052a168c65a81312b362d1c54f90bf1cf9038e9fb801b1ada51546778723002e136c07192471cd50a5600d80871dd620643718cb50a4a566c70b8724848b091417d808705a60f7416742459296006c77582f1056614ac40c85a3196a0914acd41958ea60edc0ca4265820600ac01d820f0456002c00d82ff052a35b41a38a5704ca29aa1a3c01b00160bfc19e82951dd60d1c51087c3153d0d1e00d83030bb62edc5d1433da0f62874529839114dd0a565408cfb14a62d1c53742658b962972123ce2b14e9040e3a9885d16160f2400580af8036231a025c5c10096197ca3387e8807718b41e68b0a805700ec01583cd008e002c00d88c7169900ee005802b008e006c01d82ff04ca02bc40c827b02064cb2057c0470ea60bfc00d800b0076099411582472d0e1adc0574265a86e4aec9fb8264815f1d4c11580af0e4618bc67742658ec60a52123c083010a1f74a1b92bb2b4e4fdc6279129067a1434921824721365602123c08110f908be3a983b713d601340cad091193e0ac4105413194ae43a45358a5525822972057c753063a3bc2025c5c9002e0214057402b8016006c023804b00760bfca1b8631257610d401593f70ec65582072ceeb1141025e00d8541012d012e5f2804680574fdc040802b160e3a9443e402b9dd64fdc73d808110fe4292005c19500962dbc072802b0872002c10283c327660d4c18b9312801706540258b6f005610e4132800b01ca011c00d803b05fe08bc09883ad062227ac3c5881d0e1e4a12117c0e5032a00ac7b4804b032a011c015801b0076198400580e5064a33fc775922513b60bfc122413180360d1a015c0e5009619840ca81310056006c3578acf146a29ac21f860329b100ae098823d0016039400d819500765e14123822f152627a45448a1f12c626a452a87b10c3a4cbc015422f848e002c072801b032a00ecbc2822f086e5efc6d48e0a886f28bc86a8a64848f002c85f8dca845f52cc22887b11b9504c600580e50036065401d9785087a0c82005c0e500961a045b78195008e006c01d80811912230c5b882b5181204a41d983bf001504a626784c7034625b2072c04b0d022dbc0ca8047003600ec12384371912230c8da8bf316e2528c3c082af05720ad486b8729099e131c0988129038e4a54072822f1036462c2c68497297a5f0c7ea921e8b1b206c23a90250636094403e422f803620742e385c900fa16340f5823129790396040881901ca3bac117450b95622b4c9c48ad684cb206c2e385c904ca080c03e4437832a006c01d82ff0642546c19084370f62372c247c48f151e434c480448f8f62)) (q (ReplayFast.packedGroup 6 0x1582498c3ad150e16a45458603062204cc2f3834d28ca0adc958920115191e9e54883ad18ee31043d385e30be2204618889eb103a1b8c03e45e38622058c2f18d6b069a519476b888d04064a5a3d3cc77075a0c442f681631ad615861b78bc30a7b06b408444b38d6a01f20bbc5c12b3a137473585ed02e718b467b413382662a243308a9112622a640b9853d0cee199454b8a8d0b82002c37081770f4612cc53685210c561e9c904854d102112ce4988a9902e614f43328a8d02662a2433b8a971d3a05dc445843d143e0c746bf8a8482ef04cc5448a9112622a640b9853d0cee2a5c3328a8d0b82002c370881d063a2a142b085550cc21d6444b964901b20fec52a8a6d02ee28ec7578a8e82ef2a64548803b1b2505ce0998a890cc22a440b586790cd205cc0bb8a97151a170418e800b150a1b8408a881d0eb203647a28a6d19fe12cc52a493182662a243308a9100362a343338a9715161a5454389310c5a287ca778a85178a458c4098a55162328ec5498f2f151d258e3a78d6892632a440998a8900362a343338a97117a2a1c3308a8b0d2a24c4542904d2e5249ec14b4931952222f442e875314762a3ca758dbc8a7b258c5428931152e230c330892f0a7a2a4a498c133151219843338a8d0b8224c431692d69263287c0998a890cce2a344988a3b0cc22a1c3c58043162229b41c48a8b29a239745498ccd1d2239aa666c13315122a443338a8d0b821b8443d86611cd92c460998a890cce2a342e0866115222a2c72e8a930dc21fa429092090a9a36ec40849a98fd248242a68caf102124c64b18a8502662a2454883c90ea6302401d91b5009a2a5c3338a8d1262082c115813092632a443a983c90076013449891b5152e2a2c4d4807f1cfa1eb43d88a930dc23c5c828871e93532a2c73e8a910f5a1ec454986e10e42083c5884963950e04cc54485a9199a258c70b808892c7258c4f489a907aa2a3a70bc60d151533363de8ccd1c864ca2666c69f0b522a4401d8a1f0f163332099c6630ce604ca044c6a101110f563a085a905d60f543fa87bf11de1be2705d233112d36668d18a8c975b006c5f68a8c95232a446cc8a8700362eb45464df39c262a1a5a9c4bf16a649aa6deca5510265e726d7cfd51da63f2a6ccca9915162a445478e95150d364e50f8d7f951635ce7138c789a631edc1b14cd1951624dc5444bad9d1a2a2a403c62d0cfa4514a3c47dd9652011a3e3c6970f2720ec5ce4635952e171c5a4461f8f263f422e3ca970c82006c7d24491a06a496c4398899285e12443fc8806892319f442386030c52574401a8a1f0a8a037408a958e82672a3454b8a87151e1d044b189e9026629542e38a950c3e35d40fd86710c6a2a3c52a8a870e82187c6ba81fb0cc2258c4f490990921187e3308a8f12c627a43ca867521321be4248c8e10921171e2e6861f150d04ce3308a8d0f8e2a5c2e681330f021d64283827282671f1c54b8a8d0cc22a1c547874109f61734040908d1aea2a440f687dd0032171c3ac854d24121e8c0998811814e1aca3eecf450b9a141c9368a87151e13ec30c8273022a222c1a880db175a287c54a93b31a6112462e680470f8e1b845438a8f0e8213ec04089631352295440887810f4635cc3788a3b22b21d4c1918d850fba49d440e80a70922153404e481194aa0c7454387c7151e1d0427d85cd0102258c4d488970eb20fec6689405102243cc8ac4cd187f629542e680470dc22a1454386190b52006c547874109f647f40fc87531b0a1fa467f8f6d2cbd09ceb24964100ce151413941f78e821e540fb8d748c3f187c22249158e8e4f7a3f0d1e510f91e4e00d942e8443245411045598f2a1e4c3f08cd10ab22da24a6c74305da33442ac894d11de1be46b44d7b8dc61b949fa4d6f917a22d26b5c70f0462359e0b1881c83eb18340fa457b905e15ea6acc8431ab135864178e9a8167006c059450f870a143a184c89906113576415832e9a9f18443644d4b86f642ba643c019190d17fe34d85fe9a8b006c70f4d39a7d25552697c01b2d85326e2e08c9a888b211c2224563871e158a60fc6cf183d323e1aa8c8e8a0306ac2804d2d9e8a5d2a67dc0811f91070e3e481c2859f0b3c3aa4cf9903638ea4a4c83d12911abe00d86ae99eb21b47324cd5907a34b25f8c5c117e132d64398c788d5b21143564b2782b22c9a645cce7292d19162e0864484df0c541374c8986223cfa2e8c5d113cd1d16410874498c720f46b547d98e561f62128c5c704a130ee2e090d0985b0c646cc46478f9235ba2e2c64719cd0c76933800a82c7170c18e40d98636058a03ec0d900f9054e0a9807c82b3056403e40cf819e01f2069c0d300f90346068807c82bf057c03e40b1816201f218ec5c500f902b6056807c82c70c7403e40b7816e01f204ec09d00f9005e00b816282d3005c0b4410b802e042a00ac01502c5042600a8108862f0eec18b4161810e020c3598160984b2b9c34a8ada924f249c51a4b658d2a16a46f786c90cce2d925c5cb8b15d12f468e88bd097cb199c6f74bd1951a1e2c50f85bb1d812ede52f8a5314b2297450d86271d81118e39a8462973b227cac69482924f288c4938d80972b30ec5704b8b95c201745684b85a42e2c1a5b7cddd15412db6460978d116622dc3e7847d001d2d9655581c114652d3e4608bd0968b) (q (ReplayFast.packedGroup 6 0x1d4c6918a8712ca1c245588ad71486430c5698ac10f0633224b2cae315662b7c6d48ac28e13569c47e875301021c2451f8ab515362abc19c866314b22e347be470991fa1d4c39485a91f621c245208d69153923f6013800b1d2216a447e88318f5e5f4c4188ae291fb2b8456a8fb1158d1e963d68027117a35bc5ac84790d26002c3d28753076e21843018e9111fa3dba0cec0f3033923f63d78ae322762b5a3d2c0270f5a35bc241847908921e9447e81331546352453048fd96b222f47f196d5007e165c62086310eae204469181628ff72bac3d78aec8f4b009c3d68b59117a3f8cb6a803f0b2e35bc241813308f21a4c3ab8d230f4a058c40882970cc25cdc97787fb147a384c50c47fb8ff60ce47098a1a8ff73cbc52b47a5917a002c3188c4112c9046e08d8b011d5e43143688783157e1d4c528804f004e002c5748cc9159e1fec51a8add0d2a1e923fdc62d17a60a5491347a594a20444b948aad11860ecc913860f8622183c71d84770e75046e5808eaf218a1b443c18abf0ea62944013800b0e5233245678fe115ba406c3068d6121d218bc7c740278ff6006c08d87b10ff6006c58087bd0f7e39fc8628aff104e1d4c55c8a09130627243d2802727ee41b447e86612bc6170456b85ed0d36183442d88550c5a154c86d90bf1e720fec36481b7036a0a6c0cb48fd904e3a2a3fdd3f70ff62bfc576882705fe3fcc43e47fb9d1e39fc9fb87530f5a1fec5738af111fa293c55e93fb19922b34687c05b1466293c5788f2f14d22b6c760891197da2a023fdce7f0ea639649fb89110ff61b447908ade92233b547478dd31cfe4fdc17f891119c3338448c8a2b00b633ea670cadf1452343c02d8ac292231eb448b81330ea6044476989fd12ee26f456f88271e5e297c5688ec114ee33b41c488451f7624446704ec1877e23047604ed39e6a209c3338ad304223872760c47918b6158445c81af24be34b26e9c7b11ba64312747cec11d1e2bfa760ce7f27ee1d4c7608eb1a8aa3ac476994210cce3fd2778caa10cce2aaa769d4551b9e5082760ce7f0ea6389e7138a4f1cb3291448c8a469c4f4fdc17f8e27157a39645554e279c4e199c5508e591565389e7608e2715453b067608ed31c263b563e08ab29da728ac48c8a289d83013c67d8295878a0a52757d57f15f53a6e6628c7c9cff39941678e9b1cfe2baa74dc7af1d1d3a4655b87af15713a3e576891915c53a2e17f887c9cff24645704e6595f21ebc57f411b96024314583811b1ba740446e9411b82361ca400d8b01218a040c528800b04ca2c1c9fb82ff28221b44379942d03da3434874411b9cca006c55f810314a2002c3d28027150639fc2e08e6b0bda02fc3018ba30c5a28d40218389023539fe00d8e73801650da732c01b218a198400d8b010016374c5834811902256c2731c5c10bc6148400d84f70a0a53ec0348fd71faa574a71ec3191d8e38f272bd76515f138f62e08e5f0a4223140af8c2d0cba447c01f8f8d1c7939262c9877e9c8b292c8368ab9212a28ba721c7850bc12e1e5c3940d0cb219742c9803e970f05745c34e3b886619341a54e2b8fc6067a160ce1315710a763f587f5053a0b044694d5b8d2a1a6c6ad422f964608ba6dacdb5042d184e39a86131efe4f7a713c919154126d618889b49c4b1c9c1bb87d31355387e52e8a571436296470f801b14be1a54a774e1f9436294c52b8d7314d5385e9c388a49be705ec0d34dbd830e0fd26d5c3390265366640a95f3060629f2601cf2f15c5089e40e8f7d044e02c498491cc862b0c546014d939446353452c4d7f9d1e286c1c48a529a6b51540998899280e3344a588a3b14b9334644c90652ed5313e3a98c4e999b226452b905b000531de37083191cbe12bc0b18d83051e377ca2f803f26ba3b2a5a3cb4714a5116e22d8f46975b0eac8834b1182be02f22cfc59f13e52a4e0ae8b508b23165c2c88654952320f47a14a879032447252ac3cb237528ee41e9460943f0844b6c498d80362c1a498c47508ee00fa41bc3112c791fa64268b02834f1fa40d380148fd3560c0d380168f172b2491b8ae2839b40241b741338f162a6454381cd151204cc69a8a8a8f17006c5468a87039a334231ac06108f241322f1c6e10fd107360e68a850bc61e2a0e6c1cd14aa2a4431a88c30296302458847e18b52160a31aca8f039a295454b87911056171c099887c8bc7073452a81330c5a178c1dc903f151e20bc31a805b17e6531231aca55151e2a1c5458133150a18d445e8e731531178e0e681330bc623dc4618a970b8e51543f045e3839a29540998a850bc62a5c2e38da68bc72a4401d8a3b039a29542f18a99117a2a3c79783dd1525178e5428a6d152200ec51d82ed039a29546a583fb087a36620e6ca91039a178c3d3c03b0c5d1e2e50f81331be5178e54385a90f16287c0e68a6d02662a2c5d685831531073654885e3039a17a48e08e43147604f450f84ef150e1e2c4c641cd95220eb409e804d143e178c188834d28ca0adc0e686030f4e1d4c232931b193e082c8cc47a7950e16a42778a3b1c863ab20e6c3ad28ca0c441a682b723821584103413d875a0c4401d862d207e037c884804f027a20dc6d58105098607322f1c3ad15221e9c316903f01be31dc2fa85e30be11e9e54887a7126215840b188110be515861d683110462) (ReplayFast.packedGroup 6 0x20c45ed87fa90630c9408d87fb20421e9646182390f5a2cac5ac91711ade1a4c97187a48ff70c9408d82ff0ff650943338f7a8ff71fec4c68ae68ff70e543d68f830266245cbbb478b863e36d2384c78519e90b0686a813284731c2416087af02363abc3d682391cca35bc2248027117a217c56b878b095a2f6c1e48cb08f17046c75782c10f5e1c246e08a2f0f5a08e47328b590d2641b46a747098582046c7578239004e399445e885d003618b44188e908583046c75787ad047239945ac8693004e22f442e801b15c20b043168965206e3a42160c11b1d5e08e40138e65117a1eb46b7844910be28b41608c330e120f0c5e74709945a046c757801b15c208e473288bd0e1202cc53d8bed15a91c2608d8eaf0f5a009c11c8e65117a217c1608d6f08924cea160c3791ade1124256891717b60f2453d8eab20ae292211cc11b1d5e006c01387ad10f61c2416087fb122e158c11c813285830b043d7802702363abc4c1878b003627223c5c5eb00b60f341dc97508583046c757801b0e121eb417f891718661e2c08d8eaf0f5e006c01382c1145e0f142f589c990622ae2160c7ad02363abc48b8c3300361ebc38482c093071ebc517811b1d5e006c3848983058230ca4c1c11b1d5e006c38480270f5a245c2b18e9b02651fee619811b1d5e006c3848ae10ff628b40e08ad50c222fba3fdcc3302363abc00d870905fe369c57a878502363abc00d802705fe31f41e285eb19f51f860408f348f17369c63e47099fe6199c3d78ae08bf7369c3558ff28ac70efc8dd44d380fa3df208dc899004e046c26985632e4a17ac316885d0796231a2b1c7b1004e2b5c2fd88630f62046c57f870915ae134c2fd878b14960f2c1dc90bf2c06158a3c5c899004e306c87447098b9a1ec408d8aff27ee040c3c545fb8b9a1ec408d860323225b6c3f045538dc61b9403e44d39132134c87485530f62046c57f8a09130627243de87bf05fe2b5c8c8869b180e06da269c8990aa6134c85f87b102362bfc01383bf10c6180c83685fb149627cc0818ae28bf708f444c855323221d3c02185fa8c2b1d3c17487991a0917ee3d8906d2322009c9c388990aa6134c85f83bf10c6180c3d68e450a66143438f8fc510321b944ad90c500fa13ecb9244d38f62046c44c80270932231c2fd8a4b09a643a4b7b960322b9134e3d885fb1496046c2698afe8bf7226408d8499118e1ec4013823d10be2b5c6b98bca8237002c08d85fb11fa1a5c3d888990aa6464431393548bf7002c47e80270bf61a5c08d90bf0f620bfc2f583b918b917ee00588fd0f625c943318ad71bde464208dc7b1004e230c5ec889910ba180c8da83cb001623f47f08ad70b76347a013c027023622642fd8709217e230c47b855302364e1c3fd85fb004e1c2485f88c311ee002c47e9191113243143a987b115ae20f4352861513ee0ecc4e2860f21d220bcac249f795ae230c47b8d1e938b11b45cc470982361ec408d8709107a2b5a384c11b270e1d4c24c85fb004e002c47e8899218a013c384829521d220bcac28ad7138a0ee418c8d6b05060dba4e2c4991f5d1fee013800b023623f42dd87fb15ad23f63d88ae28ff71ec408d470995c61a5c97746dd9dc6181a2fdc11b2e4a009c00587b115c62b5c8368fb08237009c3d6811b117a2d646b78fe308921c242fd86b319922b5453d86dd13ee002463e8dc5145a23f40048c7d15ea427c8a087fa8dbb17ec6648ad5004e1c2453d811b0f5a22f47f18b590d6615e49bc86932196246c755800b15c216ec57a87b5138a28144bf82ff17da28b447b8e91208e02045d286ad000a03e459f88d10dba205248dc8bd0016246c1e18ea1178a1c6c84f81289993009c2fd87af15ae002c5718e8d1d2130ce55387af15492f3e8ae8a4892cb5f4c56345fb8ea61c2401387ad023635bc45e8fe316b21ca435989650bf6267655c8a3f156a1d7c6e98a5892cb22f40058009133a25922fdc11b0f5a009c45e8fe316b21acc3a98709001635242fd8009133b18bc75089708bf71ca40138753001617ec5718a4515be363c52f45fb8e121d4caed802702361eb46b788bd1fc62d6434987090ea61acc04387a50b760bfc6a48597009e112442285fb148e5504530837d133a2f3c47b8fc6979f0df442285bb06b60d64075820f0e4e205c37186e5102a02043168c3301a604ea4cec7ad179d17ee394802702361eb46b788bd1fc62d6434987090ea61acc04385790f4a21142dd8d490b2e11242fd8a4b14ca0df4181899d179f2f3ca5b499d905e211438482ff1b3117ee42285bb0c1a1eb45ac86930f6a1e0c3688cc912ae27744ce8a37105e1bc427886ad0bf61bcc47980f92279332636887830b5233246b08a5b00b6258c52b4dd38da235826a4c02702361eb46b788bd1fc62d6434987090ea61acc04387a512ca2cae3d68d6f089232c4595928c996329945258a7d06fa0c0cb904b2b8f5a35bc2248b2b1e6628da595c00b1e5e2a1e52f8a1b17da294a094cbf720aa04a24b2c087117a00240878e2312e2403444a889316560efc09447a5809e22f45588ad71486430c569878319922b043d29069153e3cbc52e8bc52086388c1df8bf702530ad409447a595a6290c6588f2f14b91c263d6811b004e22f47f18d6f16b2002cb6a8479090600fc09985970f4a0ee481f8d2511fa)))) (q (q (ReplayFast.packedGroup 6 0x20740b1828f19ca48b425c928e99cb1d3c3d68ce4991f170c2f785ed01ba269e08a912e8c8b1b84316867d0b82191421e8db528f20454b0584dd063d156625d81770a2a18bc535862d1dd62dd4583935710562bcc9d587910dc21bec2e08db513f60c7c2a68559134e19ec95890551f0e0a1c3e587cd1092459c01f49a78b821b8473685ec8ab33514a7e92b08a2b2b3c0bb8eeb15062afc56e86910b522bcc7d88ae9042e04cc67f8abf14a21d3c5568383142a263c4ea8c8f1ca215447a082150a2a15620bbc177134e1a465678add157e16a43488b071d4a42d4580cb011f9d1a4618e8690934f2afc0bb8aad0b5212ec5288ce9160e2bcc6848661134e085c4b187810eb2141c5678a51112e09cc1fd8a6b1fba3472684c17715ba2b3c040843f887e3b3a674cabf0b521d3c5568af30f2235a2670cadd15f6011c5d5417793e61d5c0bb84bb009e0a5455689f30c5a0ee4670881b02c6170c6b5813f06de04149908d230a4a377c5d78b1e99c329445358af30dc2397c6d541778c5a2f4c25d8b0719b61b8457982650f221bec2e08b290c8a178c72f8fcd02ee19043308f7a99b71d5c4f94cc984320df47544cb199fe07ba63ec0dd0229317660781329887034c2f74227875a0c442b08226986706a400a4c1b862626fc1478b550e392f6618c8db497a32ab45838a5115e607e45094bb78ef21df42ca854e85b70fc468085a305b61c825cac3f1090211fc01f4b01842e32e255cceeb113d282622b8c848afb330c5ca44bb960215f425d8b0704722bcc48c8ae90206294455f87432451212e48c8ae88977002c25d8afb15ba406c7f09283157d12ee0058ae9159e2c04425875315e62ae450441a391860efc21984c7099e068c25d81ca95732b3c46188f7146a29447978a6b077e183c56e8bed150528264258abf0ea62944394823919c9212e005823910962ab4504803b157e2b747f0960c941329445048abe9097002c4618bd91a66217456e901b1fc2180c7c7457d8afa212a504cf41155915f6580937b0af9263656f8a2b17da29e23d2c08701061acc725457d8036002c583432196b20bc46b7429995b62b047388ad284730c843d6802704721e944c68299003615f45588da1153e2ae452e8a091c26289a55cca9f15b6281617f85fa8afb0c843d6802704721e944c68299003615f45028aff157a2b9c2d48a0926de3ec401d8acc94130f142f58a08940b15f411c87a5131a006c5028ab915661e147908081105600ec3178a58940b1eb411c83210f4a006c4c68027053228142be8be518662822502caa115363bc46f7457d98360c843d6802704721e944c6829900362d0c2be8a05154115f619087a5003626343d6802704720a64355857d14111aae55e8c251f6d15f60268c1b004e08e43d2898d00360bfc5a185fb176e310c5718a77145215f45e88a450786492456f8163104e1aaa621c7ad004e08e419087a5131a0a6460d801b140a2d0a60dc3210f5a009c11c87a5131a0a6400d811b0ffa16c4692901f183616ec5508ab315ce2b8c6198a290afa2f4452286ab8d56350452f83fb078609147044c3395c61e1455985a90076258c5224c1b95ae2b6c6d08dce85332d641a38d6f117a1a4c22481b10d66021c2cb8caf12e21c943728009041e08d486b829897df180c5598a291a362a825e7cad3105e297214cc60305322d965588a271a362a7a14cc60316ca0a625e5c1c11a9d0a665108a1d0532286a5b2cb6514ae53bc52c4b659b8a29bc68d8a70931b1e9411c80270f5a27244c687a500362822595c435189e08ac1588631103204ac6844a0996ae28245958ae31bde2b5a595cb570102373c56d8def15cd282655c8aaf1eca2af24c6c7a500360c8411c80270f5a27cc4e4898d1536288c5588ab3157a18440e08c4293ef0eb4188856112ca359a4c6c3210f5a009c11c87a5139227cc02682b1003627dc4c68a27145228163068b6493ef0c8455387a50036389c9fb8eb093932d646b788bd091206c442f803f06ca165c392498d8c4e16a43d68027047227cc02682b1003607042be8a43148a260e34a86c88afb189c2d48239004e1eb4021857d102e047e1cd80430e9e070431385a9023e3ab470980bf19d115f63a7857c8f4b0c8408d8027155a2afc56e85a90c1a1e944c1898d13e628d40e089c92dee231c0058fe10d91272608d8a5113922c024f9c3b90bd5263608d8abf1306294402787a506422ab45808a83131a28d414a89c9a1d23cbc579498d8706046c56e860d19b5260e3d2811b157e16a41908aad047200ec51a81c10206219656e8fe11a9d0ac68488c4f04560edc64f881906de0ac48cc47a5823639cc432470d95d2269c6f743218236009c3d2870d06411e9611c811b004e1e948b183c9236a2c1c7f6810304ca1bea3d2c0271a661e92418c59716b11fee03e834c8f4b260c08d802705fe1fec51a8a2f1456006c2b18edd0f4a1b443c18ce114651fee4c1811b004e1fec5258a51148e1e0c00d85631dba20c43d28a45105e3c845274983992a046c0138abf0ac626723fdcc950472046c01387ad00861fec4188a6b0b52189c1df89650afb15f438f496590321b94371807d12b520c600d88c10ac63b7442e8a5d14be294c7c486031b8d1fee08d8027064a1fec5798aed00363b743d28adf28aa3cd457847fb804e) (ReplayFast.packedGroup 6 0xdca132c6e10e2608c411980d1007e15243bb421b95ce2a4456d417786224762020cf4502f100460bb80110082086c01d87531616470442e8a3507922ab446381c1157e16a4432947909ee2fc210dcaf315f6010425d801104362afc411829b0b8251e427b86550cba57447eb8157175e269c0af421b960e212c583879104ca2bec39586cf0082004414d85c12059045e1e680df220e477c59485f11abe37a2008c0410c5a28d410d8aad0382004455f8177097616a4370811710b20edc54188650536170440e82a3160e47447368a991cd614542a68cf88547130474e4117802205dc25d8323008218b451a821b155a045c53583910ea6013456e890726222a0c775820f0f85045e10d817700221d4c020862d009a0f0c23292490976231c0b183230dc20024483881d09723d1414d81168437086c171801102ee0f243a991b5160e2afc5798f0704eb1e44682421b802201040bb83c90ea618b40268a3515ba327c13a8a831dd6083c07a821b1e4a29aa10dc5590023086c0208add157e2bec3168a3502ee12ec5ba8b0705462a0c0088a6b04ca2bcc3c886fb053614b43498db68a5b170490486551e8a15140bc42a38436010425d8b75160e05dc1518a6b062205e4034826515e61e4437d829b0b8238f476385450d6a207403e8c9b2542398a151caf30436010425d8b75160e20ac3c886fb053638f404a8a98843701043168a350436180c56e8abf15f62eac14d85c105460b36349943f0b0d0a8e68d8aac84372bec55f8add1756010410d84bb16a600243168add0c060a6c2e086b5059a0c447e6807d136a39ac4458e62843701043168a35155a2bec55f8add131e28547468ae9053612ec463821b0a1e2a0a10dc5c106225bdc2908ec7103a01f42a38e6a8083086c0208abe843729ac55f8add0e1a05dc14d8047042e1d4c25d8d850dc2168440e8f45022f15340538c8680232bec51a8a830c062e8c56e8abf022e086c55681c11426332c5838a990976320c34980111fc1045e28c8a83146a0dfc192898f13aa285408b8aad038206ec15185dd2b36114c22a8b3f16ce169439a855d1c25045e28c8a3506fe0c0c19284bb022e16a439a8b750a5a2c1c277882b06620fec2038a990d5e0a6c2e08e6b0fc619745c386db8a9a0c7a357cae91b6637ba10dca8304362b7455f86af10562c1c5ba84ba8437011c10d46af95f628d41bf83030c0614643188333022f02fc2d487350a5a14cc277811710ca0a6c73546418d9e2b4a2ecc9cd130e2d02178ccaf05e116be4208aa4887f0c946bf8a3906fe286214dc01b02ee040c21f829b0c5a170433e826515e600ec57d8b070f224234277872b0b5e504c36792b10bb2339416186408537006c579843f0cfa2c1c3c892b1053605dc2d7823d0cc2275431b8e2d0d5e2bec367872b0db6126456e8abf1dea1eec3dc8e1d0d3a23bc48e82ef1a091b6e5798a35160e2a0c556879102ee474454c8fdf0db51abe00d8af3087e19f4583879102ee19843a986af155a231c69386db9bba29aa357c01b02ee040c370843f0b8220743a98a350cfa2c1c95885af15060f2417b804d0ab209dc9788a6b03da0ae415b837f177a34bc54c443f80362b3c0408661087e2b722d7c01b02ee2bcc3578753008e19f458382650f2216bc18c86418c82491a2d7c01b15e605dc3578753008e19f458387910cf616bc08185c10a424ac457d8abf0cc23f3436d8add0a4e47bc70e87ad0d26044c7af828702be32b49ae80bc8db7006c0bb83b702061abc3a98047256217042908d6114d619f4583867b0cc2179ca0486db198a2a626b0c20506220d3c646cfcd00f91abe00d81770206358400d8177008e085c35786e10b4208ac5918c8d29460944a798f010c61358600d817702060edc57986610cfa19ec583885f118e1b6c3208f7a9aa7231c2324c8b99ce322c850865c9a930c441d38c3b16ed351605386b30ca91d2eabd8b05157e0a7e3a5829e9a3f2c1468ecabf0e8a2bca688c243160924962f785f11c62141220dd6b7112104de4768057124a238c09b841a9a13339c0c581871e32153405e4ce9ab8a564c1b84a8d948a297c7c88a8c99cb034c2f84ce180321ba45db4cc98cfa225a646c0d910392f46673815f0cba5a845c348a19142227a5a5c2171695022e04586971baa066c570499b821e181a4ccccb9042e19024c8c4491cdd2286450899b198522a67f08eeb11511e2e673881c8d231a1c5fb842b06320a1c7e68b951aa60fdc70d86e9015a17c22a8c6db0cf638f228ac31f103912e64cc8adc82ef12e45358a51157e05dc28a8a350aa2156634884bb0dc22bcc5ba8b0704ca1e4437d85c1103a38247a286410a9a491c736937d2b39154656e8d1115f5145628a8b0714a22bcc64687910aa1145655684b914d605dc51a8abf15ba183400484bb2e523f8428a8ce1059a1b841134515957e294455697290d261d3c19a867d0aa219543c084f704e512e60bb83252cd612ec55f8add14a205dc51a8af3191a07e425c8b07105e0e54021860d0b521e447c186fb0266344429a853315f613bc28686e11a7e1e2a25ccb751ca905de0bb8a830a2a18bc5358a51157e1d3c2ac8aad05da12e457d8cc915e512e62ac84bb02ee2a0c28a862f14d629443168eeb15ba2afc3708af3105e2f4400381330c8a2ba44c88c8f063e)) (q (ReplayFast.packedGroup 6 0x30945408acd108a4162038cad110d60a6202ac801108a29cc7388a7880a31d4c37087c900a6313c00d80551ac601543a987c922c61b84627871f0a1a1c84107822500a6006c028807115422b4453b91d102663c8c52f8e0902c633ec3c88ade80e301543e491630dc2313c038824714de29d43338e6680e301548b1807117da2a7a038c0550cce2fb4037ce13156101b63138ab080ab1d4c3e491630dc2313c38f850d00a6006c0288a21144e28a4519866700aa369c50d4055943a211451485bb0a1a470430185fc80a30144514886b146501460288adb184a2a0407a86111c7d014e38f883106410146405880110d62b4451486110bf900d6034832a80630c6459e401f804e007c0188b68804f27e4036806f00a601c40288055012238cc0138e8d13e1009e7168027142227e4036806f00a601c4028805501220174719402789722834127802713fa002c33e82a3011e276421e862d100e4abc4458035191e5964069402793f2009c4ec861108bd009e12784b9141a009c4ee83cd0c5a09d450a80930e52218a13ac4b9141a093c316802713ba22f48a8409380da01bc029807100a20154048900f1c65023e4fc808f012612ea127c091097228344fa804713fa198c29889f08123009c4ee84b9141a02445858603049d024613a802713ba12e45068091011e0de41e483b713da16844f24275804e277425c8a0d011e024c50a8275142222f486b89d913f212ee25d8d4e84eb27c47168a150cce09d42e289f50a63023c04985308b8b171425c8a0d1c5a009c4ee87530076276402689f917da0ac44f24275812201c4037806d00aa014404980530f5a1f2413a94408b8b285425c8a0d004e458c4ee45a5879246ea2d0c457094d161e40b89288abb054c03544bb8d2a1a6c71644b9a1f2093a22fc08f0126260a1c5c86f1145093e4fc824f011e024c716898313f102a605480d8847f08fc100816284e70c649624265862210cc9e7424b86222ce20eec04f0c5a0a5431788c31881009e036806f00a601c40288055004e38cc39b89f113f21834b22408d83ba0822013c9f10e9e02344f0802716fd0236132808d141a15744f8408d84960c444f2831313d2009c048808f011a0e2c4f6408d811a0ef425c824b0622279418989e900a601c402a806f00a201b4132944104e62844219845f0892118450a8bc5117e1d8a22fc1230122024c219845f1226224a22fc8bf22e628521c5c44b094d09d63c287f0811b161c4ec827504960c444f28027011909d6506862913b10236046808f023a03d44fc4273903e12e4a3d80278496009c4f0831113ca09cc1c489d884e7092c01389e1062209cc506826500a601c402a806f00a201b4a20823d13e218bc04089f50e9e270436891ae804f092c1398a0d071e27b413a88c3004e284213ac24b04e628341bc805300e20154037805100da0994a20885f138208e43c1845e84e70e5c1c589e106222792125c24b141a014c02a806d00de01c402889c10e8e208425d424b80a60154036806f00e201444e0827303da092c13a904e8497014c038805500de0144036826528822704048809304961ca411c87830fdd092e029805500da01bc0388051138209d41bc827303da08f4048808d0496083c2d086e50dc608247be8d2d01a22f0c4ec838913c916861bc88630c06023404987230a1a14cc4f8455d84721d3c5c942738aba27842c38a0d104a09ca22fc09101261ca43f7402784ca16844f6839513b227e422f89f51a66016c0138e7d1429117e302845e8b4310441c789d68abb1574506858784ca014c038805500de014403694410472024404987f10f0628022aec05300aa01b4037807100a227042ae8a11103e43e448a455d8b0e43e42ae458786f20e741a5843313d915765f189f08a5b3ed443e44bba1f24f7a25cc75113e1117e339901684cb0994508809100e201bc036805500a2024c02989c10f221d0c3fa43a188be069a13ac74913e109ce1cb824c84cb280413286e1047a09cc506827513da0e841c7838313c22794188804f103a36742ae43a184ca09cc506827513da1d0c048808f074200244f484a713ae11441fd8e2d0122024c489808f0126225c4498661117a004434b86c687431d0c11e8a0684eb46d45ba831d095a0f2c4fa89fd13c225444ec42738e86208413989ed04ea51ec1d0838b072e27644f289e10c9e10cc798427584e627b4370823d04ea0de41d0838b072e27644f289e10c9e0c449f88433022a5a7c40e80df069617146a3868b0ace1df213ac27313da22fc50a88210e863bca139c39d17f5099613282731419099613a84b906f21b8411e839d07420e2c1cb89ed13b227944f0843327e24a4c188834b022a362c6a3826507221c44947427384ea12e41bc86e1047a013c25d89e1001214b44f28311103a15747638c3b0b821714936850704e604544458c888abb024c4fe855913da0e6c4ec829513ea3ec44fc455988662dd438d88c327e2181c0c4917a8a5b08f41c4838313b227b494981150e3512ee13a84b901260e3c4f68b75063a27e44fa8fb113f909d6029805500da01bc038805113821ca40488a1104ea27c225cc9f1097218344fc44b98e520244046905300a60154036806f00e201444e08729209e27c43708091011a024c81185330dde143439387ad0fdd0e4637087272642) (q (ReplayFast.packedGroup 6 0x202e53c882f14a5179e4c6882f12110d865378a1d048e0d8216dc5e714ad0abe16d828f055e1ea23f6c2eb0fd918ae263862a8fef1e0466947e98472227a328d49d2cf5179e529880b14b9171e359803f299a22da2d6caa303ae07040088d4f003608422a0c81b047d14ae34986971a6e2b92275c2710997075c5f6801100362b7a263c1630462161a244c38102c511763a78ab0884b0c442b08d6687cb1d3c1f2441f945a2b845f68a7a87cb2d0c558439f80361aac56d4381844a3a0a15fc48913550aa631b87f70ff21a5c2e3889e84ab0204120c8bf03d32f54449868516e104b606e818c824b06e417540a7908e0afc42840a190360e7c1ce8a2b047e291a03cc2391f65012e2e0808302ba07a400c80a700960c4c26c81b10cbe13ac40e404b814e07a400c815d009621ec33e800b19464bac050404b814e012c0f4801900f2049434992eb00363bac1f28010824b0574053807900364e6c025945503d21704651865f0cc213ac72f852d1dd6004457f90a5170a0e2a03cc079014f07a42e094f70a9a1b9c05392b1050e53f415d916680f307a400c815d010601e418c848109b101e600d804b00f1038e330852c80f30904a0f8b0511aa2c0cac39220809707a400c815d0106170400d84711526095426c881900f20c64651953712aa198433e867b083e5154aeb82a9024a071c025812d098e038c319413595fa29941c08a7c81c7006c42a810301c504b63018379025a0f2442d80e3987e038a096d39b08b904962388a9302ba01e4651867b2bae54dc1548255003619f49cd9455010a170432f8e97083e19840f480190366132c2628379024a012c301885908b9049609681250be101e612a8471152607a400c815d0b82069403c80a7191615042f985ed131e1084aeb8065055233dc09a84c480f3006c0f4801904aa4bac0d2847102ba020c26c88191526198433e92b10cf651549cd841f2bae0aa42628379084a01e41e486511f2a117629687e8884b0694262801b01061094295837928aa26dc22e452bab3214aa212c01b01c5095623881e902ba17042a680a721664ac414395d683d3057412a8ca30cfa0c7ca9b90dd08e2006c21281e9090206b42e082c3103a02f437080d31a3e207c59d442582ba0954651867d2a6e006c18f90dd08e207a41438321084a51541fd8481035a19842e08011058602f42f380d319423a9a12ac1e9063e17040d881af0b5a266c05341e98b820c7c0428255036205741fc81e9164d266e0ae83f321ba151446e8d0900d5263e00c80830b824ac414980a70be6459c2a092af030e108422349539076439c1b948fb99ce057c32e48d595b23d2c34a801b15c9221e81d8a4d2e5a29fa354c5c1170d0b2e78a891318a9075e6b98aa280432f5c54f40058b9a18b45118953060620ac3068ea30b7600143548ba50d5a03e4415830318520b2c1ab88ed11f623540eb90a306661064010473d80223f84ac8440f881e221a320ca5d0b76297a2eccf37158d0a963208ad483fb13ec5dd86f1054a07f221fc8e510610d7621f835d144628ac50c85190d9e1cf21aec30301ea0d746db8219147d0f562dd8d7c86bf03d41c4835e804f009c2ec4137804e04da14ec027053900ce019802707a92536013803312991be601386f8930700cc7084951804e356228bc033004e145a052c033004e0292494c033004e44b2287c0270a1d07f601381fc87ff00cc1ff45578066155a0fac027006607d22bdc0330af5234e01388d285d700cc01382ea8813009c0198408923b009c01996b4922b00cc8ac4171806605c20bac033004e05d247ac02711e9244e0138f60836f00cc01381b691ff009c84c48fd804e00cc74c48f38066338a066c033019903fe019802701fd236601988d891a300cc46848d580662352466c033119923be0198027167d23b6019802711e52396013803311dd219601388ec80af009c02b484b804e2d9a418c02711c9208e0138b90903f421c47c8d732105202e6b98a1a9003356c54f47f19b2204ca3e1ce1900211d8e18e880718ad1d4669e8a5c82a310740a847479b06159c670453d86e614f41b7470d8356239a245cbc32476122c08446fbaa562a52357cd1115e5193e00d8433117e266a31dca7315123cf46c845c79cf61a5c47e445f88be171a267c433032e133c6154629842a087c524460988664a4cb4f424d810218241268a428c130204304947b212629022fcc8671c51133e26782b5032d00de45f86de806726c44dc8033006e183431489d5003626f42dd86950bf118a64dc860d006600dc2ff45c5875a206c40b82270b47366c8e945a18cc62b02298c9df158512ee58f849305be23fa25cc31104564c6c1d49317201235ec1a6445f9f4a21e4573415b890e0fc414383f3029e3d549a38115112622f422f84b917ee056a25cc14f2d3d117e24383f307e2053c08a8f55112622f4143934700362b9444b8af717ee2b2c56c8ebd157510f6147828702b2053c195c54300d50c860418085172a168a13ac1430c75093e9328f8681271b8438f970319663e1a047d4291ced01c65a588a080ab26bcad1877880a301443a987c90dc2313c01d805300362d5c37087c90e3e14340478071003601547b88ac280ab226469295a700aa020437087c90e3e143400d85f70422350c27d80918d2a2aca047d5a715b6) (ReplayFast.packedGroup 6 0x23b2006c11103ea2acc1688ae1001a0f0c4308ad10b4a004400f87ad1b2a22cc3498bef08f236dc53b401fa2862b7a006cadf05a22b840fa8ab314be003456885a50022007c6ca914281832b7c3c0879111222b9a00fc44908f2120c1608aa0801b263c52f8adf15660b44570872f0d9e189c0cc8661047a25dc53b85a915a2007c18396471c1e13bc278800d017e030406385f31062058c0e988cc801b0dfc181800d066606f4377829c803f07042d48a7706fe1cbc367862702223eac18396470bba1b2417381bb023a1a7400f42d183ea2acc0888465181208bc5508a7715a235cc008805115be2b8c11c932e83eb04440fa8a5f07860134221848b0ea64c6c1058c9f05a2241a245c44303ea297c55981990cc22b7c57086cf0e5e2b4445c8ae7104e122c13794d502c607b478685f289172b840fa8a5f02222acc2218ad111722b9c56f86cf06222e2c77a82391f9a01f4111848a88872b44559844315c229dc4bb88b915ce2e2c460850f154122e645e85a50021110e53b811103ea297c5598ad119da110c5738009117a230c0998011196a2a82221cadf0e821d4c31389770f2222e44608443154122e60088e7d0f5a08e437085ff0e3d07d6088832503ea2b841178a770ea62b4445c8aa107920134098c8f1026122e653b8d73002222f40288a0515cd07d65688adf12ee1cac2d28011117a23045738aa10f2207040fa8ab28b4b2b7c74a8ab2833316943a98ae113022b0c0cc8ab315be1d0445c8aa115a2146474a8b1300222b9c0a58ae30c2e4a6453b48b993022b0c0cc909f132d16964c08ac303322acc84f8a2910be0f2445c419993022b0c56f819915ce22f44618ad100223f845508e67145200ec5598e9515c106660cc898f14be2d2c57087530b492d2e56f87910332297c0cd801111822dba0cccad1169606645738009117a230c09980111fc22a8449fc83d1201066655985a90c1a2d2c0cc8aa11182160c008419995be1e444c08ac303322b8401d8a2915661d044bb8443838207d20ccc98115862acc5a583c315be1b3c74a8011117a23045738aa1104e373c77a8ae30f5a24fc4318e1314520a5406f826704de06641a9934302c60c4c6af8442927f2b7c5a5898115862acc74a801111822a84316893e969726045618ab307862b7c5a68ad115c22c4c5738b5315c608e43c191ee96272b7c74a80110f2238748f786931a55260656f882d1566186468c48b99c262a822d2cadf0f2239dc6ee80110b4a2a822adc4670ab51ea652286df156517fe28685fe8afb2b8441d857c8de32d5c44044938202124a36bc6d71c691b7e57182390e9e48a236bc2f100c1185e23c8c2e8ba32b948658f7713ce00442ba85d1089211b453b883f0c2e45cc571461793ce3ddc2ba85d108da29dc004842316ea3cc43d180e7030a065c1e58ee0892742dc4598493116d13d64d0831e878f0c4c8c2423b810e020c35940c3917e08ec1e380c315fa2254449857500363b8c80387a90c0e0ad485588e7116a11e423986fb117e0f1c47388b508f24db400d8ae515b216ec46a84f50c9228c47ca96be89eb21d427a43c798925c9c45b423b917e225444980c304762bf457b86d708e6006c5728ad90b760f1c23c86fb2c2221d477186070c9213d6a988814878f22fc44a8893018608ec23c8a7f00362b9451888d515b23e546e3423b917e1c5457e8af70f5e1b5c11d8a67074e0eec53f8981149908ee45f87150aea2bbc57b87811dc61ea415a823b09ea072c1e396e689eb5c1c85588b8818722fc44a866111261e040a58f3115de05ac0618a6709ea2c6c57b8acb162616e448e44f5917e05de71a806108e65c9c0bac5930b2e070a061c01b15ca22fc0a58acb0b6a2254798818902d62bbc33088930f0205dcbc680c315ee1b8436f87c91c6a4b8c93c842e81872b2c04086cf0e561bc427a84fd177207b41a983bd0776185c5188a4d0bae030c0ba4b43831210ec1a64b41904e3a3456f4b3f8d2a28a232dca711446474454d460fab1a04ca131c6930cb63f820d1c3ad04ca230c0d182630c1d2ce646188f6941b283459a8b1f8c1a288a574ca811056294a567cabd104e2ad251aca3514652a4e55e882b14b114f653c88271501124e24987cf057d0c6e18d853c90cb1ff44158a1b10ca2972544ccd3156d28d64138a2a942b2bac4138af8915f0afc45688af0b39284e3ab85ea93bf277c5514a118266432422889de941b184459a493b8f5a1edc6b7801090cb3e244e74493aa92124a3cfc86512761e7a503ccd3156128063c18aa293af230c47b89d693fb3d8c66c49f99bde2b52321c60d0c8527d606f8bf7111a0f024f8cbc5117e192409449399272058a4f6d1ed0be527a60348de293cb037465d49e1956a20bc52c49df905e295a4eeca65105e2bb24eccc150021275e0d18c6d056a2fda4eac7c9200500be219802f112d27361888bac87830f0477441198906046462649bd82c601f42f749b98dc226aa4d8c13d0c5d16b62d485ac89d7209c53c84eb1455132e04082710b82132a355c08104e218b4265c6ab104e28ac2658a7893571f2c3bf45e7948e20bc51b42a381022f3c0eb885f10160f3c2f382a30205075e5e7880b117a230c00882db105e075c51549a7911255d408a499b912e0af45fb498f94be20bc56f406f80de289a4aac67d1a89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb460f78b7505a24f7c55d42d196ea3a549ef8ad885832dd44db429d8f6e3e8a0fec92b206a2a620fad4a12a6107be5ba826882cf1a145fb867d255e059c60941b78d0a2fdc33e828519c104de40b85ee818f0ed4b17837281832b6c56988f912323bf2006cadf001a291406380c115420bb409b8ae30472318209bc00d0182007c0db8ae7117a04dc5a984c114be267c0994137801a29140608aa105da007c0db8ae7117a07bc44988950c0e1e8c0c4813714be00244da8fbf026629dc1e2844b0a5e28a209bc1b715ce007c45e81ef112a181c0bf816b11261e04561800d148a030455080c715be25dc0fc838f1cea0ff42068133189a29dc4e88d75119e04da0f7c00d148a030455081b715ce031c56f83fb03de1e043d08f6714be07e41c78e7483df003452280c11542007c0db8ae7117a3d345cd864715c207bc52f800925aa04cc5d98a772e6637dc2e241ef95be007c0db8ae7117a3d345cd864715c21b3c448866107f6030455080c7001a291419281ef14ee07d44a3853083eb1d5c7ad41ef871e0bb48a984a3089224ea060c01f036e2b9c45e8adf03de204c4978ac30cc2251c06041ef801a291456f801f036e2b9c0de8c0314bd077636e8892837b1c6c4eb811d0c9d06de00f8adf10f6209c3c881bd03de2d5c0db8a5f0332268a0dbc87b03de2d5c5618adf036e117c73841b7836e007c0de800d148a077456f41ef836e007c0de88c1001a291456f88f71452075452f83951f0604cc0eec9170f923e9c57041d596da23042b181990eae018423e81750d6506f6550800d148a2b7c1768791018e341455941b7801a1ea20ccc8c117fa45f43868916818f003476240a58766306423683a11065015e189834d0696351c71c83212c3a05ec00a801701a1007e008800d148a2b7c02b8ac3003e0bfc65c903516ea00245508ec514be07e40528ae12b9629dc66d81bc814b40d400482ff09822dd43fc800d037606645fb8889111a0a1c257874705fa08244cd4089904e1e6a00fcadf003e2b9c3c880a5096e00345228adf014a297c0fc8011003e2b9c0cd8ae10f223b1402b8ac312ee2acc04486e1018e058c72f8a7706fa39d420b81d51452010c5688fe11cfa0b143df81b683ab004456f8ae703362b843708ab300ae2b0c3168ad103a716a434d8e7d0c1a1eb42e490730bd9031e00880571586007c573808905860cd4568883d1d91029655985a9001a004456f801f15ce066c5708ec500ae2b0c522897715a23f8473e8ff90f7a18544d881b7145102363de88ee8113003436f8a44803f015c561801101122dd400f8ae28113003476280571586291456f8aa1011229dc052808d0012297c0fc80c7037b28a46258ab283770c6400486e118ee359c3d18231051e48fa09fc2392655031e18c801100ae2b0c0068a4515be18b44f983b915a22acc02787571e5e183409f8d6b15c603ac08285ff072102960068a4507360e3c51481dd14bd02360088133011229dc550808d09fe2b82046c0111fd204cc0068a4515420bb404681ef14bd023602b8ac3001a291409e808c81132a84008805715860034522835508ae02244c7862f011b45745144089801a00441aa8a4515420e0c2be883f15be115c9188ae30dc20bb402b8ac301122fdc3d1915d094628a41fd862f151a1b2c14384af1a020bf4046899a811300340088a4515420e0c22b8aa1001a29140088adf24622b8c1768057158645742518a2907f618b444b969f0f42279202bc011001a29142e6805714ee02244c08661014a00240998461018e0474550915d229a28a41fd83c5112e5a7c3d180db1f7d06e641f845a814b2b7c41686610332003453b883f148a297c546837d014a2a8466182ed17ae1aec2534199801a3b1453b8a4515be202481a8009014a297c55081f905da352c1fd8e0a823b230c1df8433099e49ac0c28606818f2b7c5718239265e2aca060ceb91565029642388c30ba1022657385cd16022d5c7388ade80af2b7c41685cd00220034522897715a23f8441e8ab309f61d2402b8e950b5234ec5708ae30112297c54681f9138a2a841c7911b066e03146b486f9122a1bda044cadf15a23a5457086e1001a291418883ad044e156440e831515423df47a080db01621eb408a84e90eed015e56f84fb24362b9a006c00d1565007e72e8ad0801b007c02b81990cc22b7c00688bd00a2030411c8f9c806727ac0ca400d802200345618619003e16a456f874109f6031c55081990ce219d4040823d12ee2b447f0883d1a762b8c08e80a514be00240448033206a57d208ec057018e00c47f490351851029630c85a9154225dc53b8cc306060dec05291a90abd015e00f8adf15c21cac36780c71542003456180810332198411e8977156613ec2d486750ce2186408e88bd00221edc7ce87810f2a1be444b805707f6238c5dd8e510a6a3b940ea8513008a07f484088cc823b007c56f800d158613ec04081990cc22f7c44840c7803e003456181990cc22b7c461892f15c636a4559401f801a2d5c0cc400d801a28a401d8ae115662b7c00f80111d2a2b4200fc00d145201ec56f87291566427c45e8ae70f22334c0068a2900f62b7c84f88bd15ce1e440cc86790cee23045508ab30e5200ec570823d12ee1eec3dc8ad1003e1a741758d04803f16a430685190d9214cc0dc804511c6) (ReplayFast.packedGroup 6 0xbb46a5840d0492085456d8e0712990d16316885d1a660cce0a688c6864308e463142e99ef22b32172c54f0ef50b164218d70850b0b54311424f89063b320a6c14d050a2af20a6c24f15f20c8455e814d058a05341cf42c59466006c00688c1058a2bfc3e48332858b28cc8b18a4f0086006c00686650cd22bc43a085a913161d743c182391a1e1f4c3ea87ef007e2b6c17482e5031e0b1421f424f95f2093c57f8321157a053451986270b52006c006907f1182458c1a287d30faa5bd46128adb0d862fb40da8a81076636e41afcfbd09910d1657c91630036343c0064333916a11e46a88a80849f0534519801b001a1f2483f88c1122e2b6c31a8910829b2af400d824f1556016c0408b57159a18640a6424f957a093c57c8285803600346128adb0b764a0a127c499157a16a4199803b0c5a293c0278af119260a545348f2f15fe1b843e485c91ad21e043238779050a1f24370801b0ace1a3c1278f810e4e07840b142858dc217b42fa81630b8603740f0828500d61c9c29f852486672af4566861900362d5c040814c86432af400d800d16ae37bc56d42ab847622ea0dbc083090e1362057c0af0022025419040af836e02bc2b18729012a0aac3c282390fd609fc2c441b7815e06dc7f088c11f121a4c8be8133080e20ac04a8d41055506de0db8095020506de00d81b686430ccc86941b7836e004404a82ab1c8659a204ac0af0d262db40088095015e1a4c5b680111fc2085c09983211f1252c486943379646178a190c693015e2db47f080810022219c86987911e3a0c8204ad0d3066e04cc44c8fe110f61a4c2e083450dc2207404a8f450622153490482471dd619ec2308e471f0d025686983370f2204cc04a8f88866f22647f08693042e4b742e08287066e0d160cd93ac866f1b8428a854d13561884424433383364eb444c8fe1012e06dc155879106650c8600d801121a602bc1df887b0d26085c19b816f06423d14394834b2cd207b46ba90a6866f006c00890d303364eb41558097036e0cce2f096688643011c10b83bf0dc205bc7a2834b103a1e2c0ec858682df05bc90442c988824c72057c0af001a21ac10888270f2221f416081b7015e00344358fe1100208445a48f890e861e44892887b0d261d846d0866d0cde0ccc3d688bb08920b246bb837907060e6c1238b3f027a284a164c0af001a1a8c35382c1036e3f8440083fb0802104c17381331062091c18988e5108a4424164832086670b040db967710010c861af8b3e862f05f40d342e787f610044da8133090631346f98c10858302bc006869505810b4e22483d685830b0443d80c0858302bc108882705a602bc7f080510556200443d82e7040208149fb82c1026635043d2831307f63dd44ac90bd07e205ec0568487002d0b9e16983c3015e3f8402882ab100221ec9fb82c1026635041898cde85a702bc7f08051001a21ac40085fb1f1103be3a983b71c2a08ac21a8907009a18b40958b2b115a0dd2057c0ef10f602ba130d25f27e903be13080ee853b09fc56a41b784fe290a077c1b70eba08e440080ef02660a7400884511c824832110c8d904410b06ada8210836f1a4c15582c1036e38d47f041b7858209fc0778133036e200400d801108a2100442f83790afe35dc51390d714850b0613f887b04c223e2077c29d036e200434982c10036085c00885c101de0aac16188c50cc2434c4138e7681df0b0400d8011042e217442f837904fe1e340e082d3048e5bdc1db8a5d14860bb407742d38f62219c50442c18d263f8402f88b71166121c2e387cf055609fc56a8ed115610aae13f8ad6853b1e44569827f8d361a54008801b001906de1308011036e1e4486941b780221a6c7f0872910021a4c0db81130ea6290c6838ab0836f004434d8fe110f61a4c10b85c104fe0b0c462866111f206dc3a8427f9fc2004434d887b11f2040c0db979a84c320041308133003600343338cf50f220842130c01b001a1a5434988b71166121c2e387cf15ae1e1443d81fd84e23c820f7c05f1fc106de1898753042e36d42e085470aa6259442d85f082d32d146698a3e825b2dd40a58813058210cc13e81b7111204543d080e127e207bc30493bd17d20ef40e4812d0082206c9ad85f3027213741308317297a06a44aa816883df038479485050b8634520dbc2c104fa10cc0f7881316ea332444b81fd17ee06dc1558265039609fc69c829d05a509fe7ca86ae83970ef413f41b7858210cc44b893917ee332413e881316ea50ac0db88191e8a1de43be87ad2a9213742ca803f2ae60cfc2f886031fc20d8c35741b7858210cc44b868517ee1a1c409827d199207f40db81ef16ea4ef40bc82e703964fc41908333053a34e2199d31f16090c861698b0515f654cc8c942d39f2a19841698abb14623a1c57242d3a7be2084bae41cb80fa1b9c3bc877d2a9216540e5803f2ae60b4c1a284c485cf10cc44b81b71026052c25a8c6500fa1b9c3bc877d27da5a6a13ec4331026052c5ba831305a209f49c88bf7050e3d4477684b50ed2319213ec313029604543d0901d01c205e425a827d1a8e3c42168c5c10cfa5a7c0ab90ef0db61aa2160c1ef10262dd41608b05157e29ac56e882518b10b065ba82c114ce29645318a5d1f12184a160c2c105a22bac5ba8aef104a3be2168cb7503de20bc16893df15ed)) (q (ReplayFast.packedGroup 6 0xc948fc849905da22f42088743091618b453887570b521b8432287f30f5a1b2c5fb8c8f063e359c14783451d9912c62fc8b48894f122c47b862d18a6294c84f8a3910c20de4537885d094e2a04176875714f23cbc53e84c1209a1042253c5f9091618b46298a5311ee29bc5a48a78891729cc2458a71048e29d44dd8a7b21ae000e539808f150216a453a8fb1001a002c001926d14a5122e539808f150222f45418a710b5218642458c0118de1b02245ca73011e2a044618a6f117a085c5368a831d0229d2208ca6f094e294a157c3c5055e2a04574848b096e19841e58a6f078a294c20885f91101122e1e28a53079629bc1578a810bf229dc2088ae917c10abe316885d055e19f425842af878a294c1e68a390c5a21741a38a8314f25764157848b0f5a1edc53d86e10e420a143bc448b8c5a0d1c5f58a76855f222c1e2880b0c5a0d1c1e583cd134e1e8440b881b02c6122c77582af000e29b225bc62d10ba0f2c00d88c7096318b42e085ef00360f1400589a70eb2034c1618762894f32c453640038102006c10b8a831dd6000c536448b94f62174431834711860f345418a6f14721edc1768737221e29c208fc87b023e2cec00d891914ed047e538879114de023c53985f910f62464006801b0b82231c2458a1d023e28e42328b468917023c53985f9007618bc5a48a5288bf153437092091cd636ec26d8835007d116e1888b7688af3f0c639444394ce0c1443c81f5102902e6b1d80b88883291400d8a5086b3087c2298358887f006c5708ac70cc60a7409344139c5617bc2f885710d1e05fc5c4440daa322ab400d800d08172a9454f8e8d1535101e1478f130b1633821ebc83b10ce333a1dad68919650e8637286e301a2256a1c4c31109761e2c118923a813f027c1ad4367907a416c52e8b0914850d8e69a8010866f01543bb86d904ed0cce52e8ad316922a7a174d01315610b267468a58858f263456942b3908a17f2153c3cb099a1324159915483c7078c7ec42999f6a3c82139c3b91156239c7ad87132671023e047827300361f040064273815e21a208dc5af153d023e05782c904e617343398011054e046c14c887b133220a469a846d011d09ce16382a710f61734339801102360a6469a82e9076609cc38787130462306410b800d1052397c05b84e920523c82174c0110b9a21ec339811b133220a404742c78b9a0a9c43d82e9118e0b1a174c5cd0ce621ec4cc882905d21b8429642e9854e21ec2e68011023619cc057829907660ba41188863105218c4199800702660c649728ce92c5e148c6ec42e9802212a469a429990f60edc5a688c7005a3e6c099411b854e21ec174811b08ca354c98d8753096212e208dc5cd10f6569c17482a7075a0c440578011133219cc14c83331146227c22487ad0236304491d8ce90dc208c43c5962f001a1ac42a485230b3e1672199c0110ce620f48314299875a0c442b08d9b18221124614829885d302bc164c01110f617344cc86731dce227c3db8126854f0b24006801110f6427448c80110ce620a443d85cd1332220473b82a7156a25ec53c861913050b262e682e910f6266489b403d808e1b8410b87531b0a00f440e8f4505921d62174c01114f2173410b8133015e364214bc91711820ecc08082731832166c87e4251881623f210dd1a30021082e331806f0cc616d413f8d810c1500ce591803283231d5c31a8296814b1f6c21180a482df287453891bf14f505366cf8a6480571eb44a28238803f053400f8abd05d2007c0a681910056082c10b8133160e28ec56d402b842e011c1db802b066e08ac3a98b4d167a1b84191816f190e231c0d782f10039082e0c883ad0622007c023814d13322c1c95d86e10f162b6c1188c8106dd0646540819115ce007c10b8133029a36220c8c14d003e2af431b82e882631efc642401f829a2c1c56d8333032228cc308801f149e1d4c10d8c09079201341c08195150203d41058251026229a2128c313083a09141b3420b950205345838bc9026506561e487530416065210dc191029a231c8ea8d6c803f053485281912c2e08f40a690a515b60ccc0c88a33160e211c1b187ad00f21b8400f85c104362a041c480f50b0a2a5c02585150a9a39a43bf828d04a1086e5ec89f71a69007e1998847029a2c1c56d90a506c601e437087ad047a06445198611107a007c35883a115020ecc10d8ba50a1a03ac6918c1902c634d4a2b883700fa152429d948887432b6c0a6801f03223d621b1c363150206445198611029a2c1c41e927d113d0d8e0a68b07107a0ccc1b185c11cba227c57f925b073f1b8472f436398c6007a0c8c19100760cce0a6876e83230d8c0c88333207d0d8e0c883b913e605345838363157a2b6c30689b11a6a0c6460c827301d61c3c1b3cdb50052007a1b1c19113e61ca481f83b915e20534583944b15f2395c1b193e30622037c8838f7d1dae0d9c4a9436395f227cc39483b9029a2c1c139820f15b6004c9ce855115cd0d1612e8e02832318bc0c8814d160e2a0441f85c119724dbc57f8dcd02c651540038ec9152d085647986c8832318bc0a68b07150208541a28abd0b5212645348303149e0df4394862d02223fe4583883f15b642946b2860d1c3a1b2433081910bda23cc277904a842b2a043178a69149e0df457894a9029a2c1c4c58aab170a) (q (ReplayFast.packedGroup 6 0x2b243f0800c80a7014c11c82ff042e0b6405980111fc203da16cc053042e0c64031855f117a120c45a80b7036e239a05bc8bd0201018e10b8c1680a7085c029810500c6085c00680b70892120c0088121982a0ba205bc009042e35bc0088fe1272e02dc16c812109510b660188217063208dc043828d094e0dc4090c3b90f6e40ba05bcdff0019018e10b810500a6018c01883190f5a0b6411b812106ee12a416e83b90ee218c440e8347016e552492f4121842e048216cc47f05b10486224848300223f8445241059bee1482029c06306322ddc1b28053020a0042029c6e10f92014a082d5a7042e37dc4a380a5001200c4006831911323f8435882e9024204141dc836d8cc647a2082c319020a0dc2090c1211132003436085a914b232f4014892701d65682174cad3158216841744365842e0c645bb8df70dc2018c00684490902120c5d380111fc21f2cb4396890e3e0d943bb877f09ca217c08a804911120fb4058818d036a30542d08c0d1561018e10b80090062003418c859f16ee1b846fb804f06da106c03183b90722120423f8483007e004435887cb020a1694303818512150e4620d86e106320dbc2d787130b49018e2cf831916ee0db420d95a70dc2085c0048031001a3bdc1c88061002216bc2d2871300c600a22d7cf570c0d1696957804917361dda1c8c217001a112424189d886db00c402782171bee0294004800d063222f442b885500221ac40828371089212043008c151ded0416ad386e1063202dc27284e90b4a04141c8932106da1ddc67487a12911169607580291ded167e01887568b2b1b9c3b5815307ed161e2158ba9132515fe2cf8010806315fc07380310b12161c10b801106323f84ad3859501d600343318d8100522ac22cfc87128e116560068871076e10541b84589917a106c059458780622b1c10b800d002221c479e8c6880630edc10b80310456278c2afc55f002115fe00f808f158a1e4410b800d10d625b22becc632f35157e11c800d18c6142a2aec663024d029646180a48ab300642e18d6709c215462f681730be5151e00580b31fc24e5c17f8847199e14c2059c8bd016506ee01881ba8a7b18dc7f08239108e14c44388c6321725e6c01d88470a623f8485c822f2f3514ee1818fe68a6704cc54a453180222c12297c4291ece1e8430f40a38dd234a204fc0a3013d144e1888f6719122fd2287c0df288913c6260888909e113fe44b84f198fe0a1c5fb44cf917e45c46248c20898b108c45f847322fa22d45bc88e68977209414f4411883a0c4c1a8834d0776081a006c00d0821059e343816683cf3c4c46e81ab02fa005203bc7c90dd22ddc03b81e71b92195a0dbc1ab036d12e623c88bf1d8606bc22b44b7808a234447044b1902e058c2e182250e4e57ec292400d801a2b944108ade894f0c645ca8317862e0fe2237c3b1063233a216fc2df0362166c01f443d851a0a1c21e803f0a7e498c2ae430188de0c02245c46d17f225d40d38b5083430e9c1888931098a1cec0d088368913058c60589bc88232acc006829f15c90d862e985d5017e5eac2e742dd87e20fe421681a685b30c6416c82dd185a0fc418b837685a32b7c00d8af2855f023c00f41d3964221320b7c04b0eb20c7c0af83f9223e0a3401f411f898219f408f831f17a1024e37086d6808725c44fe400382de074c1b082af00862304049800314e1010e460804308fa36540308093147229c43a782d11502406466942d18036024c43d81bd08210abe1688a8109123bac1238a7503a629cca9282af063a300422f81d32e2d0abe53981d3143a122c0048217055e294a245ca831c5e29b2244c2d115022a0c53a81d306c2230c0a596e285a32a0c53a804310f629e429e8791011e29cc0c7895f1cfa172c3de87bf001a239402588f514d9010e0218a73011e2a0424581d305a2294c22fc631114d0b4653a804314e6023c0e98a1d09162a0418e82af98023532021c48b14e20b4420880931472074c6bf8a5314f23e0c099874f143a010c31385a91d5a14cc277850d048e29d484482af0cce1b8400685c11a7e1452208ca53012628e454088c3029629f47978a7885a3122c0498a7505a22a04461814b063a29f40de8e5d15050b462fc887b091629d41df809303a629e429e89650f220abc0ea8a830b9600342e08e09103a54ec43e8f450cc2153467c845e855f29e43c8887b0a7a29f472e8f21055d024e53881d3143a05bc0498a810b1e29bc0e08a750c22091c641411f8cfa0b444458758812729d40b7875310f6023c5398a790a7a1e44244811f22c62a0c2e58e7d001a1eb411c91ad0e3e024c1da8b7b0b2235120b7ca7b0822122c1238a75094e2a0418e901f02dd129e333805d055f0abc006448b83a60d82208c1d3143a29c41239088855f006c541416f94ea05bc0e9c48b0c5a129c15788570962294c2088a6f17e6016c0e98b0b1675074e0e98a79096239e20e9c4a70962294c2088a6f055e215c245862d17e62a0453c879114e2016c5418ae9235a29d40e985c1268912c6245862f091629e406f84a7055e215c394862d161609bc53d81630d9e477c2f889f509de329454044118932129c1578857091618b42088b0b14f229c453d811f150222f45418e9514e910461578a79082212c454042af891618b41578862882328e42538a792bb2) (ReplayFast.packedGroup 6 0x34e058816300a600c40068449002a0c7c28a86e10212007c071848701a504260b185150dc20034072857e81a7199c006801f10d6000c08480d3020a242452e4109801a007c43586cd02c602f4086862d19ca13bc0828a6312ce2982080c2c914b9039645e84c081c702c400a81630a2a1b840298031003e038c006801110e2199c08282da81c70c7c0b1801501a6082405e89e9035a078462f40b1816211cc0088b75003e0c040298031001a3f34373854907d21df43c092b90b9502c600a800308e600c45ba847102c6014c18f85150dc202c405e80e3021a18b42828fa881c7058c086862d1b4a0822058c44901a651dc8418dc511f1014e1898fcd00a61074a82871d016212ca029c031001a002400f886b08920054029881702c61c742138c1b0f5a015c24380e50021014e1898fcd002a0b0c70484b3017a06b4029805701c60a1c1ef895881c738e43bd92a1238d015e3e8919680a71dd471c91c70ace15942f94031802a006c2e0804b0586014c24a803105ae38e48e385452165014e2e0830103e2152c33d92b10cbe108414382df07ee2064b8240318096006c00a825d092a465c0188ca300961aca018c01b00221704161811f003e219c33092b12cba3cac95c8cc6802b0c6401880150036170400880531f9a38f42f185210cfa4ac40af801f21ba219c2248c2911f1014e00a80310632002c02983ad07660ee402b8e2b01c64374958967881c70054005801f063200c42e0881d00a60ee41d6805725720bfc0ab894f06ee07940af80e30ab1015e02983ad002a002c00f92b907720bfc18c80310b82006c008804b089211fc01f805702ae1f8c05780e30bde15642c8885b02be348470b40578016007c95c82ff0211014e00a800b003e014c17f83190062170440e804b00ae1b94371881102be4ae4080847f001e0426071911e82030c64ae284d880af014c00a83190062170440e804b0ca6015c22484a903ca1bac92f82cf13e5015e00a800b003e006c9cb80af24420042029c103002b0c640298483002a0edc83b8c5106e2015c26c81a700ca05f45994057801a015c00f805309060c6400a83b706e200c462896c11f9a560c62683fb0166199c6e140b7910202ce1388a1516822b3a02bc05309060054b608031117a1304059401580a6120c018831900ae005408088bd1ade02dc5fb84c10b3606dc215892d001d0406018801502c6015c0298483052e0c644f481010316078491d8c11034e0fe416a823716ee1362080c48306322d6c626817f034e0ddc16a823716ee0a4a00ac05700a6120c14b80310632059c4f48101037604240f08c4d0a0205fc00a41e18316111a084c05309060c6491d81e11821040678986e9051e2ed202bc05309060a5c18c8057020204241278f1311ba0a3c3e8817d26ba304408ccb9f080d04260188053063204047e6805709060a5c0b18d6704122ddcb998e2b0be605848f982370b160462080c053090600c418c81091ace04040b1822d2b06253c2709332845b0fe486e84d91db60aaa080c05300620c646b3816300ae120c14b8c1106e20ee471584130be621642708101116a2c9c473410980a6015c2418319037604241bb822d1e4e1f140be8501002904260298483063207844f183b902125c1c0d792f283c3078418b8f268377014c006801f10d6120c18c823113c648ec1dc811907f64ae4a014057890600c445e8d6f016e162426087d311ce27fc76592ea80a7014c00f803100ae0024052800d037608e42be80108413058c3168c42814b00ec117405780a6007c006801110e200c418c854700ae2fdc20a8f5080af00c4029801f06320b742a38fcd1ace058c02b969f112e035c4f6405780620824029801f05ba0c642a384c110aa2164316804d1fc2180c0528011057a474c0758056857b029400490770b0d0826029801f0a8e00c410483b710c2014c00f82dd0632359c006801110e20af4342888923e61a4215ec03106323f3483b81630bde4fd417e420980a6007c16e803102c60294004800d002221c418c82090eae27cc2a38fcd057a2fdc2f787e327ea30b417ec4151fdd0af621587a3050e0af432882fc8693290c7a08ab085cf42e400842dd8062014c00f8009001a0b740dd853c85bb00340088871272e3f847648cce80a7014c24592b9001a199c1d98c1908da00444388031063214b47e6888107f63c4cac1883280a7014c43d800d002200c40459087118e199c81f93c703822d745b94229a38e1a62113c011001a1a5c1eb41059b4e1032029c00d00a6041495c8f20820b21ec018848b118e40fc23289f680af00341148029153e5ca4558405380621e0463b8fb48063085c029801f011e0d9401882e714b500c61138057042e0b74082803106320eb42d142e7803e00345ab8348844f015c0298365042e0b74018800d0dc2007c43582270721015e1738053003e0d9424c8217011e00c4006886b01020ee41c88ac51e76015a1c8c08f14b62d24562436585ce014c00f808f110a085c16e810500a6007c0478a9d076630641b2962f06321b9c40e84e509d2362c23682e708de4c843bb8f870ade1ac42ce436580a6007c0478a9d0766306410b800d10d602044a7883307f61bc2173c053003e023c10b829716ae2a74047800d10d602046d3888105ce296a16ec053003e0b6610b80f7811e)))) (q (q (ReplayFast.packedGroup 6 0x1dcc65f85f2801f0194018802101ae3f3418986e705860054001877d2ab6059c1f1800d010a18b4026800f01ca191c3e887cf003e4de4294886b012a26844d785e5031a06940e288b705f6216442a82771c3e062c199400f802a00c401080d70dce021431680b505861df40b3800d1f9a0f8caad83130f5a000c0088eeb0d623f840c98897031a003c0e28308801f007c008862d0c06003c3e5800591f2001401441938bca061427a81b30b32003a042c2c30062008406b86e70efa059c00680651f9a0c4c3d680150bde19845fb8185003e025443580850216050655c80108217515400f800d0c8e1f440c9886110ba1d5c1e4819e810b3f341899455003e00343738021002a21dc0858085035e05045b6819f90d650a47904141803e02543d6819f10c6050402787532605067e775801107960c2206bc31f1b0e1452045c819063e1374a7e40538aea076a010c05300420fbc1f1831f062620640188ecd02ce0a341438163002a035c045877710a6150c271854900aa01ac0078f810c5a02d427f801f012a067c35881b3030a06042f9419f801a007c435804d002a000c45a885910aa0bec13b8fc50666387c9bc818b86ba107a045c05300420fbc1f1831f103200c47668167051a058c00a808b001e067c26d81a71ade13c408a86b10be6062c0c080b50365069e010831f033e136c029831300623b341438163034e17cc2f6862d19ee019c3d541a780a60a1ca53419f80a61e040188ecd02ce067c0d381bb803e3c8400641a780420c7c029876d050e2684281806b051a022c00780d707de0f8c189881900623b340b3800d02c600546b784c109e2098c0088eeb0d6221c40c580b5009a06cc0c085ef10b2215419b92892b21067e029802107c60c7c1898031002a515426084f103ae062e3168c8e8117014c3b680d700420fbc1f1831f00623b340b3800d002a022c6b784f10f42098c35880111dd6522443885232b21022e029876d01ae008418f881900623b340b38163002a000c00f8e691ffe13d445d85230115035e029802107de0c7c189881900623b340b3828d02c600545ba89170d62035c31680b5031633dc0338181036600fc2a48f8683170054010881900623b340b18053050e059c18f80d70c5a02d448b86b107de0a340c585f3033e1ddc2a1854900d65e3c007419f80623b340b1818b0be6014c1438b75294d062e010831f16ea39a206bcb751cd202de2f68fa90aea159c3bb402180623b340298167051a058c7e68d670dc21dd40c583f3016e00844de85ed0bde47cc2b593f50a4e035c2c58917034e1ac40cf40d780623b346b386e1016e3f3410480530042149c0b185ef27ea035c2f691f30ad6062c3ba8167051a35bc5ba86b103a2067e2ce81b3001d00860188ecd016e062c02980151ace1b843ba8167001a4de40108d6f16ea004413188712b2100860188ecd00a6059c6b386e11f9a062c3668163004202f4259819f122e06ea002c86b01ea001450d4021803e02540188ecd00a6059c0068d670dc200543018fcd016e08240c586cd01d604340d788bb0376004400f886b002a4de40018ded004102de018818b07e60fec7668d670dc2014c0b3800d050e19845fb801f10d602da0ddc01f002a4de4006803100062d44a2a886b11f20f54a3b41b78d6206ca0d3c4bd098621820c5c053002a00c47668d670dc21dd40b18fcd02ce0034146828702a602b41f3815900d6256401f81a717ee15c42b6801f012a17c443586030c5a149c0c541a780623b346b386e1002a058c7e680ad00a60a1c0a9806b07ce25641468159007e1dd43b58167001a082409b88970be6180c00f856b012a149c435818b8b3a1ac448b83330b762cd20b3c28d050e012c96e92b1007e164c88f88fb07de3b1a029c0311d9a014c0b3881921ca0c7a0b3cfcd02be0fe2029c0311d9a014c0b38fcd015a0fe20b3c16700a600c4766816310320c4c18f877f09ba17b43168cf70fc636f20b3c053006232fc0c58167022a1a3a0b3cecd18fe1de48e392af0842206437380ad033d014e0b38053031715d42b3877a80a700c40b38cbf00a5059e0188ecd02c6069a029c0311d9a058c0298515251e39a434785f280a700c40358ecd02c620647a8868f034d00c600a803107d60fb40d48fcd00a6058c0af80ad02a6059c02b81a70316039408a868504ba0b920c5c03107da014c0b183eb1f9a02b46b380150352059c02b81a702a6057c0c5868f0a7e4a843bd41a7a45a17ca0c5c167002a00c41f58fcd00a6057c00f8d670dc2000c071808b8022504c04584a082cf00c41f580531ace1b847e6815f001a11245ba84730022305447c405380620fac7e683ed05861ba42e08c3300ce2edc0298b75289d02c67f0863e80a700c41f682c30b820fac7e686e91866019c5db81a9002a015c701825d01ca513a018c449002a00c400680b105860a3c02980a31c361eb49fc80111dd621c44274053806202c438e8053001a1e04024801f02ce11cc00894550b95059e058871d0092014ca278b9e821300447758ec881a70a3c82a8746816300c40068449002a02c40728fe100223bac62340b181a63f341f486e7016200c40068015003e21ac084877f0f5a015c243811f80223bac450410981a600c400684490a92038c00a8eeb0022007c43580951145038e2438485001d) (ReplayFast.packedGroup 6 0x342007c001003e023c0028a9d042e00344358b57001e369c52d400f800a000400f821716ae00344358081198e0014000801f011e085c4a38095002a000c56089cf144a0f1493c831305220d3406886e71c12137c274800f0002007c00282170d1200340408f210f0253f43bb806b0f9e026c2bb400f8002007c0478005153a085c00680150436000a000c0011eee001410b800d002a000c012800f0cc2106c45e801110e22f5c3318a9c801f00940028217128e00047bb800d002a003c073841b117a0044775887100e256443d686e10eee21c4893400f8002001410b8021001e22f421f90670c8d003e0128005042e003400a8003002230140028217001a004443880151dd600840008f77001e2a7454f8aa50c0a1b842578cd500e214343d6803080430094002821700023ddc004800d002a008452d8a5d1d7a2962010c023117a224c7a683fb0aaa0082012c005042e1a4c7f08b59117a021c45b40218006008c45e8021153a2b1421b8a4080471bf402b40218dfa251c006923d00ae000c421802112f62a8c5698a470c0a08649da90f1018a112422a84531b2a00e410989128043000c3678021004604440128a9f147a181487b8c3d1c7e24d43ca8f96804b0c0c421837b086e290c302893506b246345e388e505d61be46cb402380060c0c040833d0662169c06490cd1431008601280232809000600280210836039c004800f00920454056801502fe085c04285af103a16c41fb87670116245c1ee923d26f2038c2bc8b590d2611240b587810102000c21f8001016a034c367830f1029000640680b101ae00040728a5b14ba181407c8e3e81cb30f45208a43147a18141bd89508163203455180b114c1035e40680d714ae28dc8198eb481af30f448e8a4081a74de405a80810d9e2054097908d17720c0c186961b146e160449440b5aa822a8c5308aeb0163291c1bd8eb48117085c00a800d002221c47f08eeb18f502160028217001a021408a8021083605fc024876707ea021c008887108921eb400a88a8810f1f3c0714085822a008420d800501ce003c02480ad042e0054042808700ae22d45ac83e91c92038a043c31f111e0fa418085490efd021618f8015001e012400280210836039c08a817f010e02b410b872709c61dfc14683e9173235bc0424087850a3f641fa4021801e012408a80ad000a02c40108087011502c600a8005042e22f446187ad001a00444388003107e01c2056c8190b290086007800500420a34045c8c3117a085c00a80858022003402b80310a1a569c54882e880af3f84006801110e2000c41f95908043001410b800d117a004443888c30092003c701877f0a6e138c01083f50286251c0584021842e00340088871002a000c41f802101061cf4018cf9f0e3d0086006801110e2000c41f8c450e4e1cf2007c005042e005400c86e9051e003c02481151e261c740bf814f0836279c45e80570689003e0028217051e00343a38891117a004434b8005042e00341478747112222f40088871002a000c41f8ec8800b005401087ad000a1704006800f16ea03940088eeb10e22282007c031000a058c2e081e7001a005400f886b012a02140078b6d02110216018800502c63c4c8e3828f078e007c2e0800d10d6034c1fd8015010a1e042b980ad0bea037c04540ad8b82003400f886b0c5a022e265887e810b00c40028163003e02542e0800d10d623740a185b11b0614dc31f400f91ba3c4c0be8118800b00843d680310586003c045831f0a2a054c0af81590dc21dc43e883f1000a004400a93791fc202b43428084815b4abc347400580420b0c007808b02b21f4400885150dc202b400a8003041217cc2828069000a0024208881e800b0b0c0458209001e02b428a813702be00840ac87d11fc200340088871002a1b849bc87ad000600145ba88a0800b180c0088005003d022e00780311f9a1b9c1f7808b0efa137405a8cbf080902d60078fcd07de1b9c045877d09ba150c29b82c302ce0c4c0a18551001a198434780e500223f84438863c8117003c7e683ef062600c43c0808b197e15d408a9455003e19843478e770535022e3c0808b022a3f341899455058600840dd804b11ce2312045c0210eca003c3d6801521de053c00687d100223bac7f08dfe801f008401880d71f9a0c4c007876707ea0aec82a80490116140c3d5408b8be617b40c38172801f00c401080d71f9a0b0c00780b5011617c42f9814102161302045c503011601aa0a0c167001a007c4358095002a3f3401087ad0bca1a3c2a184f50b3214a43e48140820b17bc2f885030d1d02d616180310042035c0b3800d001e3f34189801519ee18b40b7801f012a02d44358181050e0a343b9806b0a0613d42f6866128aa062c3e4805b020a3e620c5c5990f5a062c69987110fbd062e0088003108a0c220c0c6e707ea1df45da84dd0bd9059e0b38b60816b3f341898a5d006218b40b7801f004200346d080b510d61f2402d810482df1304647810b911a2fdc14383f4816b00447f080151dd600843d68085a46a007a007c0310042035c7e683130dce0b0c00a800f030e062406e818107ea05bc44b80b5051a1dcc04285e9003e00340c586670215062e00f8095001a21ac3d68140810b00c401080d71f9a13d42cc8529007e1f240db400f8062008406b800f09ba)) (q (ReplayFast.packedGroup 6 0x3443c80bb003e199c2758db0812b008c37080bb062215844df40238176211c011883d108a14c400180bb0ac2058c04a8810817704f43d34023804602d63088b1e804702b40758023262e27da011c0ad001a16ec13f800301ea2884517900b004604fc50c40b190f210043c286671105008e000813300060c2c006884708ca470401186ab055222f429840ad974a003204ac753076e2d3402680ef11560ac2015c6e100021eb401583b52005022e6c88002810b0044439845128e101ce9d480108087010c14e8cd680af01cc00f4043800204cc0218a4314ba00e451340438036003400081331d1a28fc5118a5900730ff483c40218036102c0064015800240e2004c0010266000c18590570b0a25e44c24005801200145ba80c0800b00240028a43002a427c45e80c0802b2a7c000813308962ac400d8a270c4e07041c28015003e22f461c84be802b025402b400995622b5c00d8355000204cc0048a9f001e007c6d08708801f000445e804280132b5c00d800d00b6289c5698783001e336448d844914ba0dfc004400f83fa007a004cad712e6000409988430616457c1ad821d043e1cd442180ed01e2145c6d14005800a0024349800102662db44ed4009800204cc4ed800500362dd402d8a27156236848444005847a0d5411c97b08003003c00f80af0012001400082ff0109003e004800f002a00149bc800105fe002c865888f047200447f08df08013003c00a8009000a00045538f0b1549003e00480050002538400780e70176279c157400f8012001400a93790042007c206800f00720042010c0210c5a002400280010016003404383c91186279c0948f76810f2a7c4008aa51442383454d4021802a000c004800526f20004043801f001600340458a9f100202b41e68021144102b60008009011600145528aa71002218445e87c281170f245f9408780120014000887b081a0f247268258810b003c1734063871a1932007c005000223042398c2e8013021c00780010472018c3958a07001e00040428103010e00340048dbf003d01c611f8116801300240078001010a040c00685bb010e08e403182ff002a000c8f789e100e22962010c6110041021e00780010472018c0028e9f0f061cac13d4085800200140078e9f002a4de417f8003010a4fdc0058009001a5e6cbcc85bb0a750216000823900c6003c7778085003e066c48c8440810b00040078063002a000c7778a4305fe002c004800d146e179c2dd807186060b12031c005001e000457a8783156e1d04002800104722a22007c00515d6211c007853100c601c400f800104723ed48f78ab480e312640008015000622f45768ad32932291c84f8ab50b5a28aa031c00500020bfc00a800301022b14047801f00124e84569954109a9005ebcc8eef14c1001600280170f02000417f801500063ed400f800b112608e400688bd00221a5c92740058002005c7da801f0f02001495786851122005400188bd002220fc17f8239001637f4006402181ea37b200bc0170042000411c804880970c0c2bd4049992a334c4ce4017802a0014189800105fe000c00b8199083a0efc0088245107e08e46da8c9c802f005401080050c5e0c4c00b800d0b82012c6da89fb0aa61b8c0868b10802f012400a8003002220fc00b404980420054002862f0012007c00d800d000208e400a8003015e017c0248785089e2b5a024c66700de16ec02483e502d1017e5c78a9b24522a9a024ca1917da290a010c0050002211c01d80210012470400f8603012e02bc02485310332015e00686670061012600080210012007c057823905fe005492780028073000417f80388043008400a91631dd6004400082ff0b1e00e600f80af0fd100c636086c50b521d32010c001012e005400180050076008400f800110ca0a640064021802a000417f800b0472008445e811e804300040058005007600543a9885d0546180c0108b650062295c52c94ef143500c6002803b002a000c18180010016003442285bb17da008e17f8a2b02da28ba010c69303dd0016002808f003e008445e805f0d26008c86b808f003e002410b808100020bfc00a8003001a198c2da96fb001a16d442289cf089e286c515830302d9008e0108005011e007c45e805f0d26569c03187a5219600040048217001a16d40408015000608d40ee842d2222008c64a804f133a198c68b80bf006204ec09c885b004a211482c850d187e1c944a088e68063198c34985b501d6376c012ceb915a5008e88883cf1ff603a41f0886080430014047801f042e000401088c308460772010c0150006004441f8217001a005e00082ff1ed5003e00082ff047200545048002800b085c00680150006001454e821b0002003c00f80092b2a0054001800f003e2b0442288bd2b4e085c824800d21ae3c7c6f6400f80020b62002c01500062b04422821700022b24002819900223cf469d4005817629048b78001800a000400f808f001e02ec5208021158a005c7d38a5a80430014000801f011e2b1c00780210f92245a010c0050002007c0478ac5002a003c05d8095042e2904001801714b60df4181961b001a2d5c0088d5d082e2b044b78aaf2b4e0084233846902e10086422886b1145005e000801f011e001400780bb042e0c4c20e8f732a0a351c71c83f102a258740bd80171866) (q (ReplayFast.packedGroup 6 0x24c42e8603006227243e982bf236601c611c80968063006c00680238062007a005c00b0022007c057800102662404206400b9dce0042004c0230016011c00680090cc62b1c557800fab4e251c5609049196d0026011800b008e00240078b2d13a6023c00f88bd01c5003e394800f0166002c0118047001a08e400081331b960314011800b008e0034059843f13a63af456b902715a5003e059800b0046011c006800f010208e45578a9b0ebe01c44fe95a7156215e413f853921c2155a038c0ef0011003e0408b1d003d002e00483c5052a17ac31680df1652013c133826f01e201c41a981631e8a357c0824009801202cc17f80230002003c008939729220b04818800b003d003e059802300360034043800f003e02bc3338ffd03821b14308806c801f02cc00482390046006c0068087001e0f0c66c88bd057e349c43085790e52180c31890430f02043413f80e71845043611c8a0681cf0004099827f0b763a1428c8a2312d607044e5819d17ba1fb2007c0b30046039c00f800f022d039e0598001026621ec7da80e7153e09c490640e7800204cc0118003016602bc9d0937905fe538443d830b0896474451a881507a216ec037c01b0019002608680e700de231c0118001003e02cc00483ad0622089cb7b8daf0225043603780b300464e9a037c02300de0a7408c406f80360034073801f0cce008c086806f010d0436073801f00623a343088a2281cf02cc01180e7001e0004073810c823f198470940e78166002c0118001023e22f400880e7272e252a073c0b30016003408f88bd01cd047e01187572ded039e059802305fe00043e380108167008c0598047001a04942da866301ce4dfc08f8a9b1bf22a8a08fc02301ce02cc023800d023e082c092c0b301ce008c023811f000600344238a9d144a2abc8d18531024a384a08fc3ad000204cc01180b3008e003443c808101ce047c092905f117a36c400f41258cc23acc5ab411f808e0034008811f0d2e0db208fc047001a004434b8001026621e408f8793024d047e5638a9d10762402059c001026602cc5a988bd002221cc0119397022e0c447e68b9d0d2640c419a94fb0966422a08bc001021b04cc0088873004625a2059c0b301ce043400f801b001a02bc01180010266046408b8c410006196c74680048233335c55241178c0600c633380af0061043600f80af000204cc436802300224e5c5ce40b38166231a004c011000233fc50b800882170cfc64640b3803e006c0068667000204cc4368023016636c2073c001078a03bc07382950bd618b406f836b117a013c133826f06a6058c9f9892481cf0204077801b01ce22f493589472b4e19844e9810b04fe4184108410b81de039c45e83c510be1ca4ad3801b128e008c96a8001001a10fc1748e8d108225ac55a810d1d0a147428d8117021635bc3e88707000637b44118c1e822f25ac42088bd0036003424988b300061f440c78ded0fb203e4165410b847606c4458810b007d043607788bd00464b541e280010f5a24ec6958fe30476171c085c48d0b26144c03487a124dd039e04080010266006c0734109837e0492078c0df213e09bc4fa816316c503be01187dd01c7003406dd39700221a5c000860e81a7019406d8496818b280c008402b8056000a04bcc9502d21d7c2d487f328161e0c977402b9ca60042011c0e3004600044238a9f0056025c29888bd209a08e41a44097804600ac5218a9f000204cc228809722ba289a04bc0970056008c0718a9f1486117455880bb05da0d2468287ad04721e04370877908b6351c0698d0d062a05247b34097800204cc0118a9f08a2038c0158a431dfe25cc00181b90262025c51383c501762ac422e80811582569c7a087ad04721ef437088ef15a6468c00681491ece13ec0fb88ff06c1025e54f80011f4204ca015c023012e038c23288bd00221d4c54f80010266142c01582e9001a36140628eeb120100ae19186e10ea60e0423288bd0022000409990311b0a03143c58eeb005645a204bc0e308ca22f400891c10c061d4c01180bb07022d943499031012e19f437089bf24123d12071c023003e023c5588ac1015e02ec513862716c9025600f866700023172011c0010266008c040809501c6039e00f8b57011e2f9a071c02301c64dfc04a800d04fe47a4331803081c7008c04a800d0002211c071883d108a14c400188bd1eb6435c8268729047203bc6e540e3812a003401180e3153624dc54e40e381c6435c0118095001a039c64a823901df425c076c9370ebe24f2074c8190741039e071827f000204cc82680e592020042071c27f000204cc45e80111c5e22f418880e316ee004404a83210019038e45e8011004602540068df70642034e591881706220f140008f7d01b6034408a84e91e5a5ea421c8d0c812b008c000801b012a034c071831101ca002c93680c50dc22cf46ce8389009e2154b7e870681cb02040008133003e023c54e8d571589038e00d801101af20f4000813304fe38ba069c01b012a004441e827f000204cc0698e2f18760312069c023012a231c82f40c588b6002a04ac011107a09fc0008133075a38ba011c0230036004441e85c1000209fc099809508b638ba04ac01b0022000411c800b2af1008e04a80030046000409980c516a622f4064cbc90021031604a80010266) (ReplayFast.packedGroup 6 0x27dc52c402180120004099805b01760082019c01f108e2ad41b48531002f006c48c800c802b09fc0048031000204cc0018845002e016c00a402394323cbc515401780062114000813304fe00c405a8a2301ea3744006801b002b379c008400b96ea246a004c023153e002451086110016000c07a88451002000409988471b2214c400d80ac8013008c54f800b0006000409980c900462a6c00d8023002e002401988bd21ae427c00a8aa5153a12ac55140338046002452b80010266007c7788cc48047005c0058003108e00cc298802300720444038801f011e2b0401d800515a900e60118009000204cc0058003089616da011c00b108e00cc298801b001a09fc2dd8051141a014400081330016000c225802306f6211461b8847006614c400d800d0b76002400b8eab006201ec04288150e0200e421f4085810220ac84f88bd003d01ee0058003108a09fc00b800900023aac01885f70c0a183403d89e1102901ee2ec807b0e522adc55a86ff18a9014600081330016000c225802306f6211461b820f108e00cc298801b001a16ec13f801700123aac018875300a200ec04088150d9a1c8c28690470bed014642380330a62005c0288753000204cc00580030896008c1bd8845186e083c00d800d0b7637140048eab006228bc058801f068e180c159850d0e460a8c4754071944e002400d8017117a427c86b801515622b046488ad3054a1e046aa40338046002c001800102660ff4225803300e23db45134071810a1a8434f80330016000c00081330896008c1bd883f00123aac03883fd2abe027c08880ff22d10216005800300ef00043f840718016000c000813300872f2456940338016035a018c0010266211c43c88730061008e0048a5d0016005c42380230a62006c0068a8714b216a47d88a5b0076021453140238016000c0048a5d108a3e2400086be802f01c40118001026600240058003002e295c51e8aa306fa3e0c797801f154e22f41ee4017804600240058003206600cc51b8043003e22f41ee8239002d00ce00480010266002c00d8003001a21e41fe914d0bce00cc00f86672b2d00ce00d800d148616ec0058003108a291c00485e70046000475588bd07ba292c368919a8047008c00480010266002c5318aa52b522694524402380120004005801b001a1bf4011801f1d6e20ac04a840c8047002c00188430dfa0004099801b001a21e40048eab117a25c42e3818f1fc63adc3d6802320662ecc5218a4712ae00cc75f80f9043a18a448985aa8047210c54f80231545010e0058003000204cc22580090f1e35da019c84319d500c6006801b0a6100865498006802f005c52b400b8016008438c800b0042011c004808f003e00c49cb843f117a210400a8ab10f02270c820403180160084000813300622a9414e843f01c900c60058021008e0034331894700620094558403180160084023800d000204cc43c894700860c140408ebd012500860058021158209fc8f4800b0042010c00080330062435c5208ac51e5e18d4564403380160084560827f153a0004099801120d62402010c00b0102002400080770772025c00880b30ea608ac21a8b2b006604ac01083750e2e1664292844905e2558c9928121001902ce0088009000204cc1b38006812f023c00f80090002006c00688bd209a217c86b82392f361ca40768dca80ef002c3188435011e007c004800100ee006c00688bd209a198cbcd89371b2501de0408009000204cc0088007199a20f4bc340438016002452d8a5d0086006c00686631bde2962021c0091f12297452b8001026624fc0084021876e1d4c4ca400b801200840218077001629747c48a59010a00448758462810b002452e8f8900361904941402393be3882005c00102660084021800b213e008c0089397118e201c818958c804700840058031213d002e000813300ee0024036800b00360034011808516ca3a342dd884110f20c144f080939ae22ad2042c021076e217c394801b00861a4c13f821109262cdc086400b8042010c0048001026600449cb800b10e6036c006867d0b820b345ce402380da006c00688bd004501de01080430012298c010803900da010c552829d1845010e00480a480730004099909f00760a7403b8031800204cc00d800d117a015a010c009000204cc0188021207e00e4021801b001a22f400f808514c629241c78f8315d5021600f8667000204cc607801f001220ac08040438062008481f8039000202140994039801200040998aa5153e046c400840d003e22f40494021806200e4021802102362a9413f8009000204cc049c0070c862a6a021c03904fe00240188043000204cc03bc011272e563201cc009000204cc52e8a27153e00e45214031806201c60008009026601c452e8343153d01c60008133002221cc004827f107a001c50888a280630004099801b001a0024018903f117a007c02fc6671f3500c601887290012000403888171036058c6b5831b10ae413402f8191041a2fdc0f582ad166101c6018801b000201c437081610f922ddc03b863513aa22f442a84f7016d01c6004979b04fe01c2043ca4325fa2b5a036c0b500da289a02fc23927ee05a2018c01b001227cc2638087117a007c04982390062017c05a8ed88127006c00086e102c21f245bb80770e3e0ed44ea408793e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1637e8009001e0054002802300661e3445388f8806700140118011001200cc002802300260042011c0070012003c00a801b001a53ac746878c800b001408886fd004600ec37e8009004600442dd8033801a0c7402e801e8047006c006800b0b760302002c1110dfa00240078015004600f44608563000a000c521824b062211e412d8839006500f601181110dfa00ee00888f900120054018800102662dd4012800308c24e2a01cc00900760c747f040258012003c0d184ac8017003c004800b0029008e003827f25050056004800f077e001c012831d095a229c219800d128e1ca4301802300723f8401e8753002a2c64367855c802b0024012831d00463f8401c8ba1002900f6004800f004a10cc461831d00e100e601180110012003c012831d000e2b145608e95158e163c08e9180804700240078025086612b4461831d00460efc0de86070392018c5f44025800e211c00f808f15820094298801b19ba0032012c01f011e2b040038ac50f2225bc040800f001200c400081331cfa08e43de8025007a290430a8f39011209446144025803e023c5628791006233ea011c009001e008c047845f003d008e0078009108e008c50585308047003c00480010046007c18e84ad034618ea011c89926fe035402388990012003c0188001026602bc83586311b22228c8e089910005003e0048025001e012418e8023001a163c040807305d1009601180110092020400780010266007c0478a5b2b4e41ac05780d52002325c69d8d91198a361456480030cc21b844d440238092003c004916300ae000c011801f011e296c520837d0071008e02b8003001e00248b18049099e1a4c01283cb00b65654011814c80b7002400784cf00ae458c460801b00921b843e480611fc6078cafd85c6804b002400784cf22e2015c8b188c100360124726863100b611f40f185c70b2e2624004800f099e23048b191710092001c726863100b611f42e3859705be015c00d81e3128e00047558003001a020401894b72b2a198c5b5802480b700244608d6f010a071c47340578012230400d800f076611e4030805700be007a02bc0f70093003c004804922c602942c78011000601dc00f404980920de4003800f001216a402b831d11862ce4036805b1afe017c7f086c9036a021c2248085010608ccae296cb06e9021e0048b75002208e4452408586be133202fc0870011015e0008133108e015a024c0010266211c0248057803e34d4298801b00be0032024c05700b618b43018007192a0024018800102660c745ba800d047201243fe8bcf13ba16a413f8085105e28ac4e5808b0f021e243c38255002200a4afa8ff901e62702045ccd3000d0216003979919a501260048b750472016c64a80850091021e5ed8479099e35bc38984b8810b00244618007010e021456940878012230c5ba80071e5e2b5c042c0730fee07a2039c00100e604ca02dc007192a002451b8a4700b62dd411c8cf11495016e0008133003e0d8c662801b0cce003202bc05b0bce291c5218a370012000402b800d08820c7469a4057800204cc2dd8057001200040998b7517a6292c5cb800280b7002402d8085063a2dd459c8bd3001a000c0248f2f15ae2fb4517404984725e64024408580b6001c0008133108e007c7c18a5d1a6a14c400d8be50019016e0048001010a2bb45ba83630036016c5a782c6810b00040998085257233443c28f2105a10216004801f063a2ce45e982c680ef02bc03b407b899e007a007c00f00120c7400f80af00364e5c004831d003e00440038031000204cc45188f91c3a0174486897f15d619dc204403b815e007a007c03b00f62b1c007800680f7001c0048847010e14c4460807b16ea185c11c93a10006021477a8004810b211c04385310012230403d8b750c2e000c02d806d001a0a7456a8dc7145901ee006801f0cce001c000813300f63a3404240878012021c5ba8ee7001a1a5c2c64087803e00343338001026601ec02e8085998a297203dc00d00a3199c4fc80068077001c30c800d0cc6173404085b50ba613ec50f40159b02001e004800102660054557808f003e0c74006803b002202ac0039241156d001e000813300a20054557808f003e00ec00880090102163c003883d156101460048015155e023c00f831d118612b42198051156e1d4c038c11d03b901460048015155e023c00f803b00220c7400680ab000220ec698403b80a2288c01d8015155e023c00f8009063a2ac4048911880a30054557808f003e0024461831d00022954394805108fa171c0388753099e06f40ba899c80e300545578ab1000204cc01d830b010200c455b8efb1569014600a8aaf011e007c00495a70796295418e800d0cc640ac46180811ade22dc2cd88e713fe071c26682a704d62e3409c403b802a2abc047801f0012230c24c800320de11e45ed8de11ade166c01d827308ae27fc11d84b9038e3c1482e403b80120054557808f003e000c3188bd28073000400f808f0651008e1aa92bd010e4464011403380120ecc1b891bd1b7100860458132802b2ac4004801500422dd44618b39186a2f6c0d180330c2e479c008403394b200242c78b808043005400f80330072004401d883d004100ee00483b300761d4c5a68381009a065201cc01b1da900860198021003e005400081332536) (ReplayFast.packedGroup 6 0x17c3c080030092147c43f832708321bd427c884b1cfa341448f87bf05dd002e08c806f001607c602480bb808e032400485a913dd002e0378119007616ec04781e500660c0c06a80db117e002c40980730162466a005c0db117e023c037811903ca00cc18181170f02044c4e380570176002c01541c9979200ea02cc86f10e621c402b8533022a0164067c1c902d2055c38e818d0292033c0a7800c8233035414f811883df00ec00486ad042907a60a8877683cf05340b941e58232014425d8a5283c7055c00640f3864a0e5c07941e180ae032469d41dd81aa205200ec22b0039076e1bf803083af022c751803a83ab00ac01d8e8d008d07460d98056836306c402b41cd812a34ea0e2c73102b106be0b481ae837f31e401d41bd8cc2160a0ddc9010a6506e665b802a836f2fb401d41b39cba00ea0d8c0c91c3106be0a9806a834f10a47888c1d2c3a0d341a883a91a8d068e2da819f8cc63ae4023419d872a00c20cdcc29007503160b995150019024e298805d0a6611440ac889707f6050402b85f309ee00340a180930282031429984510715055618c84291759040e214831319f9001e30c8046800b00143c080ed003e4fdc0ba8b21178205540cd800702ea214495581031455066e3c093f71782001c0ba801f062221449ef8b0f1042410c05089cd0c3a037c40e8f67111a077c2f985030dd5040e3c18102814f4dfc587400794022a9a002c005000e05d4590824315d9001e076800502ea048c0378783000e4c5c3af80eb0c4a2e9456940078f060014003817508f22a8c523839d1642029a003c005000e05d602b87830045001e0768311000e00143c0817503361b94118953b06de547449c925d112e31c41a08d0303d5066e076817506222c8498d8c9502c620744be896482eb4c6c5908c95161d055656b878315a503a601d8def008d02b637286e306220eacb1792df01d1001e9fb800581da1e0432387c90dc200d48db8483000a307400340358dc21f243bc8647062201bc31a8007103a13a405682bf02aa05d401a951c815b1b843e487790c8e0c442c9930f0a7e377c75d9649137e01945864007800e02b46c68c5a83330a1411a87790efe00643d0859302e90656077884c8327199433482ea821316a4364907d021103b6076803283231444028838300c5062e37282310399060630f951a814701a4481400581460012099c8bf026505fe31b868a82ef18dc6fb41758c6e153a0b2c63702c9003632e800c82e7195400641718cb200320afc15f001905be33d800c82db19fc00641698d0600320b3c64b0019055e0ab800c82bb057400641598cfa00320a9c681001905462a5800c829f1534006414d8a8a00320a4cce7001905062e0800c827f21ec0018b48827b20ac43d80031e9d04c62338130827711e422b4137876240f2052c0a51cf5031e06c80c6820f01a40834135926211ba099c4330d6d04be82a8714825722fc324412990320be2093c5651d1104961dd890482431b84310411d905e0c1a08dc28f08790466b158046822f53fc0114113ac5200e2086d61f00ad0416a2d853082074b3402b410198ea023a07fcfad004503de297800281e70e6403140f18c36000a077c0ed0726209414f8a9a81db2964a50829e81cf2c5422240e59b220142000c0010885038e000813481b700049b440d78002221a06ac00103e9032600088d4818b000429540c38002030a060c0011e5102ee0008176816f000468f40b580021bea013c001004d02ce00095288163000480340af800209a2056c001260102ae00095868133000404c40a58002500204fc0012955025e000949e812b0004a0f40938002518a048c0012909023e000936c811700049e5408780024e42041c001195501ee00091e280ef000448740738002235a038c00107a5018e0008a4c80bf00044c3405d80022aa202dc0011191015e0008afc80a3000453f404980022c0a023c001157500f600086328077000456c403980022b2a019c00114cd00c60008a308057000457b402580021d52011c00115dd0086000875a803f000458d401b8e8a29c200ac3b50e3d004655187451535003e00092cf14fe0cec554400b80022aec56589c315dd002600089b6800f000446540038002000a002c779087a1dda001c005001a21ac00140058002006c3a588670002000e58189432ce20004a568b028003211c004800f000a001c000853122c60752000c00b0006000401187f08017005400380050dc2003c05d8424800f003c00a800501760134004801f000a003c00584650016001c11c8c9500224fdc6694011801e005400489d7177d002e11c800b001a002401888c100223bac6fe401f8ac2007c0ca8c08803f003c00a8005017627da005c0150b82003c01083110016007c40e40218002006c00880230041007e00280150012003c1df810312c9002e0078015000a02ec6a48008800b0054002800d0b8200ca002c009002a00040998005003e2dd459c800b004a08e40154005800a0142019c0050036002418e801f002a004456a800f0002094c73e87ad0d6a00e4958803309ee48b4aa88d4480730054004800f077e01a4b2e80411e8a134a019c015001e4df400092d91935008e3498005001202bc14e807b0071001637e8005047a1d5c004800f095a007c05785630dfa4e5c008803118cd)) (q (ReplayFast.packedGroup 6 0x2e2008c00f06220de402780eb003e18744e682b7002248741b94011803e037c00789cd0c3a0adc5fb843b1ece0554088804f01d60c441aa8379064a08f40a68201074617cc490850311d2027405e80fd031e05940378010803f0174007831106f200c41cd8063021a007c7b3806b01c20d3200fc379001e0174018839b00c605340868bf7024e0de4007805d00620e6c031814d021a2fdc02780eb262e0c44012807d112e019cb4f80570056008c2b4856f003e059c40e889506e2139c45741678f5e254c298402588520a241bc800f00ba00c41cd8063009e03ac98b810d062203ac1b89199009a009413b40938622053440e404f801e0c441bc8047012601bc0278063029a20740b380ad00760024045802b0b7637d20b3c093001e013c031806f008e00ec03685bb02ce4484041416786f2003c0698311021a2fdc1b9836f035a497c01e89bc829b058c2a080d384460c6a027c06f008e0174007831106f208f41cd804f004200c430e80df139a034c15b820717ee077c0c5803b103a00ac2dd8519029a5d3c2fa414d8bbe342a049c0930075050e02d8894821b10e4b8540938a620174007883d00221a94014806d02aa06ea008c05d06f2004406f80310736018c06f814102b200f404c84f7018a00343ce87d718e100460a08159001e0c441bc834d014617cc2148f6709ee15cc00681730356239c11d92e70125003e008800f02f614c2007c011001e00ec047800902ce37b4037400f801e04342a080df00362fdc2f981a91ece140c7a280eb06f20d3c10080bd02860fec0a68051016a14cc1ab817b0a6201bc43c83d88353003c086854101be006c5fb85f309ee00240b38379029a441c44b8f450ae6136c0bd801100d614c401d804700de16ec7718191996e070c015401b88720f02008c01b002105ee0078379029a05ec1bc800f029a017401d8e810a6505ee44c8cff02ce006c542887318d5059e0648801070e091a0a6c42922fd006e1c3801b14f10046008805c821b0644592805c81ef02c440a40538b7634ec29880c308461ccc299400b82465bfc0a0815901ee002c5b884230922228c614869302e60534086400b8246059c451849100a65bfc0ac88970282002c0bd969f0f42055c0f1814f0a1105ee09188a30ff2229414f919082cf5bfc0ac814102461a4c34d817302e204340ac81412d3e05ec27b85f2821b45cc56b4053adfe05640a081711132048c45188a507161fe424881572d3e431439f810d27bd002e22496ff01ee014c0ac889902461a4c45187f90922021c23695e70016074a07bc15902822264091805b112a22441fd81670d26228c40680f7092203bc179841b269e309a0b3c891112a0aec0b98171173630c2029c1590282112444c812300a61244451869302e206a49f08127807a17ba029c1590282021c1808b5f096a00f42f7805304521f8c0b885930019046620e831306a20d341dd8d471c7101f67a2873900f9045e40c86e90dce1fea089d7a9018a0d4a082c00d02e606ac71b40db883a05ac2578301007e05746d640d7829e1b9c3bb40cb8196381407140cb90321b9c0af83f681372f24299405982d6053493f800d02e606ac02c4079819607d408281db0232045c0f280db00f200e404d808701ae050444b8b7101f6015c370814d0eee0034386817281f7426c29940d783ea041408c81db022e026c04385331fee079204dc119008e16a40fa81050cc200ec004858280f307d408281190196076c0238e5b013601e408c80db022e07940238e5b02a605a403586e102d6038c29980d71ca5038e14394fd0602059caeb40d783ca04640238e5b02a605a403586e10f5a1b2c0e485328137032c0fa81db022e036c04d81f5020a0464023807981c601e4997802281371734043816b0136225c5b8814d0aee049c28340cb83ea3bac08281db0232011c08b80db0056082c2998423038a0204089808710f60464019805f01f604440f280d7047a036c24c8661041a1edc39a85a905422f34108861903e616e478a80cb0412100c27984b70a6908463db91ee841b1edc39a875d02ea334a0e2c1190056045c06d812d112e071407141f38c321edc39a85b90bae203c6c086a103e5082e08c802b211e0792104c8d30fb21e7a0fac06f0232076c08b80db0482044c33180470c3216d46fc802283b7076c08c81f100dd00563e480150c8d07ce78a87050e06087c28b41db9dd6041408c800303ca00cc07d80db03b607cc350869f03ea156c47741f5823200cc024800300be082433c867703e9082608c803300925154001805f10fa1e5c3cc81fd827a212a0f9c0470b520124001805f027a1b1c33b81f303eb301c42541f3800607a2046c7bf011907a62ad8f49011a227a0edc049027a0124088849903b61a8434f88f30f7e119c7ae41db8006044424c855b1e92227c3de88f282d71b843e581e882431ddc0a6806a822f002c07dc1e512c2076c0194059807e0a2c090402781f603e4013400b81b6046400581050932035c11e81e501aa045c0198eeb007607d402c81f32bea3b7c0b541f380b2156a0b5c0db0232002c082849901ae08f40f280d5022e00cc775803b03ea0164057830300be1e0447781fd02d620542de85bf11a207cc379416b82221264058811502d623cc06480090d9107f608c81f78b52011a0fac0af008e) (q (ReplayFast.packedGroup 6 0x3e4402284a3094a103c1ff87e50fce1af427e8535008d02b6027809d016e000402e805b01421a5c07887b70056468c028845b062202540bb88a311b61124299931b034e3d4404983ab040e1e848e240a9883605a40a992af1e61028e365804b02d2106a050d26b02d2054c7b38f30813b0004073404f816e0744091809d009e048c05b848f0301013e590805b000202040278195012710a4449404f809e3b8c2ba809316420004040819500d60ae418991c506f22cba027cb21000202040278194813b02dc85f8d131002227a049c0b7000249a2033c8ef11ca212c37c84fd2119012e08a81208023055c38e4005ace65874860400180ce0004002801101da012c299802300de035401586cf060a21e40eb4001800a0044076806700ba012c29983fd000201e41c78063019202bc0238009012616a40ba849f0d910006008804b00ce14cc011805d000a03b400086cd100602c436a86d30f9202840b080a303f226941248449041e4d1c4c48f030139028e064803b0dfa01bc04189890a1a002478740a18a6603b41fe80a30dfa017c028914d141e3afc11080f9007500060338005002203b402580d50142000204ec09d10360dda049c6e10f9203b4182822b012626244d78f090efd028602e853307fa028c37e8305004601bc19c832f00c6020c0f680930141028e2268f928143008c182805d07fa0cbc0fd8f8b03ee02bc02b81750192017402f80a10fea1fac24e87b303261b1a050c05702ea032402e805f0946103c06687eb008e00243d981088003019c0028011009601bc299803b011e16ec000409380de21e43e486e102c2262404e881b02c612c40f5934704f20b4a03dc09d0d19012e0258163102e0044037807b00ce00ec0238e8d00561f2403e8f09175d01f64c487c9044a008438f407b802201bc03d806703a901ee02580090022058c00280ed00de03543d2806700ba008c01d80c9008e015c05888751e5e018c112807b006201f440d85b1102e01bc40a8ba51e1e0c0c075850d1c4a014203ec08f0202314203dc5a9179600ea025c011000a03b403780d50012019c02e8047007603242d48e8d00561e9403e804b0d9201bc43a80570dc21f243658bf7073e01445bb831f058600ec0da81c10062323c03d8f0909b61ddc63e85f280f71b843e4898900f61c7c11a825f1c7e03ac09c85e901ba0cac276407d81da0de403c838f0106278a025c0c900461bf43d2804b06320e7c72f848300ae1b943718f2f09b2560c0418376809700ec0478051060601bc2dd85a90046017c2e68d650d92070407b8b77063e1344787850d1312083c87885db093603e4025407182ae0fca008c005002201f403880950282024c02e88db0a65027629080a9103901d627b80c480e329ac2988aad17622b72033c009000a01c2008c095016e016c03e807502b22fdc3438011097e0ab403388711bfa5bfc3d6889d251e1b845ce407580fa016c05b8095000a01d425f8891022a061c0be85f309ee098c04981bb00b9024e004807080eb0024002807480fb016c05b8009012a0014260807583c201c6077802480cf017429980c9120100d62f984f7001900961ed870b10a1006600c85f2803f02bc964401b9bbe26e200cc00d214205c2007c72d10a22c5c41080fe800b02bc0078005259100460088aa712922a7a008c01115ae482c5454011982a2524a59400f80ba003c0088b53003210a44458047003e01bc01d80350035007e299853108a221cc0cd4019801e004402389cd00620c4402e8fcd023e225cb4f8e9301c20302008c057001e0c4400883ab0076011c727802b015a20740498021098d00560e685308023011c018805d01925ca2007c00f16a6017402d8011002a1984074806e802b037c5a98051007600642148439111614cc02380150be604a400f4015902e1504031802117660054015401f80de2ddc00dce8d0055006644b806f01be00ec2dd80c9008e00242d480190036206c7a285f309ee136c0c8401b808e1e04287896300c50066023806f007616ec01281b88023017400c8661002200c200cc00f16a6016c02e8005003214cc028844b0062070461c969f112e03840608e9309be049a00cc429062631c40ad969f0f461e8411481cf01c201c40c686b90402058c01e87d6801f05d402e800f17ee006406f801b00c60bb464a8d05008d0066018800f0cc20174008ce13008d003e0078531016205d402b805d000a0b8400f806f007616ec047887500a2017c02380af1c9e00ac66987ad0f6a1ecc00883fb08523d9c05a85330aaa112c00c87ff102900660a3814507fe23ba008c0df112e004440b881b02c6150467e801903b2008467740118be600442b98e9309b601ac03d9294804b037c18981030a1e028c90e80211d06081a00fc00f0a6201bc02881b7006100468f685530be5003e02b886f00a206fc02e400586f2003c008801f000a009405c404f8852050a012c685007a034c2444005803e1a14007831106f2187406f89cd000a053410085f30a0658bc05e81830272095c0634005801e187418880df06f23df40ef881d001e007c18880df06f23df4010818b192a1874034921d1a8e00440f68067028201d41b78449182a02dc15f8005022a386a002c325274200146f280a129c1007e008800f06220de47b389cd069a0d2c070806b040a) (ReplayFast.packedGroup 6 0x4011800f00de16d401780a7098a00ac01d91010a65003e012802300720204019800d00c600540288531005e00ec0648091231200c4014807500ee003a014c5b30606198c72d85b900523c3a017c0250066003402b8063003b3cbc0114015801600340318c950046005401b80d5006607e400e817501621bca00ec0011bc222fc23c88b50b3601bc44c800d216e204c03081371a4a00e48028030802b002c29881d1001614c400a8311001a00041328d47013a14cc4398433011a00ac3db86ed00750056005803b001600cc011800d00c600547978056802b0354005800d01220c640218021008e00742d486e11f6200e47e6862a801b003404780950146022a009c03100da2df2006c00b001a004c05285308027002c00a802b0362002c01d801500561edc064801300b65aa4299400d8016008c00a802b0d9e00ec028800d00ae00bc298806f0b7621d401b80330606077201bc00b000210cc061402f8016005401581b1001b002c0288023002a00ac367803b000200bc298806f102613142dd8081001900be44c800b002a00ac01d80c90026016c059401d801600ac01d8001008e04b401c80c9137500560058015014a14c40f08015014a002c2988001005a00ec01b801d009e012c1418140803b00041d78009005a08ac02680d3007a058c5bb845b135a37ec0168d79003a1c440174037802a000400486e100160294298802d0a660324011807b007100a6005805f10e2198c40a887109ae18e200ac00b0192008c01d80010052015c00a806f006e03b406a80528053002c028803b00fa14c402280650052019c04d40298016044402385a9019200ec00084990b7621c4afa80a91aca07ba013c027005102a6438813080cb002c023803b0072396c02d809a808b01f400580510a6200ec01880f500ca00245d2804480cb002c01d90c7007100fe0058cd3008d003eae5802a801700fc000800b004a04cc2198bc5117e01bc007817f00ca06140cb83790499003e01f80010016009409580a906f2003c00080a9074e2f045e28bf705720ad449c8433117e45c4267953b215610bc40c855306a100fe000800b004a04cc5e2806f077602a40bf8001001600945e288bf17820eec097847b08fa00fc23984331686062440c96f91dc636ec3e888b2815300044f88bc0804b03b406a802501e6074a053c001099e45c445f806f0f921b847f181992bf600fa012c00b004a02960008de1117e11e445a80a312ba000445f83af08f2378445a859b216e1f4449789ff034a04bc1b88e61099232643be856716e1028e00083af1bc208ac25c407d8002133c8b888bf0f921b842628fe3007e165c03e8dba804b01e4012408d874e0c4405280a88017002c68e404f8002012c5bb847708ea11ac017403d82b200f200ed32d0d1a007423b846a808b056402d803d807a013a012cb210049002e00581232e622084022400b810e029c05180ff1456002c64a8cf3148d002e04380a7014603fc005800104ca4fc4219970b040202345758ef9010203845fb969e815b351c06882070dce01a43be817f029d0296052893119d1029e00084330016273407340a38e7e002c000808704ca10cc05180a9014e04b400040a9874e0c4405289310342571497d40a58dc2351c702801b05e9028e39f800b010e00049f882650402042c053409d800211b48c7408da6364c5c23b8260810f0354057832c80f708ac4398bff113e11243d6801d0e4e03ac28690ad1ca22ac2025c001242208ac00e881b01b23c04990802f0d1a0a0426d8bf72665011639f832c80870004211846d13660c647898f51231e0a3408d815d02ae057c0a4803f022a01ac37387770b360112017c81b0dc201ea005c00b14f202340218a8e8017039c017808d001500be025808701ce00041de8433277a037c0e58117025a00bc7a28fbf1a8e008494487a31e121df2017c001029604b44fa802e811b0004025808d013a035414f8ab4813b012c0008087011b579c073408780f22fea03bc11500021b84043816b02a6038c03540758002108c06740718002108c18980a1002205a40a9806b050e3d4471c84b51c01019e0ac801080b7019c008c0010846016cb4f80110291019e000842302d2054c08a806b050e0bdc0ff80ca80b7000421188972d3e078c0a781510eda0c7c180918e809701b4025400b814a091cab884610015013e0a085ed00ea17ba025c0af202a47ec428400d8a6621e45c14001813a011c04e800d00de000401c8937007501160a981e6801b0274006802b00460114000803900ba017c027805b016e0204ad3803b019216cc0098e8501421474019911b023a24cc22c8066801b027402786e1008a008c02e805b016e000402588a5195211240558533063201dc44f887100e21f343e5803f02ba23741f983f902924abc3b98153001901de01c8805033e02a2025c09d0191011604e8023000200e402780b70f5a1edc0568045006600ac03c8077008e020c30c90ed0a1a025401d80c920b1011605b805b009e02743d687b700561b840388001007201740408045009501c64388873014614ca025c04f013a02dc3db802b0dc21eb4000803900ba2f5c028808d08921144299831903461b2c025842d00e1023605b80951145011601987bf0f7a017c34b889b0d422274054808d11ca14cc46f83fd21aa)))) (q (q (ReplayFast.packedGroup 5 0xa020c0410005016603f800280ab05e40014053820e000a027d6070005012e04c80028093579c001404581c2000a021c0df000500fe19f8002807b0c4c0014037884e000a019c3bb000500be00180df0a820046001807f0dc2005c0bc812502da004200ac0af002a0cb200fc141003d00460018f45029e00442188104803f116c001401782821b84034816f00b10046001814f022500166f58003810e002c001805d006604fc0114003810e002c0118017010e002c0118791000601e400886fd06f214c404a8005003e018c04180d3008e02bc0f0804d19a6341437087ad05c601541364005810e00ec04a85310016008c001807900220de4019849901aa04440f08e7d0dc21eb4002802101221c7c2368c19026a3b34291962e800b0d5402f800b047a00141d24011810e00a4008402d817601ba012c0250a61000e0438003005300040374027a46e00e2008c087002100963db8e7d0075007eae3819d006500160028922802705b40b7806a801f16ec35280128007007c01980230016000c09f805c800702bc0014005801e02240fe4003803e00cc011801500220254064853100161e44790800f00be022409e884b000600140284003800607a2000c00103e100760019136803700042e440158002027a008c001012d003e001851e801b000c738400b80020122003c0010006039c01180490f2200e404f8cc0800b000400180490f2252c443f853307f60004024802d000a018ca168056800b0e7c0a48f13051e006ca2f4003800600060028001006e0252000c00101160012000c0050246001c018800d0002002c45f9171011e0ec423c813b038e0212005c0950009001e0028123000e00e40198023012a0034002812300c6000445f8f2f00e5001e0028123006600340318ca70045001600580c9000e001401b8001001e002c298827d0a660054072400f800e00dc006800b192a05d402b85310f6200fa002c00b01920054003800b000210cc06180b3000a001c00680010626003c050801100e222240d78169077a42a410180ad18c9003e003800b0002001401c8081001a198c2da800f017e175c9bf8609252642a408a817f269202b2007c0010866030c298869710e200e43318275023100160038037001602c402b81750046005402880070a6203ec0068c950102000421983130de607b4854834b06a2587460e84b5021e00140494007801a000401280630066001c00788bf003a01ca007c0250a62001c019801500a2003406a8023005e024401d806710e216ec098800f00121b4c36a803b10e257d4013400f80ce21c46be4007804a00e40038025007200cc006801500a2) (ReplayFast.packedGroup 3 0x2c01680150002005400580230052005400c800b000e14c400280031dd602ac7238019002a001c01d800300ba00140288531002235cc0184011803200f4370804300c2004c01b83e716a9001e003800b002a14cc011802500320504019802f00b200440268017008a0154020806b007e035c17b804f0e2609da014c01d00710096adb805c80330054014800b002a009401540058282007c032805b000a017c371816f02da057c029806a80170054005400380b2000a002c141000a016c02f86e302be0062009c0530026050401a4065807a050440e400381b6000a031cdd700050186287800280bf154c001405baa76)) (q (ReplayFast.packedGroup 2 0xc02880090a62012400740038016005400480030042001c01180050032131c03140098032005400580470a62008c370801d0b5200e40a0803b001239f43d6801b037a012a003c015000e14c40058015007249140114007802a000400a85310032005401d8533003e2f240284005807219ac0064003802a) (q (ReplayFast.packedGroup 1 0x14c400a81b30006005402b4003802a002c01680150016008c3c885310012009c00a800b00063bac004853100761a9400280ab2441001600a80070076) (ReplayFast.packedGroup 0 0x3002a0002001c06f002a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477597 : (runProg 6 (evenMask 217) (s2477597,get4 s2477597 0) p2477597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h56 h64 h100 h107 h112 h114 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477597 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2919 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z4001 u114 114),Z873,Z873⟩,Z1485,(R Z2196 u171 171)⟩,⟨⟨(R u71 Z310 71),(R (R Z3181 u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4075,Z1034,Z1034⟩,Z1572,Z2363⟩,⟨⟨Z498,Z3424,Z498,Z498⟩,⟨Z1216,Z4161,Z1216,Z1216⟩,Z1718,Z2610⟩,⟨⟨(R u70 Z670 70),Z3928,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1379,(R u7 Z1971 7),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2948 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z4019,Z921,Z921⟩,Z1510,Z2238⟩,⟨⟨(R u1 Z373 1),(R (R Z3233 u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4093,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1608 u160 160),(R u48 Z2392 48)⟩,⟨⟨Z554,Z3581,Z554,Z554⟩,(R u121 Z1261 121),Z1769,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R u48 Z2016 48),Z2787⟩⟩,⟨⟨⟨Z141,(R u57 Z3013 57),Z141,Z141⟩,⟨Z958,Z4037,Z958,Z958⟩,Z1530,Z2303⟩,⟨⟨Z424,Z3297,Z424,Z424⟩,⟨(R u7 Z1120 7),(R Z4113 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1628,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,Z1306,Z1883,(R u56 Z2659 56)⟩,⟨⟨(R u48 Z758 48),(R Z3965 u114 114),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1415,(R u121 Z2096 121),Z2817⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3101 u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z989,(R Z4056 u114 114),Z989,Z989⟩,Z1547,Z2329⟩,⟨⟨Z466,Z3352,Z466,Z466⟩,⟨Z1158,Z4134,Z1158,Z1158⟩,(R u65 Z1676 65),(R u121 Z2525 121)⟩,⟨⟨(R Z627 u69 69),Z3910,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1349,(R u6 Z1925 6),Z2710⟩,⟨⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2147,(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2923 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z895 u114 114),Z4005,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1490,Z2226⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3198,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,Z1578,(R Z2376 u112 112)⟩,⟨⟨(R Z522 u107 107),Z3446,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1226 57),(R Z1744 u114 114),(R Z2619 u179 179)⟩,⟨⟨(R u70 Z677 70),Z3934,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1383,(R u71 Z1988 71),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2952 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4023,Z931,Z931⟩,Z1514,(R u48 Z2242 48)⟩,⟨⟨(R u1 Z383 1),(R Z3237 u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4099,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1613 u64 64) u160 160),Z2399⟩,⟨⟨Z560,Z3613,Z560,Z560⟩,Z1281,(R (R Z1797 u100 100) u107 107),Z2647⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R u56 (R u48 Z2028 48) 56),(R (R Z2802 u114 114) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R Z3073 u64 64) u188 188),Z164,Z164⟩,⟨(R Z973 u148 148),Z4042,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1534,Z2309⟩,⟨⟨Z437,(R (R Z3315 u112 112) u120 120),Z437,Z437⟩,⟨(R u7 Z1129 7),Z4118,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1636,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,Z1316,Z1890,Z2663⟩,⟨⟨Z777,Z3969,Z777,Z777⟩,Z1419,(R u121 Z2109 121),Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3110 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4061,Z995,Z995⟩,Z1553,(R u48 Z2333 48)⟩,⟨⟨Z473,Z3375,Z473,Z473⟩,⟨(R u56 Z1176 56),Z4139,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u65 Z1684 65),(R u121 Z2532 121)⟩,⟨⟨(R Z632 u69 69),Z3914,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1359,(R u70 Z1941 70),Z2732⟩,⟨⟨(R u65 Z837 65),Z3987,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,Z2158,(R u56 Z2875 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4011,Z900,Z900⟩,Z1494,(R u48 Z2230 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1583,(R Z2381 u112 112)⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,(R u121 Z1246 121),Z1748,Z2626⟩,⟨⟨(R u7 Z691 7),Z3938,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1387,(R u71 Z1997 71),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2956 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z4029,Z939,Z939⟩,Z1519,(R (R (R Z2271 u100 100) u107 107) u112 112)⟩,⟨⟨(R u65 Z403 65),Z3257,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),(R (R Z4103 u100 100) u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1617,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z566,Z3645,Z566,Z566⟩,(R Z1292 u154 154),(R Z1823 u164 164),Z2651⟩,⟨⟨(R u71 Z732 71),(R Z3955 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1407,Z2064,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3077 u64 64) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u148 148),Z4047,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1538,Z2317⟩,⟨⟨Z450,Z3319,Z450,Z450⟩,⟨(R u71 Z1144 71),(R Z4123 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1640,(R u57 Z2493 57)⟩,⟨⟨Z610,Z3902,Z610,Z610⟩,(R Z1320 u122 122),(R Z1901 u69 69),Z2667⟩,⟨⟨(R Z791 u112 112),Z3975,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1423,Z2135,Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3117 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,(R Z4065 u100 100),Z1000,Z1000⟩,Z1563,(R u48 Z2340 48)⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,⟨Z1190,(R Z4151 u114 114),Z1190,Z1190⟩,Z1696,(R Z2562 u178 178)⟩,⟨⟨(R u6 Z647 6),Z3918,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1371 u123 123),(R u70 Z1949 70),Z2739⟩,⟨⟨Z849,(R Z3991 u100 100),Z849,Z849⟩,(R Z1476 u125 125),(R Z2167 u122 122),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2943 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z4015,Z907,Z907⟩,Z1500,(R u48 Z2234 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z4089,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1587,(R u48 Z2387 48)⟩,⟨⟨(R Z550 u140 140),Z3519,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u121 Z1255 121),Z1754,Z2633⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u71 Z2003 71),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3003 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z4033,Z949,Z949⟩,Z1525,(R Z2297 u173 173)⟩,⟨⟨(R u65 Z411 65),(R Z3262 u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),(R Z4108 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1622,(R u48 Z2436 48)⟩,⟨⟨Z574,Z3773,Z574,Z574⟩,Z1296,(R Z1876 u5 5),Z2655⟩,⟨⟨(R u48 Z749 48),(R Z3959 u107 107),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1411,(R u57 Z2074 57),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3097,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,(R Z4051 u100 100),Z981,Z981⟩,Z1543,(R Z2325 u125 125)⟩,⟨⟨Z457,Z3325,Z457,Z457⟩,⟨(R u71 Z1152 71),(R Z4129 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1661 u161 161),(R u57 Z2502 57)⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,(R Z1344 u155 155),(R u6 Z1920 6),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u157 157),(R Z2141 u170 170),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3124 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,(R Z4070 u114 114),Z1004,Z1004⟩,Z1567,(R u48 Z2345 48)⟩,⟨⟨Z490,Z3413,Z490,Z490⟩,⟨(R Z1212 u120 120),Z4156,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1705,(R Z2566 u178 178)⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,Z1958,(R Z2748 u125 125)⟩,⟨⟨Z860,(R Z3995 u107 107),Z860,Z860⟩,(R Z1480 u125 125),(R Z2192 u171 171),(R u57 Z2915 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2920 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,(R Z4002 u114 114),Z876,Z876⟩,Z1486,Z2223⟩,⟨⟨(R u71 Z311 71),(R (R Z3182 u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4076,Z1035,Z1035⟩,Z1573,Z2365⟩,⟨⟨Z503,Z3425,Z503,Z503⟩,⟨(R u57 Z1220 57),Z4165,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1724,(R Z2615 u179 179)⟩,⟨⟨(R u70 Z673 70),Z3929,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u7 Z1976 7),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2949 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,(R Z4020 u100 100),Z926,Z926⟩,Z1511,Z2239⟩,⟨⟨(R u1 Z376 1),(R (R Z3234 u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),(R Z4095 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1609 u64 64) u160 160),Z2393⟩,⟨⟨Z555,Z3582,Z555,Z555⟩,Z1263,Z1784,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1399,(R u56 (R u48 Z2019 48) 56),Z2788⟩⟩,⟨⟨⟨Z161,(R u57 Z3014 57),Z161,Z161⟩,⟨Z962,(R Z4038 u107 107),Z962,Z962⟩,Z1531,Z2304⟩,⟨⟨Z425,Z3303,Z425,Z425⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1629,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,Z1307,Z1884,(R u56 Z2660 56)⟩,⟨⟨Z760,(R Z3966 u114 114),Z760,Z760⟩,Z1416,(R u121 Z2098 121),Z2820⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3102 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z4057,Z990,Z990⟩,Z1549,(R u48 Z2330 48)⟩,⟨⟨Z468,Z3353,Z468,Z468⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,(R u65 Z1679 65),(R u121 Z2528 121)⟩,⟨⟨(R Z628 u69 69),Z3911,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1350,(R u70 Z1935 70),Z2727⟩,⟨⟨(R u65 Z832 65),Z3984,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,Z2150,(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2924 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z896 u114 114),Z4006,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1491,Z2227⟩,⟨⟨Z315,Z3199,Z315,Z315⟩,⟨Z1043,(R Z4080 u107 107),Z1043,Z1043⟩,Z1579,(R Z2377 u112 112)⟩,⟨⟨(R Z524 u107 107),Z3469,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1229 57),(R (R Z1745 u100 100) u114 114),Z2621⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1384,(R u71 Z1991 71),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2953 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,(R Z4025 u114 114),Z933,Z933⟩,Z1516,Z2243⟩,⟨⟨(R u65 Z396 65),Z3245,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4100,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1614,Z2401⟩,⟨⟨Z562,Z3632,Z562,Z562⟩,Z1283,Z1800,(R u56 Z2648 56)⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,(R (R Z2061 u112 112) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨⟨Z188,(R (R Z3074 u64 64) u188 188),Z188,Z188⟩,⟨(R Z974 u148 148),Z4043,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1535,Z2311⟩,⟨⟨Z440,(R (R Z3316 u112 112) u120 120),Z440,Z440⟩,⟨(R u7 Z1130 7),Z4120,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1637,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),Z1892,(R u56 Z2664 56)⟩,⟨⟨(R Z787 u112 112),Z3970,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1420,(R Z2112 u107 107),Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3111 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z4062,Z996,Z996⟩,Z1555,Z2335⟩,⟨⟨Z474,Z3376,Z474,Z474⟩,⟨(R u56 Z1178 56),(R Z4147 u114 114),(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R u65 Z1685 65),(R Z2537 u114 114)⟩,⟨⟨Z633,(R Z3915 u100 100),Z633,Z633⟩,Z1362,(R u70 Z1944 70),Z2733⟩,⟨⟨Z840,Z3988,Z840,Z840⟩,Z1466,Z2161,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4012,Z902,Z902⟩,Z1496,Z2231⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1584,Z2382⟩,⟨⟨Z532,Z3500,Z532,Z532⟩,(R u121 Z1249 121),Z1749,Z2627⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1388,(R u71 Z1999 71),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3000 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4030,Z942,Z942⟩,Z1520,(R (R (R Z2274 u100 100) u107 107) u112 112)⟩,⟨⟨(R u65 Z405 65),(R (R Z3258 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),(R Z4104 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1619,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z568,Z3651,Z568,Z568⟩,(R Z1293 u154 154),(R Z1824 u164 164),(R u56 Z2652 56)⟩,⟨⟨Z735,(R Z3956 u100 100),Z735,Z735⟩,Z1408,(R u57 Z2067 57),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3078 u64 64) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z4048,Z978,Z978⟩,Z1539,Z2320⟩,⟨⟨Z451,Z3320,Z451,Z451⟩,⟨(R u71 Z1146 71),(R (R Z4125 u107 107) u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1644 1),(R u57 Z2496 57)⟩,⟨⟨Z612,Z3903,Z612,Z612⟩,(R Z1321 u122 122),(R Z1902 u69 69),Z2682⟩,⟨⟨Z792,Z3976,Z792,Z792⟩,Z1426,(R Z2138 u170 170),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3118 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4066,Z1001,Z1001⟩,Z1564,(R u48 Z2341 48)⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,⟨Z1191,(R Z4152 u114 114),Z1191,Z1191⟩,Z1698,(R Z2563 u178 178)⟩,⟨⟨(R u6 Z648 6),(R Z3919 u107 107),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1372 u123 123),(R u70 Z1950 70),Z2742⟩,⟨⟨Z854,(R Z3992 u100 100),Z854,Z854⟩,(R Z1477 u125 125),(R Z2168 u122 122),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2944 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4016,Z911,Z911⟩,Z1505,(R u48 Z2235 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3228,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z4090 u100 100),Z1057,Z1057⟩,Z1590,(R u48 Z2388 48)⟩,⟨⟨(R Z551 u140 140),Z3524,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u121 Z1257 121),Z1760,Z2636⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u71 Z2004 71),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3010 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4034,Z950,Z950⟩,Z1526,(R Z2299 u173 173)⟩,⟨⟨(R u65 Z412 65),(R (R Z3263 u123 123) u125 125),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),(R Z4110 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1623,(R u48 Z2439 48)⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,Z1298,Z1879,Z2656⟩,⟨⟨Z751,(R Z3960 u107 107),Z751,Z751⟩,Z1412,(R u57 Z2076 57),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3098,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,Z4052,Z984,Z984⟩,Z1544,(R Z2326 u125 125)⟩,⟨⟨Z459,Z3327,Z459,Z459⟩,⟨(R u71 Z1153 71),(R Z4130 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1670 65),(R u57 Z2503 57)⟩,⟨⟨Z619,Z3907,Z619,Z619⟩,(R Z1345 u155 155),(R u6 Z1921 6),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1453 u157 157),(R Z2143 u170 170),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3158,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z4071,Z1022,Z1022⟩,Z1569,Z2360⟩,⟨⟨Z493,Z3415,Z493,Z493⟩,⟨(R Z1213 u120 120),Z4157,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1707,(R Z2567 u178 178)⟩,⟨⟨(R u70 Z664 70),(R Z3925 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1376,(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z863,(R Z3996 u107 107),Z863,Z863⟩,Z1481,(R Z2193 u171 171),(R u57 Z2916 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2921 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4003,Z882,Z882⟩,Z1487,(R u48 Z2224 48)⟩,⟨⟨(R u71 Z312 71),(R Z3183 u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4077,Z1037,Z1037⟩,Z1575,Z2372⟩,⟨⟨Z506,Z3427,Z506,Z506⟩,⟨(R u57 Z1223 57),Z4166,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1742 u100 100) u114 114),(R Z2616 u179 179)⟩,⟨⟨(R u70 Z674 70),Z3930,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1381,(R u7 Z1977 7),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2950 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4021,Z928,Z928⟩,Z1512,(R u48 Z2240 48)⟩,⟨⟨(R u1 Z377 1),(R (R Z3235 u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4096,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1610 u64 64) u160 160),Z2394⟩,⟨⟨Z556,Z3603,Z556,Z556⟩,Z1269,(R (R Z1794 u100 100) u107 107),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1400,(R u48 Z2022 48),(R (R Z2800 u114 114) u120 120)⟩⟩,⟨⟨⟨Z162,(R u57 Z3015 57),Z162,Z162⟩,⟨Z963,Z4039,Z963,Z963⟩,Z1532,Z2306⟩,⟨⟨Z431,(R (R Z3311 u112 112) u120 120),Z431,Z431⟩,⟨(R u7 Z1126 7),(R Z4116 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1634,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z590,Z3895,Z590,Z590⟩,Z1309,Z1886,Z2661⟩,⟨⟨Z768,Z3967,Z768,Z768⟩,Z1417,(R u121 Z2100 121),Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3104 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4058,Z992,Z992⟩,Z1550,(R u48 Z2331 48)⟩,⟨⟨Z469,Z3372,Z469,Z469⟩,⟨(R u56 Z1170 56),Z4137,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u65 Z1681 65),(R u121 Z2529 121)⟩,⟨⟨(R Z630 u69 69),Z3912,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1353,(R u70 Z1938 70),Z2729⟩,⟨⟨(R u65 Z834 65),Z3985,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,Z2154,(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2925 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z897 u114 114),Z4009,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1492,(R u48 Z2228 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3200,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,Z1581,(R Z2378 u112 112)⟩,⟨⟨(R Z525 u107 107),Z3470,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 Z1231 57),Z1746,Z2623⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,Z1385,(R u71 Z1993 71),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2954 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4026,Z935,Z935⟩,Z1517,Z2265⟩,⟨⟨(R u65 Z399 65),Z3246,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4101,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1615,Z2422⟩,⟨⟨Z563,Z3635,Z563,Z563⟩,(R Z1290 u154 154),(R Z1820 u164 164),Z2649⟩,⟨⟨(R u71 Z729 71),Z3953,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2806⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3075 u64 64) u188 188),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z975 u148 148),Z4045,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1536,Z2313⟩,⟨⟨Z443,Z3317,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1638,Z2488⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),Z1895,(R u56 Z2665 56)⟩,⟨⟨(R Z789 u112 112),Z3973,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1421,Z2117,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3112 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4063,Z998,Z998⟩,Z1561,Z2337⟩,⟨⟨Z477,Z3378,Z477,Z477⟩,⟨(R u56 Z1181 56),(R Z4148 u114 114),(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1687,Z2557⟩,⟨⟨(R u6 Z635 6),(R Z3916 u100 100),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u70 Z1946 70),Z2736⟩,⟨⟨Z845,Z3989,Z845,Z845⟩,Z1468,(R Z2164 u122 122),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u57 Z2929 57) u185 185),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4013,Z903,Z903⟩,Z1497,Z2232⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1585,(R u48 Z2383 48)⟩,⟨⟨Z534,Z3505,Z534,Z534⟩,(R u121 Z1251 121),Z1751,Z2630⟩,⟨⟨(R u7 Z695 7),Z3941,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1389,(R u71 Z2000 71),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3001 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4031,Z945,Z945⟩,Z1522,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u65 Z408 65),(R (R Z3259 u123 123) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),(R (R Z4106 u100 100) u114 114),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1620,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,(R Z1294 u154 154),(R Z1825 u164 164),(R u56 Z2653 56)⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,Z1409,(R u57 Z2070 57),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3095,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z4049,Z979,Z979⟩,Z1540,(R Z2323 u125 125)⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u71 Z1148 71),(R Z4126 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1656 1),(R u57 Z2497 57)⟩,⟨⟨Z613,Z3904,Z613,Z613⟩,Z1322,Z1905,(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1428,(R Z2139 u170 170),Z2850⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3122 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z4067 u107 107),Z1002,Z1002⟩,Z1565,(R u48 Z2342 48)⟩,⟨⟨Z484,Z3386,Z484,Z484⟩,⟨Z1194,Z4153,Z1194,Z1194⟩,Z1701,(R Z2564 u178 178)⟩,⟨⟨(R u6 Z650 6),(R Z3920 u107 107),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1373 u123 123),(R u70 Z1951 70),Z2745⟩,⟨⟨Z856,Z3993,Z856,Z856⟩,(R Z1478 u125 125),(R Z2169 u122 122),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z35,Z35⟩,⟨Z913,Z4017,Z913,Z913⟩,Z1508,(R u48 Z2236 48)⟩,⟨⟨Z368,Z3231,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4091,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1595,(R u48 Z2389 48)⟩,⟨⟨(R Z552 u140 140),Z3545,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u121 Z1258 121),Z1763,Z2639⟩,⟨⟨(R Z709 u143 143),Z3945,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1393,Z2005,Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3011 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4035,Z951,Z951⟩,Z1528,(R Z2300 u173 173)⟩,⟨⟨Z417,Z3291,Z417,Z417⟩,⟨Z1105,(R Z4111 u100 100),Z1105,Z1105⟩,Z1625,(R u48 Z2442 48)⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,Z1301,Z1880,Z2657⟩,⟨⟨(R u48 Z752 48),Z3961,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1413,(R u57 Z2078 57),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3099 u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,(R Z4053 u107 107),Z986,Z986⟩,Z1545,(R Z2327 u125 125)⟩,⟨⟨Z460,Z3328,Z460,Z460⟩,⟨(R u71 Z1155 71),(R Z4131 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1673 65),(R u57 Z2506 57)⟩,⟨⟨Z622,Z3908,Z622,Z622⟩,(R Z1346 u155 155),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u65 Z826 65),Z3981,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1455,Z2144,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3179 u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4072,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1570,Z2361⟩,⟨⟨Z495,Z3417,Z495,Z495⟩,⟨(R Z1214 u120 120),Z4159,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1710,Z2594⟩,⟨⟨(R u70 Z667 70),(R Z3926 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1377,(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨Z866,Z3997,Z866,Z866⟩,Z1482,(R Z2194 u171 171),(R u57 Z2917 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2922 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u114 114),Z4004,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1488,Z2225⟩,⟨⟨(R u71 Z313 71),(R (R Z3184 u64 64) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z4078 u100 100),Z1039,Z1039⟩,Z1576,Z2374⟩,⟨⟨Z512,Z3443,Z512,Z512⟩,⟨(R u57 Z1225 57),Z4167,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1743 u100 100) u114 114),(R Z2618 u179 179)⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1382,(R u7 Z1978 7),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2951 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,(R Z4022 u107 107),Z929,Z929⟩,Z1513,(R u48 Z2241 48)⟩,⟨⟨(R u1 Z379 1),(R (R Z3236 u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4097,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1612 u64 64) u160 160),Z2395⟩,⟨⟨Z557,Z3610,Z557,Z557⟩,Z1280,(R (R Z1796 u100 100) u107 107),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1402,(R u56 (R u48 Z2025 48) 56),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨⟨Z163,Z3052,Z163,Z163⟩,⟨Z965,(R Z4041 u114 114),Z965,Z965⟩,Z1533,Z2307⟩,⟨⟨Z433,(R (R Z3314 u112 112) u120 120),Z433,Z433⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1635,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,Z1312,Z1889,Z2662⟩,⟨⟨Z771,Z3968,Z771,Z771⟩,Z1418,(R u121 Z2107 121),Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3106 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4060,Z993,Z993⟩,Z1552,(R u48 Z2332 48)⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,⟨(R u56 Z1172 56),Z4138,(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R u65 Z1682 65),(R u121 Z2531 121)⟩,⟨⟨(R Z631 u69 69),Z3913,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1356,(R u70 Z1940 70),Z2730⟩,⟨⟨(R u65 Z835 65),Z3986,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,Z2156,(R u56 Z2869 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4010,Z898,Z898⟩,Z1493,(R u48 Z2229 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3204,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,(R Z4083 u114 114),Z1048,Z1048⟩,Z1582,(R Z2379 u112 112)⟩,⟨⟨(R Z526 u107 107),Z3472,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1232 57),Z1747,Z2624⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,Z1386,(R u71 Z1994 71),Z2762⟩⟩,⟨⟨⟨Z88,(R u57 Z2955 57),Z88,Z88⟩,⟨Z937,Z4027,Z937,Z937⟩,Z1518,(R (R (R Z2270 u100 100) u107 107) u112 112)⟩,⟨⟨(R u65 Z402 65),Z3247,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),(R Z4102 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1616,Z2424⟩,⟨⟨Z564,Z3642,Z564,Z564⟩,(R Z1291 u154 154),(R Z1821 u164 164),Z2650⟩,⟨⟨(R u71 Z730 71),Z3954,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1406,(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3076 u188 188),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z976 u148 148),Z4046,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1537,Z2315⟩,⟨⟨Z448,Z3318,Z448,Z448⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1639,(R u57 Z2490 57)⟩,⟨⟨Z609,Z3901,Z609,Z609⟩,(R Z1319 u122 122),(R Z1900 u69 69),(R u56 Z2666 56)⟩,⟨⟨(R Z790 u112 112),Z3974,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1422,Z2126,Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3116 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4064,Z999,Z999⟩,Z1562,Z2339⟩,⟨⟨Z478,Z3382,Z478,Z478⟩,⟨Z1184,(R Z4150 u114 114),Z1184,Z1184⟩,Z1693,Z2560⟩,⟨⟨(R u6 Z644 6),Z3917,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1370 u123 123),(R u70 Z1947 70),Z2738⟩,⟨⟨Z847,Z3990,Z847,Z847⟩,Z1471,(R Z2166 u122 122),(R (R u56 Z2882 56) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2942 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4014,Z905,Z905⟩,Z1499,Z2233⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1586,(R u48 Z2385 48)⟩,⟨⟨Z538,Z3517,Z538,Z538⟩,(R u121 Z1252 121),Z1752,Z2632⟩,⟨⟨(R u7 Z700 7),Z3942,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,(R u71 Z2002 71),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3002 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4032,Z947,Z947⟩,Z1523,Z2276⟩,⟨⟨(R u65 Z409 65),(R (R Z3260 u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),(R Z4107 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1621,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z571,Z3756,Z571,Z571⟩,(R Z1295 u154 154),Z1852,(R u56 Z2654 56)⟩,⟨⟨(R u48 Z746 48),Z3958,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1410,(R u57 Z2072 57),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3096,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z4050,Z980,Z980⟩,Z1541,Z2324⟩,⟨⟨Z454,Z3323,Z454,Z454⟩,⟨(R u71 Z1150 71),(R Z4127 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1659 1),(R u57 Z2499 57)⟩,⟨⟨Z616,Z3905,Z616,Z616⟩,Z1328,(R u6 Z1918 6),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨(R u1 Z802 1),Z3978,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1450 u157 157),(R Z2140 u170 170),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z3123 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4068,Z1003,Z1003⟩,Z1566,(R u48 Z2343 48)⟩,⟨⟨Z487,Z3390,Z487,Z487⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z1704,(R Z2565 u178 178)⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1374 u123 123),Z1952,(R Z2747 u125 125)⟩,⟨⟨Z858,Z3994,Z858,Z858⟩,(R Z1479 u125 125),(R Z2191 u171 171),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2947 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4018,Z916,Z916⟩,Z1509,Z2237⟩,⟨⟨(R u1 Z370 1),(R (R Z3232 u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),(R Z4092 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1604,(R u48 Z2390 48)⟩,⟨⟨(R Z553 u140 140),Z3546,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u121 Z1260 121),Z1768,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,Z2011,Z2778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3012 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,(R Z4036 u100 100),Z952,Z952⟩,Z1529,(R Z2302 u173 173)⟩,⟨⟨Z421,Z3294,Z421,Z421⟩,⟨Z1110,(R Z4112 u100 100),Z1110,Z1110⟩,Z1626,(R u48 Z2450 48)⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,Z1303,Z1881,(R u56 Z2658 56)⟩,⟨⟨(R u48 Z755 48),Z3962,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1414,(R u57 Z2080 57),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3100 u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z4054,Z987,Z987⟩,Z1546,(R Z2328 u125 125)⟩,⟨⟨Z463,Z3351,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4133 u114 114),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1675 65),Z2511⟩,⟨⟨Z625,Z3909,Z625,Z625⟩,(R Z1347 u155 155),(R u6 Z1924 6),Z2707⟩,⟨⟨(R u65 Z828 65),Z3982,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,Z2145,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3180 u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4074,Z1032,Z1032⟩,Z1571,Z2362⟩,⟨⟨Z496,Z3422,Z496,Z496⟩,⟨(R Z1215 u120 120),Z4160,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1716,Z2607⟩,⟨⟨(R u70 Z668 70),Z3927,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1378,(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨Z872,Z3998,Z872,Z872⟩,Z1483,(R Z2195 u171 171),(R u57 Z2918 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477597 ok2477597)
