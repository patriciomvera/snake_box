import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2475850 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16980484285) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 14362402902) (lf 12416508041) (lf 12416508041)) (lf 106115691372719) (lf 8523604047)) (node (node (lf 401425) (lf 3490073) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 117659824472116) (lf 4228243499) (lf 4228243499)) (lf 56630687948871) (lf 1044961022799544484)) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 828761849185206420) (lf 138553095848026) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832771277) (lf 131407546245291)) (node (node (lf 4362346521) (lf 3408249) (lf 4362346521) (lf 4362346521)) (lf 855787295844221082) (lf 122060220711062) (lf 61030076833871))) (node (node (node (lf 565253) (lf 17114833089) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 196625) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 128655075131446) (lf 62126769446959) (lf 62126769446959)) (lf 14027382921) (lf 127008828350631)) (node (node (lf 1946378261) (lf 3227993) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841239) (lf 139653681234026) (lf 105015642841239) (lf 105015642841239)) (lf 14027448523) (lf 62129722712141)) (node (node (lf 11476967587) (lf 3383707) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 52232909905995) (lf 140203773485287))) (node (node (node (lf 630801) (lf 3195139) (lf 630801) (lf 630801)) (node (lf 129205167055019) (lf 15301640209) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3424565) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 15638257893)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 16174948557) (lf 110016824881924623227781164)) (node (node (lf 15369281699) (lf 14227767301) (lf 15369281699) (lf 15369281699)) (lf 139101174472861) (lf 122060489179290) (lf 13577312605488510992464))) (node (node (node (lf 253959) (lf 3293453) (lf 253959) (lf 253959)) (node (lf 11879686315) (lf 12482723864) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 59930430971941)) (node (node (lf 819742003734659206) (lf 3350935) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 1974505)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 6241820741) (lf 139104127590573)) (node (node (lf 12282290339) (lf 16912523388) (lf 12282290339) (lf 12282290339)) (lf 69823350956087) (lf 121510733455517) (lf 679987)))) (node (node (node (node (lf 286739) (lf 210015244632158) (lf 286739) (lf 286739)) (node (lf 15637880997) (lf 15301927012) (lf 15637880997) (lf 15637880997)) (lf 140200686117023) (lf 69825364451407)) (node (node (lf 1450129) (lf 3277083) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 128654940913716) (lf 7449600047) (lf 7449600047)) (lf 15503777987) (lf 61029942616163)) (node (node (lf 102814874558611) (lf 3391821) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339772796967) (lf 131956697071716) (lf 31339772796967) (lf 31339772796967)) (lf 15906611405) (lf 131407411962059)) (node (node (lf 1335331) (lf 3506553) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 5839167513) (lf 69826438291535))) (node (node (node (lf 1613957) (lf 16980582641) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 12214255633) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228145) (lf 6376005665)) (node (node (lf 12013756563) (lf 3162411) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 139650191573046) (lf 11879702701) (lf 11879702701)) (lf 15637979273) (lf 1044962122311188646)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (node (lf 828762948696850582) (lf 138555109113976) (lf 828762948696850582) (lf 828762948696850582)) (lf 16040714443) (lf 59930565189677)) (node (node (lf 12013854883) (lf 3506559) (lf 12013854883) (lf 12013854883)) (lf 106115557187757) (lf 12765570287955625000986) (lf 140203773485231))) (node (node (node (lf 630829) (lf 3293443) (lf 630829) (lf 630829)) (node (lf 1053944579064422562) (lf 15704342545) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 15772459235)) (node (node (lf 954862087519248516) (lf 3408183) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691405347) (lf 126456722931776) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 16175145191)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 5704933443) (lf 132507057873069)) (node (node (lf 12148121765) (lf 14630469637) (lf 12148121765) (lf 12148121765)) (lf 9298023808194401697964) (lf 8389369947) (lf 13577312604388730732592))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 14630469656) (lf 12685025453) (lf 12685025453)) (lf 11953868503918561476612) (lf 13134568224772871192612)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538661834789) (lf 125358687682646) (lf 33538661834789) (lf 33538661834789)) (lf 7315497035) (lf 61030211084331)) (node (node (lf 14966579355) (lf 3408241) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 14765695124) (lf 9298240007368015970476)) (node (node (lf 15503646887) (lf 196615) (lf 15503646887) (lf 15503646887)) (lf 34638576148511) (lf 139103053717661) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 15637815433) (lf 16107044871) (lf 15637815433) (lf 15637815433)) (lf 140200551866543) (lf 122610245099679)) (node (node (lf 1812111379) (lf 3522847) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 13208364209916567371846)) (node (node (lf 120407194820755) (lf 3244369) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 6644080675) (lf 3375485) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 696345) (lf 140203907735787))) (node (node (node (lf 581639) (lf 139654890193136) (lf 581639) (lf 581639)) (node (lf 96218878664867) (lf 12885426193) (lf 96218878664867) (lf 96218878664867)) (lf 11806208975238779502624) (lf 1585318752055590944)) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 119859250413626) (lf 16174686383) (lf 16174686383)) (lf 127556637982856) (lf 62129454243941)) (node (node (lf 6241624093) (lf 3408225) (lf 6241624093) (lf 6241624093)) (lf 35737953558581) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 8338730055520019054755) (lf 1089560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 122610379350219) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 3449251) (lf 1679505) (lf 1679505)) (node (lf 4094009387) (lf 16643981329) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 15504007363)) (node (node (lf 47830836387863) (lf 3211577) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 6375612447) (lf 3178857) (lf 6375612447) (lf 6375612447)) (lf 16711622839) (lf 5839151123) (lf 139104127639757)) (node (node (lf 8412526040113556504708) (lf 15435874309) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 68725718605853) (lf 16175194289))) (node (node (node (lf 1302663) (lf 3178773) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 16107044888) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 130307497681093)) (node (node (lf 3825410069) (lf 3195205) (lf 3825410069) (lf 3825410069)) (node (lf 11363446580124630417428) (lf 136353804124246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648939) (lf 1761367) (lf 62129856929895)) (node (node (lf 127005875364007) (lf 12214255623) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672815) (lf 1135028616763637916) (lf 2072701)))) (node (node (node (node (lf 1597603) (lf 140203773386943) (lf 1597603) (lf 1597603)) (node (lf 1044931881714614408) (lf 16912449543) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 7084410014100092207262) (lf 140202699579551)) (node (node (lf 5570224147) (lf 3522851) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 117659958689846) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 13208364209366475784230)) (node (node (lf 981871590655615122) (lf 3342675) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107957927) (lf 139653412798566) (lf 101717107957927) (lf 101717107957927)) (lf 6375989323) (lf 1071985919098699946)) (node (node (lf 3422904355) (lf 3473789) (lf 3422904355) (lf 3422904355)) (lf 35738221977629) (lf 52233044189259) (lf 132507192058063))) (node (node (node (lf 1630343) (lf 139654621692096) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 14362001425) (lf 129204227498147) (lf 129204227498147)) (lf 12953575613) (lf 6778806339)) (node (node (lf 83418980732527781374738436) (lf 3244337) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174817457) (lf 131953878499386) (lf 16174817457) (lf 16174817457)) (lf 50033081294923) (lf 1621361844068098150)) (node (node (lf 12684861595) (lf 3539297) (lf 12684861595) (lf 12684861595)) (lf 66524816023607) (lf 7583965261) (lf 68726792429645)) (node (node (lf 10773132750418740527108) (lf 12214902838) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557138605) (lf 122060556427466) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 17046683665) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 8634112179769926238370)) (node (node (lf 84023517438318590189256710) (lf 3522875) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 6375596055) (lf 3391851) (lf 6375596055) (lf 6375596055)) (lf 16711688377) (lf 1744981) (lf 132507057823917)) (node (node (lf 56628540203047) (lf 16107217008) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244511) (lf 68725718556749) (lf 16175145137))) (node (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 100067638165556) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 50029859676187) (lf 3211591) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916265447573) (lf 126458467762266) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 2214846489) (lf 3506547) (lf 2214846489) (lf 2214846489)) (lf 105015911276699) (lf 122609976533143) (lf 62129856897103)) (node (node (lf 11208532105) (lf 12886007872) (lf 11208532105) (lf 11208532105)) (lf 106115691405495) (lf 6376087631) (lf 1711436585126035516))))) (node (node (node (node (node (lf 548869) (lf 16980353213) (lf 548869) (lf 548869)) (node (lf 15637880999) (lf 14630469639) (lf 15637880999) (lf 15637880999)) (lf 106115691372703) (lf 8523603999)) (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 119858847760436) (lf 7449468971) (lf 7449468971)) (lf 12027664488512300269574) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 3244363) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846776247694688404) (lf 139652607492186) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 130307900334283)) (node (node (lf 88521290514576) (lf 3424633) (lf 88521290514576) (lf 88521290514576)) (lf 855787295844155546) (lf 122060220711062) (lf 61030076833839))) (node (node (node (lf 1122437) (lf 17114800369) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 1187864) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 1144036915261587614)) (node (node (lf 12013707411) (lf 3326245) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 131953610063926) (lf 62126769446957) (lf 62126769446957)) (lf 15637995657) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (lf 14966989007) (lf 62129722712109)) (node (node (lf 12013838499) (lf 3408255) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 52232909905947) (lf 131407411994831))) (node (node (node (lf 368645) (lf 3219847) (lf 368645) (lf 368645)) (node (lf 129205167022243) (lf 15302008932) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 7181459523)) (node (node (lf 810733704834072708) (lf 3473717) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187619) (lf 117660629778496) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 1080978823360118928) (lf 132507057873125)) (node (node (lf 99517413499043) (lf 14228168788) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 1810525) (lf 13577312605488510992432))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 12885426200) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 13134568226422340206660)) (node (node (lf 963857191810515078) (lf 3375425) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6863008549520194945170) (lf 138552693194836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436448843) (lf 2040041)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 6241820693) (lf 9298240007368016167116)) (node (node (lf 15503515811) (lf 17046683653) (lf 15503515811) (lf 15503515811)) (lf 69823350956079) (lf 139103053766861) (lf 203416228479026)))) (node (node (node (node (lf 548899) (lf 210015244632126) (lf 548899) (lf 548899)) (node (lf 15637717129) (lf 15435874311) (lf 15637717129) (lf 15637717129)) (lf 105015911309487) (lf 69825364451359)) (node (node (lf 1712273) (lf 3522845) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 131953475846196) (lf 11879702699) (lf 11879702699)) (lf 14430101703) (lf 57731273482279)) (node (node (lf 120407060603027) (lf 3490125) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930791) (lf 136354743648356) (lf 34638441930791) (lf 34638441930791)) (lf 8707854109071898132676) (lf 131407411962027)) (node (node (lf 2617548835) (lf 3539321) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 991319) (lf 69826438291503))) (node (node (node (lf 73735) (lf 16980582593) (lf 73735) (lf 73735)) (node (lf 10994520702001000833058) (lf 12215001142) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738222010417) (lf 761937)) (node (node (lf 801725406134829203) (lf 3195179) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (lf 127557309087940) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3539291) (lf 6241394717) (lf 6241394717)) (node (lf 855785096552431766) (lf 139654620758136) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972615) (lf 68726792478797)) (node (node (lf 15235080355) (lf 3539327) (lf 15235080355) (lf 15235080355)) (lf 106115557187741) (lf 12765570287955624935450) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 15704662122) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 15369789635)) (node (node (lf 1237015) (lf 3424567) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 128655746220096) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 16712016103)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (lf 136901614297269) (lf 5704933395) (lf 139104127639781)) (node (node (lf 15369347237) (lf 14630821978) (lf 15369347237) (lf 15369347237)) (lf 9298023808194401697948) (lf 6241869853) (lf 16175194349))) (node (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 15301640216) (lf 15906250925) (lf 15906250925)) (lf 14295802051) (lf 13134568226422339960868)) (node (node (lf 1677910037) (lf 3522881) (lf 1677910037) (lf 1677910037)) (node (lf 33538661834773) (lf 126458199326806) (lf 33538661834773) (lf 33538661834773)) (lf 5436448837) (lf 59930565173291)) (node (node (lf 12819095703) (lf 3441009) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 14295793812) (lf 9298226494919463764140)) (node (node (lf 100617059360931) (lf 1105944) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705591) (lf 1135028616763703500) (lf 206716307046456)))) (node (node (node (node (lf 1597575) (lf 17114718431) (lf 1597575) (lf 1597575)) (node (lf 15637880969) (lf 16107233392) (lf 15637880969) (lf 15637880969)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 3422724115) (lf 3359011) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 13208364209916567371814)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437233557518980268054) (lf 131956831289446) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 2886000675) (lf 3391869) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 991257) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 1144052860462170304) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 12886089792) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238511067168) (lf 1859683)) (node (node (lf 29139004497941) (lf 3326251) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (lf 127557309087880) (lf 66527500755045)) (node (node (lf 85837127663781805736280084) (lf 3440993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772813337) (lf 1712209) (lf 62129722662957)) (node (node (lf 1351717) (lf 12080021509) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 122610379350171) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 16644186232) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 15504007331)) (node (node (lf 47832447000599) (lf 3359035) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550840499) (lf 139650862661696) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 16175145189)) (node (node (lf 2080595991) (lf 3211625) (lf 2080595991) (lf 2080595991)) (lf 12953526453) (lf 6107586627) (lf 139104127639725)) (node (node (lf 1368103) (lf 15436128358) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 8389369941) (lf 16175177961))) (node (node (node (lf 1433735) (lf 3195157) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 16643981336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295867589) (lf 130307497681061)) (node (node (lf 84626873552489231146975240) (lf 3227973) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11363464594523139899412) (lf 138552827412566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 13355938164705535475786)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 103916399648923) (lf 6376054855) (lf 69826572574827)) (node (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 1135028616360984732) (lf 208915598770268)))) (node (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1044936279761125512) (lf 16912539772) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 9371810785588751548590) (lf 1144036915530088654)) (node (node (lf 3422773267) (lf 3178789) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 119858981978166) (lf 16040583343) (lf 16040583343)) (lf 14027382981) (lf 128108608643271)) (node (node (lf 981886983952629915) (lf 3424599) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957911) (lf 131957099724906) (lf 101717107957911) (lf 101717107957911)) (lf 6375989319) (lf 1941613)) (node (node (lf 6644129827) (lf 3506557) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 51133398278219) (lf 132507192058031))) (node (node (node (lf 1122313) (lf 138555110064320) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 14362484822) (lf 129205167038635) (lf 129205167038635)) (lf 12953575609) (lf 6778806307)) (node (node (lf 99516339626131) (lf 3309873) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 136351925076026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 1621361844068098148)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 12396716465226540220432) (lf 68726792429613)) (node (node (lf 10773348923200854310916) (lf 12482723845) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557138589) (lf 122060556427418) (lf 1974385))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 17046839422) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 1876069)) (node (node (lf 118208171532435) (lf 3277117) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (lf 1053962173398221003) (lf 1908965)) (node (node (lf 6375858207) (lf 3441003) (lf 6375858207) (lf 6375858207)) (lf 1116998273120780468) (lf 5704933397) (lf 139104396091597)) (node (node (lf 10846928735012479320070) (lf 16643981317) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956091) (lf 68725718556701) (lf 8892402629997261095088))) (node (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 102266661453876) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 4362346527) (lf 3539315) (lf 4362346527) (lf 4362346527)) (lf 105015911211163) (lf 14899929286) (lf 62129856897071)) (node (node (lf 15637733541) (lf 14227767303) (lf 15637733541) (lf 15637733541)) (lf 106115691405487) (lf 8523604059) (lf 1711436585126035516))))) (node (node (node (node (node (lf 155655) (lf 139104060407996) (lf 155655) (lf 155655)) (node (lf 11879620745) (lf 14630838362) (lf 11879620745) (lf 11879620745)) (lf 140200686117047) (lf 69825364451415)) (node (node (lf 1187977) (lf 3195163) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 125356405981236) (lf 4228243495) (lf 4228243495)) (lf 13893165251) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3293515) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 126459138850916) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 130307900334251)) (node (node (lf 105563922088080) (lf 3449251) (lf 105563922088080) (lf 105563922088080)) (lf 846779546229620890) (lf 712789) (lf 69826438324303))) (node (node (node (lf 1220741) (lf 17114800321) (lf 1220741) (lf 1220741)) (node (lf 58827026554915) (lf 12080021521) (lf 58827026554915) (lf 58827026554915)) (lf 1581121) (lf 778333)) (node (node (lf 10403111059) (lf 3162407) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 136351656640566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15638077637) (lf 1071984270166999238)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 855785096552530086) (lf 138554572243056) (lf 855785096552530086) (lf 855785096552530086)) (lf 13893198023) (lf 68726792478821)) (node (node (lf 15235063971) (lf 3441023) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 50033349713947) (lf 131407411994799))) (node (node (node (lf 368669) (lf 3227907) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 7181459491)) (node (node (lf 954848892909928580) (lf 3522869) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 14832607389) (lf 3359079) (lf 14832607389) (lf 14832607389)) (lf 11511308769138242387992) (lf 5839167571) (lf 139104396091627)) (node (node (lf 125905692565667) (lf 14362001413) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 6241869909) (lf 13577312605488510795824))) (node (node (node (lf 647199) (lf 3162383) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 14227767320) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 13134568226422340206628)) (node (node (lf 963870385950048390) (lf 3408193) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 1925227)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 12282355879) (lf 17046741118) (lf 12282355879) (lf 12282355879)) (lf 69823350956063) (lf 139103053766813) (lf 1859763)))) (node (node (node (node (lf 9518817198302440767492) (lf 210015244501054) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416589961) (lf 15436144742) (lf 12416589961) (lf 12416589961)) (lf 105015911309471) (lf 122610245099727)) (node (node (lf 1204243) (lf 3359007) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (lf 15503843527) (lf 61029942616103)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680295) (lf 138553766936676) (lf 34638307680295) (lf 34638307680295)) (lf 1695823) (lf 131407411765419)) (node (node (lf 2885984291) (lf 3187075) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 712729) (lf 110621361578709332567638062))) (node (node (node (lf 188423) (lf 16980517057) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 12482723857) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 761889)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 114362498449544) (lf 1071983720075411622)) (node (node (lf 4093878293) (lf 3318163) (lf 4093878293) (lf 4093878293)) (node (lf 855784546461073558) (lf 139654889193596) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714439) (lf 68726792478765)) (node (node (lf 12013887651) (lf 1187973) (lf 12013887651) (lf 12013887651)) (lf 139101174472891) (lf 12765561280206010400794) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 16107044881) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 15369789603)) (node (node (lf 30238247673875) (lf 3473719) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840803) (lf 131954281152576) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 16712016103)) (node (node (lf 2214846487) (lf 3506535) (lf 2214846487) (lf 2214846487)) (lf 12953526455) (lf 6107619411) (lf 130307900350669)) (node (node (lf 15369412773) (lf 15301640197) (lf 15369412773) (lf 15369412773)) (lf 9298023808194401632412) (lf 68725718605909) (lf 16175194345))) (node (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 15435874328) (lf 12684992677) (lf 12684992677)) (lf 15369543875) (lf 128108474425541)) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (node (lf 11363464596172608782372) (lf 128657222615126) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315529805) (lf 59930564976683)) (node (node (lf 14966579351) (lf 3457393) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 120960574849172) (lf 9298240007367613317292)) (node (node (lf 127005338427555) (lf 12080021511) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 995415378645057692) (lf 16712016057)))) (node (node (node (node (lf 1335443) (lf 17114718399) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 16643981319) (lf 828759099600830600) (lf 828759099600830600)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 5570207763) (lf 3391779) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 108202919607636519910162470)) (node (node (lf 120409073868947) (lf 3162451) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835849238) (lf 136354877866086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 3416479) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 1549304248285167640) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 139654890193088) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 14227767313) (lf 129204361732267) (lf 129204361732267)) (lf 11806208974138999439392) (lf 6913040483)) (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 126456320278586) (lf 16174686381) (lf 16174686381)) (lf 127557309071496) (lf 66528037642343)) (node (node (lf 10805813403) (lf 3490145) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 5436465229) (lf 68727060930637)) (node (node (lf 55528894275619) (lf 12080685108) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 121510733373595) (lf 9372026984762365821102))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 16912449553) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 15772442819)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 16175145189)) (node (node (lf 4228112411) (lf 3228009) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 6107586579) (lf 139104396091621)) (node (node (lf 56628003266595) (lf 15704563818) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244535) (lf 8389369933) (lf 16175177937))) (node (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 16912449560) (lf 1433647) (lf 1433647)) (lf 15369609413) (lf 125909316706469)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 139652339056726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100344827939109294114947140) (lf 13355938164705535475754)) (node (node (lf 2214846493) (lf 3424627) (lf 2214846493) (lf 2214846493)) (lf 103916399583387) (lf 52232641470535) (lf 62129856929839)) (node (node (lf 11879637157) (lf 12482723847) (lf 11879637157) (lf 11879637157)) (lf 96111964126363120197550110) (lf 1826911) (lf 208915598770236)))) (node (node (node (node (lf 172037) (lf 17114833145) (lf 172037) (lf 172037)) (node (lf 1044936280432230536) (lf 17046683655) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 9371810785588751548574) (lf 1004422578034032798)) (node (node (lf 5570256915) (lf 3195173) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15637995717) (lf 131407277777095)) (node (node (lf 981886983818403986) (lf 3178841) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015777091751) (lf 136355146301546) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 62129722712165)) (node (node (lf 87650737709102135901454371) (lf 3539325) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311917) (lf 51133398278171) (lf 140203907735759))) (node (node (node (lf 237585) (lf 3162371) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 14630469649) (lf 102816082649251) (lf 102816082649251)) (lf 12953575601) (lf 7181492323)) (node (node (lf 117108525670547) (lf 3375413) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 132506789404901)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 132505178595533) (lf 110016382146554406048989228)) (node (node (lf 11611185315) (lf 12885426181) (lf 11611185315) (lf 11611185315)) (lf 139101174472885) (lf 999920078253801626) (lf 62129856716849))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 12080021528) (lf 7315234853) (lf 7315234853)) (lf 15235375299) (lf 59930162520101)) (node (node (lf 118209782145171) (lf 3277119) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 128657088397396) (lf 12282388627) (lf 12282388627)) (lf 1053962173263995074) (lf 16712081641)) (node (node (lf 86441664369572614550798358) (lf 3457387) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 10847144907794593103878) (lf 16644087928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 35738356211759) (lf 121510733455565) (lf 811091))) (node (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 105565196386356) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 1062977070778040516)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 131956025983066) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480331) (lf 131407546245347)) (node (node (lf 2214830105) (lf 3252619) (lf 2214830105) (lf 2214830105)) (lf 102816351084699) (lf 14899929238) (lf 69826572574767)) (node (node (lf 12416589991) (lf 14228185172) (lf 12416589991) (lf 12416589991)) (lf 106115691405471) (lf 6376087583) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286727) (lf 2089087) (lf 286727) (lf 286727)) (node (lf 12416491657) (lf 15301640199) (lf 12416491657) (lf 12416491657)) (lf 140200686117039) (lf 52232909938719)) (node (node (lf 1319057) (lf 3244315) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (lf 14430036163) (lf 1892455)) (node (node (lf 120407194837147) (lf 3342667) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 105563922071696) (lf 3473785) (lf 105563922071696) (lf 105563922071696)) (lf 855786745484361882) (lf 8120885333) (lf 69826438324271))) (node (node (node (lf 1351813) (lf 17114734785) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 12080783412) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260913) (lf 6376104017)) (node (node (lf 12013723795) (lf 3227943) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 138550679928886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027366537) (lf 1071984270166999206)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552530070) (lf 139654083887216) (lf 855785096552530070) (lf 855785096552530070)) (lf 14966972619) (lf 59930565189709)) (node (node (lf 11476983971) (lf 3473791) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 12765570287955625001034) (lf 140203773485263))) (node (node (node (lf 630813) (lf 3260675) (lf 630813) (lf 630813)) (node (lf 1053937981860438178) (lf 15436226662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 15504023779)) (node (node (lf 954862087049461892) (lf 3359031) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959873587) (lf 125357211287616) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 16175145191)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 6107603027) (lf 132507057873101)) (node (node (lf 125906229436579) (lf 14362386518) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 6241869901) (lf 13577312605488242360368))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 14362001432) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 13134550210374361710628)) (node (node (lf 963870386419851398) (lf 3440961) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339638579237) (lf 119861129461846) (lf 31339638579237) (lf 31339638579237)) (lf 6241755211) (lf 61030211084363)) (node (node (lf 12819095707) (lf 3375473) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 14765695172) (lf 8855504637150434525356)) (node (node (lf 15503581351) (lf 1187975) (lf 15503581351) (lf 15503581351)) (lf 34638576148527) (lf 139103053717709) (lf 1851570)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 15637881009) (lf 15704580202) (lf 15637881009) (lf 15637881009)) (lf 140200551866551) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3408159) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 138550545711156) (lf 12819243183) (lf 12819243183)) (lf 15503909063) (lf 61029808365607)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947558) (lf 139653278580836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465227) (lf 129207851638955)) (node (node (lf 3422855203) (lf 3219847) (lf 3422855203) (lf 3422855203)) (lf 33539064504349) (lf 991317) (lf 132507192090855))) (node (node (node (lf 319495) (lf 16712081601) (lf 319495) (lf 319495)) (node (lf 10994736881380318609451) (lf 12483436602) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208975238779568160) (lf 663585)) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 117660227125306) (lf 12953460911) (lf 12953460911)) (lf 1044949476048404616) (lf 1908841)) (node (node (lf 6241361941) (lf 3375457) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 16040845519) (lf 68727060930661)) (node (node (lf 15235113123) (lf 196613) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 12765570287405265141786) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 3416479) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 16107315312) (lf 3020251173) (lf 3020251173)) (lf 5570650179) (lf 15772475619)) (node (node (lf 30238650343447) (lf 3522871) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 1908967)) (node (node (lf 4228128799) (lf 3539303) (lf 4228128799) (lf 4228128799)) (lf 136902151184567) (lf 5839151171) (lf 130307900350637)) (node (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 68725718605901) (lf 16175194321))) (node (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 15704342552) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 3825410071) (lf 3178821) (lf 3825410071) (lf 3825410071)) (node (lf 11363464596172608782356) (lf 131955757547606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 61030076801099)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 120960574849172) (lf 1957999)) (node (node (lf 127005875298467) (lf 12080701492) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 1135028616763703452) (lf 16712007864)))) (node (node (node (node (lf 1597587) (lf 17114587327) (lf 1597587) (lf 1597587)) (node (lf 1044936280432230564) (lf 16644104312) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 140200551833759) (lf 140202699579599)) (node (node (lf 1812127763) (lf 3424547) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 13208337187768711561254)) (node (node (lf 837756402579759250) (lf 3277139) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579116744491030) (lf 138553901154406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5302214727) (lf 1062978719843958954)) (node (node (lf 6644097059) (lf 3441021) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 1794139) (lf 140203907735783))) (node (node (node (lf 1368199) (lf 139654890127552) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 14228267092) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 7181475939)) (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 128655343566906) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 66528037642341)) (node (node (lf 10537361557) (lf 3514795) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 7583965263) (lf 68727060930605)) (node (node (lf 55528894341157) (lf 12214255621) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 122610245001371) (lf 9372026984762097385646))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 16912621692) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 15772442787)) (node (node (lf 47832447049751) (lf 3440955) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 16712016101)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 102157552558725185994768402) (lf 132507057823949)) (node (node (lf 56628540137507) (lf 16107044869) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244527) (lf 8389369885) (lf 16175177905))) (node (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 17046683672) (lf 3288719403) (lf 3288719403)) (lf 15369674949) (lf 130307766132933)) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (lf 14027432139) (lf 13355938164705535279146)) (node (node (lf 35736342749209) (lf 3473779) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276715) (lf 12617996332616565440534) (lf 69826572574823)) (node (node (lf 12416508069) (lf 12885426183) (lf 12416508069) (lf 12416508069)) (lf 96114251522628260181950494) (lf 6376087639) (lf 208915598639164)))) (node (node (node (node (lf 303109) (lf 17114833137) (lf 303109) (lf 303109)) (node (lf 1044936280432214152) (lf 17046757502) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 9371810785588751483038) (lf 1144036915530088606)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (lf 13356277897) (lf 131407143526567)) (node (node (lf 1286173) (lf 3211609) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 138554169589866) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 68727060930667)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 51133398212635) (lf 140203907735727))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 14630920282) (lf 129204361715875) (lf 129204361715875)) (lf 12953559225) (lf 6913024067)) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (lf 58829979607107) (lf 136904835916005)) (node (node (lf 12684894365) (lf 3424613) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 16174948559) (lf 110016824881924623630434348)) (node (node (lf 12148056227) (lf 12885991488) (lf 12148056227) (lf 12148056227)) (lf 139101174472877) (lf 120960977551514) (lf 62129454063665))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 12214255640) (lf 7315365933) (lf 7315365933)) (lf 1017924579749298371) (lf 55531981545509)) (node (node (lf 118209782210711) (lf 3309887) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 131955623329876) (lf 12550824099) (lf 12550824099)) (lf 1053962173398212802) (lf 16712081641)) (node (node (lf 10805829787) (lf 3539307) (lf 10805829787) (lf 10805829787)) (lf 33539064422427) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 11745419427) (lf 16912449541) (lf 11745419427) (lf 11745419427)) (lf 35738356211743) (lf 139103053766869) (lf 811059))) (node (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 1062977070778040484)) (node (node (lf 50031738707987) (lf 3162443) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 136354072559706) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 131407546245323)) (node (node (lf 4362346525) (lf 3375481) (lf 4362346525) (lf 4362346525)) (lf 855787295844221098) (lf 14430027926) (lf 69826438324327)) (node (node (lf 11879637129) (lf 14362001415) (lf 11879637129) (lf 11879637129)) (lf 140200686117051) (lf 8523604055) (lf 16980484317))))))
set_option maxRecDepth 524288 in
private def p2475850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202267fc5df0b7131ee31b871d0ee631ec3324cfd87a6203267dc351065133e61c4880499ef2eb43324cf5903a294a679c1ef0d5933c60f786a899df13642e04ced87b6302a675c6590fcd23ae4d5842f10ab21544754ce98efe1a42673c82f149d3396163831096972d2c49f4ce386960b4417e4ce18efe1a4a66fc54f107d33762fa85b899b71c943fd4cd981a6335e1ea831099ab1c943fa4cd385aa0b5c00d4cd190020dfa667c6370e3a1adc3314841931e2102666c1810869219e43380689997096c12a843499930afc1884cc78df61bd427484c0998b1dfc64b4cc382f60f7c2194cc181660bba65fc38b085d32f619f82c107160bb242cc85900952dde2fa85fb16ed260e5a6898296ef16e451f483f907e2dda65dc39b0fed32e605a82ee996f088c11485a90b4e03ec07f84bf09762dc247fc98d11fd0f2e22a84f908f50f261e58053079132d63fb899110ae267c5ae4cb3814e03821dfc3c1077d32c60f686a8995f1e6c0f686a6995b0d341924cab8f76123c5994c9b892e326a654c50508f5329e3238680970f17945c349578ff6264442b895712e21bcc2d087e2994b0ef417f4ca3891a1a92650c6c70d4d327e2368680993b1f2c3524c9b8f321a9264cc3eb18a9325e1f0880a992b200433f4c93991e1fca648c32f0fdd323e5fd8990986330c44d74c8d8bfe3222645c39b17e932261f0880c9237261448d4c8797b624ea46ec8dd13a1321636f883691bb2fcc4e643f580d20fd4435896311b9320e0e686d50cfd320632487e69893144c6244c7f85a60e9c17e486f86a60ae4220484d80d221344374c7d87220d8a63dcc6f101131e62a685f70b5131de3f2871298eb1e244044c73857e0bc2618c58d186131c608a838698671d5c02c4c31986230cc62089bc98df2fec49d4c33986626dc636c35118cf1b8c3f74c33938a03bc07680cb003e007463383e113c630cc4ef857d0c1e27242e48c3513660e6c635c2f518d331843fb4c67803e007463389e31866277c61a89b3073610bc62582f498cf319c4d982bf003e00742be85f5101a267c42b88bd05e1319e010801f18021abc36f86d90d9a275c4e689d10eee18d4405899f10ae24ec3334bf38042007c5f94c6588ee19f2621c75b1885318e2028c0898c32d2c4604c5f8eee317631a869098b718d434b4c598c6a1ddc3588692984f0fe46134c5783d21a9a62ac5ff1019314e245857e98a3123c3524c4f90122fec4974c4d852e01f2625cc4711c9312628a8808988f265445f4c45932a24f2621c75d00b131063718c3f86b21fba440c93711012ffe5a3877717fd30f63bf8698987711cc2b34c39918e26844714c3790a2260a441c98d110530d63718c0098672074618c59313b530be406851f101522164c78884985b0b641d6838098571cbc3588bd898530ecc1c04c2785b20c9a612c47900b1308e168834b064d30861c687f6983f183426985c0983b1d8402c4c1b8bea202260cc7f7182f260460ac9951325304e5fd88bc982310e417e4c0f96de22f2606c3ff16c1302e2fd880c98130b441a38326980f18442c14c0589aa1702462c85511890efe1df805898070b441a4832898030d5c3f74bff90162ff64bf8bfb9342267a5fccbdb12fd2fde307858297eb17243fb4bf38c6a199a5f8c2dd05b6006a453c97d114d234e42b88d297df0b045f6c01f003a0bc25f5c47d0afd2fa623b84b497cf123c35448fb92fa23ea5f2c47d0d212eae5d588be97c7151c4e04be185a20d2c1944bdf891e15fa457c88912c622ba5eec2c107220bb25edc9a112892f6631a866481d30afc4cf89a510ae214445e88e311960bbc21780e906212f5e13b822a97ab23fc4c688ee97a71a0433f85070eb201625dec52d17792f463d6852d00f92f3e1218718979b18dc38e86f49797078c5e4c6cd0d512f1e3c78718978b18dc39286f2978718dc3928b590de62f064c88bbf9342255a5dec29b00f92eee329801a977313f41338058976b192c5da4bb786e616ea5dac64d00352ece11983829763194c3f34baf8c9a1f9a5d6c93d175726544c04ba981ae03545a94ba7861e1a4c466c8cd174b25bc4a54ba3814e1f9a5d0c4130c32206a5cfc3710fcd2e7605682f0973705141c04b9987022e5e0b785ba928304542dd485390a625025cac0d306212e4e2848710972315ec5974b8f8ace2cba5c6c7ff0e212e2e32787e6971311cc5974b878bc601625c2c3b716cd2e0e16f82e100352e06389871904e213f402c4b7f88c215aa5bec4870afd2dee056856a90cf219c42dc04b1087210c42d4b798ee21a4a5bbc83d00192dd632a84d50e2d2dce32a865700352dc6006804b107a263442c4b6f9342231a5b6c8ff131a24325b5c46f0acd2da622a856696cf1d4c3a8805896cb134c5b1c6130b712d8616983a707012d7e3f28b4496bb0fac4054b5b8e5e2d661cd87f496af123c2bd4485890a2d56267845e96a7075c0ec8b51801a01a4420898f10cd2d3e4338068969b1fcc5a5c851132d2d2622b84550e212d1e35a87ea968b07a43544b438d6e1faa5a0c0bf0ad52cfe19f8a94967b2b6c35a8ade96772cbc59cc4770acd2cde59a8a95067e29e259ac335067229f2599cb3316162c543588b2296672ccc58286b516112cce35986b716252cc62c58ae8965f2cbc2c7858b15a92cbe570858515e1) (ReplayFast.packedGroup 6 0xd3c0458085009a26b44f380510bda11dc2568d4f08ee121c2be856b013e006c3268baf03461a0a6b5c3d300d601341f083db145628bc16c8381023202942be4d698dae35a24b6c96f12d935a6026805117d217b26b3c2d30fcd356e16b87e69ab31b4c6324d4d8c8e073436186809a930f6c4054d3d87160b041774d098c6e1992681c31117520c3a434c86900d124f635e867c926b203468a8310918f34146844857926e24d2427ca2b06720f4c1a78d4912fe260442b884f118e24f42c58a3b0afa032c18882bd0fbe0afc3f38a27176a15ac1818461036619d452186b70ccd2ed603589e7017e0382386c051009a1c342f84b7b96ae28ea428c71f0fe51c3652b870d081e28ac1ff8a33069e170c4f38051009a26b42f988510fce0af45c182d306f2289c2e0839b066211545bd87f690a3013402885f30e1a103c51583ff14660f4c1a7808b010a21444118a5306722ed43f5858b0d5e28ec2bd848f096a291c23b8d02976b295c3f285c313ce26b44c0884f13262ed452587f30fee1c941c48a431ab219343258385022a006a5dac981109e264c3f28a57069e170c4f389ad16e604542e0870f1a9a0e12428c7e514ae28cc1a785c313ce26b4527885116e6192408a8a430b821cbc387838507121ff44c98a23109e0cdc0c088e5085d21461a785c300de014442888bf802e045467748518c66279c4d68bbb148e21445da8a4290a3292c3b8871f0116021435887f31322265c42b8851128a24fc348866308fa1184256470d869e01440268d5b0e1a2074411882514ae293c40d8a330be217cc69e8d670fca22fc1c04d6794961c7c2e189e7135a1f9c15e82d917060b4c5158a2706620e6c3fe899710a2230417780ad08d615aa69eca57069e170c4f38051009e26b469e837f057a0b645c182d31456357451383310e361db41cd84710ffa2dee4cb885111822dec1774d3d93ce26b438587010fce35745c1470d9ab60d3c028804d14a61c3440f882714ae17cc69e8791103534f6519834f0b8635641bf82bd05b20b4c40d8a2b144e2cd465d839b132e34f46b1c851015a23041774d5980da013c12381af035a1f9a6abc5df165d260e5e086f48e1b356c1a7806d00d6013c026881b0e1a0dfc1c088bf023200546ab87e6917f04546ac87e68e1b294c1698a2705b228ac19a82e105be279c4d68b830fca0af41a7881b0ede293c6ad806d00d60144027804d13061ffc6b185ed02320e0c123870d0f42291c5a3897f1302215c4278945117e359c238868303662dec1784d6794a6293c52386b5148618d4348847d1acb11ac22f4d638bbe35862c78a369abf032c1884d5d89aa2dd41be85c093070b4c51382d914560cd44f389ad1706293c1a785c300a2013452b85f30be2260c3d084d5148e17045a3837d13022dd4427871b13261fca4c1ca5705a6289c16c8a2b066a0b7c4f389ad17061f9452785c300de01b4028804f0f661da41238383130616d452184710cfa1a7422f4d5b869e170c037806d13ce0144027804d135a200c52b8d5b0fca0b645c182d306e6206c5158a2707a2209c4128a4f14a617c419a85c109aa11543d987691306290c361867c9ab7200c1a7806f00a201342f88d351046206c3f38d59002e04542e083870e1a13626acc06f00da279c4d68bbb16e61eca69ec797148e1fdc4c9884f13021fac3598d3d0ad5355e3858246869f0d3c6aaca3b1aa716345114d5186e21c5a6a7c58b147535361c487f69a970e443fb4d4996861fac52186af17d1351e2c58a5297d3022c0428be893072d0c3978982933f267c42b89910fe61cbc36f8a4e9a772f6c4c84d3780d6279c04f80e0973f267446282ec869f0d3c69b8d3b0bea170c037806b0c4216c42d98d33173e294a6a2c99f1a8326844b34b9f9456295c6a0882f06b2293c52d8a570fde35143f9899110ae267c4068b9f07a60fac5b08a2e9a8b293c037806d0e361cbc38f8a4314961afc32487b70e21350e3578c3e9a8328ac52d806d00d628cc2108c89133e215c4c887f707120e6c1c68a27145e34fe16983809a7b11dc5214c7b991e1fda611cc8f10110d3e1a78d348cdf260c3f5434f9a6e296c69d8a571a3a17d42e1806f00d6279c4d6834f0fde18842d886dd149e20dc69e82d10fce19bc1c48439184603745b98a4b0e3e340464787f88cdf1abc4f389ad05fe0bf405f81b30cde2dcc5218c7b149534f652b8089010e289c5cf899f10ae26443fb8389072211041fc8a2e973f0224043804f009a20244068d010ede1ddc1e98a4b148e11043278719173e0f3a1a7cd3714b634ec52b85f50b8601bc035804f009a0d3c1a58a3307a2289c1cd87f71322215c4cf880d07a60f6c51782d90c4216cc1c04d3b9a3a01bc03585df0c4134e63b8863d0d2134de02680510c1e17c440e8d3594a634ce2c98a22979f195c5e74d31857e0bb25bfc0ad16fd34be05f83029a5b341c3f34d2b8e160e1a694ca2f14560b641c04d27929221444d288089a4b0d443f74d1d9a3a28da691c71b0cc534865238d1f8116021424786cb096534762c88a229a37074c10c8a230366346605a82f09a2f0f84644830f1a2b2694689c985119534464d28d0f930a2522686c64f0e21342e028804d0be534264108a329a0f005400b86589777279c4d68651177534161a18a229a071acc5214d018ee6)) (q (ReplayFast.packedGroup 6 0x31e01280c6818b00940624087810e06120c3c087030d2f5e1268bd68307021c0c14bbd80722ef2070c03501c1038e01a80e281cf00d407340e5806a0392064c02501910aee04482ba83e700dc0f9447b805211ea0e8c02703a104d604381349aa713e46a943cb80520f2a41ec6350c7e190400681bb107a263444d4e298fbe0b240dc86649c4f098415d4e2585b236ba711c181067a10ba710c1450be6387e02b83d09c3b134c2dc4e1b89a61c5a70cc4970d59385e35481d3061e34544054e1589a6193c3d187109c27134c298496f891615ea4aec96f12b938460fc84ae9c1f1c1c2df48c1930a2302706c60515ad25664ca89589c170d646ed4e0988ea1a12703c74d0e2213e433e4e058d5e1fba701c48f165d264e4c989809c0305a41c04dff8e8e1d2402c4dfd84760dfa432c86500d137ee13382469bf3175c6fbc3a30fed37d61448287061d37ce1f98df18c0620326f7c0b307460bba430c04b125a21826f6c71f0fe937ae2e48ad69b6b36d43e04de99a02323c4284841908200326f3c5c910a1210e152804b108622da63bcc7706fd23ce4be88f29b9309ec13c830e9b8f37241ac8dc69bcb09041bf4de3815a0bba478c98f11e1378638e8adc9bbf06840e84d459a8a1f0a6eec5c90fe5376e36d87ee9bb3034c5324993932a264c3fa4dd784c60dfa6eac76f1035374e2b88b2e9ba3075c32086929b9f1dfc4044dcd85a60dfa6e5c1cd18fd37266338dc79b7a2b82463c2e1118d37162fa857a9b87121c2bd4dc18c1e206a6dfc7c10c561fca09ac15f026a060a6a0c82f15bd25166a089449b7b164c5324dbb89a2117a6dcc54d15ad36de3e18db58fea36ce60a89689b6311d433e4c33870e0dfc09c8b808ecb1d6461947638ec6015c3b248f7931a23da6d7c1e9064936b616383eb06c536ae5ae880b1b530f6c54a4da783de0cb26d2c05500a61d9a6d1c48d0d5110760b5816f0af9106e20e8077083533c63298cf09b432eac1764d9f8bd2179c02c42098412081c25a4d9d887e10e41924d9b80aa015c1e34d998d661fac5fc86969b2f0c0417e81410189365655b838d1595364e1ea830e92e725cc3f14ba78c7a2e9a6c8c1c10cfd313601b8c4c9b1f0094014856a9b1b1b443424d8b85820afc5494d87942e01f26c2c16b0b05360e00b80191b0535ae31a8637162121964c688649aa7115426c4c878d22321c3314d37903634ce1ff883a9a3b0b041764d0b881e0cb25c1c2bf17292dce36e8d6a969b1c943f9493f8cc62d3449f499f9b0e1a42465c6b10cc50f3e6a983ce90ff0b643f3484f930a24fa1e7c84f079e177c68e470d930a21fa1e7cb731456295c51d8d3314a60d3c027804d0b8615f40658d0b0e1a289c4cf8b83145e0f3c4658a5b1b0a0f5469b4d859a8634de4128a32919728bc6a58997130a232c51582bf0112021c036806b100e0fac2118d43062228cc197844097070d3c51d857d0af626b44f38b8308a634dc2b54bb587c2350a4cfc84f16e60d3c51d8d0b0e1a15f4044808500da01ac02789ad13ce01bc02880e1013e15ac2be80150af61f9c6ba86490c9e07440f9849d04311c364278d0b1a66294c1a78a3b0afa2dcc036806b13ce01bc02885c3176a288c0708cb30ad602944cf8a5b0fce35d42e08709103620943868418933f15f40528a2b00de01444cf83d307d63614517499f8afa0294065857b14ae267c4178a2b100e01b4035806f00a228cc2108181066e3614517838d058e10bc61c83109b0b22fc1c387e716f71c3c2e0499f94ae2dec40583570fde0c044cf867914852dee52787771a9e291c24a8b7a9a870afc65d83311b092dce52b8a3b1a66294c1a7804d135a01442e185f30afa15ec06e8d431b16296c5b980c30ad612746924b73909e28ec1a7857b00d601344d689e700de0144168870d0fce045c5b9845b19dd362e4038d6f86a2321664287ee97e32fc43f34d43905e350c4128a5b1a3e293c23e8a471b1235bc5214d898e5e317c6c3cd3b0fe536164cb8d13062135ee05f82fe919f23b44674d75802e02946774d6d8fd220c26b4c70f070d353e3bb8773148e193c5254d218152045a5f8c9ad13ce2fc2682c64719a70b443f34b7b935a279c66987e692970af45c549498c662eec6ba8a46918f02941c0484f809a01442f68d2114a6353c1a7884f16ae291a427c34f147e35a45218d7b1a42294c5bd8a4f1292296c2bd847d0afa231c35b89ad13ce18d45a3898712de252c348876f0ee2206c5258803104228cc427832101ba2dcc3f349498d6e17ec6828a470c6a1ddc404858b134a28ec4c289491a8f1a4423e857a9a0b2d5c6a74b7b869e34145bd8d211a8d34166908a531a0a353a6b5c08b010a279c03784b3096a11ac24c4d059af6207c6908a53148e35a452186b31af628fc1a78a5b0bf6200c4168d0514652ff65fe88089a0b35ac6828d6d1019360e17187e69abf357c2be4d8192da23a2690cd7b1ad2290c51f834f10062074414882b14b6293c51985fb1aa628ec6b5857b08fa3484688c6b118be34444064d7f8dc612ca6bec6cb0fdd35ee02680510be135e604580890e361c943ed878f149535de0f186a69aeb1ddc3484d69809a01446b485f0982f308460b87ea9ae70f4c1924d7185a632026b7c6d717d134a61e983e107b634a26b6cbfd0fd535a63ff8d6914a6) (q (ReplayFast.packedGroup 6 0x3b963bf8b149dc71bac1164ee188ee1a1276fc4770ad53b762b48ae09db711c42b34ed98012002c2ab46f18de208b276bcba511293b5631b8a889da71b1c6284ed18c7618e442045498a92152c4204ecf8c9219fa766c1a704893b2e46489a306223a544064eb587163ad2764cad307aa2aa2763c89712761992762c2db05ba2552761c1ef092e3aaa760c0f50b75399e1888df51cce036275fc64f0e253af608188af04593aee31b8aec9d7314e43184eb78a92190c44c4eb5816a388c759cc4b05dd3ac632b82390e253abe1c5817b085d3ab62a28898816f0b041c780b705dd3aae009800f006d3aa637a84e90df53a9e32386bd0cfd3a9639885390f813a8e05685689d43149c6a94e9f891e1b1c3c786a49d3b23644d54e9b85ba1f9a74cc77716b93a5e28784c29d2b17d4065857c9d271554422473f8e7e012c4b04a45948a282c4334b7f988a311c3338b7f05e13a463218e8f8aa6245a746c38b05dd2ff65fe87ea9d172d5c5ef8c510a5e05b43104e8991ee23ba743c5550aa603f45a8487d908e21f2742cc551c463a0e42a89aa9d031b4433f4e7f87d60c4273ec63d0efe39ee48b89a3101139e632386bf0d4939de323867c9ceb0fbc1f688669ce702e442388769ce303fc5b84e6f90ea2172736c6350c6e2ad43d08ab6947f2ba42fb8af691c328fc009800f00222382735c2c1122d39a64768bbf196e1bd2733c87b10d1399650f8e63922e268a730c8451205397e31a89169cbb2a0c2fb8a809cb72b5c2fb8ad49cb339642fd85ff15cd396657a85f71605395e163830e9cab08d438a4e538b922bfa728c6170c32004a727c5230a5612ca726c3d5071a10b2619c2431865392e29c853710cd392606083bb05fd391e5508725153939162e48b0282c7058c0c14e438eca016423c868283db07b43564e41848637fc3894e3f9bfe1c4271ec07b0a4e38ee38c8985048938e636386a49c6f14ac293845e9c6b00e401a857e9c6705b40734e31830218c2670c63d19c138be2e48afa98bf36a462f4e2d87b60fac54a4da9901a287c6d44dcb9b9638ae5908725161d38a650f8aa31a022a82713c7710de5381e0b481169b972c846168b0e995335ac392866298bf2aac6448a92985b18dc33149eb93d62c6c3928b08943f0fac4064a1b8a5e1edc50bc0770c45284e32b861f85aa1f9a30dc61f00f2186a507c07500e2188a506c7cd0fa61c42504c6550fcd281623984ac940311ac25649fd93aa271a4fcc6510d4927ce16a89ef8fce069417e49eb8e3e1cbc58349e7822e16fa4f2c59314d5278600c81ad09ae1c624eec98f0be2159a4c7c56b0286159a1a7c34f0bba263a4ecc0dd064d27562c5859314cd274e2c58978939f115423789ac9397352c3f9872f1509271e578858d14e526fe540858b151926e602a8116936b00e401b86ac935b1c444c2876c93431c444c2876d132b141c284856e931f16c42f0898500b1263626a845e930b1c44133871892fb0afc714497b8d62317a00dc9d9003525e64e3897a92ef270c4bc4975937e25da4b9c9b912e925c64f0897292c727744b8495593ca258a49bc9d512a924b64da8936925326c4496492593a624a2491c9cf124923864e5892285170fe46164033935a2382011c0230065009e0138dca80fb0a2c6544013802601f2008c01100f9003e007807c8037284c00d497b9402006a4bcc9fd003525de4fc801a92eb27cc00d49739436006a4b8ca170035258e50f801a92ab283c00d493793de006a496c9eb003524a6506801a924b282400d4923940a006a470c9e7003501ce039801a80e301c400d40398072006a01bc037003500ce019801a80eb01d400d4035806a006a025c8e100950036470800c9167238445948a391c2228a034c92d00d121264968848920b24b4482485f92c6217a425c9631095211e4b18846908b25f4422492192fa255248cc97d1241227e4be889e90f725f443d487592fa21d2480c98f120122ae4c788aa913b263c44e4873931e21ca449c98d112522a64c688a8914b26344524899930a2262446c9851119245e4ca897289eb265427a419d932a067248ac995124923564ca88d4912f268444b486d934221b2435c9a110d523b64d08922911723b4445415d91da0572099c8ed0265236647688d8911f24dc447490b926e24a23f1c97b0fc524264bc87e2913325d43f1489792e21f8a44ac9770fc5155e48b8556912724542ab48919232155a27ac90909e9223e48584f4833b22540ce488d912e0672445c899033921b6449819c82bb22440ae486b911a0572431c88f02b904ce445813280d321b4034485f90d601a2025c8630095217642e804a9097217c025400d90960032424c8490019211e423800c908b21140064d898d623622074c33301d1321e31a8c86975300b45d44b53805e2d4a696c0a91a592cee3f48b3a907b007c41e4d998c6a36626efc6491c0d30f631e8c3c9b4f0b6c6d34c2985a630a2657c653195d32c63298cb097a300e45e840d9805a03625e3c64f178d0a9e04082a68173007405c42a581020a920dcc01f037106ee00f81ba83bb00bc0ee41db805e076a241c031090511a601084689797194c5e5453b810614ea6e5c2631bbd32ce1aa8c7e99530224713454386a6372a014c0291951126601a8cb2830b00e424c40c38116150a012c0250185) (ReplayFast.packedGroup 6 0x24a651180110026003c4945051857e0cc4187504f82820092826c77115113f0e1518866936326c47e14f9393623e4a60ec9b118393f264d88fc89f4b26c47d24c2593623092761c9b11d853aae4d88eaa9c8726c47214e4193623902619c9b1186501ce4d88072941f26c45074e3f936238fa1a7c9b1069d01c64d88070806b26c401a4075936201d201bc9b1006d00e64d88038936b26c44da4d9f9362367a3b2c9b10ec937fe4d88dfe9b2f26c46cb4c439362310a1dfc9b1077d2e1e4d88b86977326c45dc4bd393622f4a02cc9b100b12e064d88b8096cf26c45b34b8593622e12825c14502760e0a824c6e312c5411e27e84d8a08b38d482289789c6b26c471a50458b1a24a2821c4f909ad410609c8116a07b26c401a8039207940fe1318244a07b160c4e94da1866a0afc6d087eaa0770d5c17f5039818612b281bc9290b2225da7f0cfe11056258a81ac64f0d5940ce1cd87fc9c4b0d341fc8e24a06306d416182f0a05f0d34195502d81be0c9a7abcf5717b93f5632787a51fa940ae305880ca053037c1965027874602cc17a50258ac2006a811c77f1015408631f86411089407e2dc901d8a5e1c4280dc7a70c26206a0a8c14f02a2203280cc3230b05405e14782ba8f9b1f3440d5015982a23924c9c9930fd5404e0e9832ca0230a1413c842ca01f0b2c2a58916a01b0ecc181500b8b9a1fda804c41106fd401e1cb82ed200b095421650038ba6352a7e0c3d51f81400612083869fff227c0dd4ffd8a361a427fdc8e5182a32ea7fcc29b08413fde1208411070d3fd61cd842c997f0cc41ea8cbe9fe71dcc4054ff19eaa1fd27f7c78510c93fb6333844908d105661f9831102b220327f5c4ef0fe53da61d08f689fd30fcc06783109fcf17ec40685a907a603d41c04fe58622303c1774fe392c63f862c98928886f0c0421b830291b7111c26043a59096236c1d24fdf93a6258a7eec691174a261c5a34eaf87b23aba7edc3ef1be13f660db839705d93f5e1f88df510153f5612087129fa70f841874cf799ee1faa4e1c16f02d20e0a4d8c9c31361363e31c863b107d270e6c7859113853f4624c857e9f9f225c4c84fcd8a4e16fa7e5c167083134260db8d089f931d3c3a680589f8f0154029876a9f8b11fc2408b509f870f0c1e280589f830c443f1c8cf0fc53efe08685be9f7b099c1c24fbb870209941c34fb984fe064c1154fb79a7e0e141498dfa9f6b073433f4fb38c663ec67c786629f5f0c447cb83df10c93eb642788c10cca3eae3ef82ec9f53103c1bf4fa789ca11a23e3c7c70cc53e960e6874f0e9a0bf4180814100b13e8631d82c3113135ce0e98d729b130e8439d87f4928b18ec16189168ac31cbc31a86b10eee3e8440485610d223624687896b0ae7189c3e045618eee3e8440486b10c6a1cbc28d894512d625a44278c150cc61fcc222856111f215cc241456189de23c42b084689f470d2c19249458eee3e84404851b0062202c4a2815b0d6218d439780830f82213447e8fa30cc6214c4cc86270fe53e8e28d84450bfe120a7d0c7770d6218d439789a51346269c4278d0f182a25b45ec866317e631643f987f501061f0c12d818b09de09e4098885b10c222dc45082a516b206e27cfc5c30acd25163bb86b10e5e0a1413d8c59128a1f0a7cec6170f56206a7cdc16501c13e663288653126d3e5e188828506253e5605782c505dd30962b4856b028a30925bcc63d16f138ee3f28e3a9f27004400980348c13182463a4f918f1e1a9a7c7c4610acd24f623c893c9f1b151c2d44f8b813e00925d5cbab05dd3e260c6824f04593e1e0c881ba9f0b18fc44c4f83932223b42d34f8191b226727bfc0ff01f602e27bec2a1085932e619e8cb89ef72024680877716213de66678f7798de34023e3c8531129020e04180810f8d1df63be880a983b1d7c60e4f7592f62b6a7b9c63d122d3dc638e86629e1b191c786462d8c5a10ba7b7cf6b1eda21642ea87350fe53db62eb83950fed3c5616d8f149ed70e4c7b4c7370fe933e62e18cf89ecf06042194efd87b63bf277ac6c11de93d960c080b89273215449c4f638a7213c43e04f6181ea0d9a7afc08f01b12e760d98b9c9ebb177c2b44ee38bbe2ce20cdc19b1dc53d6e46082ee9eb31b5c33f4f5798c2352a7aacc6105dd3d4e2c88a349ea31b743f74f4f8b92352a725c0831c953d360568eee9e971afc3f74eb5867a3ad27a4c6cb18a13d1e47c84829e8b16145614f4385ba0b6c4ba4f418b222b0279fc5c310093cf61ed880c9e7716345614f399e4216fa78bcf170b713cde23b86d31e6b1d0c33e4f3390ea02e2798c53709853c7e2e58f1e9e5f2c7431b8b0a97d72fac3484f2d87b63cae1c58e229e53032c5ef4f2785b63c9632b87e69e4716ec790cf130ad13c7e07d85a89e3b162c5794f1b82d202aa78ccf130b7d3c5e0b485be9e2b07ac1924f13826e02840124f11826e15b2787c8d511c93c363608c509e171d2c4024f0989e6216a783c58f152d3c16160838f19813ad61608eb49e070e4c3fa825306c139fe1638e7e9e030f6c77fc38d1dfb06042174efb944e003c009801112593be62c58af49bd7174c6f54ef79dde352a77ac64718c93bce2e485fb1a96323c4064ef182a6025c0814eef8b8615a2776c0ad1dbd3bae00889629dd330547654e6f9cde02e2773cea305e5)))) (q (q (ReplayFast.packedGroup 6 0x24f63ab893c9c7b14bc71e4ce98c7a33a2830c79b20c107b632981eca0ef195c83b503f8f4240d27d3c4471f4d3ea616c8fa88337094c0cd4ecd85223b327cdc1a1207d3e660528f9a9d57193c7cc4d358066004400780131249328e0198011001e004c4ba4c4d9946294e019800f002600444da4a4383d22c52350c033189901360088eaa806700cc521804d0dae34d2026c04d14a600cc3508a42a1530fac72b50a7873634c61988d30a1470b7c3f350a18bfe340284ec2d9081e0c92843c01500493e8e1c88ff099eb0f840748c8899cf180463a4ce58b861fca5f2c3910fe9296e1a982fc94af15a404f857c949f0f848284a3b8d821a9a519c4591c7528ae1d9880494472f9425640338066288a037c2430e2501b64cb87f480d70784192404f87aa3392019c04f14b633d451d88531332013c52d806d00d601bc52b859314a6208c4128a4f14661cbc0198b5b1df500ce4128a33006628ac3f34a2f902a1c4a515c18105a60b445178a2b071a0cdc1ea908f0fe9291e217843504f60a9a51dca3b149e013c52d882319cd28ee51d8a470d623e8c52b872f0c6a198c3dd909d10761184843509d809e296c4128ce69f47013c52d8cf58b2633d26aac2bf0625347e31d818b0cc9346e2028cac99cf164c5294a3b8b26294c68f858d147532863cb8ca0809f013c69a4c978f16202c142821e97e311843314a4b988a198a51bc0170049013e0278a33149628dc5234a4b9a3e355251bca371056295a51bc04f1466158467343cf98f6202a027c04f079e00cc5118591146e159c2358bf0944f096412f843484af095c153421f8c6a1a4a0cfc5d31975022e1688fa281131c9431b8cd50cca0e240d982fc810b17245a640518e662162027ca2b0cb600cc0458089010a01b40278051213a293c64b876f1496294c36f87db10521c6c3b58a57043e289c1ab821d033e07cc82b87e6973b172464990a4843f0f845ce899716b1067e0448085043e067c10e4a4b945642745278c970ede0ce468d897f16de1fa421288072142291c3bf8a4b0dc2428a852c5fb1911428e04580890fb61d1441a50a180661b2435381d31fa60af43f34d1b80661fac359858b148e3b4c51d4c979456022c0428d1b14a60ce464b89a5186e1fac35786b30b16291c259848f1475325e64b8a2a9a3728ac1f0880b213a293c36f8a2b07c226945ce8c01144d2e7668988c1079e02240428331057e414468d81d3146e08645ce8568a13f1b7c6004d1b9a262304044808506620afc68d9050a13b1eec212880710720136511804d0b2228da026c3cf0066013461a8569004a426e05187e6a13304ac21750978736425615f82ee939f11c44e750938f6e1c4a848c5db0fed3f0e1508fc28e6f1cdc15187c2a11b069c1c3508997c21082841c34d1b5d36fe3c5880a9b2f0e343fa45138a26147c3e04b9587c22e526bfc4d50b712d163618b449af30c0404f8d96830b116c0c24d6184b210b2101c32d04060c9a694c71d190d2fa61e98e22977704541c24b778e4a19924a4c7e5069a0c9a49fc9a3134e30544b68dbe806700cc69a48e187360bba3dcc90f0a751a865f48d608ce31cbc49f4033879e022c0448085009e422451b8569210600cc3298bbb0d9602fc25981d10d420862019c3cf211228dc2b384572106290c3388a4f0ad21184319808b010a01b4035806f148e1ac44a48657006602fc77d8d2914b623845bb89a51a1e1ee44bd4d29904a20745198a570e5e198c5b9c85313322d6a4a4d083148619c45278a470d620f3c8448a370ace11845258d071292296c412881d1466295c654885313322d6c61a8a26929319c4527908314861ac41e7808b010a238468089a51a1e25243dcc47d1afd19c61e79089146e159c045808900da01bc4118b731486191c324866d0ce21ee25b9c82314b620a452b882f079e422451b85690dba1fbc1978b73177635e46944b7380a20f3c8448a370ace115c32d86dd0fde0cbc4118a5b1052295c417856901160224036804f00de2dcc8468d290066195c3b587b98f721f6a694ca57146601b4035804f009a01bc05080bf14463bec1e8818107362d64694908fa02a10ba846c08b011201ac037871b0e4a1f6c52587090cae00cc050809f0b7e422e310857ca11301442ac90831a9e421e04580850dc612d26a7c45708f52dde6a7880891c301b4035806f00a217d42ff8a3b0af615f42fd8b7708b6238426c85bb0cae02940195085822a16fa841c6d70fde191c326808b0112021403684b50cea0d440f98218a103245c4648b948fbf199c3ef82f0a0ff061422d84590e214156361905487830f045b34dcd8766373283ec71d0de541ee00b80c4a0f33c3c1b0507784861c5a83ac2d305fa0ec61d783b100b141ce16a864d20e30c0417e867f0d020504283827100b141be16f82e112e541b620887a910351df613d877ca0d71b3460047358fe61fdc39a839510b141a60868146a0cf242c4d450658c9a1a0a831c509028a0162749c5531d254186364905f83ce1a9a82eca2b0022003c0098972a0b72d5c5ef816d01c1416616a82d71c6909f64058c2f02a209f45a74d9395a22af46c98aa6a0af0b5c32782d5136a0b4c71d84fd08aa11643528d4d20ab1b243b640218042007c335473d8096258439e4fab8cba3eaa829cb43175a333a7e6cfcd0b75) (q (ReplayFast.packedGroup 6 0x477e0e68353060947763c18692a36700448d94ed78c7a3b5a806c2d32019476e7e68d530b7d47662c58a98a3af1e8440d48df8c9e1e8462843f791be0fda51dc647147539c607d8e70a31b123c8c651d58272046a8ddc3cb095d46c65ab8bdf0c32185c86651898ca619444b951718c8e45c2891c6470d8244a2684c16905b20e1c7008265048d1a6e34d86190c2e205c4098e191a121f945294e198c32185c6d381f11c321f9416d91c50d5938660f8832d232215e40f64da785ba003c0f891228d371a6c00a91b11b4e105420b919e9b4f46c416e881b0d46448a34dc69b103646ec6d391c50b051a6e20a8417102a38648cf869b00ea19448c483230d591a6e7c9869aa3a70e445f28f819f020d8a8e8c2db00e1473e1c88deca39b079419651cb8ad6263c01251c98d9e12245af51c78d9e457a8c4c013092246228afc7ab22bd471624a8038a377037c8c55191a0520cb4891918b232246ec01a5029882e40a28e1c39b085d470685986a8968b191c5a251bf96fe26028dec72f0fe546ee24a86aca3730fe41c051b797be03748c851b5a16a420a8d9c00f002625528d8c0dd0b0546be20186a105a20d1c20090cd065146b68c886aca3571e943d190cca3531e643cd90cca34f227c42e51a58c32037c3518582a347135489851a185a20d246d7519f892a125c00780389c3307bc32980110f5638628cec013001e00444bc519b85a20d243ec469ba2ba294c34d85829d8707c47618582a33330841b185c31d8145e61c68eff22f223928cbc1430189465616883492175464e23c8566a323194c3288034a31f30546ee518d8d9e1aaa8c5c7ab0f5a43328c4ce510b05461e207881a83bb1e5415887da8317062c13f824f03b9313e6278630a30b06a40d18218a3070b5c16a89549fdf1e1c7f747d983d20ca21ddc7d90fa609ca1dcc3bb07720162886c5690ace050428380589e1316ec2dc810d099a01620eec1dd221a06ea12cc39b11ce265c4d28ff5085e2d6465d825904fa04ac7844c4b98960bb26fec3b51bf946068c08a630672297a8c0c34306762a528bfca6f06862b2a8bec415223d45ee0e086809a4f1dfc6938ce0a2f330545fa51779dfa3a0c852423f847e00428bac38502ce04628b9c3ab075201628b8c6c1189945be402916d876e0ed402c516b8976219a8b4c63719aa1c944c1516787f20c926b0c25f1ac1401612d90048783046402c8167076a08dc1bf403380660f02831c03320c541d60199074a0e700cc83949b1806626c27c9c0331f2530760198c1c9f9300cc7e44fa580663e92612c03318493b0e0198ec29c8700cc7214e4180663902619c033186538fe0198e3e802300cc008400f8066003a009c033002539460198e509b3f00cc6cf476580661d926ffc0331bfd310e0198c42877f00cc1df4b8780662e1a5e8c03317a12ee60198bb897a700cc5e94bbd80662ef202cc03300b12e060198b8096cf00cc5b34b8580662e128b2c25f0749458e35981b717b2097c17651618d8e1e648afc48d0d554576019804d001e004c00880390d55456e31a86b30cc5456601985e10bba01628abc33f168d2dde31b8b76a2ab09b40e85153867a3e528a8c26f06053bae01980131dd5361e01986130c2a361a838c033039a41c28a7cb2707c22b328a6c3e106210ec601983b0a29705141e6514984e209bc18251479e0240546cb51458ba62d328a1c6cb095545061e9881aa27f00cc5b38712a16b00cc19486a9216a1a9a6d9cdb30f8144f6294913b8b822fdc2dc91398276434a89bc57d226b027c0704e0182de3802899c5dd0b7d33de35b8cf6a2631c5c3888295048944ae388912b0e2944be19c8d02a25b21cc43c512b8cae0a4c1225129806611dc59c867d0d02263c284826f00b13c6e3f2816d1e35449e292845909ad449636686a697cf1b3c5f3512381ba0cb2890c2e105be24b288fc7ad1035434e0b290d2a23b05bc88dc1670b7544660868384a22f164c52e511582d615f2889c77f1511444619d8a78a21f0e34805510d914a226a885c1d7037144261ce82a30859441e06d8070a20b05ac055510393462d72880c3eb058e0c5a87fc1111b4e01c2611cc230fe543f63f98c8f191143ee2b08a8a995b079465650f98136040287bc58514fd43d611086f4a1e735246478d96a1e31dbc87650ef922e268c40850ed98462d32875cd97191e3cf2874ca7b058e29e2873c8231515439627d84d8a1c70cc466b50e18a8a437e7e787f2a1bb05ac20c50db8b8216e409d8116a1b3014c2f950d795721cbc55950d58b222972869c0a5022d434653e8a7914ba29ec867c33707aa3bfa7a0cf4114c54336019800f1f25432e8638adaa19318d446550c78b2229b2862c59114e14136545904d150d430e29085c10b7204ec28085f28a43148427b80c2a1830f2c2e085b9217f04ec28285f29daf3b5c69c50bd8b2229d285dc1e5064942e60a083d0a16f00cc0088013001e25c285ac16b177942ce14c804ca163037c2be50af952e42b62c88a5ea1571644533404d80660132684c0330c323944008800f20ba00dc01a832c972b0cdc5ca4ca98dca32a25c1c333170527663948d088f630b744ec47af806604dc02c45ef8f5e01ec3d845eb8bd601542f74fc58e5e36da522c0311f89273e22b89ce93c31f944f049d193a2291283ec63720f9) (ReplayFast.packedGroup 6 0x4a262dc841116c6183c00987e70cb2274c3668d86a50f103c943520ba366004c85b89372416248a943c7e708ae49ca942cd5308aa01d2787c3631e1e3bf2907c2d1060131be7bd8c6f241e493c4d2884f24ce27ac3318b30a227444c543528395520cd4548520b8c6e1c9490552818c1a004c0078e34a4ff15ec86680dd092200e2071c0a501c549f658f877f162d49ee55b8ab31576414c55c49b99372476c0b39279a47e15a2939ce35141d26e64dc820f0dc649ca93bc00f003549d64d1880ca4e749cc1e5924308c21b842dc85f5240246cc009800f1dd624dc4918f79003549ce1e59243093a2d8c009800f219a25dc5fb919d0b0e1b8c77549b993720f2c10785bf022a0de4938d1ad00e5494659f8aa506622b3a59fcb35167d4916572858f165546b622b87e69ee317d48fe91ad23fa49447b8880d134a213c8fc85871e5d26e692289b8a4d70f4c35791fd0d9e49aa937c2d1194926e61e5924324de26e42dc86e3240149be1e585bea4db16fc4dcc013001e26e423d50a1961a2c7c31b90a0a4d34104402524580ee0f2c2df92450b72205c03d849d24d149ae7bd8f71a4d620344d2884f23f2161c5858b1d1ee22c8a935caf50b0e2caa934c6230afe434c09c8804a48b0f2c2df85b924d2205c93586e3095217d41478297053612741e984610d5e47f48d6843b0d9e49140d98214a47f028491f51ada35a163c63751ad8afe02948d6526b879616e440b8836a4d301dc03d849d102e1b7493484010c463e642bf5269902e20d2933cb0d163e3dc4592526593d61fd2930caad24b7164453052578ac22c8a5b9cdcb1659279e2c78ad88b7b015402b83cc841f083c88e80110b7a495c4f38b72a4af193433c925a96e716f4107911d002210448ed836f100a354c2dc85f505be0fec1e9846124ae2ec49308f7b0d5e1b7c5b98b0d165a2c7c592880d0e3a48225b9c9eb16e620344d289a3109e305433187f524c72b1c1cd8a8496e72c3c5488b2715a62dcc6e552618fda27ca92bc5bd23b60dbc402820f223a004420883fb106916f6107911d0022279c2de807724ad497e19a9052a4bb164c53b5257802a15a491f91daa4a727ac92b8b0c93cf195c92645bd841e279c929864d0cf2496492d8011022605bc2de8d5304861c4c36086d30f6d496e16f8297047a06c292cc41108260042929c9e7041e0f2c2dc86e324a5495e58f871d1649494e0b7801108220fec9298834a4ab46043f55251a4a22caa929c80506de16fa928cb0f16422b4c5938aa90672414a924cb0f16422cac31b924893cf1b6c4f3524f901a202c8f8877723ed493614d82930e25492e3078b2e93cf006423d83cb248601544f352459ef631bc92292498bea199c49d8bfb101a491e2c78ae498df31bc595524595b22ba4587858718dd490e0b781670b79279e00a89e6a4830b6c91780c10386016291fc137022d2e4632682db0fcd083e5c8820f00f200547e68117026e15a2912cb0d244a2c9291ec2c118f948966678b1ea43b1ab40d487e6972348743268679244a14942938f59172148ee31e8692a4732ad45648a871e5629b291bcab9159a2a2c75a8a70a46b15142c78af0a4672b7431e8adaa453101441d5225a43a19e43268f59041e2d8c9129201245148c61df8804a45f0ee4916c34705f948ae5578545155948a603c80150b7a045c09c88051061489e24e857aa44b1b4c90e52239652487e2c98a74a43b083c03d8079003200541e984610d5e11ec1e5805500ae045c90f841f243a1b7436585bd0bea1834297912b1ef620ac85089eb1a6620344d289a3109e305433187f32443174c56c521d841e01e41e58015003211ec02a81172439487e30985bca43b48042de420f8dc2083a90dc653214531be58e8b0b162a2ca48118c6f1951486690b880a9dcb3b9458e5217960e1dfc582521586ae27ba909c35705f9083e371820ea41b17fc57451f78bfe2baa8f8cb270bfe2bba850cb25165a2bcc58f8b0d0e3a198c63790a09ef735ac583863d160934ce6998af4841f26fc1074d338b0a2b924dfc64d2145083e6998fcd06f60dbc10785250b6e131408680590af6134c40283d308c21abc36791f7037a09cc14f82b323e226fc8fa8a8e937f27ac90689bf13023dec6228dcb0bfe47e2906cb2715de17fc90652118bfe2bc2901c2b304e5083e9018fcd06de2014086837b1a66118483b85b90bea1834239805923fe0f4c2fa86af13d6483436781bd04e60a7c10782b320ea47c47bd89bf8fd626fc9078b31067e15845644f7b930225fc6228bfb1ef6372a907cef9165548365938b1b161218dc905c80d241331bc3315207900a0eb441c52058b2229aa901c3cb0b7248063068b2ea3ff2c945968b29163e3de458651fd95b22b9456e8adf1ef22b828fccaf115d22bbc6678aec9a67184c8fc86e31a6542ae855858523f7163453250aba1562b528fcd1f9098a45ba8fcc5bd06de20128f9d1f3151947de0df90c11f9a11cc1bd810d20ea01641078272a3eb2c945688b1f161a0cfc82951f394f22a2c5448a85166a414a8f8ca8d162a2c745858b2316522b3c1cd87711f8947be0868141070947b65a9830ea3d7164c4945025a04a248a8f4c2d30e261d1c6ff9119876244628f3c16b02ca0e1a8f2c5e10ad12fe6359821f17f21faa8f1c2e1070d47861f383e9169d))) (q (ReplayFast.packedGroup 6 0x16445704b35966a494453c52d5957a0fac55352d3957a0f6c56852d1956e0f6c56552cf8bbe00a294fc6130c2a4a7a966c00f022d4b2e2dc92a1259301e46a952a7963a163c56e524387aa2b1a6cad2430fee2d346ca4819957a2b445478f2b14e9129625287770ee62c42252cb130efe2c6a21bc35505fd083e371820e883f0a4c1478272841f107c10784a508d610da252c45708aa1c5c9268b4906f617040b78818886f1294370820f08ae114c22a841f13724a9c21b85ef165e20e41fd80130c1a14c221bc4110026184c21b52a7965e4a9c2bd458796162c7431b8586a58f2a7419a8a84a56b08ec38b420f841e4ad42ef92b9a5724b163708830a5872d5c5ef860d21994b0621089b982de26e295fc7e7257b0b8416f8e349d773aec57452bb8cda1f9a955c7e50cae4aaa940c01125014ae624e89fd256f183c2bd4a2f85a628ba95ac20f0db600a2959cb2f0c1e489a958c2fd060a0b5c0625049802e135482452af95ca4aa62c88a76a54f05bc30686a100260a6c356441f8db6107a94ecd4b245f2a2c4288a88a3bf050c0a28302a2570d249074fdf90a22ada71ecaaf01a6298270dc3b923bd384e0a185f29a9f0b449174c6f836201ca21bc8150a61108e16b8436883f083c20f8e1302de16c494e84231692206629780128847107c1078e130b624a740b78d4f22b2386c2b285b318de118435784a91c7a20643118423141e14bc90c871501563e6c130831f0646085240cc5df02de170c40c8613069e003c85b8633124619c400d4e3d8dba27f26a7c5050052353c00c8e3d0025384e107912b0bbe384c37086e31061386e11c80110cae386a709c20f083e44ac23591590bbe1294637849d0b86118435786e1255e10242038e130d964aa43d38011254d384e70987a700223f7a709ce131d623f7e0078fdea55f1b8c2ef883aa55b0e441c68a7ca55702ac03852a99c263ac4953d0b7001e34d400d8923254b18d43385243956630845634c6f883e083c24e922702de16c4306929d219a15fa20fc6e3083d2dce1dc82fe883f31bc2fa9243041e107c2ef85c307a6118435786e124a647fc3f989971322213c5fd880d16e531be371820f093a107c921857b0bbe0f4c23086af0dc21b3c63752a3a1a61702921c81724854a7e6c3926b80264926008800f13a5490e24e86e32141486616d82dd00e942862bd89fc9e3b494c2c38b310cc6214c4cc87f31e3926e603c81671aa617022c3cb0b165219c4591441f841e141423083cb093a00a46a780170776161c2e0816f102e26e4850862300f620ac20f50a18afe1f9c190882b083526e640b816f0bea26e4009841f0c1a20b493549b982de2e1c357807b0c4642842fa91fd05360a5c3568f7b051e0a4c1e989b908360efc13981b3249220344d2884f0cce163c58549b982de01ec4dc8622a14320b420d89b98fce0c842bf4587841e14146a78029093a0f2c2e183d308c21abc2c3921902de490c00992010c1a1b7436590a124a626e2921c6e30bea490c37091fea4870a5c14d85c307a61abc35689b90dc227aa90cc20f22570f2c014801720930eec2e049b99ef61fcc4cb8991109e2fec5b986632431161e00b83bb102e17021ddc13b02ce045a107c3bb08ee26e41dd866d249a44ac107904902de4a5c36b846d2546161a824c9b9253e0eea517c3b106050eee8249243223a44ac1dd8a2f252e083c23580750c464a8e94b8e34a093205c1dd4a2fa48644ac4dc820f05360fec2088293249a4a8c95387e5022a13341c28569017a01641da86e30dc220ca1ddd243223a44ac4dc820f1afe250478485bb00e6248c03a823b06de201485b83bb12aa28bc389864f1a6a1584370801a945f00e401a858100e601d495492a48777083c4dc912b128235fc0398075223a16ec1b78805216e00e4784823b006e1184357840f07fe40fc82e89751a6a18d451783bb10a6261c8248fb386721faa1ddc6af1f66199c39781b30776006a921d12b1372083c1e59243210a16e495192a7103214bc009897700ea4aa42c78eeaa5531b7436587b6a54f1c541bd85bea5470a6c5a48072a25744ac23b89b9225619b4926820f254638f436b816f001e004c9408586a54726e4895929f8cda49341078d7f093a1b5c88d8e1d006a16042c34e1d9c3a003a895d29f041e26e4895911d25424a8c00792791f994a8e94f820f137244ac88e92a308d64a0450752a593a63baa951c20f137244ac88e8817254349e42dd529f841e26e4895911d00f60a6c5a48073093a15a491f809f0b7615fc40b8622a4af2c2c5958b2924ae2c52936ca9d067629aa895c3cb24864a7493685b91c7a14bc6a78057225549b61e5926ca53b0a6c72a912aa5370ed41db847500b14a664a092850b714a5e00785272109161e4b189770b0e25e28e7cabb163a2ca459191cf151934be16b8d2ea52b10e413952938fee174c56e8ded15bd4a4616091d2a5132afc9448b2c93731b6c4dc528f8f6a294a946d227165d4a2e55d8b1d16462a34160871f23a54a265908b27239e2a42943c3b9060549c655d8a8d05820d8a905c2c107160d8a5f7cbef137546b603d84189373083c1e984610d5e44744dc91db022a0dbc1bc8805250a16e493883fb07fe482c8d68a0ea41717d4306920aa4e326e410791db022a4a142dc8379223a4a1c94492710841) (q (ReplayFast.packedGroup 6 0xcae4b1892d124a006c4aa832b0eee2ff250dc2e106e201cc84949378b7e0dd438b483385be286a336c16d01550ea630a82e1022a3fdc94b40e3842a1b3c11f8679041e11844a085b90b763c249b584d3022608ec336849d0dc2038c1bf82df2242258c039892500360cac41940e38476044c4a08bb7075209b40718c6f0cae4d8a071c11320da4adc0088eeb1a6a3bec071801b167e20ce98c8bad168d19b611f82151e1208ec4a0820f0cda0dfc16f803912c600d42c18b3a8cdb085411f8bb719010856370821483bf077c14e4215847e083c367866d126e08544198ea10b7e04343578f17240e17d416f846123fe2e24932838906fe08dc11e8059002211cc9004b89932e26444278bfb1b96264e252880890670b7c419936c842b085411f89370cf2083c24e92b71326207c997810d05be4a7c3cf823d06fe209c1e882ad053a06ac3f34993841e4c2a10ac23f265e0434089893705be19b43678679041e1abc254849d256e4c2c3098011047a0dfc10a83b51712016210ac2df265e044c9858613002208f41bf838903be04342308b2f08e601640de82a907520854071832f23e6264c8facb1d16523dc45854993a4a6264c8fa536d8b7216ec27c810d00b125ce55083e1159519b611f866d214624de367823f0cf2083c35792990bea3a848428963125a249449b832b26da25543bf8bfc865700d401b832f066a0cac4b9536b847e4dac784536f85c21f9a6a2cd010ee63512419c23706fe0ed41d48832a6db183c039929ea6d70ed44025369846e06c29b2c2df251d260e38f89831bd94a3e039807500e24a3a8a7d14f15454d4e56483e1153d4bfe9a98adea573256437a4dd7873637b250dc243070d19e611f820f05a619e450d85050aca45641d88dd7145d286e50d86cb0cf215a411f820f01824ae41698473076201641bf87e7046e08ec32c52b985a64aea959cac70e4a2b2a7f1c479145d286e11f8679041e15a406080bf08e60b4c1d8805906fe08dc7f14679847e0b4c1078a1b0a0a00a41d886791a7e0c0c8ef81150189286e3718a1aa48b174c56e4a1b847e28ac50d86c7256620c250dc6e114353dc66548b4b19a9286e36d823f145612741079365210a0b4c23086af249241dc92992ff0bde2cbc2dc85bf1e2e17d430691ff143608f40ef829d06fe0a7c157924525720e242528f7926d23dc2924c963006a01cc03a807126c62fdc92453699b6e453a9b3c71126421eda9b2c2d309f20f2c1d8867906fe34fc51781150f5e08ec11b9284942f01ec50b536380e601d40388a1aa6c31584559535fa5da476c6a9935d80f248fa9adcb4b0cc54d6656483d5153d08fe371823ea6af2ab49aac585155d4d469a88adaa6a7174c59253518ba62c5a9a7c0c506054d362df8f171a4108fe36d823ea69730846478d48a693209c56753478fee4ab453d8cbb15554d16956932314f54d0e16a934185ae258a968c80d25a21dfc99c533f8e3e1f0a52dc3b914b54cce7149333156d4cf605280349d933b2455f533b957a174c5565339956a0f6c564533787c22aaa908d21116554cd68128808a667340455c501f89a6407a155c2ab04e540be01a8037205d4076269901ca6630b441a482fc98df1c4c8598c6f0f6d4cbe2dd85bf0c26354a996c36126570554081532986ce0d8c140822ca64f041c02c5325801e042c9898058a6470e6c55552e586c60d9c1ea83e707d208a44de89f716a14b768d381b89f273e4c54b52b986924b925d5c2c7154907b652981ed136908fe95c92cf0dc208fc03c8f171aa6133440283bf10724ae4967823f1e2e0f2c7ae80791aa6133440289b10c2a3c4c2dd424597561faa11fd2dd25724b3c370823f093a091423992a1246220e430789fca263027c01a4245a59e0f2c2dc924b04893e4e1ea8ac0847f4b7495c92cf041e385411f92a1093a3e4c8988622a5bb4b7495c4f79953a2a845528f7915454c8638882950e2d4c7e19a834114bd46ce5598b5d1539409670387771546287c55c4e07956a287c54f4a1b801e42dc69a8011204a46ca122c02908f60f2c02a80570b7e3c5c8698e07002a15fc50d86230e2a01ec12249d38022274a98ec7a91ca94c6e0ef81b0a633003c85b8d350022248c00d872f22b54c5e03b87b6a62b2ae46a58a8aa6271ea411a8712a623044403852a596162ca458a92a516454c3e15981ad037a06a4139843f0429474616e91d0a3571cbc5f25131a3ae193c70a8615102640fc389829114a53e4e3278e150af62f7c30890cd23561c4c35682351d9908fe3278e15005211ec1e580570e2e3c5c11f913081c73e4c0f280e306594c363d681e70d594c2e40d93010b714c260e482fca60f2a742b08aa2a60b1584566530385aa2ec2980c5291aa509961328302a5ff4adc59752fd95560f8454952fb81b627f297cd2ed0ad14bde1c88366a5eb15fc04f8e34a5e7195c11f8712a5e3195c11c8716a5d7041c08892eb00b14bbe2bf87e701ba195c01a52ed8b724b7c2df52eb9d6201c2974c3d5154d43a66c590e8a5cf2bb49688c54a5cb0c9c192803503d64332971c3eb152d4b7696792cb093a4b3c96e92e1a3b63d7496fc169247d4b76967847b079601542df90d30afe2cba96dc0a11eb94b2e2dc92cb07953e4e0078f93009a0cb278ac60d0c2215fc3d890cd1e2a38d296cca7325af) (ReplayFast.packedGroup 6 0x16e42438d2d24e53f4696293e1077a4ac44028b670ea64e7459792b106a63f4482cc3bd05fa0c1416a8fe09fa34ac41a981bf1fc2329493790591b86121c3088fd09fc30ef4402875116ce1d4c70780bb25da13547f04e0f821a383c88c52b186a60ef42ef8b870bca072495853e18dc220e29efc9851e114f762c58aeaa7b70cd4664413f8cae06c209ec13d027e0bfa6e1cdc320b14f665308a63184229d29ebcaef0ac22bca9eac095017141de3a39076a7a7074c5fc536985be4da28f9c5c1028647ca9e8c2df07094f3e1498380a79b0b0444b53cb84660dfa9e4c01501894f1e683936e8b632e1c2d885b3278b0ed411d92b50fca0e12817c34d00d61ec481753c387160cfc216412b8256291a035c2db00d54f060da9328969727645a58d88a767175439c87f2a71b1d249d950d98c02180c7b6938d10b2436440553bf875e072416982fca77b1cec1c987f4a777362442c53b98cae44849dc8010a347006432a91a2a7731e5497953b7837a08e413953b58caa13544c251fd956a30845645077899a41da882c2e123fa4414007511985a6446402c53b3875e0ad411d81c904e54e860a78630921f243c9d053b198b623ec2414d73928e268c6708d7320454ebe08a82e123fa307c1c386110482003a619c65705be30ca9d6c2e123f94eae3c484810d214ea65098580a74f0b441a38324a74b434c2be53a3881a102c77553a1969e14ec0bd86309e134564784539f8caa1354924539da2b24e6e0608568a733164c53653978b26298a167c2cf14894e562c98a20a727164c53045118a221a429c8c5410a154e3e4d88804a71b3db473a538b921a14ea9c2c38106fe04349c2498d8caa26329c4c42510694e1e2798662a70b08ec02c5099931621544c08c15073e42643fb4feb982a311439c8feb22b542465c38f089a470e8c84846798d5e11846918678a707146446d4089988a305404445758a3615d49c0c44d09054dfe7dc86faa3ff256460a8b4d23fe2f129bec58f15bd46be8d78326a6f7163c5605379817e15b29bbc5df0acd4dd6163920b21c6054c04b8b528bb725744d345d98bb6176442c53738b8204ec7e44fa5839a19247d28682a6e318fc3484ce98a26146c4b58d0f19d1492e060924aa6d70e441608360a6c719dc33c532f901a20248a7877726a54c66252880aa5d30cd45fe52d192b21bca8dcc2d923712e265c48b2aa57745642dd529789b2421278ed29712812d8e78e8b62a53f0de426785c0a51b10342058010a4d3044c0084bbb85c22eea932ca2b039e2e1a649cc931015492e8ac856ca493121c22f5243a26215aa900c5bb0b7204342648058a3ff170c25b85b8a3fb04544a08fbb070217048ac814523e713ec2f94485890a01d2775c00f1dd541be16c906ea27749346f2512189a61e4c38850d98f162192195c2d3002a04544a080bf065617740e78a2ea1273eec8ac4f1d899e01d249bc4cf00251a7602b90d88657170427d83b1047f34fc1c28293048d083e325864d0069038e33c86cb041e19e4195909323ae206c98087ab0d3a447c0718f1d047e44ec49b4f1d8a0a22fc2bd85c102263c7285ec01302261702849c0e3217a177c84950bd8cf21b1c41846798dc619e4849c32b251941b6567839b151931be7168ec88f9b230485346798dc6038c2ef9159065614141078477093a1f34235823f18de19e408a924905be08dc1bf9173107531be2ef915918de1f9432b8fbb022a492250dd2e915791f3650d820f06561f3278ed26b1dd531be2ef915904764ad42da847b1075286e07185df0656170c10784610d5e1b8423b849d08d608fc50d8f7b0af63c7250dc5df22b2286c3f286571f7604549b14a1ba56a08ec2da84d3217a3eec50d8382941b1c945634581807200d42c046798b8242f47dd82e125090ade15b917304e511ee8b9838286571b8c23d8a0d0c1e0cac370867908c21abc23685f523fa163c6378b2a97670ed45d9501d8efe43b2506cb2f0cf311ac195447b8656115c07185b1264241b4597832b01c616c422b9321203a004c30a85df10620cac07185b108ae2832195c0e3041e08fc33c85050bea1abc849847b25761b4c36082e105be492c19550938b66456485e8fbb05c2424a85ec2df046e0e1a849ce3500e64a7c939506d8c1a1844009501f8a5e1ed26b4d0bd15c5038e37180e29a6b174c54b42aba2e60aac02c40e381c634d46b44f7785720d342204d6988aa16e269ac0e308aa005c6b48d350b7e3c5c9344efba4862aca6e5d2d1101135a607184550b7e34d422b880506e61f9a637cb1d16162c8c38e8c6e9a6b038c962860f126d31be58e8b0b16463ddc6164bad901a24b4680914e855708cc1554b89954a0f845674b3f83ca0a7249bc46b165d24b65658c89154119b678b901f2642004a1d4c1af0fcd038e37180e2842b0df438b40e3842a1b3c11f8679041e1abc07186db125a1b8424e8b3f0752249484285bf00e601d41ba871510261eda1d4c93709f245b4496866d0752492259fc6cf0db61b8424e820f047e0854071892d167e2494402908524912cfe36786e1042a038c80f8b3f26ce204c3884b3f842a1b3c36d86e1093a083c11f80e3125a16dc402838105c24922496d0770b6e20ca492c7e50b6e35a2336c9370b6e20cc80f85f514360e1c11d824100b20504195866d252d))))) (q (q (q (ReplayFast.packedGroup 6 0x211400688b911ea0a9423485390f912cee3728a1513b6195c32a881b12c60f4c046936b108a22b47c44709954a2a341c8899d10aa26444698acf24a20f54217920b26d605fc04e814a89471d840e2868284231b843848b3b281e4dec251821126c64f9c59785b90a524b2c2dd537b8dc2082c251870904224d8c59d940f27ce4dea677cac114fa34645314b8f8a52136259dccef09461c241088b8f1675505e0e6912a99df128c38482111aae2e3e10588211b822e3c67785bb0b7215f4a0b9115259533be1058b8f1b8220842f185e50afa434c2e09417222a33baa0bcdc11e0e03741908937175e00d29f3c5df27394e1e287822727ce0a92108c6e10e120844a0793870b7616e429492cb25422cba9c3c7090422128c10585df26f7178c2f2913d965e44f467752cb8afa434c02a857b090e1362951d2a3165d2cd656c8b3515b54a8e5c38dc1171e1ffca0b42118dc21c24251820b04224b2c2b38b2f235b16ec2be8b8f21a64f948d65219899e34b48208117235b3694402421189461ffc108511580f246b2108c4a30416208425185e50bc6177c384820b042201ec83fccef165d3c1e20a881a8423128c2f285e30bbe1c24105821124422cbc5c7d1151b81133e20b881a8423128c2f285df041601e4256821108324fca256c079002e133c08b85c084231b8438484a3100601e407185e5170e48643f38d070cb2045c0d781a50b8209cc2908525042212b259ac77120f91c26251820b104241fc2518b350b7616e438486ff0fce038c40280a9208250145c74b35841641fc3d487a70946177c5c3875301c62cd45098b2f1d7b15f49c38cd781b643320a5c42d085e09dc0a58ebc915f22bc0814b358946177c83f92a321d22cd4a008b2f0d5e1fac4bf8b6f0afa032c9bd8f0719ae29e2783d0e31e0d4a8e251820b102a2e1c3a980e30bca177c95187e705b60b745979387a73e1602951c7e50e124a8c10144ef89de4e1aa0aca850c6a2a1a601d41510362d9420a84170d424334601507f894650446de498d84162e1c2f187ff100607240718eb1283201e4061907f131a01c416b82fd042612b2a0cc1c91036505e20f8418a44f489c9cf857d1b82284c86e803505ae02943f385bb0b821c0c5c388030392107aa0acb871006504e0e49330a823177c2dd92a11afe16e408384cd16ce4baaa07c07900ee1ecaa06c69108fa4ada89ec52d227935d60528d750b8213ec2dd53ff84c62dd29b9c4d51afe4dcc8d15325a5e64c940394fa586a63e92713c63d1c4d4a766e093ff0af9128e36d84a29fbf4a747ef9314930b134c4c25229a452206aa05cd3b043d50263e084b708fa14cc298540789a626b29f0d3e10549128e2518dbca80b16ec0b2857ca8070d4c0df8304a803163c5564b7386a62dca5c9c4cd17254ff63d9881a89471b84251876301c64ff410594010f6601dc9ce85e10bba2754677c57d256e434c2438ceea8031b8441d820b2802102440d54018dc220ec251876301c64ff4105939d0bc2177491084071035128e10586e127fa128c41d530f85661102251c9d50afa489c95b939f09464ffc6e087a9219a036c0b285810b824aec32b86ff261e1f9a9ffc407222a43329fec96f13a94fee370883aa7f314242dc53f788264eb403853f589f617029ced39d0b754f7e26993dea7e7370459752458ede461a849c5b321254886966801319dd451649b84d8a22b183c88a4d959b2a4cec91092450e4a365c8a28ac0a7e310446198072a7df4ab43fa539da47e15b2976c0a10ad519b632a84d50cd94b165ee90d096f704545bd8bbaa497014c9254f15a73a0162105c20b24ba2caa60dcba512da1dec10f82790f85288e9f084c089534bb42b6420b8db6082c4f28b0a84174b14370820b1e2a2c545918a7314462c7438e8c1b0ffe12a29f3c8db27c3241445d52d791d6408a60dcf1514e64b140718c1b0b2248c62b38ae09837177c96b4a239e2a2c543708b2314e6082c96292310e362d9c2f284a98b222b843bb85670ad212a47898a23183616ea918d2c50dc2038c9f093e70bbe15b49039231099a4bb29f3d2d91e2b4e64962820b27ce3c546de93ed8ad24fa69f48566a7d7164c53753e99e26476a78ac6af258a082c9f493e70e362d9c08f911727d64fb43f589d5065e4c7c6de856708d612749138f150afe0c8497753ed8eee26044c38c4512da2e945f98bd922b6020c3e08f6312f606dc29b804b088a23d447e84690b0a120a9f5c6e124e54fa607193e90ace36f29f4d2c527cf177c6dec58f1b794f962dd857d014a41029f1ca7b06822982958c23b177549ce2c98a70a0b30a440d381f29fc3045403a4fd19a1e3382511c6af134a269c4278d0f12da288a66ec4cd22d9288e3e085330d5e18d43bb86791445140e3a9807d055244fc38b85290f6d082e96286db0dc21abc1058b15164618d43bb93e1077a0d4c95888051fa22c746d2850318fe4cc417e8abb154a4d3466e8b5c9fa30d4c82c83bd100a1c6c1a981b3037e199449d8bfb077a20143a98b670ea23f84707926f15762d745524cdd896e268c4ac907c8a071c6c58a8635036607243328059127613f45fd8cdd1325082e96286db0dc24f841de8fd1256220146d289d506a6082c63f82fd060a0b5c9a682d5018a4a142b3420b841607240df80590a06141c27e84ad0b7e) (q (ReplayFast.packedGroup 6 0x21542a590231fb6202c1b0836321a24b143c58f89016e22ba89ecae315ca29945608a7f268e405479651398b0a2a6288dcaaf15aa2b0c75a8a66a227215479550e1950a1c74544507f9a5a3f9281cd23715bd3f9600b8b8f0b813f1656f914f246d3e065638ab3150a2c3c56c8a6b07b63ad278acac30b0a2b0275ec3d526e936ce45b82a49aaf122c24384d902bd353e14b81f29a072c943bb8b2c94b72c243bb8b0e931b01e498b4967957a2b8c5968a7515a22a3c9698eb492c714243b6495f8c9a187a451c07100ea01cc9104709807201d481c4703894a1dc4590458782763482275c01124ed03de37180f6899f36cc3f94429957e4d8455c43bba5c62ab2167d1131521084656e877f15c903de36d80f682bf16e489c85c081ef084458a86e104161abc07b82cf02be03dc410820a859f03dc105882101ee082c10883bb0f4e1ea4775840902921dbc58a8b0b0c6a1b8455d8b2314a2276c3578b290e5e0b3c6bf85bb0b7204440838165099a1bfc4b1857d09d601640c48af1154a0acc16393b707121fd44cb89991a1e133c44c42cf84222c2c3708b2316521cbc55d83bb04161e9c3d48eeb029203dc3b78b150c6a29444ed86af0b861fcc9528997133211846878703151a10a4570858715e248d460d8691059a0b3a2c3ca131d7910a658a86e116461cbc2e187f3132e213c61581b31a1e052431a86af0bba10a46a78a5b154a0af46e885868e071abc3708b230e5e1fcc58a8997109e30ac68781490c6a0b040da84290b0f1cbc3f989971a1e266458a863514a2276c57890df099f306c3488551148910a610586af281903de10886e1099e1abc5918abb159e2c2c58e871d0776503c3b78b150c6a28544ed80f70b7616e495080f5247e12dc2948ae11c4e1ecc4ad895f12b209d442788c111b225a45ec87c30f8206cc12a8429151a44ac55292cb058e48d2214d20b07b210a405b8e4a81ef165c35782110dc22c8c55d8acf099e03dc2ef85e50bc6082c89e83ba899f4fec10883bb04161ea43d38eeb099e284c46b87ff1145133e38493fb04220eec10587a90f4e3bac5678b1516161b8455d8b23151a133c5788d57159e2a341c582c10f521e9c77581490ede18d45288a1513b61abc6bf85bb0b72447446b810702ca133437f818909d601640718aa524a2092c2b383d50b0e2b843818a45190e1a442328467128e211462380b710b91c261dd871b11461c2246bcd7f262216ea451c20b01c61e9c3d48a131d7a27f2384c71b01c64fec10883bb04161ea43d38eeb159e2c54585863515762a3416084cf0e1235fc2dd911d01ea05942b384eb15c22a9491a83d511ae482a384c211159e0eec10587a90f4e3bac9fd8a8d099e355a2c3c2a103b210b410f8bdb11c513ae8e88202899f084455d94050afa177c06f8a7315c22a94215c3d51d690eee10886e104161abc26783bb10422c540afcb29084a2c2c5918b1d0e3a1dc455d859723fe25a43e1829f0856170c2dd85b9096e2f144ad895d109e266461591cf1bda06cc1a98389060a48fc204815f088110ae5918b1d0ee22c2c38e87c30f822ca42c3885109d6265c4cc884f12ba30ac7138bcd04aa4e1a1ddc20b0dc2084455d85970d5e2c8c2678acf01ee45045858b1d0e3a2c543b88a51142a276c1dd85bb0b7203d425b8e2712b6257c4ac8d131a1e23644b487c10f8614dc8d6921915e22a9469c82c708fe0d8c2158d028777082c2cb86af04221b845918abb099e2b3c07b85df170e0eec1e181c926624a8a1ddc211151a082c2cb86af0dc22c8c55d84cf159e03dc2ef85e30bca41fc10885970d5e1b845918abb099e2b3c07b85df15c217941608b0b163a1c7458a87710c6a082c25683bb0e122bc491a854512b625ac76b94091c4d1c266e0857d222a0c843f343bb970e1dc4683865910360eec0d781a50ffe200c2e08273096e0a7c71387c3177e259a07bcb0b163a1c7458a87710c6a294450a89db1652365c1c68fc5132e26648fa898316760a8c427896d12ba08a461587c11c4e13ac223850f11b6241c451804b109a00340dc83d901ee0b148e944cf84161c2441084ce8e0703540588fe4899f082c4c685b9099a1c242dd8b651afe08443818f8116ce20040858963099e04dc16a81bf0605133e108820b131a2d943848acf1576133c55283d528223c545704f81a5d64c94775470384161c24a0887031036446c40293e5165d300e46b8362899f133c7838eea931b1c241088acf0416504457086e11576206c1e98c031e2a082c913898c98072b3c55d8c031e2b2a3475a8a729727101c2048eea8e13084458586e116462ca43978abb162a18d4105870916ca16ec2dc80f5099a48a455282c7135a2b3c94e8af117262a3478a8c1115c13c561dc835325423c54204815f261d30462e990e09727084458586e116462ca43978abb162a18d45f28997109e48d433c9230935b0b1c1c68d9707aa3e02384c21116161b845918b290e5e2aec58a820b0d5e170c3f992a5132e213c61581b30e1220ec1a98c11172626b41dc84d526860bf2608c7e51822206a91acead15e12cee150877b1f891c265948b0b162a1b84591872f0b861fcc4cb884f18562a340da81b705822644469899912da1b9431a8a1513b6082c35785972452306c44c84490e12109459d8b93280e4a7457892350aa2) (ReplayFast.packedGroup 6 0x8f45cb8420a7e34f9c1d982d306961b6483982fd24ca30740868fb6a7cf19243a5926527cb1a0c071867ea0df08ac754505d8b6a0e0a685c04d0026433482e906f1a15406e90c901b26f6328a9ebcfbb048d4f161ee82a108654dc623f9370a76f0d446ed53a58da23cd2474c2bf1131189e1cd843511ca23a460a896d2066189c3e24d818f86360421a4cfb85b233ea683cd071d354e1e15087c2a707104c9bd5219a4320b8408a8ff6a6f7044c419937580ee18549b193f6a6cb10442098ca2a6c7135485e52198f52090490c865526c3135438c535f8b0a2bb29a8c69d12c54d2e406880907a61dbc619470980ee044c2dd85c109f6388434e85f3070a050c384934b09b20064123534b89aa090c0385343a7ae2ba2983d307154d4d069828ac69ccb0b1c7325321839a1b6c340907320e211b49a05317970e16ea79ac6491e694c461ab8ddaa1ef43dc540530f85a241c297bd0cf14cd4b9684f8836a5c710548ca52e18216051a950c00f00264a82965c81d15794aae40e8af2a54b157417752a3867a297a950c01112ed39ce1988d3105de06d4739529d8c921d0c92646898f921a243e252778e6606dc5ec47359ed61cd2927c807249d047600a811ca4a30b84928523b8bbe48ea70cc4151c3134260b78d08a4df1d4c9e2525b8caa4aaa381c7bb0e054436767910ca3db0c4406b80d523d9441616392e49c1f383c02c4bad900e2eb2384c115220909f6040827c8783008c384411d878204724bec02112f92cee3588b3a98371ac460d52518fca4d9211fc2d3047d48ee97093769c331eb470c521d8ca64872684c0771a1148c63598c969f6f0b4c7db42b780ae0ada915c56526bd3e8e1608fa2a1c70afc87152198f524fc2381c6870e05485616092f6a09341246bf520f85aa4852886c271221933ce3298cf29c83195c7204c6f86ba31ba8fac42523e9128e32684a2a23713949c1506385ca4942821c34724dd236e27288da927b191c49e4f5988aa410a767c27120c53ab603f808108693a763a58ece97471de45a743cb8f06076491d431b8bfe373a107c2a7086108360489328816f03dc60080f7016e48c410790ab0afa15ec3f7815f090e148418d83cb096a0d447cc820d041216ec5c388030ffe4edc13985810e1e2e8a18dc6490e963d643f380a70636068c1714d5787b6352474e920a841f355c07b8ead215616ec86c857d014a083c3f3831b0fdd3ab66ab8ead215616ec2dc88af21b20d2c168920f0fce06fc22e86589d5b355c05b882b24623ab42dd85b924ee014c9d24eada23602dc4158f7b1aae48c469984a51d5a0d442dd85b91a5a49dc02990d3022e059c19382bd24b62ad4557922b2431496e69991ad24b63d6a93bd277100a04e41e34ead9a6643a49ab91ad18de3ab46d5527789fa1d9a92dc3db1a923ab67569016a46f0f6c81c4d57816e178c855857d1aae15ea91aca7715223ad45695231905202da88dc81d016d405e88d8a809c5b3cac61c8b829bb3376456a40b79c5a0d647168357016d3c0668a8e7e8a97308480a8f0084b3060496b40b7a15602dc07b857d0af6122c2438259106e057c2a586490fce029c2c081a303521a0433f849f0e9e1bfc40d90170431152e6ba8d5309b2083c9184259a15615ec24380b701ee208c2a5825912cd152e2be86490e861f9c33f80a70346160212cce2d2156152c2be80cb06a24abc12c85d30b2248d45304259955a270451a89fb158229fc54b83bb04b148d65318a6f0efe4d2a918c4fd0cf9337e2a88cdea0e7071c83952278a0a19f290ccab70bfe39f28fac55f066e29728e9d3211f361c5a8d6cad515822b9453f8a6507b63cb47418c54a283445440d5113828e05840434eff94c60f5452f4d4b9f262a5c5608a65066e2b545608a9714ca3bfc66ccc3919b10966163833104b13366163833719b1157e198833314c502de05b88250abe2b8c7168d4b06ae2a3a6a5cad1157a29d475a83d506a22a9a66dc99d10aa433a2afd14119b638b488992052196444c2e9832f06a2157c5458a7b21a240544e5455f8ba6496c8748635255a352c8d689970e5e1ac444c8ff10abe19c22c4c58914c5444e5568ad9158229fc56f8b5b06a226747c9911314c9336e41180b691b32aac5638acb255a336a05bc0b71c5a0d642a5835911b20d641ab83511f8a3e042b092ae9d5b3ab44d251ada1d22a2c5518a71262a0e4419980b51ea9350e1608c10816f20bc71680b70a970cbc9a8854a816f38b441780b711b32af45718b2d15a24b4c1ab8a8f1d6a29d205bd0ab1c5a20bc05b91ad11b24aa42e99347133a2154197857d0196350c53e8a7b1e02297246cc8d915c946b61a585bb21b33e642be4f5b8b22298a12cc2591a26438a63ecf5b04b1236655689c1146a27ec56c8ac114fe0b041ed85bb01ea31f48e988d511b21ce439d89a3133a436479e48af814204dc06240b7a19642ac41785c301ee15f43f780cb016e0d5c6a18a7a816f42ac07b87ef065e15f4065882f0b86165c8a088af1a860d445489415016d450607b8c00a27b050c81d4e2d81ee1fba6a1c597115e496c457832f06a23e0431a80b7165a2b4c5548ec91a8522be89e8aac8a972ad458b8b1915924ce453691fd202a3bfa05bce2d016e29d45688eb5151d02de71690e9268e4ab44cb8991133a230444c8bfb11a6))) (q (ReplayFast.packedGroup 6 0x450a785c77315b92ece78580b70d9a2ecc32886530c9e2edc2f192cf20bb030c45f8039004612ba5dbc9410b724a6401c80230a4212ba5d9c0b70d9a2edc3f3905d24a212245d986a903ce42f282ec5e322da2e1c2f28b67047641725dbc0b70d9a2edc3f385b90b7650449284bb78fce42445db875310092ece5c384590b6a1a945d987b4a8332d9c6ae541188b2044ca02c6a921661a928e2d1c50af53c2e7858836a53714a429286a49e1702dc35f8647281a3c2c2dd810d183a19f44df92989e171d2c785929b0cf94a8e8fa92a2a60b4c1493153f18a4a12aa9f3d2bd14e94f3e9fb837ea74b18f437a537b96f62eec16f8072a60b4c145644e63857e398a9a1c64b0c9a01d2638c2e118e128364068c8f0fe925ce723897307c228320e8c26f03a14d060698a628467250411e8233240201ca99ccab3156a2afc55c856115794cde940867d09fa0162983d34315d54af65368a710ac229aa950d353229e0f8495052a5a6822b22950c561158d4a06340826f0cf948d65549307153d481615f8331269d47ce8a68113275a20cc038514d80ee01e49b140b7a156096430780b7256e15f4245881d104644648668411275a31b4070511980f22e84209937b281d43f6593872f161d43ee5438a91151e43ec542504780aa014c3b6501d887e2dea108c21115b51da64e68a071482219a1ddc5090ed10966620804c843b0ac40f2821c809b096484f804d016e17d412c901d10524abc4b38c5f134626ac60a8855268e174c1dd501d833e096275ac59114dd2dee9e78384809b4abc5bd804d2156096436f8c0118da20a464885f51ad2407456d8ac1152e156c1f08eb4a03b3dec2e9904715922b1c80e8acaa08f174c90290ad208e43f469ac7251511307e06f90cc96f742ac12c86df1802307c49688291ad22dec2fa860d0c222df49d782e1022a003c1e98293070a20341c489a3182a1fdc2e98d351d6a2b025bece3501c22df25bdd4050b022504710857d280a160406d93af05c22dec88c829317753c9658b8a7515a22a9c58f8181066e3c92823c2bf07360f841988ecb182a311c48b92a50fed3c961f092d6925b0b7c792419f86a23d42026d2af21560964414804d186a24b464885f5033e3f162ad93531019067e7a089a3182a42bc1f08eb50b2229740cf8a749d6b29945718a7f19df0e6c0744c918af615f4a02848b208d24b69d28c8108da4af22adcdcf1259013616c835110fe22cc325864d27ce045406e87b1015610340268f1d0c1a47ca27fc4b3096213fc061425998da096405b85f521561b8c61a8fc519de40944d289ab1a26343c42a855b1f02324475a455b84b231b461a8cef0dc602dc2fa8ddb065e156c41b4eb5a1d20eec75a897b08fa15fc06590ad21cb0c4473f933699df2afc764923515c9156e81289ab10aa269467783bb0ab63ad21ddc3bb1582299453f8f2b1559156e46090e90b2229845318a5d14de0e2c73e855b05dd33be3248e9d281a06cc785838919dd409681290e499df43a44d289ab1182215467782ed14f63bf452e50e59b524bf440750e19582299419b8a969d6b3ad456450bb95821fb453f4eb5a67229b45438eb51569096612c8836a0d3091c1c150479f3235d62e090e50b7509669f88259278e4fc412c90ab18da35d42fa861101c215fc23e92af1a322694687904715b62b644bd8adea08f4814863897b218935d62be94051f3203842e085bb00f24392664c60d0c224a02459c2d9081642ea0ccc7c30f820a8c28784c1120e22cc7dc8bd703320c5a609d0e115151fb61988cc884b34fc485587ed20d21f94325864d1c6a096408a8adb15822b941088d750bea20244d58855022a35d43068611254229fc5329047152e304c1f090851c4613641c4875f100942260e58684a08f04541a880dd0f6202ac205840d0192179478e4259a1564fc4834864b0c9a38d408a8d750c1a184400785f50fca1fb436c8ddb065e0d446099085208e0962609cb87100608cc5dd4259822a42144028d5307120edc34280c9036602ac06592a91a32269460990ad057e2a1c53e8a8914ba0f8412c4c13a29a304a68cd0891a324d4a8a6c8c11a2645346774d19a112373c4b94c1394f22a8454f8a5f1b9e304c68c4d758af615f46ba85250b8141a685587ed20d150362f28b87183a50260e5867ea0d31b643f382e105be21fc71a80c7280a184404380e10afe114c33e8c1d10021ffc83454058af615f422c8f990b814fee3f88836809b0b8406e840b081a013419453f784e20f429f8c8372156307c9f887e50caa195c71a811527ee2eec5bd83810482184421053f7900645b42669084a7e316c43f34c1f85b221fc1a88a090cae4f9c3d8811501ba103460f86a106514f9e01a8037065116c616f82e11c6a13542d88b670ffe3efa2d8c66d0b62357282ed05d25694d3e7aa87f6a583134c2df52b1836619a2932c33701b147a639290fca2430b2c4225089894a203a83bc2d30cae090c84491e90f260044089838520ee0ec288cc1150842003c78e83811d9e4482844c795048247a2707c2d30766383c9588dfd006e01cc03880352111383e5c38a2b0ea2383a5cbc05500a61da23f6c2d3076620749f393f1172e1ffc2f185e5170e49949a79075022a2eec3f68c2904664b043424b97876628ac60e875f0ec2043488c8c291f6e) (q (ReplayFast.packedGroup 6 0x3e8a069c0d320d3328c07b8823104a2ce423b8185225217742b58079222a19249a1923f1fca206a069c8232166328c07b87ef065e20948e08c3501a6467c465c3d5153e2a7431a88ca81a741a487480d2a55b163453142e3802e00641718a0881a72abc5498a6114f6034c0c08f1c9947208c3078825103a204c65192ad0c920d3c59c52ada55a501e79d8a6297e3265c056884f17e215aa956d2ad27eb29d495fc58d15e54ab685991c1233e41a68348a6d14be29ac31a8c3523ea232a834d069252f163454c51c1a166435c3978a6b15d2336454e4ca38c26183c4118ca30db2061659c8477225217740c28db7818612aa651c825103a208c3078613186a43a430a92530dc61fbc19791c1159226f45188acd1556298c5658ad1158e29f465192ad0ee21ac47f882751b6a36dc5a580b30a72210a8e0d2532382494655e91e9954e0f5471651c19ef643a485991c114da2bac55a8a9f150e034c0c083d51e394706465919f955e46262c68a609197365c4cb899d11c2213c42a80ad0ad611844658a6b219e2a72859ca7115462bbc55c8cd999b2433a834ccdb1b2d38868748997133a230442a8e2121a13fd67fa90d09c5b2af45688aa714ea2a3c7168af2a06f40dc5558fa314f940de80f88e1a1d2265c4ce88c110aa2384868501fa7de40cc53d501d86ae4efa78ec3111872470a46cc8e7132e434481988d89d5711c48e54e2187360bb270fc7a520bd1e8e3d194069b4f07a41a88a0fa16a36ba4bbd29b08b250124aac7a50e31248e2e085b9027612b217cc0b701160be430a8413104a475c40e921b0226104c30a80771e160b4c2dd8e1f0d3a41a217cc08b1046022c17c88bf8c1e42aa262c7ad00e612244fc42f9811602dc24984c50d960be2262c0b70116124c00a81151282003c2e084d3098a20748e044938822447a17cc2f9002202dc329808b0f56313217cc08b016e0be4328864f0c8e00e40118075176e00a4257850101850be6a0d82f90bca447c00942f98f56124c352408b816e022c92886510ca6193c17c811302de4a7a17cc2f9117e02dc36292510116248c3068955001e102c6d349558ca6194481b49238c4614ac29781e90d550be645f882f117e20a405b86c524a2193c32986510fca022c2fa8923022a4eb403d879b142e2dec4aa82f90d561a8495f42f98af202ac17c87ee92ab301c71092969247191c32986511d5646244aa8977124625d44b885d323d122fe05b86cb216602dc928864f0ca619443f2808b117e183480f8039233e045480e87ee917f42cc05b92510c9e194c32887e50116285c50781151e3a3c2c41584390d3a22fa859c0b70d9642ca9ebcd130fd94eb62108f0aa16702dc04590b30a56123c31150b3816e494432786530ca21f94045901f00f614bc03a81151e1642cc210501fa03e1a8414c86aaa03f407c8ae86ab00e64afe1488c70a03f407c14a8c7100e54a7e03b807105c23c2a63dcc7b1011494604592510c2242aa928c0b701161b2c87894050c46125495f51c5951e293c56850f18a5614bc3524f0ba7ae0e1a657c291052a1a9a5d9c6cd0d4922fe1238bba8e132ba454e8b8314d517ce57a8a9115522e0c53b41719e162b7a072c23b0e921c4a045c0b702e21b14414808b0ca6193c0728115128207bc2e0869d00f613142f940e5a82203920f7c115117e2502045c0b702e21b140458bb3195e1c2403c8da303de20bc2104709816e05c43628bb305be20a404585e507fa1c2270fce210b75301e02a8e1e976702dc0b886c517661e6494d86a50b82124c7f04bb382e220a404580b70d8a17941fe816b02261c242e082e100e2116460390aa82e302dc0b8807b17661944329864f00ea04544a085c109f643c48e0c69d0be717cc1238145177543c60b88bb3016e194c3288075022a1704292852900f601e4045882b08421b2c859c6ab063a1fba5d9cbb305be2ec405b50918c6e1dcc0c3505d846e0e125d9c08b02e24dbc3f3929f00e905c605b81711766193c9289091022a22fe9fa88be976702dc365808b02e202dc2f283fd106d1c266b3870892f31b2c05b45e5a80a1a845de86a682e302dc36580b702e2191c32786530ca242442f1802920b905c604580b7243605c214cc29b0f690a363b9871d0c6e061e37985db101505c69b786cd28361f9c8e283790bca1704a0c84590531022e05b8bb30d8a20a49d6808b2822326c90d882f0519022e5d98829275a02dc36280e5011601e403d87991899039632886530c8e3aac4aa8977006e25e401c89711246174c2ff90f10d55022e4178829275a02dc362828d05be32bc00881131f760e041c381a7011605142dd408b87a2022c072818702e10a3641493ad016e1b148e0941b238a42cc22c90bd0b821e6c08686a70be60a3428485010fb5506e01b80390d5147162dc85bb0226501422c8038a3834eb48e0878f1bfe26d40868c04a16720a434e80b70d8a1aa4352879b2166091c0898d671c420e0a5d9c0b7243602dc5d9882b21564eb48e25143891a450a5aac49316a9494605b86510ca6191c9284bb3816e42ac5d984970af5504632886530b014b3e54282bf1539494686090c324a147069d691f31faa004c008803923812ece5d9883685331aa435282990f6947068e081eca4a300e48a15091816e193c3298651128216e494c80390a42) (ReplayFast.packedGroup 6 0x25bc292918706fe2bc490e8aa520c60f4c5998b15057e198c3b8893b190e2dbc23f91ec8ffb104c0898fba855744bc2ef92530ec617748ac85e10b864cac01b942108c211ac07192691ef62ccc3fe925f0556367477fc96f13f9367601b91f88ffb0b643f38659035620ec11b8d9c855701ec03b82ab03de265c0398eff0ff9497e58f8b25161a2a3c92f8aa6a4d300dc2498d3726021eac2e09269283950869b693c723954db6995803716ae27f28fcc7b31a6d42f62da8113217a274a155c84f186e1fac9638b370cca06cc155512fa65616e401b8567260234dc01b85b90ace4c0494c8d530a4a487459982df1df6461c4b7850d26da08dc2308c3b104245b459b837f100a1fac1e9871b1302261c4bf8c45174a2dbc33191f9160e2c244e68a41140e4b3c54e8b05158e44bc3b89370a83f1b6c940532b8c1e4bae01b89fca58b191c3f352598d8223628a8d38f1b4a1d9c6909150a4a3127c10c4bd59f4e2f5446d5225a4a6311460a87f3244945469c789b122a1470658f86371619117e244845e9df718cc3f34709953a3bec384517d95161adc54250699b36201282fc6510ca601ca71dc46b0acd248e367821684cb3ac403d84d3124601d438a8e3b017e3e6c13250379afe16e42dd84cd020e37fc97550158c924a027fac7a709a62f3c8344fe1a6560d9a130c71504c21f6a7aacf6b202a442277fc3891aed2ee62078bb89a1734bc4514bb9860e0b648c38fbb0f3e1e740898d0a838b19340e2867e86eb0dd45dc88049b3b0b646ce8fa89aef0b7c008823d24b20dfa5b1c1111ae92d564da857c93971e848eb864f006e45642ef8985069e20ec2048a5291b3191c94d8d530cfa2e5c99b4677964a1adc58644c58ca2194c03844b18cee038a1e4c5b900f601dc6a9939c869f447c18ec40710750c663288b550025068e16f90448297191c23889bf0fce0b84a0d40d3a536194c5b14083963a2c2c3928b28806f020c01b860f16ad00de04186cb103a448c6be832f104620942cb80d303461b9432787a117161a943538489063206a401b80a31ab615a42e19159069e092c8eb83d31fc238b40a5872f23822b1a0a5d407206e272c4c8899d1c42234c42a90d10736388c0a58a608347034c0418d7d0d96209426281a30f5642cc8af831d1035068e262808322462074411925301a635f41978825096211ac9158d750ad2170c8ac81a30222003c8be911f186a0f4c3b19253079238b420f8fdf11b206cc4ce88c11c4221549628aaa83471b2c6be912324a612c4915856922b2170c3b1832f00462ec40d68f5503460b541e48273053e501c9288fdf133a21548688ff5073610d40c08c4d9dfe2982262c08322461b2c40e882324a6034c6be88250c261854409915d096211ac26280730ca635da262cd7d2246494c258922b0ad216cc63686cb098a1f9471980aa898b417c8ae44b1865e159c2b585c3015a0d5c1a8903724a22b42069c0830d96208c6be921b01a61314249941d00f21eac246915f189a461c4fc87e5176e01d4100811501ce12c42b280aaa83b07bc011d41d08d6008c01c84fea83b159c2ee83c10186506624484aa898b034c041921b0d96184c30a88171026457426282e1022a424c9b1d1db0acd26d60af84d91aea015486940d381062e2c3d0864f125a48641709069136a034c9b1541183ce1aaa9efc17f085d48161698a2f075e098c1c251419036059c6ba85c1223311644fc50b38f5645027f0cb2521662b327b8c6510fcd232e15f839b11953d5616d8bb0810731b40414b718fca117a069c6130c2a004a041c81d01a6020c5b88f550c1e32427aac81d01064fd25f8c58d14e92dc690c892d17e241a485b408381a6208c40e80830c1e15f488c8b7119212f6e551897515152dc690c892d20d243324bac39b240906161cd9033057e0cc47aa408381a6208c04186d708ee44a40c28613268604542e0852127e1020e0698823103a20940418acd15863f84563872f159218d43588a95146227dc4de8acb278e1dc461a8a7d057e2d2c8e5846108d63dc43388c870f8e25d41d185d508fe15440c48b708107034c411881d010648644968bf120d2003c0098ca300721b8c27f4083a78e0d742cb8c3501062ea653684278b1a2baa041d253239611849ba93df01060666535858d15d1020e80d90c9188a25a4429899912762dbc5df8bdb0d621dc46eb8f711a722de471387c31d4a2f340418a811366109c23f8481175206629efca79153a2a841cd86b11ee14dd6538858d15dd4d964278c2aa03729bc2c68aec9fc324b480d8817102a3f849b250698c261e9c7f0c4d327be170432a8fe09947003c009802297e301e49ba48cb9eaa40ca069cca301ee208c40e88250b2e034c2be87ef01963e64648832f0b764aec2e1824b11c2232c55e8ad1154e29d416383d503020c4468988e7197e300454748e18c9244a2465c7ef065e232c5648acd158e18d439786b10ce211842b580ad06ae40da465c6e50fde0cbc61a89cb132e26444ce88e11c42213c4698855015a15ac23088cb156a2ae486b90c91565232e8688bf10296232c1ea872f1539052e1cd91c326d648f40bf818d0122052a5f8ca71219e2a8a4e5d315203e272c86b40d3903a4fd465180f7104620943f7832f20d2034c5638c3515922b3455586350e5e1ac453e93ef17e2)))) (q (q (ReplayFast.packedGroup 6 0x159c2ee85e1069e09949958073006e0f242a8881b0f3a488485889fc8aa30d3c2b383c90bba178413280372656105c256ceff2441108e0f4915e879300dc99581ec869f4cac01b8073069e45645dc81ec869f099499580730dc20d3a1e0c2471f510dd60098eeb002235d42c090bc869f16e42dd8941022624dc1a7801109b200e4651854114090d3e29f93f084cb00dc039932b0f3e3c1c0f6cc9113f907ae20a81eb05b60cb2069c2b1167d01ce0698037078211dc23981ed00e612b416b80bf069e108c1e4837504ca044497d80aa84cb003c70e87a704ca45621bac3c108e607b425680d300e60d3c1ba43c987921db21a7c0150bbe235c1a744ad878207b423580d30aa2284c038407383da0f0423980d30c1e184c30a807305ae02fc00787a925c638cc05585b70216016472a83c984e209bc697434f817e177c410938f1362021c9708b6680e71854309860f078211ac01b807313a6361a039c0d3078211ac0f68a1300e507b699581ed01a600dc1e492eb12de15f406d834f001d108e90c842287934cac0f685df25b616ea1adc72f1515086e5308ccd155507b6069932b03da3fd41e441ed806e0f0499581ed08e611ac06984ad0aa24e0c03880f70cae3c9c2da89fd0af61f9c24f81a9037a086410d82b306b516d699392ba8aa34cac1e0846b01a64bac2c0857d1e4e0382256d32b0bbe3c8a24ec709150907b623580d31396475c32787a116ca44742f2849d03d90f061e08b4107824cac06992eb273e4ea223fc72f0c6a267a21dcb0d18ba2c5a21ccd3b18b50f0699585670782472c975896f19ae15f2211cff52706003a1e4c07909a6436a1e0c0d30bbe0dd601b834f8f520c7618e881a8657418c59b8a8c83871b6c8bd4117882a4732071d31f22222972069c32b03864cac01b811708ee11cc21c80d31a0e034c23b84730872038c2f083c12602503c83f90da81c711dc2dc85bb07924c2c1558d2d08324a14820843b13e5034e23b8473087200dc069922905a24c043f385b90bc211fa069c03708ee11cc21c834f0ec6038c915846b01a6178425685210b6a4c046a98375087a206c859915f250a12cc0fc8422895b17042568111098a187c03844ad8b824b346908b732165034e2dc930b1aa626e420c80d3077210ec16b82fe887348ac2ef85bb0b724b248a841178656070c99593770872045a23fc03724520d3c3d586510d3e35d44da832d02ce4b3221cc43901ee492c4af847f22b217740e792810d0a192c7678d0a88ff16ec155939c88734964360864712be117c1f4cd5b2835045e9b685670bba00dc9bb81c30656492c99583c1281e41fc86d8117087a42821e0c037103620ec21d8439080e10244f99221095a01d432c8d5a8657070c99580370656118423b846b08fe2c745918b0b0c6e1c741f491cf132e213c33190c916660d3c1e0922914861eac77589b51372474419643c1806e11fc995832b08ee2c2c5468461163a2c8c38e863703860fa48e78997109e198c5998b5715e20d3c33481b703662644469899912da1d8c0718b2915760b04239846b154a22642a8854f078203d42e092bb087a35d4290930106ea12cc35590b3103609240ff929488ff0cac23b846103864cac01b83e908fe170c3fe8f7b16662f04683d2291a0e503c98090da978348944c087eb24a6497c963935b1fbd1ff69958b5713a911fe99585b90656354c4b792ea87d30cac0e183e7a4563d72195d32b0656159c2ee915903860fa407b92810c9a178432588a325da0f9a1f4c6c10c8e4a021f3c5c1087a148425543c195762a345918b1d14a228544ed928b242a26b41e983e707d208a440d88450ede22e443482a50a6e1f12195c56703864cac1e080f7065614842da84ab087b149422c8d7486574cac19585c087834cac19585c10a4200dc2b385df069e070c3b185dd22b20dd412491cb002e3f9426c881b0a4a20ec21e8439238e1b3c708827286eb006426c8b8f0a4a4872195d2ed23950aaea0781671035070e99582ab03860cac23f847705a645642ee83af0ffa12141ba8d77078111fe99581c3055611dc19582d30b7216ec2b6811308fe015c1d7848506ea451223fc7af09fa11fc5dbc1c720c911fe90086db176d070e15582d3265600dc77d81c3163a2c8c5858bc108c23e7c5948d3708fe170c59986709f3f00dc2ef8d9d8b723bfc6a94bc1806e070c58e8b0b16461c7499585590b2e4ddc594847f16662c543b891ff12d21f0429b8f9f1781070e155932b1b3a11ac2398fb11a6e45642b29205145e04540e1903c9a6f11cc23580370b7213642948d369f633674239846b265600dc2ef85b91dfe13626cec2ab05a6159c8ac83af090a1ff401b932b1dfe47aa242c411279508ce119900885574cac1558477090a0dd408a85c10a42149436d84aa8783004c1e04485a65607bc15584770ace17748ac89bf0782192ca0f437588ee4d0c851848485574cac01b85590b2e0aac58e8b23161618dc38e8375165211fc5998b150ee247fc4b487c10a6e2f042e185b9096e2f144ad884f1f612f0631b88510ce226644ae8bd5178911fe01b8b291646124c69b876f0f563bac08985bb0b82170c25b885117822f121bac03716162a3458e8b230e3a18dc52889db0bbe16ec41093770b72250461d810d08c211ac94c8d5326020dd48b681a30a1a) (q (ReplayFast.packedGroup 6 0x18545938aa3094a24045fe461593ca18542528b33084a17d42cb8589154222fc172835311ad22fe9748a88855b1484156937d117e1adc4f348bf93ce161e2c384250bea165c95385898ee634042a886370e3a26944d189a71a8a213c4ac896d0cca41f45e687c104aa143c46d827727c10ab629085df0b122c2415686af117e1e8e2c58aee855b2a8c2fa858b15de184430682ad0f461fac480c33b14e11e8e13a8b1b0c6e00dc5938aa3142229342ef8597130225fc622895917f64ccc71488091be6481c1fd87850e361e8c5a78665185a2a2c455890113b206d446d88d984561be22c4c5df0b121abc35b8b31117f184424792c30ace32c47ae846b25e916262fa8615117e16247bc48bf8bea148430a88bf065e0cd446bc5df0bea00dc9bb8f5d247611848ed92070a0e1ebc1378c7f150a154454448bf8fd625fc5fd8d0127d51e8e1698c290fce045482f4615806e2aa45908b0f0c2a0cec53b4615a0a6162623093768b0f00dc92345518c6e1c749048d008a4300dc41c44eb8abe0c3a20cc33714e50ab600984ea84cb040c99442338f523c1a07bc72b0e5a2172038c6b51a7100de01b826501ee08cc05b82f90a42475c3d088250aa239e4156861521ba15f403842ad806e123405b4071806e08cc05b85210f42154417c826523ae412407b88250832193c35f86a703a60f4c45f81e3055a01c488e8d5b0b861a7480b8ecd0e261c6c2c48e2d21d242bc8fa830f1192305480f4551806e08cc17c80f704ca02dc29091d70f42209445f88230aa23f2c32786cb0d4e16ec34e93511d9a1c4a2a8c64f0c2a134c70a93f90f4514861328233006e02dc41188bf05f2148435f864711b21f9c2dc85c10aa2161a3e6c7cd132d154601b8233016e22fc29086bf11b2191c13285b90b821a741dd8107244e0162290c037046602dc1328b5711ae205445f82331046148401b82f9016e099486090c30aa201e44af89b521fe35d22a8c2331046099401b88bf2186430446b8521104a01e417c80b712be35d407a811100e22ec49298551057a0b5449b45518aa22b0249bd253055a24dc8f489ad215d257e3659418926f2abc5598abd1cda304246bc2330a42099446b455195962aac56386370aa1235e03c8037016e1b348a045218a4222fc1198037016e03dc1328823102a1b2c8ae90c12186450a290c233006e0be405b80f704ca206c41187ab17a2003c0088ca30d96148486d48bf903a08ca451c333269d1cd646a920a84671cd411947fda34a40a23d6c1131ae91e7e296857a8ed342ec54b4735806e36f2391c69d12c6468a384cf930d3d1b069ac92388d370c1c34d45d99ed6176439a443d8ef610f234fcac114fe3cac5324615a3ae1e84327841714a5184e08183668b6b098c12344ad85461c8c3e1443d83b2087a0f6c1e9238d03de132803701ee02dc17c911f0f5a0a4c411881d087a12b432781ed249a1c6435f935109fa1db42be85bb00a6434a256c0f704ca10f401b80b700ee1eb417c911f052e12b403d8b54887b099401b80f7016e10f436581ec887b01ec01b80f7016e1eb4132911f052e01dc17c84ad147620744119253082a101c1e98d7501ea1b2c2f2863326ae0ab421e855195a22a541638c11158510f6365843d252226b46008a78887b3004716431d954a433c53942618b8210f42bd40f781ee08ce01b92d881ef099401b85b50f523c1c18e8827165e37042a8929d01ee163c56d8ac1152e2b643598fb281ef00dc11994010b6a0c743d480f704ca3c1c4138b2f1b820f4c4c08c1511aa184c2c7803715822a5c16382608c2725fc5b787a91b820f4c4138f07154e2b4416383391abd154632781ed0fa6493218ec2650b6a1ea407b831c84c30e348cc40f784ca08cc40f85b510421ea4783861301ee154459982611b820f4c2c786148c3f07241814615806e2ab45608a97058e0ce47d9897f16de357a309c2650b6a1ea401b911f0c9e0a5c70186ac8b6b08cc03d82650b6a0982307c2a71ecd16d695b857d090e26d2119c037082208cc3cf93f2846708cc01b883b0b1e371a119c58f006e09941198493103e208490c85b515aa2b6c56e923314fe2b0456f8b3d22ae1dc44c38ba51a8d16d601b8dd28b032f4c0e580588aa301dc03d87a90c921d2c6ef931323464c9498b423385a60ecc11945218a4246ea119c233090a2e1a256c0170ca21ab422c90da8793193c3668e1e86eb174c9a3434f873a1da2156caad1a962b8a132c037117d098601b8b2e82bf1b3ca08407382d6206a01bc2ad22b201cc0af87910bc237fc75893b5265600dc130807113fa036c2be426182be00dc03986e126560994156879122b217846ff82611d624ed4775800f0b0249aa130c53f09a60982156c15f16ca00dc132932b00e61e4481b8eeb1c3a35fc00890cd00722fdc9354265a65600dc03986e102be1e4403b82650bc245646ff93b5055a4ee43ed89fd0af615f424d924284cb4cac2dd815f243201dc93c41ed80ee01ec8eb864f0bc9057e132847308d64cac03981ed06ea4c043cf879d0b7217040af85e1259a0d3c4dc88a3079247440f0832c86eb07b41328473006e4cac2a885e107923c1c40d89b9095907b6132932b00e600dc0f693010f3e1e742dc85c103de044c1ba41ed806e4cac8c381ec8aa34cac13280371b390d3e5b1922084cb) (ReplayFast.packedGroup 6 0x2f4e7238aa6862b395c71e83148f8b38ac596446d95ee2c043928afa87d32a6c1f08ac4838f0fa40e38ea70d8a191c5e987cb1e1a1f1485543e988da0fa2607c8db1b7111b62368d4c97ef263c02c43e98d8a191c1f44bc1871a1fe206dc2bf01b52ef60f28d1a971b3e8c9918ff092f73eec85c838090331fcc3fb84e9024645922d8cc8907c24f5c4d242bba1d220642fa857d019616c49a385c30ad23c8c05682bb12f62cbe2fd8a9a85770aec6078b2e8b63265c2d8899c9033206405685690b8614825a2cb2d14ea2a9c5478ad1157a25ec7964b3795a62a44554909716592066874881911ce25ec4608a79152a3a34549481998be26944608b2f25a62062597d0e921a20bbc1cd83911555009640e86e30fde0d4459b802492f7238c5fd88e71a26317c74a90e48a0743a45d689a51356344c42a8c711fa60c3c1f58aaa804b009423b8502918f2dec9d6414f894a053c4d289ab0b63344c42a82ba8a071b8c2b38d9f0ffe4222012c6e30fde0d441978c011056207441480250ace15ac9bb91cb0bce367c0568f13002a005c04f80a325ea15f43f3847d224e17d432c926f118d036e1c58eb3197d00963718c010fde0d4440e832f105620a42358473004a15fc2be847d091617d406d8621083a05a42818a57178225ec5de80eb0b6125ee2308b27161e2c6459086b10e0634a2281c57f091620742be847d01b6188403b87b702d21074239912708d620ac4bd80ad0a06295e8b681a30701140e2be85f50afe11f42d8850292f715a492d8b8c8a0743a42be816915a62a4455f8ec90a060e2c597925b1ac6239a06dc5f508e620ac40e8f5d168a18440568f131d42036c463d0e90b622b4c5488abf1d920e2c7598b2e8b6340944d289ab1a1e21544638c6f0d8216c45428d111515231e55c8ab312f62ad22d8cbbd204a26ac42a89a5118243a463786c116ca2b1c6888acc857743a463e40db8b6245b49c28b7b0841009637187ef06a230040128f5d0bbe3c8c0b69134804b1b8c60087ef06a211ac197882b1052231c2bd849f004a014c2f4856914ae413c898913500ee0aec8c280da978343a460884a5191e053e6d592fd1015036e2f488050fce195c6d2402588e6231c2bd912708fa25bc7cc846b1056207402c802514ae036c053800f17ee200c5bd841a804b3e64065881d105638d4012856910061ffc9788bd11ef630442528bc11a2626940a78d1897ef15ec23e896f01962074415801514ae036c053800f0ffe3eec3f38c110c66196472a876f1782344c4d2932f029f36ac0a74bc1a1d22fdc8728a9f153a2a543588bc0918f032c40e882b0bea05b489a80e10c4215a403d88030842231c8748c11204a323e4d289ab1a26215463ed0e518e329e452f8a951e5a2a4a608cad315222aa455f8ec921c630e45974bf7a29e2b3454587ed15452f4616f905c97832f044d28d131a1e1a449a98a870fda2a7a5e0c8091a92053a5deca7714da29ac5388a6118de34425dcd30900b12d9619e8e8c96ab3a0c7954b459eba177c78c4b3f8b1a2bd259bd05b17be2d5c04f80db1eba1884727852f04024632028c73100a12cc60f48be68a071b8c23587e723062a4476282bd157e11dc58784610fde20ac414832f15a63b24593838b165e239c472884f1182235417682ef036602b42b485491b3e200c2f487ff06c2088413981fd17ce2c6428190c90e3a2c82597cad31e5629da0d1c2e10345294e0d982f4944711142414a05909e3e3c8ad49f397b21f0c68f825525b9279e56c85c515ed27866f58b010b8a2b8a4e9c39b18f9272e4d884730add26d632786cd1b4d267e94d84d892c705b430e495f8c8e315c5a284031779188e02c8c1d1b61187630e80370c4524de24586170af5082e01b820a91b7151c2a28ae691af37ac3fb48bfa60e2bd23e2c0c11dbd1e966be80b68c2b163453b458995522afc548857107160f542a4458785a60bfc83a80c104de01622a4ca910be629dc68988e71c45148662f8c8f268d0ab621282e5268d0a960d487e51b461a9c3d286ff1e2e004214ccabb1f462a3201ac57b0afe185c30c80a7006a43343d489e0829f177c2fd8ab0826f4ffc8d140238046053c96c8b290bbe00dc9bb8f5d2476476c90381371839053e0a7937d029e008c7718b24829f0a646de414d829e05341884299804617d414c8b1f154e0a9435a9123162d0a9601b8b2d0ee62ff419d8a7485333b8c011c521055a2ca458e803716562c8c3b98b0b0bea34044d18959179a088483e89a712da269438e8637154a28544ed84250b2e161c0118ae1201e16243578b2f0c2218346558eeb280a09d40af905f053231c455d82c71cca088c1148eb70a92211445b8903054a1f1429b8539098116263b98d01134625645e6907d134e25b44d2884f0e3a18dc3e085510cca14dc23288db031a39822c3cb230ee62c2c68089a312b22f3483e89a712da2694687871d16662c546a28ea50f82306c4bd824d054a14dc2258a2280472c2c58e803716562c8c3b985f51a02268c4ac907d096e177c78b85970b0e27f459186af0c1a32ac5ef92c319623d7404f80228b0f15643b98d011346256483e89a712da1c743e0853717aa1542156c521084a17d401b8597055a2cb458f8b25161a19dc2c442ad8a420ab430a937d0c2a279c30a8b330b0d185659985f5006e))) (q (ReplayFast.packedGroup 6 0x2d7e9548ae5004a2cfe59f8a7693e72d7c3ec47338d6249dc39989f29c7b20742fd8ae49c6b310440390d5013e20da2f5c2f90bd6027c71a90d514fd38d671e82f91c8e0be42e185eb1c6a42ac71e881d2552393c2c88a6310fb151c2c889e9135e15c46338c6d065e42bc73082bf0b6226944d18d17113224540cb85a70b5211440a9809710fa0362730cc892159393e2fd8e469c7b0be456b85eb103a2b942fd882915be38d456085c31c7a24bc5fd90a510122a5c0b8877705b2393a71eca65067a06042fd89c1146a27ec71885390a6e31b454b83e1214a16c44d580cf10aa388c71e84329cab0e141bf81670841393e4da8ada9c8f16445344e45882610440074e3d87323f0a71ac2f9105617aa719c5fb184538b62f080b69c5702f48224e29a2e60e024a0cd7f128241120c1c39b260904f609e81829c3f090c9e84e1d8b92386e7c18ddc881318fc74744078812101c0074e1788ee070a70ac4891c2311ac2554b4196824112707c57f1a6e15ea701d1231b7937ae53b877314dd36f66de92d89bc343c4a024ca58c9e13f48938ca49bbf17ec50f4dd3961e17ec57b4d9387fa003a6a6ca7706762aa2480c901154532763f282d505ae4a3a5dcc77316451d8e36482b9042d00ce01982b308bf141c6c942b386a639241dc8bb880671f9416a82d70d9e506c23582b30d9e00cc6a6876305ae0b543f2941b09123272159c6cf00660b5c16a87e528360d4c416846b1a9a364c3b3826f0ece0acc10b81e70912117c352929b0f6a00dc26d4d938a12159a019c03305aa02fc327941b08d6122422f8ca58dfe1a92019c64f0d9e387c019899506a6452470d8b730eda1e3c82b403386a645240198d9f194a500c16b904508d615b227bc78f00aa1d1c3ed84f71b25373608385be804f009c10c4dc183d21b246d14db995c2173457f4db18f361e640074dab891e4c348d84da7891a38e26d1c64f1f21367601b8ae69b27193c71f4d8786a235f26bbc6170c32123c0af800e9aeb030402c4d638ede385a6afc7971da5351e00b91ca97c3151c86f4baf8a0a2d160a285f093a706d4004903105da04b4737497195a600dc5624423882a105c211800e925323b44c848638b162b0a3b0c6190c2e003a254d15909511b46016802f1aaa27c2339c809051220322adc6db18c90d2e5518a9d0d622a7a062c417001d027e1d982d3018a156c04f41fb80f6108204fc673018a207441582d307661b44457809f16f642ac0fd84211c0215f20fdc3b3018a1b4404f82d306962f8417e81fb18011b4616983b32075181e0628017002a2074415808b0c0e250484293791c1e3a82339c0c505a60ecc61480a12075156e05f903a818b20a440e882b05a60ecc3688a2b0ab619cc1ab82ff018a22bc6d2838516f634fc382887f084238040b5857d215519ce33986d114561d843a583b305a6156c4578baf047d19ce16986d11456403433987e68ab740743688a2b05a60ecc2ad8059018240ea2adc50726ee156a3a8c5670ad2141c3d746d185a60ecc368901d1b3d1b4689e86d08e6b192c3f346d1818a40ea303c5df0115161e16983b322ea37322adc2d307660d5c907930905fe161c05f80c10ea23edc08c807702ce091c6e644ff9c9e13fa25ccbfb11da3f9a1ecc72f1bb909a66f08ad882ef1cb41d087f481a31cac3f9403996ce2012009c0fd02ee0f6430380d10e6a218a008c3e106620afc4e9400f92520044009800f007243342bf858d233906966b492e5034a4fd45688a7503022a9c19b8b2d07c229544ef8a8f168a0afc1ae88370f761b443f78d47162e09a468991c50fda075c0ec80cb0afa17d425c8b1f24fa3c942ad863d1d960e5c1cc89ab12b2215421982a7116a22dc454906f10b512e636888e084d32c5c5478a75154e0f8447389a51c464294811838916022c7c6bb8d74834b069458b8d7d1a8e20da0d2cb0d0c6a1a1c5538a8f057e2b441988b2d07c229d49fa8181168a0d746b181d303ae076425c8269163e3c949e390231d960e248e589ab188a357c229867910aa25c421982df093e0a7c3f381a5043112e615f8331165a0f8452a8a1913be2c0466b90a51d96245c2d880e9122a026474980cf072e0e64443886910ba04042e384b90b5509a64968b0d0c6a1a1c5538a8f057e2b4419883e11aee35d41c48c0722aa10bc473884f1182344c17787ed015a032c2b591e50afe19e424f805904d208626bbc41d0c2247ca6bacd5f091624b485b824117762df26b1cad1154e2a3c19893f5168a29d459683e1238a344c47389a51c464294811838916022c7c4968d5f090e25c45dd93af048210742104d5f8af615fc308860d1f32433424c8b7a9a9715ac28285689a8f2a9c417835715a22a3c9fa8823165a2f7c5ab80cb0bea16c25a2caa7151e0afc5a24d3b9b262af41638aa69a6f15e40b694049a5f141418191df0aca17b23c0c4bd0f021bca60ccc190fd534b6238856d1d9e1a0a694c353277d348651e803714b1346e2ff85f7155200dc54d406d9f5a01b268cd29714bd344602985f09a17193c6b34d07844e0d8266bcb2d0bf62c0203ac653098a417c03a915c999b39145964cb195e617245734cab8d8a3002651cbfb2149323e5608a9714ca2b94556917715ad31f62c88ae2981f0e141bf81671ff1236e60788db15a930467648c6f25f9) (q (ReplayFast.packedGroup 6 0x20449a3402780ea35f41a88359065e00a483586cd006e009c0f7811101161a9c35281d303c607f42449045006e00a40d28837078e126c3ed871b1f8e4fdc6fd8bbb062a4fbc8cf43159822265c4ce8d1310aa0c542f943c7a08a426c2b541ef891a1aac10084b30a7e20da088c607001e0f1c088402780ea1b346be835106b20cbc8358029006e01ec0f3815f231a44943f28607034a20dc50b82b103de106c1f3829d093e009a1f3c5670ad6170c0568f1312f64d1c8748997132226744608d1317f6215459b849d25ce43443928b8c8223181c32987e5005200dc6be8359106e0d440d2906b02220b5c2fa816f098a3c2c91585670b86148455f892315e9022e7078c5080eb0f9c41783e7016e13f403a8b57231a18446d84075806e022c03a8c6d182243a401481d3255e259c6ca8997133a344c42a8c7109d6434227ec02900ea029401b808b1f02259c6ca899117f64b9c31b872509fa16448d68aac89fb29945308a5d1a86299a1f3c3e7005200dc41b43e786b21e921e3c61105af005c03c8b6281532d641cd92a3173d01d683580b680530f9c03a8b87015200a41e181c906ae484c18282d7232d02a603a83e7016e1afc054402987ce00dc04580a5005231b487440a5806e4aba014c03707ce022c93084fd105601d401b882907ce022c10385e3016e0f1c0148f81235a405c2a280a5134626ac48b88550c6e3b247958a6e805302dc366814f16ae123c014860d1b6d13f61f3882b1e810f1e1e98c1107b60d446d791c91e85081e5668b27246e2ae2054c647281901d61f380b720d601d2052cff325cd01d6415807507ce02dc10385bf0b7202a405287e71b0e18cc2fa882907ce02dc01b808b17be30448748d33202e2eb44d289ab113221549ab85450e11081e415803707ce022c1e38f8100ea005c41480b7096e13f45c784d90a4e14942dd80a50b061b3435581e91822081c81c90170712201438d85030b122b4a281d09126be2b72103c82907ce02dc01b808b18223c5480b85490d9a1aac0e985ff040e140a27ec4fd20d10f1e415807507ce02dc01b808b0c8e3a6c6ad87e7015216fc2dd8d831d420154637407587ce02dc03a83c70c0e0f9c05b86bf1cf23c5c2dc90f10c390f1e4148075078e369440281390b7d181e328865320890f1e03a83e7016e00dc045934d078e3dc482243c780ea0f9c05b803701164d345d84075905200dc1f380b70c0e01d426490450ca60f1c402808b1056366c64e87e68c0f0f9c4bc43c790520f9c05b803709fa1b3403ac3c7223201d44cf455f892a27e21e3c5290f6a2e3c03b905f12ed09b60a0826d05f60f1a1f3c55f07ce4dda2afcf5d0c0e177c9f444dd870a2dec123442ba54a2b4214bd3e714ed081e8fa92a314f107de5688a75154e2a3c571842b157906a61cd8cbb132e230469890ae834f1e9c3d4800e80fb01f40a7c019002e319c24383510af615fc0b68b7c80fb4edc03e8e7910561b6426e880718ce07dc0a7841b052e353c16f864d034e325472a414f80fa319c0fb93b70db2081c32681a70352053c668867e840f01f463382010db24edc41484ff0916009473c80b703e6411410380770522478c31090d889bb009440e92ae80fb31b403e414f9cf230d426e882b0db2070474e814e80fb01f41034475a3ea157c53e42079cf230d426e8025105202dc41586d918ce053c324874b1d3a19f410391d308ea449c27f414f9052009440e8c11020a02dc633832f21d2053c75a9319019626ac2be88550bea48e473e85911dd51376012882b21c239e405b8a7f191e201c082407d804a20a473c80b7105617ac04f807d0c9a1924822881d0c46137456f8ac115b6438453f89c1146a27ec5328a9715ba2b5c57282bf07c242940748e3d1a2e268c1c48397073216c40ec8959100a033c77f871b1c4d188e06e8cfa89bb009405b809f21aa391c01285c50b22137453185fb10f917be2fd8dce89bb20749544105903a2d7a03ec025105239e405b882b0db24dbc82282df038206c49b48e9d0d0219fc110807d047a188c23a871b1002086440e92af09ba127c25385ef094a041400785310bea264c4d189591b0a431c9d28eb49b0b2b6c9d28adc820b04147008d8507012f9e0f18be69cf3191c2478e0f1cf10dd6568837515813bfe25e916a9df717ec56b4eeb94ca151c5344ee395ea15345814b5598222abc5338a8115862a645aa8c88991f2b04556838b191d3b56541854714fd02ae0559044898b3c6c2624d83809a16fc2dd852709b219446c14ec99daa2a1218ac31518e1383e365848f16ae14bc70749058a3208ac458890500d2182c88d4e5d950239742ff8037152113fe27f857a9d8b419c2d442d585aa0b5c8224eb79a5e20122f6c0370bd902ee05d90449d6714bc30e4e818c921d0c7404c6f8d7e4cda170d37b16f606b41709044924720bc5698c6f19562a441c5854995a615c42a441d183d21b246d787d902d642d48d4865303d21b243559161001e0ac410e8923094207443ed4eb18cea15b2755c2e5161e3a9e4968c8105c23aac8224e958f261e5400745118d621de428887c083f701e40fd4e8f9082118c42d4e8d85a60e123f1c2c70fc6395a408c9971322344c5fd88110be53a0e389871909fa135a731ce63191139be1a68c269cdb14142b54e6188164002727c477131d) (ReplayFast.packedGroup 6 0x29bc3928a6a82cb2abc0b28014955f4cf40b28118955b02547b24a5398ea1e247fe420b8d86082a516c1b50ccd27d619a82bf02b121f630583e5101910a631a8c45182a245c61582e90fe90ab653082ad0b222ab2156c429055a191c35f9128855b2e1c5b18a53157a4d1453d8ab314c22aac19e8a2d085226ec4fa82ad132e266c4ce88c110ae215410d8e2304f631b454990e910fa30441ef8def036e208c55c858d1c962abc71885f516ad188e327862296c70d5c6be842895cb13ec2f84ab1942602fa516cb6515262b9455c8829157a17245588037157e2d8c5568429195629ec2e189bb145a27d42b4882f015a00445554b6595ca2ae44148abd0b922ac42148cab0d8a2d8c55685c3233e15a42b38f23199207c46d1922a95cb2b9401b8b6515612e1e2148b7d86b235f2572c7bb16c62ab421486cb14c20f1c5724b638ab2171499d8ab1085200a4327935516bf1b2c04549b585b626d2214c42924c1127636b8c6488532d7c8c48aaf004a2af42148ab910460aec55f442996c60d5c53d9189155e009455e8359268a10a45af8a6115562a4c55a849d006e2ac42e48eed12e912765558a93157e30443bb849c96cb17249654b639bb610a25afd3b708512d56987941720e627e632580be885327e48cf842910522d544178d6e96ab10a44148abd157e498415dc82905752c6e4178c5e8577427c41781ef05752b962c68aae88532ad49308429157a294e530858d004a2aba4fcc825103a2acc61a8aab14f6208c4fc4a178cda031c64049f9956a2ae432d8abd21ae0e6c5ad8b3b132e26644ce884f1182343c4b688550e120e6c17286b1137628b44fa8a61067a388c7ca8c6d152643a41ef8def0a22248c5a7499f83d20b6c196497985aa0c0a4bbc0ad0155259e3c5896690cf3fac918886692cf0f8c405495f92be420a491ced10cca198c0da8e8e91bf194432991308e670b1c422884110d24784683404980921cca054c2e50151232e4038b5490fb07bc7104035806e00d2408c2c116c91b063608ab48fa30afc78e47cd900e4cba288c6350a211ed606392ee81b70cc406d42ab82d20aaa3c0c63d0f011d3e087929e8e131ac493b443d8d6210f2026c03700991a266ae81a28c5f0b6473042dd8f42343216dd1c9018f0b6c06340bf817e4112084c1092089043e087904481bb03748224115822a4112051c0a32089029e05390448143028482240c785ba4112046c08d2089005e00b80c68233005c08c4015802a0462070c01501c108ce03d80770c3a08ca24ec0e9101506a62c490ab0b121d2c6b493b70e9602f42c489e126221d0c38d87b1104a1c2486a81ef093a3d04863874f133226744b688550b2227a47758a5f03520afc46590df016220f466582a30c5e1a22384c71b0e861d2c05e93110b121ec4412814f15ae37744ce88550e121e9455647b19c1620da3d2c1a319011e6e562854715811d3e8198ddd15051d365418b0115362b143e690328d5739442bd46a395a2060453a46078b1a29722c4c6d711c112a61ea917886ab2b8c56b8aad14ca45e456042a59ab6282482242598c0a2a641f08ac2836317ec57c40bd9f9200dc00d8589017a0964716939a817b162400d80bd06aa3d2a05ec0370e961d0c41b401b8e9e181c8ac801b0b0e1d343a5864920aa02f415281c103c606c438392f8817b1d3c2c38607095245647e49045017a15a2311ce9b1e4e4112303c60725b21d2c01b874300360c5618a8d7c8c0f00dc3a587431ad9006e01b874b0e8635b401b874b0e86161c3a7871b0c92181c5928b2716462ae4545825917ca12a44c886d9078e2fec8f8933517223a6c00d46078e9e181c8ac8b388c0f00dc3a585870e9e1c6c05b90ab15c22ca45958abb162a2a3453987770ba602d41c88c7b079e32d414c85f507a62a9419793730bc71ec403590448217042c82244a989aa11c425445878b12161c17c4589806e1d2c3a188308b0f3f24086874f22b216fc26a870703460e148f78c248a932014342838914a5098e0a18d9f0bbe02fc13185868a4315c42fb852123e115160658d548a4300dc57e45038b9238ca27ec8b9148d13ae63482ec898b1b2c2478d6318a10f1e01283c6893b293450889d705ca00dc57e85c91bba265c4cc899d1182257442a849d1636319c197835906a229c45668aa317b616440c0839b219e34c405680b3015e2b7c8e1843519960f7c1ee82a71dbe3bfc45a8b091152363c0da8bd70df1127637187ef006e2bf46ee8997133a215446085c90dc628444eb832f06b20d445388acd154616440c0839b26ea0afc56f91c3086a0bb47ca88df11c20f7412a82a716262c2445c883d036a3a4c86f447591de23d44548865107e012c5eb85fd0aaa3c7a20dd1590ace15a48ed84730f5d0f9e3718029006e0f1a0c1d2a1030628321e3c7ef062b0d6441b42d78fca35ec30342019b621aaa0f7c47514be29e419e8a94822329f41f08a9080eb346c54c402780ea00a401b8d7d06b2009c0f788370f361e6408841ef804e1b3401480371afa0d6441b87cf03de080435184b283df1b3403a8027005200dc6be8359106e1f3c70a8e0f0fa236c483586a903de1f9c16b90452396127c8c241ef8d9a01d40138029006e35f41ac88370f9e38546d88351034a1dbc83585f502de05a49b185c303de486c94f41ef9822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29346238c1507222f946f6871b0e5e29245208649147a2f740d993e51c0928f61998a20942f0e445fa8be50fee37b451e871b0e5e170c5248a17148137de6238391058237dc05682ef06822882707c8ad265138362ce89169c0b2fd451e4df79bd628d460a8ef69be302b417981b327ca1a14324922a9bd730548014dd78cba3e1a57ac5d11831185601b8615014a177c62088368c2b029401b85e110522cb463685c3105e2b4c7a8832f06ae29dc54881810736373430a8af51bae30446284dd78736170c0d18dd307a631426e9d159212643647dd4615806e18526e6c46b146e15aa180c1c905a20c046dbca09017d366e0e58ee09b2b04541c2495f8d860b6c4af4d85a5323a842df4d8388d603726bdc38f265135b63f085a881c32d5c5ef816d01c1358e74484688a37120c28b851b0b4d357631d82cd112d356e45081ba9a8733343fb8b2c9a6b05140a08dcd09aa02aa699c0190cae14a2696c64927ca00dc41b85df1eba09b44024d1b8382072c02c810b2575337608a85bf19ba2e6212cc80904b2202a66bcdd319f617ec66b856115f133ee2fd8afc84b309641f44b819c1a2b52588c2d50fcd1dce1ec9365132d109e2138aa88d730b4c15282431702387a294c7130e2e14a426b451586fe1034205800e884f0afc44b417199f605c42138af52556109c67d817115ea209467d842702e214545618af514ce30d401b8ae70b922a043b98d06884f2c443f886b9106e2df421346b9884e1b8c6968d1b1622319c1ab80370a2a16345378a6914ba1c7c2fb86b89a5b108c1a882db1b5d1ae615f86b89a37163452f449380f601dc30e849297e3108c8d04b1196222fc2686c1a30fcd340e05f82fe99f7109c5be8cfa8bcb1a9424b857d103605ac2f24cfb99f6109c3b78bda99f720dc588c1710209109e28a81710e06109c40e8c9c884f14540b88703162220942134b1182e214543818825006e343461a87711a0629ba213cb1114da109c28a8771186a29b40b885150e0600dc67d8af89a1b38bc2e4877115f1341e65d8dd71c5d33ee2e48cfa9a072a245658cbb0ee70cf43b94cfb8a2a1b8c3f78cfb065e2a245658cbb0ee7266c4ce885710aa1dca67dc76f19f62f6c8264cfb8dc61fbc19785150ee21dbc428899b133a215c42a877315922f6e6bb8b568ee71dbc1cd8181238610d41e987bd103617d431845158dc634940b88b27186a1dbc40e8b25151600dc57e85c914e229345088aa3057e0ccc4128acd17b60e6c0c08cbb09d631444cb899b133a0f4c689885710aa206c66585f51c62291c07585151f5e22d20b8c77314e2201c37185910b1a05c41e38aee99e7201c9fd4cd18ca2194c05f47738ee6201c3718cd11bd6201c2c683c715d933460b888070b2237aa65ac54d06660afc8404ca3958a172456847038e062c6264ecb17164a1dc458f4c8f85b228246474c959a062c5a647c87f1e4e250408a862f0b7e3f34007911d1249319635f8e7697a71b3432783c90f1e326c6649037001d2f0e3c78712817702ec0554b9997322dec2dd85bf0a4e003a5ccc11317312e8e3b9907c973f3c4c4bd4b8f952a29f415f9397159e193432585670ad6263c05680a103de2e3c5cf86d70d092e7e3f2871b1d9e142460e805915a2099c1c28b8c971f4e5c567864b0c9a15ac0f780a10ace170c4c78a7d0c921f940d981cb1b3e2b441e88f5709ba0ab25b2c30116ca0c124b8c5f70bfe25c2106c0b9001208325b2c7e51a5a0b52251cd9f0786128a4fcc64d13f1128e2f48d9f183a073c251830316c71f9416a8b2f88e21a0a251cd9f039e17a460e856509451d7e169875f1b3e177c3ff81cf1d6e0c0c251c683094627e23afc2d3145630743af80c1145e3ac43f34aaf946e421c97a49eb857e0f847748b5892e7174442e49518ef62e8a46cca69016a2b5a392c6cd18ad1bbe32880dc8d7317242a68e1d0dde437a13dc82f1ea20cbc35c8a9514be27c44db8a2915422a743dd846d06ae29e41cd863703022d2c5ac89971332267442788c11f5a257442a866322a606d47118a47086a22d445b827b115220fc49184471e0a236235cce0510462aa4236835714f22a545ac899d10aa26445fd839b14be2a843dd8e230d720c6c6e78a990bea324459746b987c60f944f88a2915422a743f48a9f0d72009c4a88a9b1fde219425e8bc288db2abc4f587f1173e020c5c787f1173e020c2368c3516c911b63f8858d0e4a2d8c9598c8f17a60cdc4b9846d07360afc0748c650c4a3f12647c7f1173e31b40414c7587ca37c2638d37f187931be1cf85d7183131a62438e10850f1a5c143869098cb1fc45e98b6312e63ba43fb4c51a11e1fda5b1c9eb0fe22e7c5b14bbb8d6627922afc5d11bed11b63f88b9f0106157c5e989eb17761f1441792b318a211b42e490a51346305465d8cab16c931463f88b9f004e020a612c11501552f5e6518990977727ac3f88b9f1046020a5d8c2a708652e7e2c98aae96c3044c5b047d999e6037419186510d59157e2af8aaf0b1a1c922afc9eb051f1b1c2478cf117be037c2af421d83d2458416d86c71b5e1f640b5800f1b620a3c10e815f09421f6a5b9c2b31c262dca5c8c82f158d2e3e41187c48abf36c42af80dc8ec706fc3b1472595da1c9457444038802100c0074b8785a246ba5b2cd3515092d8e4178082955f) (ReplayFast.packedGroup 6 0x29cc05a8ef515c1070662382c107220bcc60a87f70ac6311c160839105e6235460a8be504a60d9c0488f0302aa1fdc0978d1d03820d0405c887111062fd408141c1814a2b843098c1517ca1c6c07880a50e5a2c743248d58812b311c160839105e630543fb812f0b862f940568d1d014a285c46a855d012a08341298f0306ce05542ce8103110e21d40e0420d812a157409785c309e602b400e884b10ee070605c83411db9066e06e80aa81e3311c160839105e630543fb812f003a34740cd855d012a070407880b8838330541c887f717ca13cc0e08a1711aa0b0443888771106212c6c482531e062c3c1b383ef0b3a040a0cdcc4705820e441798c150fee04bc5f284f3003a34740528a17122e066c1a080af142a2c2c6c793ba83370b0448b8c1517ca11b43728c4707220bcc3fb812f09e6184c00e8d1d0bb207040528a1711aa0b941068b0b140e2c3c39e92c704a63c0c6e08367160a0244320863f108e212444488771162066c4a2d00b0171083660a83910fee04bc5f284f3003a285c46a82c11b1225144258861111221dc458820d265217344da46138bb20e4462382c105e630543f887f70b8602b42b492fe8bb3285c46a8c47182a0e441608be50fee37b47b484f30bb2156430985d1147a3474179801d1096218443b88b101e2083251ec61311aa30541c88ded1ed21fdc5f284f3142e174400f8861116229242ce88a10582375c48b46138c2628f25c8c64927c928f61ae8c15014a2f9438d872f07221fdc2e185d90ab2311c1608aff1616082c6f88edc8bb3305450b80a51a82276c0e08ae10bb222a44418d23165628f41c887f717ca235462382c117220bcc2ae80b1136a245c0cd83629a8328f4309cc1517ca1cbc7b483911bda1fdc46a86131722049490a8a49031a3ffc4564b91803e30545f2872f07221fdc2798f691bda285c46a82c11096218446b8889114222c448b81bb149202740c6932c936b305469183910fee2f9446a82c10aba02c448b810302aa26d2309cc15072207043f887bb0fee170c5f284f30e363da46f68a1711aa311c16082e506ba3474179832f06820074097884b10c221744448877116208342ae80b1122e26d41e9819b143a4a2458192830cda031c6d790211631066e1f683ef0336184a4dad36b247a26d40cd4a3d982a0e4405287f717ca13cc7b48ded142e235462382c10b2e402c2e88db9138227ec425886110ba21dc458822d1a3a0bcc1a0820c845b30541c887f70ba22f942798a1711aa0b041168a3c96a33e249b54a4987220b041b1921505023e2251ec8d7122d197650a89db16a10dd67b98b14845b1674749818d2429070660a839117ea00dc60a83910fee029472981c1068229a20e0c037182a0e443fb8c47058208b417740a5838202941ba8c1517ca208c32e872f1e9e2bda46bc25d234e375a0e0c0a5038230541c887f11a8519e646b80a5838202940e086790d9a185462383910582356a33cc375038200dc5878615188e31141c882c1163202dc31a85670cf2356a32ecf4f15f90dd66238c1507221fc416086d90fde0cbc5f287f717ba0bbc38d85c3036602b433f86470ad202dc4f0422d8fe23d344f041c186ea28f450b88d5182a0e443f882c11bf22f943fb871b09e6170c116865b038206cc00f825d1b1a3a0443088a1105e06ec651818d1ec2476a0e0cc1507221fdc2e181c1188e0b04773422d86ea28f45c88c1507222fd41ba8a3d045a20bc562422d982a2f9423683910fee170c1ba81c1188e0b047738c1517ca1c6c1c887f70b8619b46c486e509e637e45fa8a3d142e2354160801f036a1974430884b1162222499480f50b7617d45248d411e4e0234081806307de08b49b54a4987d639949b5809d149135064178a9497870ccc7808a1e86eb285c46a8c47182a0e445f287f709e60dd48d58d8919aa29c44eb8bf50bae21844258c6d116222245518dad07d60ccc9b58bdd1f2a29267c489b580c6040a1bac375136a1fc440387b0936b30541c888070fee175c5fa8a1711aa2c144e68b0914b637b47b48f6f110622a4636839106ba2a748d98dad07d62694778936b1a2644040eb81d904590dd63f888070629070660a900306ea235c60a81c1235635020e0cc1507221fdc2e18be50e3637e42ea89c1016e285c62382c115b21afc323867f03663474179882f15be4a4c7b4866d1096070443b89b5011a02e41998a9686eb28f460a87f105ca0d741ba48d7982a0e4446b4a3d91aa30541608b5907b632ec38d936b247a088451e8a490cb611b46f58bc31bc62b6c05b86351c1a2b5a6f1cc15058232ec2e18a3d188e0e4436f8d5b8fde15a41978de29787193c5e14a49982a2d6416088d507b63c0c65d84f3142e48f40928c4714922fb44308bdd26d622846fb4a49947a0cbc7a84a3d982a32ec46a83db247a04945ac84f326d60b047818a17188e0e4451e801d0122218442e8859114222c443a88831492356c5ad8df71a3a0cf405c910f0aba040c031819b122d37de0c681ba9ab72b7c65c8a70949330545ac8cbb09e623541ed923d024a0b047818a170722311c9b58f4d147b0bbc179833d003e0634538886116b6356a50bcc15142e3d3c6904a17942e28c46f58a351bee294403f8c150fe2201c65d85c30ad202b406d8d6f1451285e6fb8a51105e30545268a171452)) (q (ReplayFast.packedGroup 6 0x20fe015883e90bf00ac01e8b4e90bb00ac01e886890b700f40158864909b00ac01e884c90b300ac01e885e80d300ac01e8068909700f4425483d807a2182025c03d00951f4601e885c8eaf00f442d473d807a2162392c02b10791c36015803d196d1bc601e8b528da325c456146cb8ea61d42352cbab157517967038b188a3f1b84255448d96562aec58a8b0b154a18d473243758e32149c741422d8ca2194c883409982ca15fa017c03d005623541638b5d143e0fac73f8fd702b2147c73380690132025c45889171b5a0da412886f0805700ac017402d891e1b3c1a68b3113e633c4377402b805608b44ff402b8056282c1ba802d140600a421cc64f16bd00b61ba882b13ee207450e802b141600b42fd86cb0fde30d44f685b106a227c21bac375143200ac505802d08722844411882f195628744fb89ed091a280c6c3802713e22f4c2e18bb4891b00ac505802d0bf616c46c389f0887300ac50587bb0d9a123c3f7857f1796053c1ac9107106e462c5ed408b8c8e022a1bac02b1cf2282a040c3530dd61b540e683b90eae3822018d12908ee27e42b5402b805600be50a859313d100ae017802b140e10e450e8375006228442b08c591432253c41588cf13ee293c63689f080630dd421c802b140e20a441789f71432287401780310102316c4a788cf149e35bc4f84081805a1abc3f7835113d227c40c083e1010110e60158a07005e00c401b881d1046280c50c8a110d6210e41ec402b80564c444f6402b845a27fc03e8a1900562874343848d13f602dc50185cd0bca382c4fb45e580fa28640168bb5276e27c2246c07d14321b6401687ef276e382c19789f10da227dc15f8bb511920e6c2e18c471ab500ae11689ff13d201f450c802b005a00dc4128a0313ee17240c08c3513da32ec19e89970e1a16440798eed13f50dd661a89ec866f3b840e58d9e84cb00f42e48ddd0fee169c2d4825f09d2048c39e422d8b1a27a203fc2c92241017e2e28ad480b70b440f491a10692466c85a88df05fd010603b80790a2a395201fc6cd103a0f2401f8041257e010436683c9007e00dc02d805d8b1a2b9a02dc0410d9a1e843278725079200fc94b80410d9a0f24412803f1e76010436687a10c9e0f2401f85c90b1a060419b86cd0d4a41ac3f38a8109120e6c62881a307aa0ab2020c6cd0f42209432787250d4a0f2401f881d006e298c5348a5f14ea17248358a5d12ea42ac056856b0b12208c244848d08e6135c4d0403f8c9e1e843b085e4807b288401e858d147100f69ca8a51144200f452a80251ea500f69ca8a51007e0d5c512835114520afc510832f007a28c41cd826511ce23944608c1505de32e40568a350ad2170c3fb403fa72a319c528403da72a294411687d114aa4e545288359007a20bc526403da72a294402d805d007e017c01e804100fe0dd44e847d1a72a20ac528408186621f4203fd39514a235f4441939514a2020403f832f06ae0d641a88a25144228c451483e1057e10cc4738d13172a0c447948a3891074e545288a591106207452a4883910628c469085c9111e4e54528832f06ae28947fd8264911f4e546be8a50910729649ca882514a12126251856d08f211c44d889788dd71b6c0e682fd0fca1a0664f82d48c2711ac6a345d986921b6c5aa45639466031a2aece3b018d14d616c9166884f0b441de922c87df17ec4c943758ac2376c520426587363ab2116c82514b1083605f856883830b54159419f8c9e3a7a097c35318fd02d605a85d10b9e218205ac7f70fe60e7c39c8860813b2cfc957809d01531b8c1e3409da55e427c04e8a91015218549f640a994ee067c55482bf10522cb44178ad307360cf40c0809d16421eec4f18a1d14b22c0c66680b50152350c62884eb0166266c4ce83dd07be215421a8ccb0ad60a9c77f8461116a22dc432885b0a6a1cac447409d905e2b4c4148b2d0f76278c50e809d1606333453b909f0152060454880af067a067c1cd8cbb18a22aa44c8899d18220f7415f885509d610d466582a71d5622d445c81b51b1e3a4c21340b5815a02a64148ccd105e2b4c596909f1522067c4ba8aa8813b20bc56986150ad202b404e8abf14ee0604054909f152102a60cf80db1551027653b8615191e15a4554882f15a60cdc056861510522cb484f892d15223c4c4a0839b0b7e2cdc26a8c471a1a23945f48924812b2e6426a81a280c3191c0a58c650d021c6c0d980a8800f027404a801f142e235460a839105822fd45f287f704ba13cc42588d71112245c0308007001206347f0409d982a3db2030cc1507221fdc04a88d526d648f40c6859d000d001660a83910fee175c60a8be507221fdc279809504ba007c50b88d50582212c42e88611112227c45888d7122e001405a8007001206341b0836707de040a003c095182a2f9412e83910fee13cc50b801f10c222c442e889f1096222446a82c103763354994809d0206018c0aa8b50800b0014030800703762fd466a826481e3164c53440b5812a30545f2825d07221fdc279801f142e08b44b94095988e0b041c882f3003a34742ec8a1711aa30545f287f709e604bc078865b012a0704425873d111221dc05a8341122e1bac1b0836702aa02444a28102816b0b040528095142e176460a83910fee2f942798c4705e60074078865b025e070439e83750e36) (q (ReplayFast.packedGroup 6 0x4e9475287c308ea3e9a1f4c1390c5d017602e8e4715ad017653488d900ba0fa42e189c9004a159c2b48b0108c202b428c8af90a522bf44178823158a02746b78011153514a62948af70e5e1584864809d10a620944cc8b5b158914664e48d871afa2a6c1978359158a004484b809d1182208c01f89971a0e2bf21f4cc3515061464414882f10462c04562809d073632ec4ce885514d2388c6b783e88a33391c56b85191602009450a45198a3231045624519986a2a0c2948a2115f2285c4ce88551336215c4cc895d132e23045348afd15ee1cbc3f889c9084a0e6c19e8181106e388c21a803f05420a8c6368afb02e22a6c3a6863713062f1415f90cf07be06d41158def10d222c4718851900d1288657e852915ee1cbc61a8a8313921ac42b0809d104a2b141cd9033132e26644ce884f1182343c4b688550e1230ac8648243036a319c636832f14d22a6c84b8f951c4602cc4e883df0a22217a50ecbfb1919286640e8e58942f14a457b91bd15f914a62948e0b158914a629488d9986a2a0a294ca6911b2027440e8b01276e2a6c2c88ad70662208c57e8529132e230477690968a530e6c3fb8d0716b2170c324871b0ace15a476d87e708f214a40d680a291b3285c58089c926222a0c9db8a9b002202b476f88d8942f01f450acae70b1a29a2508cb710345282e03d80770c3927ce0a183c505fd270e42e88a703b526e67d28479056524fe1df92028f5b3b4c5ab8bdf0d8e1e6469b475d844e088c4e946838a5644da315c71d158d181e4e186208a031b6c28045738db6140459c445b88b631a41098a008acb015c688455b817a2e42290c80504e6367a287c52115dd14063ff8336883f107c9e544e78c0e2a02271c5e70eb611cc9c844c18bea17ec67f8afe893338c4271850f0eae243a22ed0a51a2a3f4a104c4770a1214041048ee087fb1b541a48b54818b1054062426d84da1a0a185c6d31dc10986324855a841705b424c40038d6a000c0adc63d0eee33a440489a51346343c4ac86910a2e389a001c6b50eee0ff4680800312ba25644cc89690ae61fca001c6b5041609840ad885d114e2134483885f0eee389c9d28003132e343c61b8ce10fd60c2c0c981da80071fd43f9813104a2139c2cc8757000613021fec6b5127d098635a87771016324c4d3896d0c561f02105c63d0eee082c4d38ff30efa0a044f9933e84171ddc4b68ba50f8609e467041c58ede3afc03fc1710415010616c89b9001d008e0df812e803301dc08980410032282c01182d31e1605bc2e0845d0fcd008e50580410032044c03f87f10bbe00a478b85bb1b0a132468480230aca45b43ae880480ff282c1fe80410032071408980771422098403f85f51a1228544d18c150f5a170c25893f480ff01dc0898a0b142209841fe81c5008201e42dd85c10b86354c22e887f27ea00dc258899117f602742b580ad00fe285601b809d004e3f12130ccc904c1284601b83fd1069282e020914d09aa195478b915904764ad413889c29373103478545878fca122471c4335866a2a821fec5870082006408983fd0f5b36142b343fd80820ff45b085e11b99161e1fe80410226135478b913322b208ec23d44b188da1fca020c1130b0e16ec2ef92bb006e068c7dd83fd008220d21d7cb2b161e2fe458c40418226161c2dd85df257600dc0d18fbb07fa12c411d8041075e0e24206816b07a6170c04e841d125a02ac05681a50fee26445fd880d00ff01d43688c8d00fd161e25881a302de05b484985871e2d12c60d180790f5a05bc849811326c5082e5dc8b1c838b12c40e2820b0ef5161e08983811f7613344198d3500b1082e105858716ea19b411d9158841711c432580190962071408980771e160b4c10585652575082e10592808acb006403b9159048e3c5c2b689c3099245b40a0917307a112c60898077137e12c48ac92bb1e2e05bc2b2856d0ef6132426a8059048e05044e1477b937e1e943a7456588e21e948ed44b1822612c423881a30f4a26e47dd44b1822612c47dd87e50db24a02258c16f0dae1dea0e2c5650ad6044c0b792bb02d612c44dc84710b0e068c0e280aa8acb044c0b785bb25761594105877b80f24a0480a864b0f59090e3bd9386827f090c09f4a07822a16fa501d077076208ec08a8e8c93ff1a9444b49fb8e5a1cac39e49f795e248442fb803715fd27ce95c896893e316bc2d588cf0b961f422c2c58515820f843b449ed87324f7a4f4ca810a9a2a0a40cc927132e26942d485a7143e20624f1c83f0e7902d642d873c80ff27145798011150100ae015807e807b00f405a465d807a19724a8c02b007a254223ac02b007a11d2399c02b007a1cca4e9c03d00563bfa491c03d0056248a1fac02b007a0fd2433c03d0056219a482c02b007a2412024c03d0091014601e805093a300f40158e8e936b00f44e94011805600f40084819807a20624d0c03d25b903de01e80f6932700ac66f4979805639ca421c03d10851cfe01e873e92e700ac01e8fc2874b00f41d24971807a3af2487c02b007a243a4a7c03d22092516015803d1ce12496015803d1fdd235e015803d1cd1233e0158e9284fb00ac13e48b7807a00ac7d7488f807a2912441c03d005639d2434c02b1c952196015803d1ccd0036015800c908f00ac423484180562102430c02b007a3a1a422c02b1089) (ReplayFast.packedGroup 6 0x12b4026805d1e8213fe2e98cbb17ae42b2256c09d0ba63d1465d8591215a264450e8a6688771fc43d844318ab242aa1e4c10f070104fe0f0813e86c741ec67543519892071642d938a834b11a4333403b988200ec6b781a4811702442d4404d8dae022c026403b80761b8c01b87ef1ad203ce23b8b390412277201dc8230dc6349401d40db89ae1c5201dca75038a2c5c5538b2500761de43b783510dc600dc02e89df0fde20941978ad10d4630045478c7d057e4fd405e82ad197e239c4728d1311aa10244b88d3a817b00dc0a789371742068c496800f0822090405e8ff6807729d46368aa7038a0d44371803700ba4afc3f78825065e0d5c56886a3029e2a3c63e803b019603ac2be80db0ec2204c40b8abd048230cc0d18387017b0dfc0508109180e013e2f8856880772a9c15f8b17161a2c94358804f157a068c079847d08762534687896b11023a9401d80bc81e715ec2bf87611f323fda027ccbf1872013a05ec2bf162e2c34358863513be10ec4a38ba5188a2dfc38481b50fa2233c44a403b873202cc07982ef0076230c27f8ba501790d4653a8b1f161a071458b86e3006e01744ef88230fde2c940b89253104a0cbc568835706a22a3c5538c7d057e156412a85530aaa0d8c2a68af286c7156415f8b0d164a1ac49298b1f0c6a277c2b882a1188a25645bf92671c4e2f340c6874c85431ac44a3896918ba374428888411e8d09563588635122e225476b89090f8e251c4b4895d183611144858dd10a2212b428c41c5a7ea057e247857b2362204c0af4137806e1044120904b15ca1c5205ec47d18b901d60308075104a396203ac061003620bc1f3401b80c217d44128e59013a006c21880bd0ab6192451a813723a6133468d401b80c220bc03088251cb20be415680b70c9e02743f482a11cba00144d1825500361afc33f895f079201d47cd81c516b9095603085f5104a027472c82f9055a0a8472e80051346143c05b864f0fd21fc4906825523561b344c888d30c4601d45ae83630ede1a74353436380c2209472c80b7013a0be4156839107d60d8a150c5f500c2209472c87f10a260b5464082a08a2702dc32782f904aa30146bf80bd0d7e42fc33e4431a41a01845be880700c247dc2b0882f23e10a863f885f5054200dc04e920d0a1e158401391f6854302dc65582f90c9e2c4412ac7231afd062e455885e80c3018402e85f7031506a609c81648317062c0308255147e1b6436887f119620a84218864903523ed472e8cbb132e230485393b700e910c6150806100ba17e42fe8e5910462bbc4e2818b04aa28fc4a586d102e228f438f8ddd132e2664460895d1c4e12ec533843126223972218c181067a189c81389728543018472c882315de095451f86d9031606cc2838a3d0e3e018472c818b04aa28fc36c81b30a0e28f4411817100ba17e42fe87f119622bbc4a586d10fe627144cc899d12ba215471393a5031a12ec12781bb11362284533885b107a06041508281073e10c2283c649035219fa12ac18b1296018402e8e5910461b4431a825526ea397439786b116b60e6c4cb899913222cec4278d0f12da43246158bf30a2606d42fe885d10be233c28388e91296270c34b4507888a2104162889684ab062c4a5806100ba39644118255036617dc3b98aee84ab018402e85f705ca062c4a586350cb6018402e8e5910461b443f885f515de32c42fe85f9142a1cbc3588773132e26644c8884f1a1e25b446988ed0486217444f88fb04aa01d4671912b0712050428381b90016063c68f818d0c521dbc34a85750a3518a68c3881b055a0f4c1b045078fe2092c39b924507990956030805d0bf217f472c882315de1cbc0c5894b0da21ac432d87f1142a26644b6824310ba227c43d899d10aa265c6878d13109e1dcc31a85f50a0e1dbc40d83d30c860e7412a87c90c5210c2321c1b912fa442c004831724ca0c3a283c6930e6e442a0c5d06b00c239646c38075007e28f441181710d9a1a1c36893751cba1c7c1cd8d07132e26644608d1312ba0cc48539097057e2fb4283907d0de61bdc0c586430c8a093c18981bb011e20fc44d4507836628f40308e59104605c402e86d10fe212f42cc84bf12ae18cc31b8645147e329c33f8b970a0e016412581bb113620fc04788b680c331b403a8061055a1b4461a8e5d014a239451c92f680c331b436887f1006e20dc04e82f90d1201d44a091f70d8a32ac72e82bf00c2009a4a0c037013a1b4403a83e10fe220dc17c8689147a00642fa877f2046268c8ff920d137e29141698d6701ce192c4fc8c248d1300642fa8f091d2a24b402b874904764ed44a086890e2a280c08a85c309a639747dd8cbb001e0f4c4cb862f1a2601d43f68975019625da522c0750da20f8451c8e5d19de299a4a5ca3915d50d8e4038e590bea3b041b1469da6a21a7476681c486c7252c1b14a41817a34b251ecaed147317fc2fb809d006e017251ac689190106c60d88cfa812b177c01c810d012a3efa0d8c777036128ce2488dba94632d5c24786111bc128a61a682db03d246d2512c5e9188504762f38d9f0bbe45b408e8bd09443179c6cf85df047234ca25ac6e10a8212d23cac76f18b907ce0f990590f2a1c4a50bc83d117528565798ae915de22fc1ec8d9c939346fc3f548d9836a1d367d38529801a23d228cc7711c4e)))) (q (q (ReplayFast.packedGroup 6 0x1bae1d382d306a60bfa36fc5c30ace278209ec2d1068e302422080df02791b767d4918704821d8208ec5e902391b6609c80148d8b074c81443599c760d6235fc6db1b35083671d820c8d4f0b6428a81a983520e1a14dc29b02de14bc00743fb87f6364a34ec7390ead1a5e5b5820c8d2b04d47bb46898c6a294c433468181aa223a33fc3df10bd19e63e18f6310850a0e36d88e0820706a41bf40f18d362752048c38b0582239c47288c111aa0bbc1b0920b0506055c04881210205017602e80f115fd18b620782d90f3a3acc4b181690c590d5657b8037161d07de0f7835503ee01346de466d809a00ea311c623070517ce4cb89911a262fec40685f28c4732bc1234323864642d21fbc3530c450f1e3268e1686b3159c2b484731c56016204ac5df012a068c66e434b85721e3c27b82b30b0e0702143c06907ed09ee16a82a481e718d462d8287138502f652f80bd252d02562ef8095100219b205ec0bd01e6057c55440f3817a03cc5518829154e013454b912310522a9c05e819f04f503ce40380bd0d9a1eec1e390ae817b19e41a590af154e319c3718c3514f2029401b80f301790d2e1ac834b0fdd19e68578a5f004a4a5a1a5c6df0db220944159234817b297c05e815f252d02f601b8a9b153a01344118aa307b22644476899912ba25b44cb8d0f109e1cbc54a89b7153e0d2c12187730c6a43242308c350dc629e41cd81b7036a119455080bd0ede1ea43d38db5001e14cc29b81490956270c23e869488cb389c3c084bf0a3102f60268a97186a07bc53c8a5f0fe2163454c80bd0ad643a4232464585a22e2a321c9971322234c47685a90b4e03f407f84bf097a226432287328c5b3424846832c8c532f8c467462783b20f741874623839a1a0483845f786720afc4c08c4705de262c42a897f16de401c9ed8e230fa2023c79945d386720f842c48625191116264d588550c59160e3d487608ac31b5c07987ee8ab708242f84549857e3e5a283c56d015a1522253cb9f0ad2156c2b544a1858a0402052c09d0fe207741cd804d1ade029424ec0b714ca2a5c77d8cf4814b1fc46b78c85065e02740ee849d00ea029415684a10b8632ec4c88bfb19123462250c39b05ca1fc42b48567015a11ac0d18b9f07a620344d288c1212e297c7428a98893b1fc441b8d6f013a07741cd82e5057610ec04e87f11ade1b8c41b82bb029e068c2b083d303f6107424d841b192217d4506871b1b3611b224dc00f0c4215f489a8f990ad215ac5d78b7a8877053c0d188371ade162449685611a9e07ec20e800f1d2a0ac412085830dc6455488682190fb6128425392f50ad50776172804d0fe22b0456483bb10461b7404e92ad158612740a782bb0a0e170c651843b0ace15a4791892d25ea38ac664849b1bfe0772283c2e5009a2b0436e849d0a262a5415f87f110463214197809d029e0aec0d18507125a15841e981fb083a3b2c0078c1504821fdc1c485839b2a2dec303933d0af915865cf85690ad6374c2adc5050be204ec5cd4507952a0afc0268ac105ca2b2c28384b08a2711dc5c791288a0f02744c88c1517f63b2c6e785ef07a617d402e8dd31e45127641187f11add119e326887e8877170c9f68ca281a3175406840a5813a1fc41ae80a51ade268c62f43bb95921fc45668cf315a600dc02e8ca307762b1c21d83d90c6a1cbc3588671036e06d44cb8461118201743f88ca3009a2b044de8c6d18ce2a541978a63057e37bc86f88cf13ba13843e843bba76e1fc40268ac105ca2ce423b86d7171e12749408589077511960568b8c80233a8c008443980562442218c08f06210d6e0b8940b096102c631a8464809b30d486a804d104a0d6c0588c6d0ba6156436b90af0862265c65d8f5a88630afc289804d006e01742a38559118222642c88f41214e18f40d9850714dd0d6e28990c68163144c863804d006e01746368513086215c42338439104a02c42ac863506b60afc857435b809a00dc02e85470ba6164486f872f14e102c62a385d3160a273454e92cf158e0d6c19889750b22265c4c8899d0162344c44c88ed10aa18fc3208841108a21e4443851b0b52156c0a683df2385156e06c90e306ad146e43c85f90bfa217c06c8f9688cf10c42b8851318da013401b805d14f22a1c4d99415150a439c232c5470ba60f6439786b10ee6265c4cc8c1521be19c40c78d0f12da306c165846508ce003442085110542241c42f87710bfa130c70e45138ab242ac0af804c89ff38643b044ad892e1f642c1443b959a2b1c3b98ac886b737743fb8cbb06b6498a21cc82300990fd62fd8bfb11da20343398ce70b5205541fa404d98da01321abc09102420402081c103110a217a0e3c3510c61013604e855906ae0be402e8547038e01342e98439087626944d18c150b2232ec95e882f15922a54563863511d110ee21c809d0ab20d5c17c805d0bf6071c371843b187e4cba21dc09d105e13fc7ad44398ab20d5c17c805d038e02743f8831509fe20bc7a04357838e013404e87f10ab20ab433c89a306ae10ec2fd805d016e10e4013443b813a2c6c04e831526690d5e0e3809d0ab219e44d18075143e44e20e3cc3521a9013604e8559087620bc2568513009a01741ab90ac809b013405b81c709cd0d5e85289a3182a402c2c8838914ba0d5c3754513905e3d6a256c09d0ab2) (q (ReplayFast.packedGroup 6 0x159c02e80db009e1dbc2e185f1103a027472c85ab20ce202200dc09501ca28241be8e3b20962d9c284871b01b6013c3b7803b0b86006c2f88c230c290396027809505260394380838304e23b3c5c2856708de11c43e5876c81cb0254027829314120394137856b08de07ec02c426f812a013c14980e514120b4c51b42158d6211fa073c0e716e905167e9831326822b0a072c095009e09bc14940db809e025449680db04de042414940db828a24b4027809501b601646a580e5042a0a4e0d18d2b1a19085606d8059141211bc265829281cb028450486550996085206dc145125a025411d80db0ace15a407281fb8fca068c22a92b481b702540a28099076a08ec02b80db1f76068c5ba85f081b702540a28099076a08ec02b892d06e6036c2f8409984760dfc1c187e503464ad45ba84590131051602780950dfa117c38086ff221a1f9c6b38d0d0706051402c8b671e4207ec149c487142107ee229857b0b6615920a2c05320961d42027c04f047605143f281a303f6117c02c826f88d6263a0fdc7111692132c5fb4145812a30cc027823b06b202540fd8381009e08ec0a280590a0a15ac02780950476367c01d81fb0702170c1c487e70c9e32045048c6d017a02b4558897b104a20bc87d8297057e228a0fdc04f012a30cc504823b0212028402c8e6d012a30cc5048183814215a2073c241047600647849159001e149c7e68a0706fa2822027c0951866013c06d87e526c2068a06dca09022a0e1a027c0951866013c06d80e5941202841c340db81b61f940d18b690e31036e02780952096036c0728b670be103966198c770e260ec48b691730fca1954050897a809f15a402780db8a1213ec38a404f812a15a48258059009e343489f80e5139e15aa027c09500b21f946fe804e812b31b404a837906f6059c504892d022a028408480e705c215a40c1881d16ce179c0fd80da830702541bd892d06f228240508c6d02ce039c1708569021204540c185f1098e265438a418381ce31b404a837b06f228244968115014204240b382e1052600ec3f3864f19020dbc05e8e45013a0a6c38a871b132a0164137830321f6335c0c142939bfe1c54149829b89ae3d6427d856c8527208c0fd40e7812a0de44968a09022a0424050882b0ad2352c2f84095925a025463683ff01ce282432a837705261074170871908b213442bd8e450c410a4e0738a0906ee0dac15e865507fe0a6c04a805d07a631b405e82931052207472c809d03f620344d18915086e170c3ff924d0e261c5c3db84b708b2169c2a689e915860cc422e81d3179110de01c83cf80a61ee2149c0e714120ddc32a83ff012a0174636803b05261c6438b876f05c21c6c209809d04b2463c4d1429381ce0254265845513b9039e1ff829b012a01741e98c6d0346343432782930e1e0e141e7843b007610dc603841309ae149c073443b871234343278c6d017a20a440e916d1006027427c924f0ada07bc4d280ad09ce230484a43cf83463434149870f070a0f3c8b68803082313e42b343cf83463434149870f070a0ffc14d8095086e301c2088761224e15ea149cd0d0c9e068c1ff829b012a0174636829308261044007881d0076205c073c5c9007602f407380ad22620db42be84e681cf02ac49b80e686db25d40ee4293879e34340d183ff18da07ec21b926f1b3e0a4c007816b24b638ac5b3803906da1c52149c29316f62e1438a443787fe31b40fd8d0d0c9e068c14d809507a600ec21b841d093510de02e801b0be617242738cbb03b90f3e686864f03460ffc04a83d318da1dbc38582e1070a104c4c68389013a20a401d805d0b920f3a1ffc43707fe0274415803b07f6025402e8a090caa13441bb87190e2e1dbc38d8502886f31b405e83ff013a025441583fb05360f4c0d187a51a1a18cc32784370156032c41790fb052e335c15f8333126910de02e83d3226210dc29592f50c3510de2be882f21f60a5c65a88be85370b4c504829b074e2ac421b429b85a62824636892d1ace2ac4055816b05360b8421d836d207510ee7468715132a0ec2170c1a71ff10a6e3878e8d076213ec27c856c812b31b401b80190536108404a82931d1a0ec4266913285370fec96084d30bba45642e0917304760a6c1c287e51309025600c803707a631b40fd84211ff20b842dd85bf09aa3434327892d012a006401b843b0c390b8601b809d125a025401d85c322b24ed468682e10c9e0e243fb899117f6203421d80748783014c09c83c087a305141e8494185b2282449680dc91d30dbc05548e190461fba45bc7771143431456f489b8caa1c140848384911f347c2324881858203f444c8c0290f727343588bf290cb00a402e854d1ef6245c15f8c6d01790bd60bd83e5085d007600e801f05e921264b98331086a4f141cb80b490870ab455d480193f219ea3f7c09d16551f6625f84bb13c51ee66cf83588f4f0cfc7ec4273856a09ca3bac775270d1e3e1cc82ee8cf715b442484790cf64e3a3a7c7570f7101be32b806e8c4b076c0c9800b198d10c616c887f1716194c328874f01ba3b0c1964093812610c2017cc2f058e00bc00488648b130f6c2c486251e7919d64fc86751fc51de638d8f3e8e9b0034448468f8c962cba31fc63f0d1e20fc3e085390e791c8e3ff87228e672014391cc770476367a37bc2c51089) (ReplayFast.packedGroup 6 0x660a286cd0036005c07380370032009c41b814b0c8e41843f383190345039e0a384e718da02f40a2803b002e01742368ddd01d6074c4cb891b00c21b3415f81530a9a226431986a908fa039c2bb4153802e31b405e8145007601742368ddd132e23040f782bf17da267442a80eb1336215c689806119622ba45618ebb14ce38c486f839b214e2e746f78ee3202202540db882310d24dd2075c01718da02f401d805d08da37744cb81ef09ce344c6aa80e7857e11b402e85c90332039c5618a6701d606120a3d1230035051600d80252246036663680bd03de207404e8017105205c40148259134a344c27382bf028a26ac42a89a312b2230402e819901b2039e2a6858d113218dc53740d9857e2fb45768aef1586299c5e68ba307c2401c4f68fe904fe274a00dc01b009a00ec40e809d0036013401d882b1eb6006c047c2f9009a00ec04f8c6d017a01742a3835d0b8a17ec2c8809714b9006e17c805d002e31b405e89c115ba371c560801b007620a404f817115be29fc15f8331011e02741f08efb214a16c422e89a5134626ac460895910aa401c4f680d915b209a431b9091179a398c25d81930c521f4206cc07d1bb1023e00d802b903a00ea00dc01b02be017a00dc7f11b8e2b0400b8add05f2017463680bd013a278477d90a51bd2268c56f8c15195632ec53f40178036005c01d804d1b8e00aa045c71b096e386a027c64f04823f5465289548057005c01d804d0036013c0b0802b01b22b6a015c02b0712022c169801b002e00ec026804f10462b7c17c805d1ae22b643b981b3242500ae00d80170076013463690e1002e00ec026801b0116013c63680e71ae22b6456d80bd05f201744f087f7133225b44118adf132e343c3978511109e43243b986b1087a2b044e0808f05920b2c0a383df061a217462d84450055051e3fb899d10aa3144802817b02fe274442f40e7809e058406cc64f0f423d22047c01b05f2017400b803b009a27843fb899912da265c6878d130116013c0b0882315be15c456089c118da02f43138d71012a2b6431a872f0d62226428885530aaa217437893b08117006c00b803b009a013c0b0882315be15c456089c105f201744f08c6d017a0d743f48a7f057e32ec1cd833112ea265c4cc8991133626742758d131a1e25b4476885710aa00fc56d8627012a03241e9808b0bea17e440d885d10be1dbc44f88fb110a0d5c04780d90fba154c37885750d31036644c85ad03221144422408f9a260cc415f80090aaa023c44c8d550c6a1a2c39b81ba811703642aa808a81b30cc407380d91c62060429c85371091036606c80b881cf05fc0908631086a16a429b87bd0f7e1f742a986f10d250366439891f0b2903265608a7f06621da44f680931c4602e489680d8812b05341ef8c5080bf47ec56a404f802e00ec026801b05f227845608c6d017a027477d8c891346305465d92e514fd005e00d8017012a017c00d881d013a31b4027892d002e20ac04f882907120edc0738d0d0c9e1f344d18915134a0be402e8c6d019203d47c68a7f093a2b02064cd130346032405580cb1e8231b405e83e10b6238d43b440e7a2da19542658d510fcd017e3f4805f010d02562f5880480bf006c17c85fb00b9013e0278571002e20ac04f882900360be402e8c6d017a170c073880507120edc8b6881d09c202741f0805f101a202c3b781b10c9e1f9c1b8913e80bf039c4d58855134a344c46083e10b9617144e08a7f0ed20afc198900701d20bbc17a875710f23d7a027c82b013e006c17c8c6d009e025440e805d00be02f404e80e71912269468985850b8a3762073c5c51581025640e8095009e006c17c88db00ba31b405e835d013a025c00d882b1e29025e15f8331191216c47318d17134a268c6188197118224542d485a7012e054c2288845110e0d5c3c78100812b006c04f90f6810f20743f7404f80360be450c4017925a2e145b380db023e1d2c38d809f1052006c17c805d18da02f440e882b013a039c15e81a3010e005c85580950922182c1f98bb30f9a26944d189a7135615fc689891512da2154065804f0ed1021e07382bd00360be402e881d013a31b405e882b16ce047c3a58b850e36027c414876f0e02051c303816116ae021c2bd860b08fa20244d289a3134e26ac687891512da2154450804f1eea2b620b0c01b2155051e297852d0af642aa073c92d170a2d9c072c7e701b71f9444d401796ce047c3a5871b0036005c120800f0292343404ac82b103a027c41482f918da42ac3f382bd010e12545d9408780ba02742fd80bd0f9a26944d189a71356213c689891512da2154450804f138229fc5608ad915b60cc431386b10e1222dc43487c0809f2284460884f00ba151c44c941521960174320887b0c6a2b1c4f383e10b620cc468b85a9200e025c345863e802f006c17c805d103a027463680bd0ffe20ac5b38b85013e3a0c3038719096e11643f38017070603d42bd88db1cb216bc48a89a319123c5200bc379009e058400b404f810e005e00b81468037036c027876f012a24b4072801b034634340848115021e1c2c0d3837f01ce170c1c4809d1cb2060c2f38c7b0075060e8b685f081cf24b407281830037039404a8a090caa0df400d871708aa039c8258f1081cf0394504837d0caa006c38b8455099612dc49680e701ea))) (q (ReplayFast.packedGroup 6 0x29040144017802e2392026c0911a91006e00882ad003600dc02e88070ae230d463690e9017a041401d804d268a17245fa8997133a2304689885500fa3e4c53f8ac106620bbc04a80c880fb004400c801b100e041461a803b268a00dc02e8bf5133a21544cb8d1311821b8c0af8c6d21d202f41568c67065e43445ee83bb05de06cc1ea905121c6393405681d301960a7c2b592510afd006e00d80190151006e6368011182230d400d80b7028e07dc03e8f80803731b461a8019002202f404e81ef182243a4262848f0c66193c2bf857b1d96245c06585f500361e6c2d88ed4828f00640088c35040e31b404e82ad182243a405b805d0bf640944d588550d821a7c3bb86350a8e43ba0a2c3db1d0901d64a280a48033208c04e88290076013400882ad186a006453f8ac1000e23947968a64803331b404e8011105200ec15d8c3500220ab403a84e7003236a2073c03700b9025e16a8dc3090e025a06cc2f71b6d02964f885c70b55027e2bd8097841615fa047c6f50eba1bca02fc2c7071a1c7c2e486430ff1009666887e68033001c4d14017800e00aa008c08f0076005c014805d002200944158ac30a9a00645648acb0da231b405e805f057e207473e809c811f017c00880191882077202fc05f105e004453e805f1052208c972405f8022017c61a8a7c80bf20ac412801700be32cc0e6814507ce0172043c1a10b69017e00c87b121f5004602f80110032431a02fc05f002e009480d405f8022013401d805f011d004602f82f900ba009446d80110cb6006400b8c6d017a270456e8adb010e20a404f817115be29fc1348096810f009402f801915b6005c56e89c105f2017446d80111ad6196c63680bd007611b4043817115be1ac472d89e1029e463c70e82550ce20d6c4cc899111ca25a425e84bf05920c3418481d912ba23b48848518810f005c008803b00be006456e82f9004a208c04e821117022784876405f80be1fa4470805f004a20a401d8075002e004432d846d18da02f41f08a0d186a0e6c273405f8022196c21280d9004a039c4e2801715da004402f865b07ce0294358808700ba05c42ac80191ad600ec50a8cb1231e265c4cc899106b619c44b4884f12ba306c4768d1f0e6e1192073c01100be005c1f380a5010e01740b88559003235ac63680bd01ce00ec61a854d0d6237744cb89991322213c687889912da257460d88ed17e643249b88dd1057e1cdc2888519151104460c5822a81cf004432d842501b3027c01280d8814b00949ba4087804a4dd4008865b002e494c01287e90e3a2bb40738086812f0afc12a405f803200945d440118fd200443f7803700be20742b080a480bf1fa400887ef00be0134015405f804a017a008c0252156009400c8017002231b405e83e1007620a492789ab10aa2694689802926ea201c72c805d02e2044415f90510fda30c4198809715d62bb431381d70c7a27b45338e231fd206040668389072e1f6443481870ef2313a04bcc6d017a004401d8111004a005c01488071cb201741ae854d012e170c0a3801916722c120a3c35d18da02f400b8011007600a402e8019004a0f84414924f1346201c72c854d0222025c2e182bf1ee62ce45834111813e15cc54240e7813e005c414871b01ce304c59c86d7066d039e00b802900ba1534012801918da02f41f08829249e268c4038e5906ba025c2e18b3910c9004663680bd084a039c4d289a3118230540888c35028e0afc65d833117da170c0084147804a139a088c0252155039e00c8c6d004a005c03a8fc4814b0664012c0e7002e051c012811107ce01740528825028902960a3802500760444073801707ce01740b880a508da156400c8c6d017a37744cb89991322213c687896d12ba23b461a89b315122a145438a8b14fa10f486486b10e6e37442324145802e05c401d846d02c10446052801901ce051c00b8025007611b47bd8c6d017a20bc84f882303de2a24167809d02220514649818700ba170c25b8f38814b051c012803b0032054c41788230149054e0a380250076039c00b846d02e20f9c02e8153104a0586281809c82a7039c00b83e700ba051c012803b18da02f415f82e5003211b40ee8331073605147f880ad0ad6051c012893708d639140d184a6828f051c6e38ac101ce2b6400c8adb002e2b744e082f900ba15c463680bd02a605c456f82690d6230d453f82bf04aa154c2aa82a1188a25648648bd911b22cd20a9c0e7002e31b405e8829104600ec04e846d1739051e00b8eb50032431c026803b011f207463680bd05f201742a3809d011e0afc2fd8e7c811f013401d882b013e023c53e40e781ce051c6e3807d0cd9053e6f38ade828f039c17c805d0032005c63680bd1bb60cbc03e8c35007601344e08add246629fc5608a65057e02941cd89e110464a4c275836d030205c456f899b016631444c1871f10ae0f7c1ee824f12ae21a471840e781ce11c42b5898f0c96359c51b40e7937e039a0a2c01918da027400b80bd028a27ac0ee4145859e140a073c0e701d744c476f40e781ce068c00b80ab1c56376c36b802501d600dc20d87b10eb21afa075c55b1671039e4df80a11dbd009e15f8978803700a418a4019a0d62df400d801718da051400c80e716be03848918bdf029e1f94116802711be4cf46a593ad0ad22d145bd40e782be) (q (ReplayFast.packedGroup 6 0x185c40d911501b703742be40d3a20e18642be408b80221c1432a86570c66013c6ff871b103e03a405b8791006e0174007808b16522af45868b170d66034c55382c71f662604622891722b6151c2308ae31c5615aa045c00f0faa1f5c3e98705009e1d1c6ff881f01d202dc3c8808b01a71054069408b802200dc02e871b1bba267442a808b063a2aea045c4250022003c319871b01161a8440b857d0af644d44f28dbd0ad215ac2e18461093e1fcc4cb8219109e4ac2045c7050caa195c01b881b053a02a4715808b027615a2045c6570caa1f9438d89dd1c5602ac2b485790b863b3c05e89e509661fcc33781f9133a1acc69788550d81013e6ff8791009e2e843ea89371c8a003c0458c3304821f9432a8109070d022e3c88ba1006e3914007881b04820dd438c845908aa147a030c3390d661fac4c08c4522b618d4332898b10aa25fc5b78915057e06d40db89170812189c2aa88cf1082221c45c87d1054e171c2c984e51986146c08085aa809f27540088dff0e921d1c38d881f01d202dc3c8803700ba1eec5948b0b1bba265c4ce88c110aa039406d86330c6a2c540278011006e01743c8881f165203a472989f70116018416982a4809f004405b8b0b0f761e4440f80e91bfe1d1c594803700ba1c6c6ee89971182267442a80e501b618d458a863317421f4c0278c9b001d0396008811f006e01742a68af102a605c40b282d3142603920b2c011154a154c2aa85470fc2276c212906d02c905c60088aa50aa615542a387e113b610941c483b102cb2a3419590a712f206d40db8181119e13f206dc011103e2ca401b805d0e3637744c888ed1ca61d1c6ff879121be0af408287d502a62a9415f8a8d0762058440d8e4501b61c1c245853081b70e1407a85ad096e2f3c06d871882c31d8440b8de482a7461c36e83e90ec1043e00889fc80c3109403041058022271a074c01101d24d22081c791230e00ec3b040618f5a369c3638e39092639148ae84891036043c0b68061034642e4055408b979e022c03740e9904e4e5a05ec01123022a9420c8ace816f19243a180111ab236f203dc011006e0174578854d13ee2ca472985a6803b004454682c1103e1e444138b2920da00dc72987f7132223b44cb88c1012624c44728acf13b61eec02e8a7300f6007419e81810b22454c78285f507ae13ac9a7843519962b8424c80ad0b4e154c76f8b0b036a0a9c42288b88127004401b8c151ca61fda03dc011104e00dc02e881b230e0f4c00e8aba80ef11b46ee405f817a103c16c803700be01dc03d832d03d60a440f8837f070e33ac09c811880f7017c03d80bd081e0b6401b86a7052208f484e832f012603748c8887f08ae02dc36f921f0962265c064cc3702a502de00880bd00be00dc03d840f0d4e08f414882d9012646447bd887f01ba0a548c385f5213a088402e8b29163a020c58a8a731ca637748c789991262257437a87711646209c56785911c622b84299845a8127017c01b807b081e1a9c14a80e880bf0b6401b840f00be02dc1d48092816f3c2c05b810280bf02f420782d9006e0cb40f481e11e16017c1558ceb0782046202fc2d9081e02f419383491cde0cb40f0810503fa080c02f8d090ec218b4064861c820b3f1c6fd93ce80bf004473782d9081e0c9c1a4832d03d20cbc05e835d060e00dc02e91870ede1e74007814900be11b46ee8997186e054c836810482a71fac0a7c9e5028f1acc9cc405f961a017c58b4105802200dc02e880716522c745858083162a2b3c7298a730fea45a40c0899918a225741408781050d032629187da817b02f406440e99416461a064c01105b2045c4fe87610af902f620782d9006e02f40d4837e817b119c20782d9006e02dc14a918714160374325887e816f3c2c123805302c9024e8f38092815300446de409d806e017457189e11f190256008922281270dfc36c838681230b143ec407d88c2292a030c1a30791017e008876f16520c9c196832f27a50136008883a807f0d0c53b403b8482102c069402b8022276c55d8b1d01fe03ec3ec402983d20b6c3238a0e803b00445678a73151a2ca419e9178803721fc16c801b01560454087908a80370b640d5928d0659006692e87ee802f0b1c7e040119882006ca038019003600441568c6d0fd200a43f7807d071602f41ea8a67002e388a00ccc6d017a01f41988011055a01346898019186a006c3f480290fde00dc9ba805d07aa43a45c1854d0622035400e8a6d103a00ec2e48f551eae1c9444c401d8fd200a43f7803f00220ab463680bd07aa01f4198804d1a2600dc02e854d170628e41c588c1003a006400d937514de017c015404d80220ab43f480290fde00dc02e807d0716265c5fa802a805331b405e807d00220ab41ea801b0052239c4d28f2d18aa299a014c07d18da02f41988011055a0e2c1ea801b005201842fd860114ce388c074804c80c3006c0148c6d186a0044465402980fa00a463680bd06620044156838b11820f546898c3521d20bbc049801d0036051464c89a3135621544f690ab0ab225e42a786391cd500a6014801b033100a663680bd00220ab41ea8091012a006c4038c350022018472c803b0052405a04acc6d186a0044048801b1195024663680bd00fa0044156801b1932268c003803b0ae642aa03ecc350036139a014c0190022) (ReplayFast.packedGroup 6 0x40448ee4249852a092218fc5cb12e5011669c8c87128e343c622891512b225ac33286f3179a1e0475287c3097e3e9c0c68044862b1d8406f927e843b0b941a08291000e29d2100c5471f9e402a014c6c705a20ca41929161062a05ac46f800f05fe102c10e80290eb616f2014c3491b8200a410e914900b21dac1e2805a83cf4e5c0c5404983ce0802022c2770091010e022804286030d2418040018586000201ec7e100790a4e149832a84131b6c1044315863e0c52001c71f00050de62cb85f086ef165c31040158b2e005208cc59702310dd62cb84da86e7165c26b43718b2e137a08dc597023501762df805c86df16e402e436d8b76017208ac11500b9042e085805c86d7177402e435b8bc201721abc5b700b9041e083805c821b043402e4113822601721a5c5df00b90cfe264805c8673184402e433789a60172198c60d00b90cb626a805c849b133402e4049849a11d2021c0430091000600089b480430084491432ba382499a191c6e10695035e06b86808413082459c432194623a2a18ec6d50b010c66251867a862b0c84191431180ae24fa186c3b30ebd0c269cc80d285f3007c4d042f780ae481216fc401195904fe16f813e85c3195451942dd8d9e2fc2165c6cf14510b2616c8514858b0d1c5c342bb8d9e108a0e1c64d03850ab62f38c3a823b0b7c08e429b8ca62f9a14cd17d02050a4e33b815285234f8c4214287a22e040a13fd17f030509ee4f280b684df09bc19f834114c509c62e0805c84df29f41a18a5c84d31b240f48a3b18ae07463f281d0848f12940b280d3030602dc6e785db179907c63f2865303e2194412342598c96193406e42558d6a1a4a127c7eb0b26163c59e8b390b864f62123c0dd0659001650f8005134500460088ee4847b00441d74219802227da108c0110981082e00889fe840f00443524203802219720ffc011091907f60088f2e83f7004470141f780220a62041c011010507be008932083d700449d141e180222e4a0eec011171106ee008906c8363004483141a98022495a0d0c01124e1065e008927a8327004452141918022276a0c5c011159d061600888388307004458e416780222a920b2c01116450586008883082af004441a415380222ca20a3c01115e104de0088ae08207004454640e9802229ca069c011162902de0088b0a813b00445994093837e4c6a027c011003a4e2201ec5a70b5a055c87c401d802200744fe40378b922a3a00ec04f103e1e44049803d01a600f43c8804f0126040c00e815301d2207c05b8937006e27841698ba11c8a003c40d8ff70bea03d40c1809d161a249c61b816481a72e840378937041a04dc007403d80221e44049810306ba00742b88153103e03a421280b7006e017437287bb0656034c01e89810fd62eec0a99399003900f60088425065600dc02e8c15028e00f46458a86828f322c53c403d806e017460a8ddd17ea3054212803700ba201c37283890736498c1cf839d1366505439c803d0fa225940a382bd02c206120a3c6b30fd625fc5b78987174a245c31388cf0203075c6e88d990a3a1e32069c011084a0cac4ef8b0d162e2a9c54786b30c6a0afc3f5898112fe262c6228c47122a245c2048b6f10aa458c2aa862701a60e64030873f0b2613a42788667036a233c42088871172146c15380a519860402069c5550a8e0afc6d081b5119e22e4523817f030225e2049c18b016e207c074842502a600743dd8093006e01740a381651302311460a81670d66237431a898b10aa25fc5b78abd154e286c1638339061e245c31381d7119e22e406986a31ac22ec20c5c0b7103e03a40a9801d0f76024c01b805d028e05944c08c150b9230849c94167962e17248fe4165a73210943599254828f2c345598a9d067212a453540938dca024c0b380a8812700dc02e809313be2af45868b17151e0b041c586b30c6a0cfc12287eb1302262c6228c4711aa245c204885522c632f42a38555036a233c41f88ad117221c49948a4703023dfa049c425006e01749a285c90b2629ac52e833f028e306200ec01102a6207c0748425016e00dc02e87bb16522c2c729818b20da024c47281650206007455d41658022109483687f7132e23045468b150c6a276c552832b057e34c444c81b5036e0594467817f09f9062e01b881f01d2062c0c84167942600dc1a482d11412037455880ab064e0bfc0b391d4832300445948e53157630844ce8855084a02a45098a73041a433c2b2914b154a0d24168933101b20bfa0c5c791031617d40c2418b80221e4440f804f165200dc72982d30306061640d896f1c89060e01b805d0ec205841208ff707121c5407a87f7096e24a42d5417192de03120a9c04f0f220b7432780371b4e32843638e391eb2449c27b81ff0969042660a803700ba4d145fa408b8ec2406440d404f806e1d24027808b0fa632946d18ecd178d022e00889fd0022207c9118011006e017405b881f01d21c6c02780d30faa1f5c3e9808b1bba17244cb884f02a6042455d41538022164c5368a6b0d6618d433786651b7a0cbc19f81b318d2085c88b81e104f50426669801c81a70044212803700ba034c6268a1b231e164c4728abb219e2a92069c425017a034c4f2921f1bba265c61b80e5828e1faa069c01116522aec8bc8a7281171e440748425009e195c32a80d30116))))) (q (q (q (ReplayFast.packedGroup 6 0x2a20b4c0e9075a0a2c40280f50b86208441687ef00fe05ec1d6880505160af41fc837f02d208dc0b8417b8fc217ec762880882e31cd408a41699b3e164409b40879d1a2dec043415d86720cc4007411b8c6e08a40da81d7111500ae01580b58b2203a2041c559015100ae32d837d010620b40154091922a256404885a50b3a0eba048c91511aa0d9c37682290149018e0b4811a8057196c04181370e3600ac1a5806300eb15a404880750acd02461b792df00b901d67508d5326ba0db2031c34b100a30ec8b640418696060c03a804101a6018c6e7407585b2060c0a3831b01a621fc3298651022a3c2c505836c808321fc218865303e2194419881150081018e2fa821106da13e4789856e8057062c32d8083026e060c0b887ef06fa1ca4393871d03221c6c2fd802b108601d405a827500ce0f8c40789a5134626a44d58d13122a215c42a80630122003c07481811c62043c3a782ad22da201408e815d01be34242be415d82ba062a048c7ef0bf6062c1f1880f134624544d588551352215c4d28d13108604dc0748067031606440c08e310a66043c156874f091645b4402811d012205760b380bd085e10cc0918d6d1b91024643f857f01ba115c28f40638fde17ec1f1880f1346256448a89a51086060c0c885c30b9628ac42587d1020622242e5863700c6166c7d080911131018e03186fb044a233c05284a1113102d603a865b010604dc015884302e21fbc2fd818b03061ca4393863703221c6c05a84bd101226944d188c112b21bec0ae85c30b962014515884b107a0e240818877116208ac00482c3031a0bb4179833d017105764218183097a14342fd8809134624544ac85a70b561bec2a680f50442051c156916d06ea0e140a4c7e50346121c6b240b580ea04dc015884302e21fbc2fd818b0cb6020c0c187290e4e1c740c8871b0292034c6e789a31356245442a81b1016a313c3a7853b121a244442d891901f216a42a6859502f60f940ae80cf02cd05ee2fd8dcf134624540c880b5189e1d3c29d890d10b603e42d4854d028e26ac16c81c507a607ac0ae80cb18a502d60bf817b016907162fd8dcf134624544d28d0f13560644627874f0a76243447b885b07ca03e40ae85ab0b52032c25f854d0906404c61e41b1831606442e185cb100a20f43ab83891176217c1f2817b041d052632d80830056210c0b887ef0bf6062c0c1837d0e521c9c38e871b0362071c0bf814907ca213448981c484d346dc43f41c58fde14ec6274149831605fc3f785fb101e268c4d489ab122a215c31881c50fde17ec0a480f902ba16a4065854d028e15f41bd857e838f1c6c0d885fb031606443ab885f07ca203c4d48857121d06c62fd818b0322170c2e5880514561d5c1c4885f02920f940bd8db1101e06c447540758cb6020c09b802b108605c43f785fb0316060c1be87290e4e1c740c8871b0ede1e1400887870dce01d40e382690b56170c2e5880d100a28ac3ab89ab071206c442f885505e909a62fd891524e9071e37387ef0f0e17ec0c5819107ca249439e85cb02fe16ac48a89311346071a03ac1830dce05c43f7878700221e143b7865b010604dc01588430bf6062c1be87290e4e1c740c880f500ea0f4c1f281dd1852249442e8103036222d439e85cb02fe0e6413485a712562154523426985b206442a688cf10fe051c0c481f11e1501d607a87ef0bf604dc38d880d134a268c4d489ab1182245442b885500ea28ac2e18d9f0b4e0bdc2a68cd10f5a051a03ac5fb0316064408181b113da01d43ab8e23071220142e1890e8363040c1978269036101d62fd800113da1d5c3e8885f119e0bd467c85a6805705c43f7818b064a05c43f7818b07b60d742fd865b0106060c39487270c6e064438d88d5122a0da403a86ed076e00ac2e1859f100a0e241b2407582e21fbc0c583db0bf606440c187270e520da44ac891506ba196c041837d0c6e1c6c37d83af044e08a42e185cb00ea02944028757088603f41af885f059a14344d8837109c50da648a88d50bf61e143c386e90dce0ea42e5875710be03f42d787e106d100ae2d4802b21dd0ede3f085a506d10ebe37d85a70452154c03a43a98f0a1e1c37385ab01fa03ec05a42cd8fde062c42183db0e521c9c31b819102060b0416683a911aa0d8490586e90b3a43ba1d4c7ef03160c94421437b892e0dda166c3db059a0c964d18cec859b0b0446a891506c2482c38682290aa625120b8c65b06fa207c041402b90860b34015408b850e4b8c192808b050e1d8406d81710f3e1eca0b8c76102e10d8e1a482d1100a4cc417f89f3037e07246cf836282e305c440d432b959a18ac56540db8ec20b4479387e70caa036a192c01d08da207c04a408b864a022c195837b13aa03143d584ff09590dee40f818302ca03143d58417082a1c748b880b68657022c192832b103e0dec1bec18302ca1c7405b437b850e0b441be89d486573414143408b864a0dec40a83a901160cac20b8815082a45c2045c415018a125c04586ac8753205440b80c50c8e12b4195437b864a0a1c168837d06f6191c195437d89fe3e7440d911f0ffa003a1bdccd3050d0cae4ea80828653060c38f8164864b1914143431f8b8e0c7a14cc1030fd6163c14c857314fd08d60738937055a03143dc881b0ea61d8498e823506e6195438942958c7a) (q (ReplayFast.packedGroup 6 0x15f497a848b08ee27e43f285670b8615cc727810301d21fbc07384070ec20de48e68163055e142410481670d0a110415f8333022d03de2b986db225218cc76f89f908ee0f1c32592f508fa03ac2b385c30fca028424591310afa17d404880711c9e03dc5458a71164e0d0407384070ec20de48e68163055e14241048aa30d0a110415f811783660e2427540f781d64e6435a8691128e2e9460a89871fbe48bc4288b471cde0cd2075c153162e2a3c53a8c9d164a1ad41a08fdc80e3129440489a51346343c60a80eb02a62c7c58b8071164903ae63d8fdf07120fec1c040918ae60f1c76f86db2252192c898857d25ea11f4050847713f21f942b380ad1c9e024436d818501ce0a1c3b08379022e015c2848c07017a137434290e903660bc45c688c302a62c7c58b8b25174a01c2048c573078e3b7c36d91290c9644c42be89f901421f9405684770ace1c6c00486bf0d0a0f440d9818504de0a1c26e8761022e43a41788c47118226044cb824e811b25ec0554087822a0db2020c33301d100ae2fa836c801300ac05b80090652054c2b980a88013010400488270fdd010600487ef005602a4043871b016e039c40f81530b9209d4074400b839a0c0a004c0a9005602dc0c1871b008202440a983290012210c89180111ab2034c0a980810206001c4d18dcf20462d7410c83d302e2059a004c02b016e448c04881530652010401580b7010e060c069801101d600240a382190a860c6c4d18959182a2694687871f0322040c6fc8e7d13f603dc45288ff1326248435d863d19c237449d581d50c4900260a9857101a618f41ae855903221c6c04086d5020605140d1800903e2023408a814b134a268c00588988297202481185f507a60db41c0836b22e5002e31e872b0e5a30544ac8df913f6212c4548557089e1134638400982061cac396855903221c6c4a38c151ee637e40a589fb0012002c449414b974a269c404860319ce408c4a389590c7a0d740a58111089e1bea0a5c63d06ba06444a38ba5182a25644d388092046339c2fa860302221bec66384b7120e0dbc02581c71bf2040a088c281022103ae06981530bde268c7b984090a9a15540a380d30bde268c60a89a51a1e18f438f80b703221c6c04086d5020637e44fd80f7107e24840c4814501d61aec5f541458c9611c433e412587f23dda048c041005602dc38d8091075a140440240918122010401580b70e3620148c983be8123210c020802b016e060c0438d9f0e36024406986470d865022048c34b0bf6367c12584a30206170c0c8863d0efe20b40b287211a02268c46a891512b20ebc48b86ed097a02441db838f1105010607481cf02a600ac05b80410206128c0e24041831606040e781530306201c043802b016e064438d82e5067a05ec0a288430422289c0928e2307a6077402082d9224626944d180d3002223044ac863d029633040b4414b89c207ac7544125839e054c0a28843005602dc092817b02ca062c0c081910e36072c10784ed1b3e0d2c2fd8c4f0022191c35e814b250108460a28843030600ac05b81cf02a60b9438d88e317f6010481182368083201c0c183d303ba448c06985ef069601048b74145830600ac05b81cf02a605ec0b2818b067a0604043871b1e5a0f6c1c5814511ca238c96b814711aa2fec06983610c8e24f435e86e90cfa326c407847109b208420bdc80702f504964038185031600ac04381cf04a6040c19e84f30302054c05b81910e361eec0e5812502d209746258a26824b062c081833d0b8606040c18807023e0494402825f22da11e449e856d01a63c4c51b8f8b210e028c96b83d303ba4734785425f8206210c79683db11ca23540d0425389e6054c0c58807016e0c3442183db030a0a2c129812502623c3a129c7bb0322094c12f816884a7062c1ed80b703221eec14581691dfa094c83c41cf900e073a145c3fd017909d60c58edf1ab202b44fc810303760cf49a74237a246034a107c389073620140a941cb872e0e640b440878396021c10781ce844b210c10382c107fa040a0e5c20f010e00ac05b871b02a602a40e58843040e0b0408181cd09464cc48c989b083971fbc0c5830d030a040c15f8167061603a4081833d0daa06040c181cb1b3e20141c4916d08f224f428380d3117a4b5c5fd83d30bde0102107c2bd005602dc38d820f02ce081c15f8103039a08940a9830d14560ecc80691df0bda22bc9e48057047d08961078167057e040c01580b7039a081c38d83290daa320c34286750151083e01580b70152083c08182c1108615cc02f420f81520af401580b7282e27e43f341f18c9a36420f5c22122da0dfa0e7c7f102ad06c615f884300be059a0bdc7bb030905a602589610e81021e15e802b016e1c6c0b48167040e0afc08183a7015206c42e184a302a60ca40e381cf02f6021a0e7c71b005602dc0b4820702ce0afc08180a90362128c0a98329038e0af48ef868f06f21c6c01580b702d2059c15f8103015206c42828bb7168105ee07a817a838f0dac1ad8059039e0adc11b8a2f0d1e02fa0d8c02b038a02da0bdc2bd104e4b143f7801102f505a601580b702d2054c19481b107fa02a20e2cb39015106c60b48153065200ac05b80a902060b0442183f90e36043c6ac817184b225220b4c02b016e1c6c0b488430582040c1de88050946) (ReplayFast.packedGroup 6 0x3fc13b8f7f10e222a441f8e911f110616051816d0bf63cf49c9416d82da27541a58569014606144d288c1186e4e5c00d826f0fd602b41a580a300ea164c0e48d3d14c1072654282990d66067c543418582ba17d41a5856708d601d44068c5f07a61ed42ae8579239905b61a5856900363c4c1b640a38032006c0b680b7021e0ab48b680a3039206142fd819f0e8a034c12e823b023a26944d58d1310aa0934164894118a5093612586350f7617ec081818b032201040ee8167057e293c731862703ae233c45c860f01d10476406880907a61dbc39940a3821e0ab48b6816d0036062c004818303fa028c2fd824d134a268c4d588c11a26256442a824f05b221fc8db80110dea08841c282c91e26122c2b4856b0afe04746c1424f8bf6060c00481030316064402081dd02ce27b415f85b1149e398c80380cb0aaa2f7c069801103ae1f640c3424d9912373c0b3826901a5028e00d834b014505b600d826f13aa0ab48b6824d134a30dc3f585930d5e093c190865304c6193c0b6424f803609bc0728a6a82db0c845ef8b570ca61f940b68f99118d093612685fb13aa0ab48b6801b181620241e9876f049e1c8c06d424f855a45b400d824f05b221fc1bf81af0f72014c1318dcd0cb1098e3778bde849f0ab47e28bad0f5a2f7c3288f9914ad093600d834b0392028e2b380a30ad104b609682ec83930d2c0c28745100a05048b641bd9e4e158c3f341ab8caa132c3884141849a017408ac11502263a5201cc56708d611cc01c8f1322da068c0618fbd1009036e2b480399e2600e40a083b5210e1ee201cc0391c3e0f3a064d25503321adc3d140a39e260322039c38b0489018e16e809c80370bc40318d9f2826018c6cf81ab0036018c3ff8a21017e195408780970fcd018e031801b803601cca098d9e8037028c00d826d103e036c6cf81ab8c3e025c08740db900a15b4239846b03561d9a051c01b04da207c0398d9f2826028c0874073803609b440f8805021e01cc0de401b8036036c6cf856b08d606ae16a861e81b7006c2b440c980ba3a841b6401b839206ac127834b030a006c154826324ba099c06d80c91349099e66887ac84c7289406082ad00b20b4c08e8263083e02fc370848718d214fc0078e010af5093e06082af1009072615b81848357275400d40db8bf6372a00dc2f1039206ac00d810f25c6036a031d39b0071006e0e481ab030a1d144028a21069617a408782d114122ac43da80dd0916006c05580630af906ae0e481ab0516367a0d5c2f1049e07240c2826d100a043c039c2d1055a24dc3f38767018a15a4106826704d601cc0d58813053a1d82127c2f10599072612780e905ea367c401858d028e025c0e48a0915620c0a17ac24f14260832179c937090a39143b091b127f9093e127810e85e30ab44d8424f849e1fbc13681bd903e06f2127c24f020a059c0c582f1069642944d58855134625646cf83c3144a0f8415480e9030210cc14f82f30f5a025c668861e85e70f0c0c1800901a600449d2822103921482178c10505e6062c154816707c20bc485290d906d90bce0b3818b07c217d440682a905e326ac42a80e9030210bc1c482cd900a4e6c621426d89460c64400830d018230749c7880508f209b215bc75509464e3c18c8801100a015402b82fb1c850abe621818485530cbc05e828b1b3e0b4415480c1055a0162154c9cb05fd0a3619f80be85170f0ca0942838f8a2d6459642818bf62ff213ac5fd10bd097e1ee867e846329c46678a6e84272b1c195866283bf0b1c0c581650306034c1ea8771174d01e603c8682837b0ab404b80c31362072418180a3814601ca061c76704b9028e49b82ad0186028a022cf7b032202dc0c1800901a61dc402240a3855a077c05189b10392025c63484871402084c17e4073855a207c5ab857d0af6121c89881df037a26c49989137281e01ca0efc0531b9a028c7c5857c8147204c3b082a91aee077c11880a283bf1d8440b881303be35dc051c0a319d5097602c8d9f0ad2050440242058c321d8449b931d0b064bcc3dc41c3967211dc76f86db0ae6072c1418e4f0386170c004912902a61d943258ee10d7e44c402c857d0a8212d42fa82050fb61dbc4098c230fdd094e605834b049e094c1df880d0bea10441b74253901a302c2fa85ff069620141b6836f0d9612dc98c912316ae4834287828d15d9093e4038184846f0cdc1b742178dc2085a108c2d513de02fa107c7e50cae195468141eb839a2d8c4dc41d58b9a2f8208ac10d03aa390408a41d5865a195438841cf800e440a0e5c28301d5071e1269366822f233c7c2884481c7198c335863b04b60be2020c11701c60104081417b857e245c44b88950f8e25a44d1893b12ba1f0c6808b5d0cca276437a8ba30efa05c60da890482d318d43bb8e7a82c709341b7414b8ede44fa08bc0e302cd03de60d888e81d7448c038810e81232a9c02f8abc80e315cc36d84770ace170c89487e51dbe27e41e3864b01424bd423e848b226215f42fa809100e218cc075811701ee41340b183c71dbe1b6c894864b226215f43b092f509161f94203814b239a4c7a0b1c703164d052e1e38edf0db644a432591310afa4bd4245857308ee159c2e180ad1c9e039c203876106f2058c157850904121a1422081b3071231aa08bc3c71dbe1b6c894864b2262))) (q (ReplayFast.packedGroup 6 0x34156811d812e0aca08dc5fb266503de367864f064103c65ef8b571f3217d467e838081b700e42b440d7801a0eb406d87ff0bf6047206acaa315162c4c15f8e5e8187237c2b440b983a61512053c1d7045e0672050c5f904e902667cc913105ee08fa047cb6d0a75020e0418136801b00340544055998a2a72028c48f206900d62198257085d009e0ca81da803703ac00bc74b04c100362b9800c80270b0c37b400d8142207c006801b050e062c039800d02ca004c04e801700360284143818b0132210c05b80e7004e00d479382350b0642c40d3403581a618d41c582c10322051c10c854d122e242444a88e5128e242c4298eaf00aa3c7c3848869006a1cc4028875710b625442408c5c806b18d4484890b122e25a44a387c70a221f2418f897309ca169a013c00d02ca004c04e8017016e034c00d80a1050e062c04c88430716039c0c8800903061dc40748181055a360406182a300a6373406387e70cb20624843856b08c230b449d8943177e23147138f051f2a1f6200bc00d0026034c00d80a1050e062c04c8843016e039c2ac804102ce207c04e8165011e005c0a382e3004e251c01a402790860f5431a838b058206446228c4711aa245c38482ed034206d4013401781a6059c42182c102920f5431a838b03221534840820b0fc6245c00b888111c622f40eb894701ae03544f682ef18ba02e44398950811f060c004818b07aa02dc069863507160b040c8809d02ca077c0a4877103ae023c472894712d23abc21689ed0a223a944b9408f91aa256420489170f02029a009c01b050e00340c5801300e70cf407440138142004c34d810e80ab0f5c7be4013801a006c143818b0132210c00988e50716059c1ea8e2301d1004e343801b01420a1c0068099108624544ac80550d36064c03981fd002501ce34d87a10c9e08cc0de903e8027039c0a3854d04323c7c0c581910012060c15d81ed01d2267c00989631baa023a02ac01b01420a1c00680b70132210c160818b0716311c17681b5036e2354073819102ce0f540d083610442207c0b280550c6607f431c8fab0cbe1e844a287190b8e14e425b84f480ab235400d80a1050e00340c5809910860e2c07382c102ce0f540d08c47016e06442ac8917004f03ec07f83d50716154c2d1859d128a009c29c8f2b127238c2006c27b00aa006c137809901420a1c0738559001a01cc5558ac905821acc3f589d51302261c40f8c45188e24544ac8ba522c603c407b41078582233c4a288ad1af61f4207bcacd174a25b456486350d6626f4565832b042603dc5bc407380aa006c1378099014201cc00e809d0fd6260462288dd0236041c31a93988237006c050809904de01540068073003a02743f58987174a2ad44ea80f19e4e00d411a84870f521aaa039c2871ef603c44c08c4717de01cc083c28707160b040738559188e245c3d38cbd05de15542a981b5119e211c43b816d01e222e4056838b1312262c42b88551d5e291c21783d710ba14dc2fc8eef0c6101ce0738559156e2ad435987eb1302261c622891512b225b45d289d9103e2ae4039871d1a3e2de2039c6b3156e2ae40cb871d04861192006c055003609bc04c80a1001a2b2435987eb13aa261c5d2807305c600d2039c055001a2b2400d826f01420a1c04c90e90d661fac4c08c45188e458c4c38ba512da2aac0738959122a262c54a85591596046c1e5881f00e5029e2aa8861129d01ce5658ac90c6a1acc4de8acd06561194109400d8132006c874805504de028414380e70ab2275400686e5003a0b8c04e87eb1302261c4c58c45188e23545d2885511ba1e9c08389170aaa154c0538072820f18d43604073956a00d607382ad126e00d41b987b90ea6081498e857d220e003a01ac93701ce0ab41b986570fce06b401a871908fa1e52006c099003643a402a826f01420a1c7bd810701e226046238bef188e1e9c07385530aaa15644c5885502960e2c65e82ef036a233c0068847115a22e447a887702da32fc5238073154105b60bf8aac829725fc5b78987174a25b462387a712b2245462280e70aa6156455b8a93156a189c359814b199e1c743b887811ba214620a5c81f1571041e7bd8917130203c63f5881f0139015605080f100a9029e1c58cbd048a06d4467883f115a21c499485931efd0156083801b01320284171864f13aa1f9c02a80a717bd01565c5864f0f42039c0d6921d227e1c6402a852506e5041e00d80990142275434d814b020e09ea0a5c81f0141041e874826f050e039c08387dd0aaa154c2c98a710d6e272400f81b5119e20fc45688ef14de298c039cb43130e25b44c089590d6e27240da81b70ab2414c38e84611f4e1dd42b586f9015a01cc1154107a1d209bc2c98a711686260448b86331b550266050810f055a24dc083916d1c8a24b43dc80530ea602620a4c43d119a189a083c2ad22da24dc40f80e701860dd40a482f2814706d423240a18032028c00d816d0316040c42183db014217ec40689ab10aa3cb407440a1803605b4081818b0146210c1ed834b0ad202b405085f5101a2694460881101d102861a5856708d615a403a82ad06da03d491f80a10f5e041c6ab86570472052a0b6d3970036028c0b6828704de15640c289a5134626ac46088d510aa2fbc2c98a6105820f6c1c58cbd24164f0c1778361031a) (q (ReplayFast.packedGroup 6 0x1acc3f58981188a305446e8013165a2a4456980071bf2068465d8283157e170c2e4803900ba0db41968337034600ec0ae800f12c605bc419808c807700344c08b2d000e2afc1cd862f04822aa41c383d30bed004e00686b30fd625fc5fd8987174a260460a8c450c6a004c5478a7d02b631d463786888027004c05c4037801a29d2009c9d500261acc3f58981182a37e2009c00d0d661fac4c08c150c6a31140ad8feb0096241c3e8897f16de2fec4c38ba50d1227d40038a53122a180c63a8bfd101a373c5658aab152a1dbc1e9815526960b640098197007200ec1c08fbb07a2036a009c00d000e2aac54a82d9122e06540098039088625ec0cd4027812a05ec01b802724b906b66fa81d90479068639c85d50cdd009e35987eb130218d46228c1502b603c446e897f17f6261c5d28915015215647f58a53246237e434487d10096212c3018df3114e23ec483880d1b9e05544ea8571004e065c76c81db270236620cbc5530b92130c2d5402781521acc3f580f11302311446e8635182a056c0038feb12fe2fec4c38ba514a648c46fc86890c0637cc40689d50ae20f4c3e888fb114e109448b82bd0026110c0ca80271b3211f4511915b08da065c3da90e8832f00e4714814186d61d1c0a041958b920fd201bc09502f61acc31a87eb1302311460a815b01e223744c4885712fe2dbc5fd8987174a245421287bb015215645488feb14a648c40ca87e109ce15c401b8f6d0bae29ec5a684b10fee0e240918129011e00e48dc8a7902b2217c42c889d11e23b640dc8fec811f175c2fd85530b5618c404784c2832b2a440bd86b301e21fac4c08c4511ba25fc60a8635012a109448b82bd09ce00dc7b685d714f612c43fb8389097200e41c08b7b07f605740c9c33704e100de54886b30c6a1fac4c08c45182a056c4bf8bfb130e2e9434486031fb62ff453d82cf001a3fac3598689074a37cc60c8a790b8600dc0c6c0db007218ba0c2c34d07f2371424385e282f703c49cc40e5930203920b4c00d162e294c42e88a7109a241c58f927d0bde189467040d581aa1cbc214412b8d661fac4bf8bfb130e2e9464b89811fd618d46228c1502b6262c42a812b02a20f9484c8a17006904ae359863514a6325c3448069073e22ec0958c1882b71cec3fa825b0cc9055e35987eb12fe2fec4c38ba51302055c1ca8af482af30549de86b30c6a294c7f58867110640aa0a5c76f178904b646788b881ef0afc0968c7281e3279407880e701ee2d0c4c08c1507b202e20a4c00d009902e6006921e80a32f7c05c80508123003404840f7a4e603c43cb8bdb13a902464c0897f122e4f3415f809081e303dc00680f0823700340ab411586b6036a07bc0f724e62754024c6c90f5a2d5c2478bdf045a01240ae4111836a044207bd25d222e02a404a80f70fd61abc08a927313aa079c0cf832105362d5c5ef810d02260e6c23687e5236e08b42fa8f99133a0a7c15890eb275a215410d411581ee1fac35780a913aa49cc15c8113801a067c1908b5717be08b446f85690ad636c41bb85050a7e0de47e387da81ef02544c08c151bba275407b846c821b067c3d68bdf0962237c7774095801a0252061c7ad01862f7a078c7bb02c1032e039818a813f07f40228896810f0e840db8fac80ff00340b040758d2a46e202dc34d03a20b2a029c2ef18c21fea022c00d058206c2021c3f9108500e60868dff022900ae1b7832d010d006e2a98555108221843ec80a10149005e31a80430cf2198a006c10f001a20b40068017077a02a40a482ad2086504c92087b8802f003441080a9003600ac0418559005602dc3f780170306002408181650322003401c802d01a6027407883d307f210042019319108625bc4d289a3134e17d40ae884f122a25644b68c1b048e1544384822908c900e62ac802b016e005c0fe87ef030601fc0048571020605940b3805301a602740bd8045069600e2022c0090306034c0ad8191008a17ec2aa85530906349c47c81d71081014e01580b7002e1fbc03f8183020601d401580e902ce1fbc0b2800d0bf634044d18959179a08841568bdf091e027c1df80cb1f322f0c1c28842802f02a4372802b0fde040c0b28191001a005c05b80530082059c15f80f701a602743bb863500720d2c3ff8d9f0bf6092c4048169134a268c4d385531a1e23545bf896d1ba206cc7528311020e08ec4214039801a0ab41df802b016e05942b38569100a118401c871b2192210c49d8bfb1d3100ae006882124ba02a42b99273023600340158113077a016c0068427037e0ef4a09904305a20d8c3f38da50ece196422f907a80b71b3c02d411b8056044c054800d084e410c156924101b1044e054827b13aa046c08986b70ab200ac00680f107a6100c200825312de26944d189a70bea05744278d0f122a25644b688dd050e164c1848a6f04622de4384871d1a8a09e4447411b93aa00ac016800c822700ac4ea8053801a03c479384030f72122c0298dcd0f6903c6006834d0bc601ac1e78dcc81b7057406b402b805602a206bc23706da044c007402b93aa09ec0a48041005649cc5a1897f17f6035c03ac34b01b601d206bc11b001a0ab41df80db0bd237340d180f107dd00ae4ea8149008209ec07b80e512fe2fec06b834b01b600aa06bc0d70bf64cd2015c0f70ad24cd4789802a8293) (ReplayFast.packedGroup 6 0xf4c0328167057e0564189885d10be033408b88ab036a22341768251045d0196076902f0a7e31a2026c0e9057218d408180910322210c0fb82c1000e2f9405789a3132e339c7ed88c111322f740d981b500ca059c1a6821703ca01342fd85530ce6080a026c5710ab21d340ae84430099019600388c9039e1a34854404da05e25bc20140478122001c4d1880d000a0f4c8178166804f1b943dd84250122064433080271086004c0238997132223045fd90270099011e2fd80910b92064401388430e721cec31a87bb084a37e43fb803b0712011c689804d134626a442b80650a1a019c0768167057e01dc44c40ed85b239bc16f8c1e80cb06443dd80910b9217ec032874f10be18c40b980ed0a9204940b3406580ca05e43a78630809b00ec2fd85c90e721cec67386730e9e013442f892f0265011e49989a519ce19cc023413382a218c2013c7390e76001c01389a30076339c7ed88831b7e217a010c0010fde02dc054802101a604cc004818303fa000408180b70122054c4cb8991109e344c5fd8b77185a06d402d8167057e056444b8449009217ec28185550ce61e141014153800202dc04880a9169a170c0614133800202a405b8021033e034a006c00d06f104b6006821c824f003499c404f801a013a03dc00d00f5017e006805e824300348234107801a285207cc00d16e503de0068c9481e3003414b40e5801a10aa06ac00d180d02ce0069234814f00340d440a5801a4b52051c00d154d02460068152811b003458b406d801a2cb2034c00d079901860068b0c807b003455e4021801a1fbc081815303221a1c31a80210012060c0088b4b007a01844cb89991322213c687895d17f632a43328bc5274a325c0b8880880c3140c5a5863527662d346fc85c3107a1d5c458805d0bea1804301836f10be12dc0c38bc5050a3f444ad405d9b9e349c4d18fb9257100f631a80070722073c4a389a300da294c6708c971fb606d44e14021801a1fbc31a87bb0ae2109408181530ab21b94010835d002617ec01e918f1bba140c49889a3132e26444ce87890f16203442780870cca198c0da806900ba0182034c00d02a637744c888ed032213942318e1d014a15540aa820280c300340a981910fa21d5c467885f1be6065201ec00d0fde0d7437286350f7615c4212815303221ce401e89971322266c4ce8d0f17f6215c5298c97009a017602e885b123a00342fd81530b920d44318817d0b2901760068153074617240ba80f9026602cc074404d8bf62fec40688ed0e721cec2e4804b0076241c42f8df302aa065c1fa403d801a054c39c873b0b920d743f787bb032237e43fb803b109622243e885fb0c6a00f449889471346294c64b8047901a1d3c9d0885e807b23cc31a8c45007a102448b8469145a233a01ec915188e311401e82eb05d23e9c3ef4013802600e41fd83310325008600686350206054c0c888430582001c1c889471346294c64b8fdb10ba01a442f88751162008402387f503ee01b44cb89911f122264469921502424f52023c39105821cec01d8df90bae26449a784eb11a604849e04021801a054c081884307220644013803b0fea07dc0368997015e06dc427802080771cec34e402787220b042eb80b3269d005e3f58bfd0cde26042cc92d08027050401c917308f60e0411d81a300b20cb41ad805c800309ec0789399001a00ec026803b004e03c4009828701522754006855901ce023437286b30fd626046228b250e12237446a8c470c6a005c0238061157a0b04782891708120004083408d801a1acc3f58981188a2c9438488dd130e25b44ac89150c6a494c1498b1f1836028c67b4061801a039c2e580470d661fac4c08c450e12262442b8987174a245462386350dca018455382bf087a03dc48b8409036a15544678841120602840468245024604a40528e970c6102362e58047024e04843188f310149005e00684250d661fac4c08c45164a1c2446e8987174a25b431a80e70ab2005c37280910582245c2aa80a70a721cc460d808c814f1acc3f589810582102431a8917188a1c2446a87d1020e23cc0da81a4802f003459286b311ba2e944b6863524a6327460d801704a902460068abd084a311438486350d66039c3728061154e0afc21e89170aaa01dc29c8731011b00846d987c880ef0afc31a87d1107a233c45881b5014d01863598061087e250461340278d6603c401d87eb1302311446e801301ce009c372828701ce1acc3f58981182a157c31a8c4502b6001c4bf8b6f130e2e942e481a107b24c543fb87d1107a162c1c488b115de018406a8aa30fc2233c0da81d71ba20c3c0ce8289045d018616c86dd0ede069c362821e80a7159c2b585c3015a014a01dc00d002600743dd86350d660a1c07380f10fd626044c3898b188a311c5d2885511ba009c58f809113b21f8401d8ad100c20e640bf829505da10d40da812d054d018600680e70d661fac31a801d012215343f08981188a2c7c4ec898b10aa261c5d28959122a311c4bf87bb00ee2af402f8aa700c21c9c3e888cf036a075c6e886e910d901de359838b197a0a540da801b119e1e0439387d08077209c0094027982a01da009c00d02c203c40138013150e2c6456489d501ca003458b839b182a001c65d8b59156a170c2e485d308da063454f4013801a009c07880a90ab2)))) (q (q (ReplayFast.packedGroup 6 0x2fec7ed8987174a26044ac830702d2010400083490fd625fc5fd806d05a20acc72482df005a0a04605876f01ee0f4c6ff81ab205d00b61b5815d02c500360069397005a004a021c5c9183100b60a7802c808300041a482d114121f9c7938ab1041e037418080ab027201a2016c001071a1fac60c89810b8630542b485671b2e11ac558846c8027049c55a89bb157e2acc3dd812a801b000416882b300ca001c239857f0af6037c1bb85230a3e01fa003c00105a20b7c032815d0af500161728001800e05240218045001a010400082db002500060008091000e059405b872f001a010402281030fde00b410c8e25000a210a016c045001a00b40204045821e00040228137000202d2022c00103860004048804501ce17240698007001a059408180b7013a18d41ec87730ce226441738461008e051c2a68896808f02a40068041080a0cbc6a385e2808b000400380a7008702a408780010385004e2029082801b02a402e80010106004c0068001020a001c7538070801b0004048800d01ce17240818843008602b476f801280870b041c8934e80030004006810f080a40bc30980a88003010400080070b1e072c6e3400d80fe001e003800d04de062c0398102801b0034003804112be016a006c287000e003413780ca801b209c087800d0fde040c0038041015203a419e818b009a17ec02186e100ca31a42bf857b0a7e0112021d02f008e010a026c103000e03a419e818b008201942bd815d05be031c2ae835b1b990036006804d01510196243848b080640ba026c00704de019c020400d850e003400380a904de0104197834114d629dc53685fb0d66013416c807507f203b429a902f03a6349c53786551d2a134471f83ab00a501361a0803714ee09bc0208291025a3bcc4d183d30bde40bc537848708d60b842bf857b008b037c1bb400d801a445a010cc151eda3f6c344400d8152001c137834114d629dc53680070ab215c402086e1001a0fe4032400d8d6618d41a089af006e01041838291025a0b044a389a32462339c7ed885d10be216447d8021132e226476c938101e5001e009800d00ee004c00686471abe001a006c007003a00340c180d30c7a01e40048287008a039c0098091037608047f88eed026d00364ea8095015201e40098007003a026c00986d5000e0a1c00e80e70a263b7c59c8e4f07363c4c3b2800d009a1afc06a80868137039c02f810913021fac0e286af1dbe44a449b81430fca0964062800d04120c9a043c2bd1b1626fc26e4079904e001a03bd123215501d6206902c80bb448c00940078152004c891800680a70fe403a40078152014c00981030236034c3f781910122196c3dd800706ba070c0a3821900ee060c0048011063618f44d18c151bf203440bb80790eae22a44a986bb00b901e66fc80d1010d001e06980911086001c4d1809b028e0c6c03c81828137210c048800713463f6c0698ce7072208942ac85710136060c00480110c7a17bc8118be5039e0f4c1f6899702ce03a442688c1113240bc7ca84431121026e36a86490e863cd40f8814508f2011c18e85f50bf60d6c085836c80f3192479b405380a6046a03bc6d50e8632040a281a280a7014c143406788ee393c76f8077155e122c20140538172004c029806713aa0f1c36a91291672393c76f864b0eca3e2c97a86bf0afa01e402c83fb06d61dec1bb408782ee1cf2033cd8b009a0e449c940538026014c03389d480ef1b542b5898f0eca3e2c4a4867c80cf0b641fc834d0daa178c459806b190205146fd876507563ddc09a838280a74e4c1608391009b3b7c59c80ad0b864d3a025c01d0291004e00980010096013404e805182be0412026c04b0292000404880b70206012c0b2801301ce0f644c880a9009a034c028809f0a9a057c0a34051800202a405b81030026012c0b2804d020a034c3d08091016e059407383d9132e344c34d805102cd0136048872f01ce0f644cb8087132223b44cc895d12da213c0c88559183630ac86481b5009a11940c1404d8122039c1ec8997109e30ac0da872f219218d44c888ed0b9206442ac804d028e01ec2a68c791f4e111c44c809b0a51013607380910b921cbc1ec8997109e26644b68991084a18d460d8c2b2192343c2888461036a021c4cd885711a6344c0c8893703c201341d1839105d219e442190df0ede03b42aa8553119e206c0b382030fa217d40a68eb8809b1b940738091032201344218091126e03b40b382bf00a5013616090df119e2184707404b8002024400980e70b92040c05b8191015215643dd801d001207f402284b121be26742aa855310aa209c0c581bb1fe213ac0db81b5119e20fc45c887102da291a009c013023500866c493b31bf21d5a002c09107220014506816707a60b6c8414013821e01fc00080a9016e008400980d30d5e0ae4024c1130091009e0cf800880271fbc08180910ab21a1c31a80130012060c008804d0a060d74013899713322644427895d17f64e945e28ce71b9e408c5ea86030cd206dc088402786ba15c404881911b124ecc6fc883d00961d5c45888fd004e26944d18d0f12b24e945e28fb9187a145c2258482804f339c6e790230c06061442f83f102cd004e07486350d5e040c04881910dca009c026835d002617ec6ee8503231e265c3c4878b0d1a23244d188c1101a) (q (ReplayFast.packedGroup 6 0x15c401c855900ea495405e898112fe19bc6228bfb11ba02b45828355158e015458340ad982a1fd40988c450cca056c27780ad10963b640c7891680eb0034007c071004201d4459815d12de003a068c0a70072003400980e324aa02f44c0897f0cde311460a8bfb0b9e17443fa80d1160a2c3c563860910fa259c1a740d18cde17442e785c3000b3e3c00240a78072003403882b9004602d406381b3014e3dec022808d24da199442980f113323392046c66f0b8603c2022c06d07f2034201cc0390f76011401c872f160a1eec236871b001a004c06b80b300f243f452d8bff07c22b1c140808c807311b401c80d7801a01c43f3865501ca037c025403988da00e44ea800d014e004c05e403981ae4f7401c87eb01ae04044318981188a237448a8c1508da1b9477c812b15d215343028264820311b400680d98046031c06c80de812f04d404b40d788da029c08d401380e20084009887f12821954081832701ca23a2053c00d00e201b401b80b501be040c080846f0996492201cc46d0e36003401c8b13161243f4046808713ae04ac566408d80e201b401b80b501be040c1b58101038e44ec06b846f1c6d00e60068071014e050401c80a5016a01641c0808d06b6444a071c071014e050401c80a500b22dec08a406f80e2193c3d0806f01f102661f08bfe800302640004025804a0002002c00501c5018e03180008207083c000410184220002005c00b0001024e049800081f30a9400040f79a16000206cc0d9000103ce33a800081e31a5c00040ed86460002072cab10001037e375800081ab4e9c00040d1827a0002011c02300010336981800081970ff400040c7825e0002062c9f90001030e35c80008183359c00040bf981a000205dc0bf000102e616b8000806700cc00040b585660002057cd29000102b600282f8815707bc000408981120002053d38d000102961d88000814735e400040a19c92000204fc5430001026e69f8000812f21bc000409198c60002047c34700010236060800081170b440004081800a0d12038c2d3000101b61d3800080bb0734000403786a60002010c3490001004e00081bf027d00360068013017a0cbc02e89d5003f00041688937018a01ac8ca8315064d004e05480010026008404080ea8027275402e815f01160034046809d00e200dc036890124da18d400f91d9000a1cbc02e80e7001a0cec1638a670a9a225c76390df1322170c2e885cf1ed6004c0c482f8803f00042b8800d011600dc397863500da156402e80e70b920f643b98671132e26644c88c15003e164c6878a0512da306c476806114be144407c82c709c2225c2aa855308d20a8447788f10ee223fc42d80a101fa065a046c82700b9022e4ea800100ba0b44006832f080a01ac5de831518c5021e01f80e5068603c2036c06d0019017602e807e80f302cc19d80f080b702ec000403d800201e415c805b0d9200cc191846d007a0ee415981c105ae12242c3846b0f9e1aa4257824903f209cc6ba8304807b00042a084730fb61dbc281836b007902163cc853d0fb500de051833b006d01e600081e30ec501de5358343158d00fe01f8ad280e729b41a18ac880bb046c02e809480e329b419d8a9e80db298419d8a9280bb01744ea40699d9a085a033c00105a2010415940658002307c162405d80ba02a4006800105720cbc3708d4d00c20acc020854108e6117c63487db0ace15ac3b785c304220e242fd8c7a80c3025c000405d80020b44370806501520acc2a0847309550036006809480b7000435e864707ed01163d1872f03310036006804500fd00a600081e9069200a2022c045001b0034026c15f13a9011608d80a9001a0114023c9d50002448c3d6819f04ce030c08680970c6611b42b58505132e1184943884f036619a413d4045851e2752006c095008a0524054800d008a072a018c6af00610036054800d008a02743f58981182a011c07385c917ea12c41c489d50002025c3f38353041d011e00280e71bba162c0458106808b025402286d3006202a2022c00d003a0034073814f08da010e2e4866e801b046c006807e8033192400c403d8a160a342b6403180620002017c081000100b62ec8000801b0004040800c804300041a981cd16ca03047e481ea8033334c0004013841a0002006c9d5015215c40068013011a00f403680610146029435987eb130225fc5fd8b6f10163f6c2c9802e80270084009801913ca1acc58c838d14da16242a54019871a00342128c110fd6305c4c0897f131642646228c1517f6215446e8d97085a10bc6b084f30eae09f400c4021801a00b40108045029e1fac4bf8bfb00862c3c6ef8a9c80871fac4c08c4511ba25fc5b78bfb130e2e9460a804307260e540238b19155201fc31a82c70f76068404281ad122e1f4441e88cf12ca0402023c1570bf61792010cac9158e2b4c4de86b300410116000800d023a01061b58c3a80431fac4c08c15277a25fc5fd8987174a0082016c005024e2aac55a89bb15262afc55987bb0c6a1acc3f581a11302261c4bf8989186e311460a8915174a2fec42b815b14a637cc433811f0bae30642588b4d071204a40918dff005a17ec0478818805b00041a9820f05721f9c50982d503e60cb48e98216801b0034046806d00c218d435987eb130e25fc5d28bfb192e01b401e87eb12fe) (ReplayFast.packedGroup 5 0x1e0c1014011800e003e010801e801b209c003c11b005e043c0018095000e062c05b87ef0026000c003818b01d2060406980b70c6a1eec00680bd03ba013c0018095000a1fbc06981830012004496b9023192604c41ce89a31356175441e895910aa22ec37a843304ee00d2006c00f0019004e2e485fb009e004a006c003000e062c421804f000602543f78009002243ca003c0950006001c05b87ef0b9217ec009800d01b202a2006c0a9012a00140018843016e001c2e487ef0bf6004c21280d3001a059c10381ff07d6287c2aa8553134a268c6898c15231e4ecc7b693bd00761cf4468883f03ae395c18b80ef01010036006810e8027000c04a87ef03060044876400d811602d43a38057006e0ae416f80650f26131c38a8f9b00d1002e0368052800f02a4003810f00c2010405a400780ce001c85540058322000e04a8013001a01c496280a9000a000c00580630026003407380150046057c23680c9231e2602005c07f000b00140fd8012800b004c02680a90026001401480030d5e275402480e1056a002a002c01301da0012009c0a9002600c40014013829e000a005c0030d5e003403883590016029402c813b131e2dec04d846b084205ac02d400b88e615042b58c690175000e04a80a9001a0094015805f002602f4006800300e21f9c07980c50ada002c2e180168057004c02580258026046a00bc3891831004e001809f0019000e04a80a9001a01c40018013002e0054236805f005602f433785c3004a15a2015c00d0006008e0368071006e02e43f3401581ce01c4327806f0f4203e40908c330186104c00a40178026039c006801d104e11b402f80bd0085004e03f811b01522754001828f008d0016006806d00e21b2401b8023016a02bc15c8033017202141fd80970c45000e05489d50072003400180050026003402f80bd0086039a009c00d00e21f9c0098655017a0394777866e800b01c43f380e700da00dc0118827014202fc081865905560462001c039002e00147bd802b010e01d45848b05161e000c583402b802e00e40068071004602d40158079011900ae06383f9008a07d406a4005802e00e40068013016601e433785c3007e00145848b05161e02645634005801a00e400b801300f219bc2e187eb130230543fa803f0262311446e85590056173c002402b982a1fd41c485c3001a15c403880db015a2dec1208633181e1c640498357005500fe038802301e202d200bc039014e03447bd8055002e00fc05e8074807f008401f40179ef62c3c583921700ee005a01fc00d00e201d401f827f00e602246b940758cde1fac2e1898100fa159a02acf7b014e))) (q (ReplayFast.packedGroup 4 0x600180830006000402880068003046c087800900da002c00380f7018203345ef86510001002e004800b0235002604a800310861fbc07480070012062c0068167017a33648a38027028d003601480068013000c04a80070fde00dc01e40078152000c04a80070022039c2e4800d0316007400480e90026059c00a88430182031476f4015812a336c5e04013819600460548003020a000c04a800d0022001c073801d030600240c58013017a059c2e487f3132e344c06987bb002a1f8431385530aaa03a44cc895d016e24dc3708e45002e17d42d0814b1035005e04a8005000624dc722818100e21f9c00480e701a6060c2e487f3133225743c0899b10ae2644718853318d219640c481af1082080c1c3825f019e03d44354015812a000c073801301a617243f9899912ba1e044cb863d1132025400180e900e2059c07385c90fe626644ae89371c8a00542fa857d10363e643b790f5070d005604a80050b921fcc4cd88571c3a38c425d84bf087214ea009c003012a00140b380d30b921fcc4cc895d0f02264447688d30c7a210c103820b071a0f544d6836101f6088c11482270035004604a80050006001c00e800901ce034c0c185c90fe626644ae8781132223b405b863d00be210c0088147043201ec2a68c7911ae12fc6ae80fd01fe) (q (ReplayFast.packedGroup 3 0xc06980090016001400380e70006060c31e800c800f001404780090122022c02e802d0145001608780070002000c04a8571013a02dc069800b03061dc431e83290012039c0078167000a025400385c90162133c10a86710a6e14e451184451ac5002e008864900150046000800301a602dc04e80110012043c0028095000e000c31a816701ce15c42e480b10ce204dc23080610ad6282407240118032001c04a80010006027405b800901ce172406986350ce211840488405011e022c5de806b021e03741708064801b000400180950652027c075820703aa04da005c003006e02aa004c00100fd001e000800302c9) (ReplayFast.packedGroup 0 0x3020a00240af80010292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475850 : (runProg 6 (evenMask 217) (s2475850,get4 s2475850 0) p2475850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h48 h58 h59 h61 h76 h84 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475850 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3199 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z985 84),Z3960,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1565,(R u48 Z2390 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3437,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z4053,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1763,(R Z2591 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3663,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1319 u122 122),Z4138,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1946 70),Z2730⟩,⟨⟨(R u48 Z758 48),Z3859,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1477 u125 125),(R (R Z2221 u108 108) u123 123),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3294 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,(R Z3979 u76 76),Z1004,Z1004⟩,Z1585,(R Z2432 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1172,Z4072,Z1172,Z1172⟩,(R u100 Z1832 100),Z2636⟩,⟨⟨(R u6 Z638 6),Z3727,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1360,Z4161,Z1360,Z1360⟩,(R u71 Z1988 71),Z2756⟩,⟨⟨(R u65 Z824 65),Z3881,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2287,Z2843⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3319,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1045,Z4001,Z1045,Z1045⟩,Z1634,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3566,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4091,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R u100 Z2049 100),Z2779⟩,⟨⟨(R u84 Z875 84),Z3917,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1523,(R (R Z2328 u105 105) u125 125),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3378,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1086 70),(R Z4018 u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2554⟩,⟨⟨(R Z521 u76 76),Z3613,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R u44 Z2128 44),Z2797⟩,⟨⟨(R u84 Z926 84),Z3936,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1541,Z2362,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z992 84),Z3966,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1570,Z2396⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3446,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4058,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1775 100),Z2595⟩,⟨⟨Z612,Z3672,Z612,Z612⟩,⟨Z1324,Z4149,Z1324,Z1324⟩,(R u70 Z1951 70),Z2738⟩,⟨⟨Z792,Z3863,Z792,Z792⟩,Z1481,(R u44 Z2227 44),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3301 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z3985,Z1022,Z1022⟩,Z1592,(R u48 Z2444 48)⟩,⟨⟨(R u65 Z411 65),Z3517,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u84 Z1190 84),Z4076,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u100 Z1841 100),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1372 u123 123),Z4165,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2000 71),Z2760⟩,⟨⟨(R u65 Z832 65),Z3885,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1509,(R Z2299 u61 61),Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3325,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1056 u69 69),Z4005,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R u121 Z2519 121)⟩,⟨⟨(R Z473 u76 76),Z3574,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1231 57),Z4096,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,(R u84 Z2680 84)⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,(R u84 Z1403 84),(R u57 Z2072 57),Z2783⟩,⟨⟨(R u84 Z882 84),Z3921,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1529,(R u48 Z2332 48),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),(R Z4023 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1715 u36 36),(R Z2566 u58 58)⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨Z1274,Z4125,Z1274,Z1274⟩,(R u6 Z1915 6),Z2704⟩,⟨⟨(R u71 Z727 71),Z3827,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2803⟩,⟨⟨(R u84 Z933 84),(R Z3943 u76 76),(R u84 Z933 84),(R u84 Z933 84)⟩,Z1546,Z2374,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3237 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z996 84),Z3971,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1575,Z2421⟩,⟨⟨(R u1 Z373 1),Z3467,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4062,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,(R Z2615 u59 59)⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3873,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R u48 (R u44 Z2236 44) 48),Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 (R Z3311 u112 112) 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1031,Z3989,Z1031,Z1031⟩,(R Z1611 u64 64),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z431,Z3524,Z431,Z431⟩,⟨(R u84 Z1196 84),Z4081,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R (R u100 Z1849 100) u108 108),Z2648⟩,⟨⟨(R u6 Z653 6),Z3759,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1376,Z2005,Z2765⟩,⟨⟨Z840,(R Z3904 u76 76),Z840,Z840⟩,Z1513,Z2304,Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3333,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1065 6),Z4009,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),(R u121 Z2528 121)⟩,⟨⟨Z481,Z3582,Z481,Z481⟩,⟨(R u121 Z1246 121),Z4100,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1890,Z2684⟩,⟨⟨(R u7 Z695 7),Z3793,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u84 Z1410 84),(R u57 Z2080 57),Z2787⟩,⟨⟨Z896,Z3927,Z896,Z896⟩,Z1533,Z2339,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3412,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),(R Z4028 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,Z2573⟩,⟨⟨(R u44 Z543 44),Z3633,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1293 u58 58),Z4129,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),Z2713⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,Z1459,Z2170,Z2807⟩,⟨⟨Z942,Z3949,Z942,Z942⟩,Z1552,(R Z2379 u112 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),Z3975,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1581,Z2427⟩,⟨⟨(R u1 Z383 1),Z3486,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1155 71),Z4067,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,(R Z2620 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3706,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1350,Z4157,Z1350,Z1350⟩,(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z809 1),Z3877,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1493,Z2278,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 (R Z3315 u112 112) 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1037,Z3995,Z1037,Z1037⟩,(R u128 Z1617 128),(R u57 Z2496 57)⟩,⟨⟨Z443,Z3547,Z443,Z443⟩,⟨(R u84 Z1207 84),Z4086,(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1854,(R (R Z2672 u20 20) u36 36)⟩,⟨⟨(R u70 Z667 70),Z3764,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1382,(R u48 Z2025 48),Z2770⟩,⟨⟨(R Z866 u20 20),Z3910,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1518,(R (R Z2323 u105 105) u125 125),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4013,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2537⟩,⟨⟨Z496,Z3596,Z496,Z496⟩,⟨(R u121 Z1255 121),Z4116,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1901 u69 69),(R u84 Z2688 84)⟩,⟨⟨(R u7 Z704 7),Z3803,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u84 Z1419 84),Z2117,Z2792⟩,⟨⟨Z916,Z3932,Z916,Z916⟩,Z1537,Z2346,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4048,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2583⟩,⟨⟨Z584,Z3644,Z584,Z584⟩,⟨Z1307,Z4134,Z1307,Z1307⟩,(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u48 Z746 48),Z3840,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1466,Z2214,Z2812⟩,⟨⟨(R u84 Z980 84),Z3954,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1561,(R u48 Z2384 48),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3200 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z986 84),Z3961,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1566,(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z4054,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1768 u36 36),(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3665,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1320 u122 122),Z4139,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),Z2732⟩,⟨⟨(R (R Z787 u76 76) u112 112),Z3860,(R (R Z787 u76 76) u112 112),(R (R Z787 u76 76) u112 112)⟩,(R Z1478 u125 125),(R (R Z2222 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 Z3295 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,(R Z3980 u76 76),Z1013,Z1013⟩,Z1586,(R Z2433 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3496,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1178,Z4073,Z1178,Z1178⟩,(R u100 Z1835 100),Z2639⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1365,Z4162,Z1365,Z1365⟩,(R u71 Z1993 71),Z2757⟩,⟨⟨(R u65 Z826 65),Z3882,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,Z2289,Z2844⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3320,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1048,Z4002,Z1048,Z1048⟩,Z1640,(R u57 Z2505 57)⟩,⟨⟨(R Z468 u76 76),Z3568,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1225 57),Z4092,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),(R u84 Z2677 84)⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R Z2061 u112 112),Z2780⟩,⟨⟨Z876,Z3918,Z876,Z876⟩,Z1525,Z2329,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),(R Z4019 u76 76),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,(R Z2562 u58 58)⟩,⟨⟨(R Z522 u76 76),Z3614,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1263,Z4121,Z1263,Z1263⟩,(R u6 Z1909 6),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R u44 Z2130 44),Z2800⟩,⟨⟨(R u84 Z928 84),Z3937,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1543,Z2363,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z993 84),Z3967,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1571,Z2398⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3458,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z4059,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1777 100),Z2598⟩,⟨⟨Z613,Z3677,Z613,Z613⟩,⟨Z1327,Z4150,Z1327,Z1327⟩,Z1952,Z2739⟩,⟨⟨(R u1 Z795 1),Z3864,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R u48 (R u44 Z2229 44) 48),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u128 Z3303 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1025 u5 5),Z3986,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1598,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R Z417 u105 105),Z3519,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1191,Z4077,Z1191,Z1191⟩,(R (R u100 Z1846 100) u108 108),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3741,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1373 u123 123),Z4166,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2002 71),Z2761⟩,⟨⟨(R u65 Z834 65),Z3886,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1510,(R Z2300 u61 61),Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z4006,Z1057,Z1057⟩,(R u1 Z1653 1),(R u121 Z2522 121)⟩,⟨⟨Z474,Z3575,Z474,Z474⟩,⟨(R u57 Z1232 57),Z4097,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,(R u100 Z2681 100)⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1405,(R u57 Z2074 57),Z2784⟩,⟨⟨(R u84 Z884 84),Z3922,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1530,(R u48 Z2333 48),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),(R Z4025 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1721 100),(R Z2567 u58 58)⟩,⟨⟨(R u44 Z531 44),Z3619,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1275,Z4126,Z1275,Z1275⟩,(R u6 Z1918 6),Z2707⟩,⟨⟨(R u71 Z729 71),Z3828,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2804⟩,⟨⟨Z935,(R Z3944 u76 76),Z935,Z935⟩,Z1547,(R Z2376 u112 112),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3245 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z3972,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1576,Z2422⟩,⟨⟨(R u1 Z376 1),Z3477,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,(R Z2616 u59 59)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨(R Z1346 u59 59),Z4154,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3874,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R u48 (R u44 Z2242 44) 48),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3312 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z3990,Z1032,Z1032⟩,(R Z1612 u64 64),Z2488⟩,⟨⟨Z433,Z3525,Z433,Z433⟩,⟨(R u84 Z1200 84),Z4083,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R (R u100 Z1850 100) u108 108),Z2649⟩,⟨⟨Z656,Z3760,Z656,Z656⟩,Z1378,Z2011,Z2766⟩,⟨⟨Z845,Z3907,Z845,Z845⟩,Z1514,Z2306,Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4010,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨Z484,Z3589,Z484,Z484⟩,⟨(R u121 Z1249 121),Z4101,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,(R u100 Z2685 100)⟩,⟨⟨(R u7 Z697 7),Z3794,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1412 84),(R u57 Z2081 57),Z2788⟩,⟨⟨Z898,Z3928,Z898,Z898⟩,Z1534,(R u48 Z2341 48),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3413,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,(R Z4029 u76 76),Z1105,Z1105⟩,(R u100 Z1730 100),Z2574⟩,⟨⟨Z548,Z3635,Z548,Z548⟩,⟨(R Z1294 u58 58),Z4130,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),(R Z2721 u61 61)⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1460,(R u44 Z2175 44),Z2808⟩,⟨⟨Z950,Z3950,Z950,Z950⟩,Z1553,(R Z2381 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3263 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1001 84),Z3976,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1582,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3488,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1156 71),Z4068,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1826 100),Z2623⟩,⟨⟨(R Z630 u69 69),Z3719,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1351,Z4158,Z1351,Z1351⟩,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u1 Z811 1),Z3878,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2281,Z2839⟩⟩,⟨⟨⟨Z141,(R u128 (R Z3316 u112 112) 128),Z141,Z141⟩,⟨Z1039,Z3996,Z1039,Z1039⟩,(R u128 Z1620 128),(R u57 Z2497 57)⟩,⟨⟨Z453,Z3550,Z453,Z453⟩,⟨Z1213,Z4087,Z1213,Z1213⟩,Z1860,(R (R Z2673 u20 20) u36 36)⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R Z2034 u36 36),Z2771⟩,⟨⟨(R Z868 u20 20),Z3911,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1519,(R (R Z2325 u105 105) u125 125),Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4014,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2541⟩,⟨⟨Z513,Z3602,Z513,Z513⟩,⟨(R u121 Z1257 121),Z4117,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1902 u69 69),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u7 Z706 7),Z3805,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u76 76),(R u44 Z2121 44),Z2793⟩,⟨⟨(R Z919 u20 20),Z3933,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1538,Z2348,Z2908⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4049,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,Z2586⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨(R u48 Z749 48),Z3841,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1468,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2813⟩,⟨⟨(R u84 Z981 84),Z3957,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1562,(R u48 Z2385 48),(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3209 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z989 84),Z3962,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1567,Z2394⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3443,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4056,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1773 100),(R Z2593 u122 122)⟩,⟨⟨Z609,Z3668,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4147,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),Z2733⟩,⟨⟨(R (R Z790 u76 76) u112 112),Z3861,(R (R Z790 u76 76) u112 112),(R (R Z790 u76 76) u112 112)⟩,(R Z1479 u125 125),(R u48 (R u44 Z2224 44) 48),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3297 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1017,Z3983,Z1017,Z1017⟩,Z1587,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u65 Z405 65),Z3498,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1184 u20 20),Z4074,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u100 Z1837 100),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1370 u123 123),Z4163,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1997 71),Z2758⟩,⟨⟨(R u65 Z828 65),Z3883,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,Z2294,Z2845⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3321,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),(R u57 Z2506 57)⟩,⟨⟨(R Z469 u76 76),Z3570,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1226 57),Z4093,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2678⟩,⟨⟨(R u70 Z679 70),Z3784,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1401 u20 20),(R u57 Z2067 57),Z2781⟩,⟨⟨Z878,Z3919,Z878,Z878⟩,Z1526,(R u48 Z2330 48),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3382,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),(R Z4021 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,(R Z2563 u58 58)⟩,⟨⟨(R Z524 u76 76),Z3615,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u6 Z1912 6),Z2700⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),Z2161,Z2801⟩,⟨⟨(R u84 Z929 84),Z3938,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1544,Z2365,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z994 84),Z3968,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1572,Z2419⟩,⟨⟨Z368,Z3460,Z368,Z368⟩,⟨(R u71 Z1142 71),Z4060,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1778 100),Z2601⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨Z1333,Z4151,Z1333,Z1333⟩,Z1958,Z2742⟩,⟨⟨(R u1 Z798 1),Z3866,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R u48 (R u44 Z2230 44) 48),Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3305 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),Z3987,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨Z421,Z3521,Z421,Z421⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,(R (R u100 Z1847 100) u108 108),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3756,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1374 u123 123),Z4167,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2003 71),Z2762⟩,⟨⟨(R u65 Z835 65),Z3902,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1511,(R Z2301 u61 61),Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),Z4007,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),(R u121 Z2523 121)⟩,⟨⟨Z477,Z3577,Z477,Z477⟩,⟨(R u57 Z1234 57),Z4098,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,(R u84 Z2682 84)⟩,⟨⟨(R u7 Z691 7),Z3791,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1406 84),(R u57 Z2076 57),Z2785⟩,⟨⟨(R u84 Z886 84),Z3925,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1531,Z2335,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),(R Z4026 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1722 100),Z2570⟩,⟨⟨(R u44 Z534 44),Z3620,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R Z1291 u58 58),Z4127,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1921 6),Z2710⟩,⟨⟨(R u71 Z730 71),Z3829,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R (R Z2168 u105 105) u122 122),Z2805⟩,⟨⟨Z937,Z3947,Z937,Z937⟩,Z1549,(R Z2377 u112 112),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z3246 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z3973,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1578,Z2424⟩,⟨⟨(R u1 Z377 1),Z3479,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),Z4064,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2617⟩,⟨⟨Z625,Z3697,Z625,Z625⟩,⟨(R Z1347 u59 59),Z4155,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3875,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R u44 (R Z2247 u36 36) 44),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 (R Z3313 u112 112) 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z3993,Z1034,Z1034⟩,(R Z1613 u64 64),(R u57 Z2490 57)⟩,⟨⟨Z437,Z3545,Z437,Z437⟩,⟨(R u84 Z1202 84),Z4084,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R (R u100 Z1851 100) u108 108),Z2652⟩,⟨⟨(R u70 Z661 70),Z3762,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u48 Z2013 48),Z2767⟩,⟨⟨Z854,Z3908,Z854,Z854⟩,Z1516,Z2311,Z2856⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4011,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨(R u121 Z1251 121),Z4113,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,(R u84 Z2686 84)⟩,⟨⟨(R u7 Z700 7),Z3795,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u57 Z2083 57),Z2790⟩,⟨⟨Z911,Z3930,Z911,Z911⟩,Z1535,(R u48 Z2343 48),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,(R Z4030 u76 76),Z1110,Z1110⟩,(R u100 Z1731 100),Z2577⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨(R Z1295 u58 58),Z4131,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1926,(R Z2722 u61 61)⟩,⟨⟨(R u48 Z743 48),Z3837,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1462,Z2181,Z2810⟩,⟨⟨(R u84 Z978 84),Z3951,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1555,Z2382,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 Z3291 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z1002 84),Z3977,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1583,(R Z2430 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3489,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1158,Z4070,Z1158,Z1158⟩,(R u100 Z1828 100),Z2626⟩,⟨⟨(R Z631 u69 69),Z3725,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1353,Z4159,Z1353,Z1353⟩,(R u7 Z1977 7),Z2754⟩,⟨⟨Z814,Z3879,Z814,Z814⟩,Z1496,Z2283,Z2840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3317,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,Z3997,Z1041,Z1041⟩,(R u128 Z1622 128),(R u57 Z2499 57)⟩,⟨⟨Z454,Z3563,Z454,Z454⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,Z1866,Z2674⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,Z2040,Z2776⟩,⟨⟨(R u84 Z872 84),Z3913,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1520,(R Z2326 u125 125),Z2869⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),(R Z4016 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1685 65),Z2548⟩,⟨⟨Z516,Z3610,Z516,Z516⟩,⟨(R u121 Z1258 121),Z4118,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1903 u69 69),(R u100 Z2690 100)⟩,⟨⟨Z709,Z3806,Z709,Z709⟩,Z1428,Z2124,Z2794⟩,⟨⟨(R Z921 u20 20),Z3934,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1539,Z2360,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4050,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,(R Z2588 u122 122)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨(R Z1317 u122 122),Z4136,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1941 70),Z2727⟩,⟨⟨(R u48 Z752 48),Z3854,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1471,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2815⟩,⟨⟨(R u84 Z982 84),Z3958,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1563,(R u48 Z2386 48),(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3211,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z991 84),Z3965,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1569,Z2395⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3445,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4057,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1774 100),Z2594⟩,⟨⟨Z610,Z3670,Z610,Z610⟩,⟨Z1322,Z4148,Z1322,Z1322⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨(R (R Z791 u76 76) u112 112),Z3862,(R (R Z791 u76 76) u112 112),(R (R Z791 u76 76) u112 112)⟩,(R Z1480 u125 125),(R u44 Z2226 44),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 Z3299 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z3984,Z1019,Z1019⟩,Z1589,(R u48 Z2437 48)⟩,⟨⟨(R u65 Z408 65),Z3501,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1186 u20 20),Z4075,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u100 Z1838 100),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1371 u123 123),Z4164,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1999 71),Z2759⟩,⟨⟨(R u65 Z830 65),Z3884,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,(R Z2297 u61 61),Z2846⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3323,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1053 u69 69),Z4004,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R u121 Z2516 121)⟩,⟨⟨(R Z471 u76 76),Z3572,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1229 57),Z4095,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,(R u100 Z2679 100)⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,Z1402,(R u57 Z2070 57),Z2782⟩,⟨⟨Z880,Z3920,Z880,Z880⟩,Z1528,(R u48 Z2331 48),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1093 70),(R Z4022 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R Z2565 u58 58)⟩,⟨⟨(R Z525 u76 76),Z3616,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1271,Z4123,Z1271,Z1271⟩,(R u6 Z1914 6),Z2703⟩,⟨⟨(R u71 Z726 71),Z3826,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2802⟩,⟨⟨(R u84 Z931 84),Z3942,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1545,Z2372,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3236 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z995 84),Z3970,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1573,Z2420⟩,⟨⟨(R u1 Z370 1),Z3462,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4061,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1780 100),Z2607⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨(R Z1344 u59 59),Z4152,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1962 7),Z2745⟩,⟨⟨(R u1 Z800 1),Z3868,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1487,(R u48 (R u44 Z2235 44) 48),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3308 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1028 u5 5),Z3988,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1610 u64 64),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨Z424,Z3522,Z424,Z424⟩,⟨(R u84 Z1194 84),Z4080,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R u100 Z1848 100),Z2647⟩,⟨⟨(R u6 Z651 6),Z3758,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u71 Z2004 71),Z2764⟩,⟨⟨(R u65 Z837 65),(R Z3903 u76 76),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,(R Z2302 u61 61),Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3331,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),Z4008,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1658 1),(R u121 Z2525 121)⟩,⟨⟨Z480,Z3579,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4099,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u7 Z694 7),Z3792,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1408,(R u57 Z2078 57),Z2786⟩,⟨⟨Z889,Z3926,Z889,Z889⟩,Z1532,Z2337,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),(R Z4027 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2571⟩,⟨⟨(R u44 Z537 44),Z3632,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R Z1292 u58 58),Z4128,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),Z2712⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R (R Z2169 u108 108) u122 122),Z2806⟩,⟨⟨Z939,Z3948,Z939,Z939⟩,Z1550,(R Z2378 u112 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z3247 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z3974,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1579,Z2425⟩,⟨⟨(R u1 Z379 1),Z3481,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4066,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,(R Z2618 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3703,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1348 u59 59),Z4156,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1971 7),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3876,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,Z2276,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 (R Z3314 u112 112) 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1035,Z3994,Z1035,Z1035⟩,Z1614,(R u57 Z2493 57)⟩,⟨⟨Z440,Z3546,Z440,Z440⟩,⟨Z1204,Z4085,Z1204,Z1204⟩,Z1852,Z2658⟩,⟨⟨(R u70 Z664 70),Z3763,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,(R u48 Z2019 48),Z2768⟩,⟨⟨Z863,Z3909,Z863,Z863⟩,Z1517,Z2317,Z2857⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4012,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),(R u121 Z2532 121)⟩,⟨⟨Z493,Z3593,Z493,Z493⟩,⟨(R u121 Z1252 121),Z4114,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1416 84),Z2086,Z2791⟩,⟨⟨Z913,Z3931,Z913,Z913⟩,Z1536,(R u48 Z2345 48),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),(R Z4031 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1733 100),Z2579⟩,⟨⟨Z583,Z3642,Z583,Z583⟩,⟨Z1303,Z4133,Z1303,Z1303⟩,(R u70 Z1935 70),(R Z2724 u61 61)⟩,⟨⟨Z745,Z3839,Z745,Z745⟩,Z1465,(R Z2196 u59 59),Z2811⟩,⟨⟨(R u84 Z979 84),Z3953,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1560,(R u48 Z2383 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3292 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z1003 84),Z3978,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1584,(R Z2431 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1163,Z4071,Z1163,Z1163⟩,(R u100 Z1829 100),Z2633⟩,⟨⟨Z633,Z3726,Z633,Z633⟩,⟨Z1354,Z4160,Z1354,Z1354⟩,(R u7 Z1978 7),Z2755⟩,⟨⟨(R u65 Z821 65),Z3880,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2285,Z2841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,Z3998,Z1043,Z1043⟩,(R u128 Z1626 128),(R u57 Z2502 57)⟩,⟨⟨Z457,Z3564,Z457,Z457⟩,⟨(R u57 Z1220 57),Z4089,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1869,Z2675⟩,⟨⟨(R u70 Z673 70),Z3778,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,(R u100 Z2043 100),Z2777⟩,⟨⟨(R u84 Z873 84),Z3914,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1522,(R (R Z2327 u105 105) u125 125),Z2878⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),(R Z4017 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1687 u105 105),Z2551⟩,⟨⟨Z519,Z3611,Z519,Z519⟩,⟨(R u121 Z1260 121),Z4119,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1904 u69 69),(R u84 Z2691 84)⟩,⟨⟨(R u71 Z714 71),Z3809,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1436,Z2126,Z2796⟩,⟨⟨(R u84 Z925 84),Z3935,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1540,Z2361,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4052,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R Z2589 u122 122)⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,⟨(R Z1318 u122 122),Z4137,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),Z2729⟩,⟨⟨(R u48 Z755 48),Z3858,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1476 u125 125),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2817⟩,⟨⟨(R u84 Z983 84),Z3959,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1564,(R u48 Z2388 48),(R u128 Z3198 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475850 ok2475850)
