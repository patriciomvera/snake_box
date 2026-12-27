import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2459140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7449960551) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 3375461) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 9076798002144061571222)) (node (node (lf 139273) (lf 1153058410315055288) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 14630469637) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 3260685) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187619) (lf 92369177608216) (lf 3557187619) (lf 3557187619)) (lf 12175328519692063703115) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3391803) (lf 10805813397) (lf 10805813397)) (node (lf 864792845361676440) (lf 17047224446) (lf 864792845361676440) (lf 864792845361676440)) (lf 1008921229322190992) (lf 9076870068535266394310))) (node (node (node (lf 873787397950718084) (lf 140203773485263) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810742502000967812) (lf 3359091) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557171377) (lf 123709622493337)) (node (node (lf 82814444134824463330082835) (lf 2089087) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 10200743943) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 1008927827197329612)) (node (node (lf 119307280507029) (lf 3227927) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 102265856147496) (lf 33538661720085) (lf 33538661720085)) (lf 5436448837) (lf 141302345474209)) (node (node (lf 6375596055) (lf 3211591) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648923) (lf 128657088397396) (lf 103916399648923) (lf 103916399648923)) (lf 14295916691) (lf 57731273269289))) (node (node (node (lf 1237127) (lf 811059) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 3375485) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033730115) (lf 52232909905947)) (node (node (lf 46732801122323) (lf 1153061708850118846) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 14630469639) (lf 7449485359) (lf 7449485359)) (lf 8486466157489704943750) (lf 69825364451415)) (node (node (lf 50031738707987) (lf 3457315) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228325399) (lf 116560312827956) (lf 4228325399) (lf 4228325399)) (lf 6376005711) (lf 7181459491)) (node (node (lf 10625473221738958618640) (lf 3375445) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570860077) (lf 136354072559706) (lf 68723570860077) (lf 68723570860077)) (lf 119311307530389) (lf 136355080093864))) (node (node (node (lf 1679517) (lf 1144050661371723990) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 10200743941) (lf 128104447402121) (lf 128104447402121)) (lf 8338874188302428700867) (lf 999920078253867210)) (node (node (lf 6641530511650192507012) (lf 3227907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 12482723857) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 140202833862815)) (node (node (lf 981886983952621714) (lf 3211569) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 12483067962) (lf 8120639529) (lf 8120639529)) (lf 16040714439) (lf 61029808365639)) (node (node (lf 6644080675) (lf 3195229) (lf 6644080675) (lf 6644080675)) (node (lf 851282596235411612) (lf 15436054630) (lf 851282596235411612) (lf 851282596235411612)) (lf 1540282755446358086) (lf 1024107)))) (node (node (node (node (lf 286739) (lf 7449927727) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 3539301) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287689374) (lf 123709622509781)) (node (node (lf 1187977) (lf 8389615723) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 1089636) (lf 102815948431523) (lf 102815948431523)) (lf 954875284410613892) (lf 68725718556749)) (node (node (lf 963857191877664902) (lf 3211535) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 417811) (lf 109961363914776) (lf 417811) (lf 417811)) (lf 129206375243971) (lf 12986944728738600452128)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 6107603027) (lf 9076870068535266164902))) (node (node (node (lf 303109) (lf 1144045712696983758) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 3506547) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728433) (lf 136904298930377)) (node (node (lf 14161191059) (lf 1720444884832075838) (lf 14161191059) (lf 14161191059)) (node (lf 368677) (lf 12080021511) (lf 368677) (lf 368677)) (lf 127007083520195) (lf 1008927826794610844)) (node (node (lf 119307817394325) (lf 3473689) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 117659019165736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 630853) (lf 9445746397716005126304)) (node (node (lf 12819112095) (lf 3408201) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 119861129461846) (lf 105015911211163) (lf 105015911211163)) (lf 14698569923) (lf 66527500738633))) (node (node (node (lf 40134926082057) (lf 2023635) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 3506557) (lf 1384489) (lf 1384489)) (lf 5570617411) (lf 104576584825608357357895706)) (node (node (lf 46732801187861) (lf 141304358969569) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 15435874311) (lf 4228243495) (lf 4228243495)) (lf 12101532526851584983048) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3309863) (lf 120407194837147) (lf 120407194837147)) (node (lf 3422871575) (lf 12080414772) (lf 3422871575) (lf 3422871575)) (lf 7449731147) (lf 15504007331)) (node (node (lf 123705863954585) (lf 3490133) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658617006051033448476) (lf 126458870415456) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510330671253) (lf 7181459499))) (node (node (node (lf 647175) (lf 25233924152) (lf 647175) (lf 647175)) (node (lf 128104447385737) (lf 12080021509) (lf 128104447385737) (lf 128104447385737)) (lf 46734412128323) (lf 999919527894007962)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 14362001425) (lf 3288703017) (lf 3288703017)) (lf 128107132035209) (lf 140202699612367)) (node (node (lf 4093878299) (lf 3391797) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119897) (lf 12483264570) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 13208364209916567371814)) (node (node (lf 6644129827) (lf 3277151) (lf 6644129827) (lf 6644129827)) (node (lf 4228341791) (lf 139653681234026) (lf 4228341791) (lf 4228341791)) (lf 12617996332616565440534) (lf 7181475917)))) (node (node (node (node (lf 1335429) (lf 61030076833839) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 3457383) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691421873) (lf 123709622509769)) (node (node (lf 1204243) (lf 8523833435) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 16643981317) (lf 129204361715875) (lf 129204361715875)) (lf 56629748359235) (lf 105181121517887267174711324)) (node (node (lf 18143619768329) (lf 3326223) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 123155503644696) (lf 12148170915) (lf 12148170915)) (lf 129207314800843) (lf 141302345490653)) (node (node (lf 2214846491) (lf 3547567) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665770) (lf 136352864600136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151171) (lf 66527500755045))) (node (node (node (lf 1351813) (lf 1144045712428351662) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 3408249) (lf 56628003266595) (lf 56628003266595)) (lf 7121298999747529801888) (lf 8265118743802991411352)) (node (node (lf 12013756563) (lf 141304358953199) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 1572871) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 69825498701915)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 99517816152213) (lf 126455112319016) (lf 99517816152213) (lf 99517816152213)) (lf 14832738507) (lf 6913040483)) (node (node (lf 14966579355) (lf 3162443) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 128657222615126) (lf 855787295844221082) (lf 855787295844221082)) (lf 51132995624981) (lf 8121032745))) (node (node (node (lf 110512261243017) (lf 1728691) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 3408255) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 122610379350219)) (node (node (lf 117108257235091) (lf 141304291852512) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 16644104312) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396146674166186006) (lf 12080611380) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 14027448523) (lf 57731139264549)) (node (node (lf 123708011454617) (lf 3424599) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187741) (lf 139653010145376) (lf 106115557187741) (lf 106115557187741)) (lf 972894631594852500) (lf 131407411765419))) (node (node (node (lf 9961593105864873607174) (lf 136905775456473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 1572869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 68725987057755)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 15033573472) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 9371954918371161194702)) (node (node (lf 6241394717) (lf 3522869) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184565) (lf 14362869846) (lf 136902151184565) (lf 136902151184565)) (lf 5436448841) (lf 128108608643271)) (node (node (lf 12013838499) (lf 3408225) (lf 12013838499) (lf 12013838499)) (lf 8523341871) (lf 135804250415255) (lf 1024101)))) (node (node (node (node (lf 1597575) (lf 69826438291503) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 3375473) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744825) (lf 119311441666201)) (node (node (lf 1812127763) (lf 8255135803) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 17046683653) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151012419) (lf 121510733455565)) (node (node (lf 10330428900450345598984) (lf 3195157) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 837768498751226002) (lf 136349643374616) (lf 837768498751226002) (lf 837768498751226002)) (lf 1679437) (lf 141302345474265)) (node (node (lf 2080595991) (lf 3195205) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124557991190806554) (lf 119860995244116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 102157552558725185994768402) (lf 7047274569))) (node (node (node (lf 188423) (lf 1007715) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 3506553) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933327044768) (lf 1794139)) (node (node (lf 29138736029715) (lf 141304358756543) (lf 29138736029715) (lf 29138736029715)) (node (lf 846773498580123812) (lf 14227767303) (lf 846773498580123812) (lf 846773498580123812)) (lf 7896134315035445444742) (lf 53332690001951)) (node (node (lf 32437539397651) (lf 3211553) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163571348) (lf 139649252048936) (lf 846777897163571348) (lf 846777897163571348)) (lf 990906280989769924) (lf 7181492323)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (lf 1531274456545771540) (lf 136904835915945))) (node (node (node (lf 368669) (lf 16712130775) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 3539327) (lf 128104447402149) (lf 128104447402149)) (lf 14161600707) (lf 121510733373595)) (node (node (lf 99516339658901) (lf 3162371) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 10200743953) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 3244331) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 116560715481146) (lf 3825639465) (lf 3825639465)) (lf 13893198023) (lf 7047258181)) (node (node (lf 8265006124671490523280) (lf 3359067) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557138589) (lf 1015908) (lf 106115557138589) (lf 106115557138589)) (lf 52232641470535) (lf 130857655943338))) (node (node (node (lf 1433759) (lf 141303956054201) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 14227767301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681115943859833552900) (lf 51133398294557)) (node (node (lf 5838725143) (lf 3227913) (lf 5838725143) (lf 5838725143)) (node (lf 864788446778294416) (lf 15704342545) (lf 864788446778294416) (lf 864788446778294416)) (lf 1663051) (lf 9371954918370892693662)) (node (node (lf 10805813403) (lf 3473719) (lf 10805813403) (lf 10805813403)) (node (lf 106115288604825) (lf 15436611686) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 135805324288167)) (node (node (lf 12013887651) (lf 3514795) (lf 12013887651) (lf 12013887651)) (lf 106115691405471) (lf 122609976533143) (lf 1024045))))) (node (node (node (node (node (lf 155655) (lf 8523735147) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 3391845) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866527) (lf 9076770979996205891734)) (node (node (lf 270353) (lf 1121531562716496056) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 15033171973) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7822338331541218279556) (lf 53332555767837)) (node (node (lf 118208171532435) (lf 3293453) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187603) (lf 98966247473176) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 53332555735073)) (node (node (lf 12684894365) (lf 3440955) (lf 12684894365) (lf 12684894365)) (node (lf 1116998273120764072) (lf 116561655005256) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1008921229187940496) (lf 9076870068535266394278))) (node (node (node (lf 1089541) (lf 140203773485231) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 3391859) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557171361) (lf 136903762026697)) (node (node (lf 10134659219) (lf 69827243532351) (lf 10134659219) (lf 10134659219)) (node (lf 368683) (lf 10201653272) (lf 368683) (lf 368683)) (lf 98531217821735768159698950) (lf 1008927827197329564)) (node (node (lf 88520954929289) (lf 3375385) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608782372) (lf 12886278184) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 9445746397716005191888)) (node (node (lf 6375858207) (lf 3227975) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (lf 14698602707) (lf 8121032805))) (node (node (node (lf 1368199) (lf 679987) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 3391869) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5570601027) (lf 104576584825608357357961290)) (node (node (lf 29139004497941) (lf 1153061708849987774) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 15033491552) (lf 3154468903) (lf 3154468903)) (lf 1646665) (lf 52232909938719)) (node (node (lf 10404224882845128286226) (lf 3178789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825524759) (lf 117659824472116) (lf 3825524759) (lf 3825524759)) (lf 7449747535) (lf 106993846205060452603936802)) (node (node (lf 10625756950164884652048) (lf 3391829) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 68723570860061) (lf 14630748250) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237829) (lf 128108541313192))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 97318121808009) (lf 10201636888) (lf 97318121808009) (lf 97318121808009)) (lf 1613893) (lf 999920078253867162)) (node (node (lf 7822122132367603810436) (lf 3260675) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 1572881) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502109321) (lf 122610245099727)) (node (node (lf 1286173) (lf 3244337) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 126456320278586) (lf 8120639513) (lf 8120639513)) (lf 16040845519) (lf 56631493189671)) (node (node (lf 2886000675) (lf 3277149) (lf 2886000675) (lf 2886000675)) (node (lf 864795044384964764) (lf 139653412798566) (lf 864795044384964764) (lf 864795044384964764)) (lf 1540282755446358038) (lf 876621)))) (node (node (node (node (lf 548883) (lf 8523735119) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 3359079) (lf 55528894308389) (lf 55528894308389)) (lf 1144019871287591070) (lf 119311441764553)) (node (node (lf 1319057) (lf 8389615707) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 15435874309) (lf 129204227498147) (lf 129204227498147)) (lf 954875284611965060) (lf 68725718556701)) (node (node (lf 963857191810515078) (lf 3244303) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840803) (lf 116558433779736) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 1585320401457250336)) (node (node (lf 14832607389) (lf 3211583) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399003) (lf 13422592072) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 9076870067985174806694))) (node (node (node (lf 565253) (lf 1144045712696983726) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 3539315) (lf 3154452519) (lf 3154452519)) (lf 141300197728417) (lf 123709622395033)) (node (node (lf 10403111059) (lf 1720444884831944766) (lf 10403111059) (lf 10403111059)) (node (lf 499757) (lf 12080701492) (lf 499757) (lf 499757)) (lf 118211393167559) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3490073) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 119858042454056) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 761933) (lf 9445746397715736690848)) (node (node (lf 14966595743) (lf 3424585) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 123159664394326) (lf 102816351084699) (lf 102816351084699)) (lf 14698569875) (lf 66527500738601))) (node (node (node (lf 79790579942186610048679940) (lf 2023603) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 3539325) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644359235) (lf 104576584816600607743361050)) (node (node (lf 83417800140907063963435012) (lf 141304358969537) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 15436144742) (lf 7449468967) (lf 7449468967)) (lf 12101532530700077023240) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3375401) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228177943) (lf 126455917625396) (lf 4228177943) (lf 4228177943)) (lf 6375989319) (lf 15772442819)) (node (node (lf 123708011454623) (lf 3539285) (lf 123708011454623) (lf 123708011454623)) (node (lf 11658900734477227884572) (lf 128657893703776) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 990910679573217476) (lf 61030076801067))) (node (node (node (lf 385055) (lf 206716307046456) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 12080685108) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 1810525)) (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (node (lf 11215841098488869093392) (lf 14630469649) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107668906121) (lf 140202699612319)) (node (node (lf 6241361947) (lf 3424565) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 139650460008506) (lf 66524279021593) (lf 66524279021593)) (lf 5436465225) (lf 13208337187768711561254)) (node (node (lf 87650737709102135901454371) (lf 3318163) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341883) (lf 16644014200) (lf 8523341883) (lf 8523341883)) (lf 122610110882003) (lf 7181475885)))) (node (node (node (node (lf 1597573) (lf 69826438324303) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 3506535) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691421857) (lf 136904298930391)) (node (node (lf 1543675923) (lf 8523833403) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 16644087928) (lf 129205167055019) (lf 129205167055019)) (lf 47834058006599) (lf 123709890978005)) (node (node (lf 18143619751945) (lf 3358995) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 10201366552) (lf 12148170899) (lf 12148170899)) (lf 129207314768067) (lf 141302345490649)) (node (node (lf 2214846487) (lf 3457347) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665754) (lf 13422788680) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839151123) (lf 57731273498697))) (node (node (node (lf 1613957) (lf 909417) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 3424633) (lf 6912532515) (lf 6912532515)) (lf 9445602264933595545776) (lf 9150593986187843240088)) (node (node (lf 14161240211) (lf 141304358953183) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 1572999) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 53332690034719)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 128654135607336) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 7181475939)) (node (node (lf 12819095703) (lf 3195211) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 136353804124246) (lf 855787295844155546) (lf 855787295844155546)) (lf 46734814781461) (lf 7047028777))) (node (node (node (lf 6198790635083801870468) (lf 135255098540210) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 3441023) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 122610379350171)) (node (node (lf 99516339626131) (lf 141304291852480) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 1015815) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3522857) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103722518) (lf 139650057355316) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14027448519) (lf 6778806341)) (node (node (lf 7084274890716363292816) (lf 3473751) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399665325) (lf 15435874404) (lf 103916399665325) (lf 103916399665325)) (lf 990909030104334484) (lf 129207851638955))) (node (node (node (lf 1302663) (lf 136905775456441) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 1572997) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 53332555816989)) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 819217) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 8265145767599913156766)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (node (lf 101716973658265) (lf 14631305306) (lf 101716973658265) (lf 101716973658265)) (lf 6510223437) (lf 135805726957799)) (node (node (lf 15235063971) (lf 3440993) (lf 15235063971) (lf 15235063971)) (lf 8523341855) (lf 122609976631495) (lf 827469)))) (node (node (node (node (lf 1335443) (lf 140203773485287) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3408241) (lf 99517413531813) (lf 99517413531813)) (lf 106115691323553) (lf 136903762043033)) (node (node (lf 5570224147) (lf 8389615709) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 17046741118) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 121510733455517)) (node (node (lf 10330428900450345582600) (lf 3227925) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 10201563160) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 123709890961569)) (node (node (lf 4228112411) (lf 3227973) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559979) (lf 123159530176596) (lf 105016045559979) (lf 105016045559979)) (lf 14430150867) (lf 7047274537))) (node (node (node (lf 319495) (lf 1007699) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3539321) (lf 127004935774371) (lf 127004935774371)) (lf 9445602263833815416992) (lf 52233044189267)) (node (node (lf 46730922074131) (lf 140204310388927) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 14228185172) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 69825498701903)) (node (node (lf 50031738724379) (lf 3244321) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 102266661453876) (lf 828761849185206420) (lf 828761849185206420)) (lf 1695823) (lf 6913024067)) (node (node (lf 1318945) (lf 3211601) (lf 1318945) (lf 1318945)) (node (lf 33539064504365) (lf 14630551642) (lf 33539064504365) (lf 33539064504365)) (lf 1531270608053633044) (lf 128108608430249))) (node (node (node (lf 630813) (lf 17114783975) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 1105925) (lf 128104984289447) (lf 128104984289447)) (lf 15235342531) (lf 122610245066955)) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 10201735192) (lf 16040452267) (lf 16040452267)) (lf 128106595147913) (lf 140202833862871)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 117660227125306) (lf 3825639449) (lf 3825639449)) (lf 14966972619) (lf 6778560549)) (node (node (lf 1335331) (lf 3391835) (lf 1335331) (lf 1335331)) (node (lf 864795044787683500) (lf 17046683748) (lf 864795044787683500) (lf 864795044787683500)) (lf 52232641470487) (lf 129207784521898))) (node (node (node (lf 1695903) (lf 136904835801273) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 68725718605901)) (node (node (lf 84023517438318590189256710) (lf 3178765) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 16643981329) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 9371950412022486253726)) (node (node (lf 10537361557) (lf 3506487) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184553) (lf 15705047146) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573321) (lf 135805726941383)) (node (node (lf 8338730055520019054755) (lf 3195235) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200686117051) (lf 135804116066455) (lf 8389435469))))) (node (node (node (node (node (lf 286727) (lf 8523735143) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 3424613) (lf 55528894275619) (lf 55528894275619)) (lf 864796144299262110) (lf 9076798002144061472918)) (node (node (lf 401425) (lf 1153058409375531192) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 15033475168) (lf 102816082665643) (lf 102816082665643)) (lf 918844288368394372) (lf 68725987057741)) (node (node (lf 711652314142883974) (lf 3326221) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 483379) (lf 102264782405656) (lf 483379) (lf 483379)) (lf 129206509478091) (lf 1585320401457348688)) (node (node (lf 14832378013) (lf 3522875) (lf 14832378013) (lf 14832378013)) (node (lf 1116998273120764056) (lf 117661166649416) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1728595) (lf 8781695141208057757862))) (node (node (node (lf 73733) (lf 140203773452495) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3424627) (lf 1368103) (lf 1368103)) (lf 141300197728441) (lf 119311307448473)) (node (node (lf 10403094675) (lf 69826438225983) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 1008927827197264028)) (node (node (lf 119307817394327) (lf 3408153) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 109962437656616) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 663629) (lf 8302034753247350751392)) (node (node (lf 10805829787) (lf 3342663) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 14228095060) (lf 105015911276715) (lf 105015911276715)) (lf 14430134467) (lf 7047258185))) (node (node (node (lf 1630343) (lf 1666398938913718322) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 3416479) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644342851) (lf 104575551798932480008470554)) (node (node (lf 46731190542357) (lf 1153061708313116862) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 819207) (lf 4228243499) (lf 4228243499)) (lf 44535120453701) (lf 69825364451407)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228276263) (lf 119858847760436) (lf 4228276263) (lf 4228276263)) (lf 5302214727) (lf 15772475619)) (node (node (lf 106113677910173) (lf 3424597) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810925) (lf 139652607492186) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237781) (lf 136355079848104))) (node (node (node (lf 918828892453732484) (lf 25233924200) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 11274616837) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 999920078253801626)) (node (node (lf 7822230220957683957892) (lf 3326211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 13422362641) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 140202699612375)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (node (lf 31339638497305) (lf 128655343566906) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 61029808136231)) (node (node (lf 3422871587) (lf 3342685) (lf 3422871587) (lf 3422871587)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (lf 1540278906820018198) (lf 876589)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523735087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 3408231) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196232862) (lf 136903762043093)) (node (node (lf 1450129) (lf 8389615675) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 15436128358) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 105180088500219139439820828)) (node (node (lf 1253401) (lf 3260687) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 117657945423896) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 1585320401323032608)) (node (node (lf 8117414157133615939732) (lf 3277119) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 67624193466427) (lf 126457259802696) (lf 67624193466427) (lf 67624193466427)) (lf 5704933395) (lf 1908841))) (node (node (node (lf 1122437) (lf 1076488969238724782) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 3252619) (lf 56628003282983) (lf 56628003282983)) (lf 141300197695649) (lf 136904298930329)) (node (node (lf 12013723795) (lf 1720444884026638398) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 12482723847) (lf 11879686315) (lf 11879686315)) (lf 127007486189767) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3522841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973740181) (lf 123156577386536) (lf 101716973740181) (lf 101716973740181)) (lf 14027432139) (lf 9445746396616225063072)) (node (node (lf 10671579287) (lf 3457353) (lf 10671579287) (lf 10671579287)) (node (lf 7010609527555859234970) (lf 14362116182) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8043744303020015894674) (lf 57731139051561))) (node (node (node (lf 79791760533807327459983364) (lf 1859795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 3359103) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644392003) (lf 104576584825607806998102042)) (node (node (lf 83418980732527781374738436) (lf 141304358772929) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 15704580202) (lf 7449600047) (lf 7449600047)) (lf 12101532530700077006856) (lf 105784551419033653416149022)) (node (node (lf 120407060603027) (lf 3408169) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103820838) (lf 128654940913716) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 7449731143) (lf 15772442787)) (node (node (lf 106113677893785) (lf 3359063) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 136354475212896) (lf 106115557187765) (lf 106115557187765)) (lf 8117540287063797563540) (lf 131407411962059))) (node (node (node (lf 647199) (lf 206716307046456) (lf 647199) (lf 647199)) (node (lf 128104984289417) (lf 12482723845) (lf 128104984289417) (lf 128104984289417)) (lf 46734412161093) (lf 53332555817045)) (node (node (lf 47830433718291) (lf 3482023) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 14630920282) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703145) (lf 13423345736) (lf 106115288703145) (lf 106115288703145)) (lf 6510223439) (lf 13208364209916567142438)) (node (node (lf 11208532131) (lf 3342687) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 139654620758136) (lf 69823216705583) (lf 69823216705583)) (lf 119311441748167) (lf 8389484621)))) (node (node (node (node (lf 1204359) (lf 69826438324271) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3539303) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744829) (lf 123709622509721)) (node (node (lf 1812111379) (lf 8255266907) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 1015813) (lf 129205167022243) (lf 129205167022243)) (lf 56630151028807) (lf 123709890977997)) (node (node (lf 10330428900450345598996) (lf 3522835) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 126454038577176) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 123710025179297)) (node (node (lf 4228128799) (lf 3490115) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550600218) (lf 139651399532616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107586627) (lf 57731273498665))) (node (node (node (lf 1105927) (lf 909393) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 3449251) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595545760) (lf 9150593986187843141784)) (node (node (lf 7748434236364146507923) (lf 141304358887647) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 13422362631) (lf 12685025453) (lf 12685025453)) (lf 127008023044291) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 6778806339)) (node (node (lf 14966579351) (lf 3244363) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 14362312790) (lf 846779546229620890) (lf 846779546229620890)) (lf 51132995510293) (lf 66527500509225))) (node (node (node (lf 7379382255801213173892) (lf 17114800375) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 3473791) (lf 97318121824421) (lf 97318121824421)) (lf 15235326147) (lf 121510733439179)) (node (node (lf 117108525670547) (lf 141304291655872) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1106044) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 140202833862875)) (node (node (lf 120409073901723) (lf 3162411) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149972701069334) (lf 12886425658) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14966989007) (lf 6778806309)) (node (node (lf 8264866511433774596240) (lf 3490135) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399665309) (lf 15704342628) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573102740) (lf 130857656139978))) (node (node (node (lf 1433735) (lf 141303956185305) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 13422362629) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926090784102505085681668) (lf 51133398294605)) (node (node (lf 47830836371475) (lf 3178761) (lf 47830836371475) (lf 47830836371475)) (node (lf 797232803100295312) (lf 1187940) (lf 797232803100295312) (lf 797232803100295312)) (lf 8560262142083443769480) (lf 9371954918371161194654)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (node (lf 136901614280873) (lf 15033958496) (lf 136901614280873) (lf 136901614280873)) (lf 6510223433) (lf 131407277777095)) (node (node (lf 11476983971) (lf 3473761) (lf 11476983971) (lf 11476983971)) (lf 11732696719070832476190) (lf 118211661586583) (lf 827437)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 3457393) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197744817) (lf 123709622493385)) (node (node (lf 3422773267) (lf 8389369917) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 139271) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 123709890928845)) (node (node (lf 88520954929301) (lf 3277077) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834773) (lf 139648178307096) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 141302345474257)) (node (node (lf 6375596059) (lf 3342661) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559963) (lf 14227898452) (lf 105016045559963) (lf 105016045559963)) (lf 14698586323) (lf 66527500755017))) (node (node (node (lf 581639) (lf 1007667) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 3187075) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 52233044189211)) (node (node (lf 29139004465171) (lf 140203773386943) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 14362001415) (lf 3288719399) (lf 3288719399)) (lf 8486466154191170060422) (lf 69825498701855)) (node (node (lf 32437673615379) (lf 3277089) (lf 32437673615379) (lf 32437673615379)) (node (lf 846776247694688404) (lf 12886376500) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436465227) (lf 6913024035)) (node (node (lf 53328528793625) (lf 3342673) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 126458467762266) (lf 33539064504349) (lf 33539064504349)) (lf 12544200348022960848916) (lf 136904835670185))) (node (node (node (lf 9887797121271134814212) (lf 17114783959) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 1089543) (lf 101716168335497) (lf 101716168335497)) (lf 14161633475) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 3195139) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 11274616849) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 123710025162911)) (node (node (lf 981886983952629915) (lf 3309867) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 119859250413626) (lf 8120639541) (lf 8120639541)) (lf 16040714443) (lf 13134550210374361710628)) (node (node (lf 2617548835) (lf 3440987) (lf 2617548835) (lf 2617548835)) (node (lf 864795044787683484) (lf 128658296356966) (lf 864795044787683484) (lf 864795044787683484)) (lf 47834326425623) (lf 1071985919098699946))) (node (node (node (lf 1695919) (lf 1153058410315186392) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 14362001413) (lf 32438613270563) (lf 32438613270563)) (lf 117111478853827) (lf 68725718605853)) (node (node (lf 87421443301523) (lf 3195149) (lf 87421443301523) (lf 87421443301523)) (node (lf 434227) (lf 1015825) (lf 434227) (lf 434227)) (lf 58829979639883) (lf 1843297)) (node (node (lf 12684861595) (lf 3522871) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184537) (lf 16644571256) (lf 136902151184537) (lf 136902151184537)) (lf 123709085556937) (lf 135805726941351)) (node (node (lf 1351717) (lf 3228003) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 9076798002144061571270) (lf 8389435437))))) (node (node (node (node (node (lf 548871) (lf 7449927759) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 3457381) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 9076798001593970114710)) (node (node (lf 663569) (lf 8523849851) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 819205) (lf 129204361732267) (lf 129204361732267)) (lf 954873085387358340) (lf 68725987057693)) (node (node (lf 963853893275631750) (lf 3162383) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417827) (lf 12886147096) (lf 417827) (lf 417827)) (lf 120410282221763) (lf 1585320401457348640)) (node (node (lf 12684861589) (lf 3178813) (lf 12684861589) (lf 12684861589)) (node (lf 1116998273120665752) (lf 119860189937736) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5839167571) (lf 9076843046387410583718))) (node (node (node (lf 172037) (lf 140203773452463) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 3473779) (lf 2751782947) (lf 2751782947)) (lf 106115557105825) (lf 136903762026649)) (node (node (lf 12013707411) (lf 1720444884832075870) (lf 12013707411) (lf 12013707411)) (node (lf 401453) (lf 11275395112) (lf 401453) (lf 401453)) (lf 118210990497987) (lf 995415378645057692)) (node (node (lf 88520954912905) (lf 3424537) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363446580124630417428) (lf 116559507521576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 9445746397716005191840)) (node (node (lf 10805829783) (lf 3375433) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 139652204838996) (lf 105015911276699) (lf 105015911276699)) (lf 14430134419) (lf 7047258153))) (node (node (node (lf 1122313) (lf 2023651) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 3441021) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 104576584825608357357961242)) (node (node (lf 46732801155093) (lf 1148553160883421374) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 1106020) (lf 7449468971) (lf 7449468971)) (lf 12101532530700077023300) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3309861) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228276247) (lf 123157382692916) (lf 4228276247) (lf 4228276247)) (lf 6375989323) (lf 15504007363)) (node (node (lf 106113677910169) (lf 3473749) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810909) (lf 15033204832) (lf 68723570810909) (lf 68723570810909)) (lf 119311307415701) (lf 1925227))) (node (node (node (lf 385031) (lf 206716307046456) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 11275378728) (lf 128105521160357) (lf 128105521160357)) (lf 55530236715075) (lf 990912328639266970)) (node (node (lf 7822230220957885309060) (lf 3350935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 14227767313) (lf 3288719401) (lf 3288719401)) (lf 128107668971721) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3375413) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 13208364209916567371846)) (node (node (lf 6644097059) (lf 3211615) (lf 6644097059) (lf 6644097059)) (node (lf 4228341807) (lf 15704490090) (lf 4228341807) (lf 4228341807)) (lf 1540282755446259734) (lf 8389484645)))) (node (node (node (node (lf 1204357) (lf 69826438324327) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3424615) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691421881) (lf 119311441764505)) (node (node (lf 1712273) (lf 8523833451) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 15704563818) (lf 102816082649251) (lf 102816082649251)) (lf 47833655337027) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 3293455) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 119856968712216) (lf 12550840499) (lf 12550840499)) (lf 129206509461699) (lf 123710025212113)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 128656283091016) (lf 33539064487963) (lf 33539064487963)) (lf 6107619411) (lf 7047274597))) (node (node (node (lf 1220741) (lf 1144045712696787118) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 3375481) (lf 6912548903) (lf 6912548903)) (lf 141300197630113) (lf 136903761928345)) (node (node (lf 14161207443) (lf 14093884496544365527102) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 12483354682) (lf 11611234469) (lf 11611234469)) (lf 127008023060679) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 11275108392) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 1859683)) (node (node (lf 12819095707) (lf 3490121) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 126458199326806) (lf 855787295844221098) (lf 855787295844221098)) (lf 1744981) (lf 8121032777))) (node (node (node (lf 79791760605864921497911300) (lf 1859763) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826474012186542088) (lf 3383707) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97322144410151951708749891) (lf 122610379350227)) (node (node (lf 99516071190675) (lf 141303956119745) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 16643981319) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 105785658228184424664121374)) (node (node (lf 120409073885339) (lf 3424553) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103820822) (lf 136351522422836) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7449862223) (lf 1053968771877191842)) (node (node (lf 123708011454621) (lf 3408215) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187757) (lf 15033401440) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573217428) (lf 131407411962027))) (node (node (node (lf 647215) (lf 141303956300009) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 12483338298) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 53332555817037)) (node (node (lf 2080579607) (lf 3514795) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783085) (lf 15033171985) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 140202699579551)) (node (node (lf 4093911069) (lf 3506485) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703129) (lf 14228652116) (lf 106115288703129) (lf 106115288703129)) (lf 53331750395977) (lf 131407277777123)) (node (node (lf 11476967587) (lf 3375457) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705567) (lf 17046683772) (lf 69823216705567) (lf 69823216705567)) (lf 135804653084887) (lf 8389484589)))) (node (node (node (node (lf 1335431) (lf 69826438291535) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3285391) (lf 99517145063587) (lf 99517145063587)) (lf 106115691389089) (lf 136903762043081)) (node (node (lf 3422724115) (lf 8255266875) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 1089660) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687899719) (lf 123709890977949)) (node (node (lf 10330428896601853558792) (lf 3178773) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 128653061865496) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 141302345490641)) (node (node (lf 6375612447) (lf 3178821) (lf 6375612447) (lf 6375612447)) (node (lf 94905178115550791936065562) (lf 117661971955796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6107586579) (lf 8121032807))) (node (node (node (lf 73735) (lf 1657385142991847472) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 3473785) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595480224) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 141304358887615) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 13422878792) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 69825498701911)) (node (node (lf 1269787) (lf 3178785) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 11275305000) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738501) (lf 6778806307)) (node (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 139652339056726) (lf 855786745484361882) (lf 855786745484361882)) (lf 1531274456545771588) (lf 136904835915977))) (node (node (node (lf 7379454313395251101828) (lf 16712130791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 3506559) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 121510733439131)) (node (node (lf 117110136283283) (lf 141303889002688) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 17046757502) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 123710025195679)) (node (node (lf 120409073868947) (lf 3195179) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 55531981545509)) (node (node (lf 8265006124671624773776) (lf 3539287) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138605) (lf 16643981412) (lf 106115557138605) (lf 106115557138605)) (lf 1761367) (lf 130857656139946))) (node (node (node (lf 1695879) (lf 141303956185273) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 13422862408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681079912863791333380) (lf 68725718605909)) (node (node (lf 5838659603) (lf 3211529) (lf 5838659603) (lf 5838659603)) (node (lf 864788446912544912) (lf 15435874321) (lf 864788446912544912) (lf 864788446912544912)) (lf 8560262142083443753096) (lf 9371954918371161129118)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 136901614280857) (lf 1572964) (lf 136901614280857) (lf 136901614280857)) (lf 101553310987325458780586000) (lf 131407277777063)) (node (node (lf 12013854883) (lf 3490145) (lf 12013854883) (lf 12013854883)) (lf 106115691405487) (lf 135804653068487) (lf 1024077)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 810740302977712260) (lf 3482023) (lf 810740302977712260) (lf 810740302977712260)) (lf 141300197744801) (lf 136904298930389)) (node (node (lf 5570256915) (lf 1711436586065559612) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 1105937) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 123709890928797)) (node (node (lf 84122774184073) (lf 3211543) (lf 84122774184073) (lf 84122774184073)) (node (lf 29140480991253) (lf 98967321215016) (lf 29140480991253) (lf 29140480991253)) (lf 630859) (lf 123709890896033)) (node (node (lf 4228112407) (lf 3162439) (lf 4228112407) (lf 4228112407)) (node (lf 103916399648939) (lf 126458065109076) (lf 103916399648939) (lf 103916399648939)) (lf 14295916739) (lf 66527500754985))) (node (node (node (lf 1122439) (lf 811091) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 3219847) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 51133398278171)) (node (node (lf 46731190509587) (lf 1153061708850118878) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 14362402902) (lf 4228259887) (lf 4228259887)) (lf 8486466157489772093574) (lf 52232909938767)) (node (node (lf 50031738740763) (lf 3391779) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465223) (lf 7181459523)) (node (node (lf 53328528777241) (lf 3227987) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 128657491050586) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545656852) (lf 136355080093896))) (node (node (node (lf 1417373) (lf 16577781975) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 1089553) (lf 128105521160359) (lf 128105521160359)) (lf 15235375299) (lf 120410684874907)) (node (node (lf 117110136348821) (lf 3219847) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 12080783412) (lf 16040452263) (lf 16040452263)) (lf 114912455598217) (lf 140202833862863)) (node (node (lf 981886983818403986) (lf 3178801) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825541145) (lf 123157785346106) (lf 3825541145) (lf 3825541145)) (lf 14966972615) (lf 1892455)) (node (node (lf 2885984291) (lf 3490139) (lf 2885984291) (lf 2885984291)) (node (lf 864795044787617948) (lf 136354877866086) (lf 864795044787617948) (lf 864795044787617948)) (lf 52232641372183) (lf 876645))) (node (node (node (lf 927837191354318982) (lf 1153058410315186360) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747488291) (lf 14362386518) (lf 32438747488291) (lf 32438747488291)) (lf 117111747289283) (lf 53332555767885)) (node (node (lf 118207768879251) (lf 3244301) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 1187964) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3359035) (lf 14832345243) (lf 14832345243)) (node (lf 136901614182553) (lf 1572988) (lf 136901614182553) (lf 136901614182553)) (lf 941365585509941392) (lf 135805189808295)) (node (node (lf 29139809902627) (lf 3309923) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117023) (lf 8191327264458147414166) (lf 1957999))))))
set_option maxRecDepth 524288 in
private def p2459140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c44324d9f847209d26cec1ed066d366e5298d999a3a21924d6ca1f1359365e112878a9b2b1ab43834d9387d63502644c02b004a1e746444d91998628c26c7c9c910ce23bc51c4d8d8e5e08943c14d8b86ee22026c4c7450f01361e1ab88809b0b32dc5204d838c36220a6c0c78d0f6e35ba4a6ca45129935fe35b8d411afb32442f04d7b946a27426bccc390bc135de52789cc9aeb15d44e28d739a661c126b8c2b7067535be5458ca5150d35b64868a17131935ae24b876699af00a401382fd19ad34be2a08d2e996b00ac01287af1969340601580271a0135a618783cd066d24464f688e780e2239c4884d67877e0e4a6b2c5750e15282e5058a4f134d332e2c38cca9ac7163c35686469ac3213c3eb4d5f82ae19a2694c5a31a5135764e18a4513e1330601580250aea1e646604d5b9a6626aa475c96b072623ac4c14d5988a212ea6abc817114d35566598a949aa70bf4193495382ae0eda478c8f112a5253e51a894e9aa3333463b4ca5805600a46524c07980e25aa6a7cc07138935364028d4b8e621d9a6a4c4971a8f1cc43b54d459a1e29e26a1c731100a1e3c3b44d418d6e22aa69fc6ed1a7b209445f4d3b895e1e0269cc8a71a6f32dc4f749259a56249269ac2dd00fd34ce47589f29a631aec3858d2f8a86229a4c3c987079534b61b888809a5729144b44d298da21802501ca451405252e60d894a9a4f28e4495c9f91255349642c8c6e9a472ffc4028cba9a431a7468fc4810b9534764758a32925f28f44974d1b8f7a32fa68cc1b70815345e18783b09a2b01c40a28909126328fc4984d138c46220a688c5e10a9a229a687c02b004e342a686ca3714221da2685c5870b7525464b6824f11db23b44a84d09908a259c5278a209a0f1b8c682c5110cd1340e23f85ca99c721746714d018d0216fa67fc80b114d33f63dc837b10fd247e4988a3f123d33ee4358cf9913e33de5188a43948a290a67ac8590c2633ce467887c99e318344414cef8c1a2202643c02b004e321a676c37110fd33ae1fd8c1699d323a45064ce78d6222aa672c6ab0c01338e2cd86090db61802641cc83049d3386373860699b7167466d4cdf99aa0c8a66ec5130cd1336e349866292e323c44b84cd399a6270a66cc8f3149a22a266bc32719ab25a4669c8e9146221a2668c86b146229144b48326999f23bc4e44ccd8b76281e5038a1f138d328e4658ca2999716ec664c327198f27244fc896e998b26a4661ca451385330640284cd115232dc4d34cbf86ea220a65ecc5312d932ee4548cb9945e32de5278a4c995b1cc46564cb58aea1332659c7f1150d32c63b38caf98f228ba656c02b00521d74630886a99571b943034ca98ce2227a653c4950ecd3296398875c99472a644438a94994329344798a2f10d1327e1c8897f91e625fa64ec2ff193700a40138326993312bc6424c839906254264bc80b1151325647789ae992712742f0854f0ecd32464e88a3514a5323e2578786991b242c4d1ca2d1345322e39c88449913125c26446bf8b1e1afc24e85e0990f16242dd4c858b36182c3014c8391da28dc4354c8191e628bc4354c7f919a184436d872a98fb21ac62fcc5f12d1256e50b895a98f70bfc1df832298f3293c5054c7788e21d7263ac18b0d4a14c43ed4c738c5a2202638c3d700c931be2cd860d0c01319e2b08c6698db0a543ee4c6b84761ee43c34c6990ae214a633c2e100fd31962f180f31621318e42883a10cc5308e6118c5b98b62f2a630ca0318bf29145184c5d81f203dc606497992f2284650f8a1098b71f7c5e34c4d816e16e261fc0ad10a530ce42e84030dde231a611cc23179d30c647d8c309847308c6198293052a0a345788ac3150a221c4458bd11772144c288850b187e008403f8065189a055c18b840303160ec262cc3b1036e198a626cc2318660a4c14a8af115862a14443888b17a22ee42898c4d0042315e0ab866298ab0fe41d84c5391da281a628c0f3069d313e23885b6988708bc1a64c3d892e2c443178b889873310c4e64c23950a2b0c6198295184630fc61c4c318fea0172611cc3d189e2bc45618a85179e222c5dc815502ae30c461187d4989f313c3348c38989f30cc1498c3915e22b0c61e8c4d8dd61ba403f4c4b91d225a41924c4990b61d144294c4791ba0032622c0c10b71310e47989c0988323cc4e685e0987f16ac2d48020986730f46218c3f1882213c1db8af11586100c6194c43987e310442783b715e22b0c61a8bd10806100403f8511187131065618af1186a2f446208c310fad310661a8bd1187e2b0c5428403076e0c5418b80210fb6144c61c4c3f95e22b0c5428c3902aa055c61187d7186230f661a8bd0987718942e84c39977230de4458bce986b221c5e74c338fb230c6411882100fd30be4848c2d80ba30ae46f88fc985320043b44c2791b20032612c74b0a261f6a611c74b0e9a0082610c0c9183f003402e88d9147a23ea60ec34d145e306e5278972983314443748660982f0c3c1e683b0982b0fac4544c13895e17f2608c4711711303e2868460981b08cc11a8c0b801a01c446e8a3f121130264848070980f23ac5234c059442293c5174c0388aa114c3ea4c0184761e1a5ffc79710cd2ff63d1886697f7085c19d4bf981ba17425fbc79710c92fd61ae8b3c97e72fc45eb878f17bd2fc63d1879717a5) (q (ReplayFast.packedGroup 6 0x3ce616682cb06993cde1f98f358d7a22aa799c0c3078e0c92798c1750649240e02e89eb12053cbe360858f0bc13cb63388b989e57215443f4f2985fa03cc1ad83511c1e179a793ca43139d3a7e74f83509e4b1cc45ce4f2397421f845d248dd91ba0032615c2eb00ba30ac4b04d619ac20eba4cdca2d13353c8615f82bd06993c7e14983ae933328fc4cc4f1d8f7a18bc44249d1946a27442f14f1b8f7a21fa78cc0a502f6039278bc1ef04413c56028812a9e2707dc0fa83ae9e231ffc24687809e1f014431781329e1b0d2c4564f0b855e0eba784c7ff118d3c1e11283509e0b08cc39e87689e0715f43924f019a5218042d3815a9adb201c40480711ada0fd277fc80f114d3a463588e909dfb0a541d74efb909217fa77cc30f075d389e42c8e269def21644414ef5894e17f2779c6e5118d3bc62d188529ddf06940bc81d49ddb06ec3854a3394661d9a775c4630ace13ba774c7f117493b9e3f08ba09dcb1ef47134ee38f7a220a770ced717493b7e28787d49dbb143c2304e498b1e2e62519c83f0bc927365178a4f139a28cc51a8a531c92229a76dc7450fad3b6616b87d69c5f02cc717499f947a267a76bc7f1173931be18283eb072510260d981b718dd101e2048079080d3b563ce849710ca380c2f34ea7948e27cc3438ea7113d3b4e1f986cb1155337e41e8cde9da3317c1914ecf8d6a1c2c29f85e09d9b1e444338caf0ed53b2e19d8337030e038a764ca2310893b1e26287049a6b010c69a4ec58b12313a761c59b0c1a173a760cad100fd311e398873317b9270e62389c31bd533a624b8793108a33a43b34907947a241a75fc4530a2d3af642289c30bc13aee46388bf07f6235a6e5cdcb13993ae617f8322940f16dc503875c998b1e3c23884c7198a16da75bc10f1bcd3ad64438dde91df031c4778a489d6719544294eb1852a1f6a6a7cd4f0b6d271651a89c49d5f144c3ea4ead903622fa706c5df0995281651a8a04924f28d449349af869e38344d74eab91962202754c8430b7126ae51a89aa9caf182c72b4ea782de1c1a752c739101e3882751c977069d3a8606b833892fb26444be4cb19bba1cc46584e9f81d2181a74ec88f11513a6e3e983b69d3302c40ac4e9790be007425a81050c0d3a561a7883d1151395e42f8e569d27082c1934e91912238ea747c4971d1b17843b38e8b9422274a65cccb9114d3a2670b88a69d0f1ffc3ea4e8589f21f52741ca55106e287650f8a1c9d031e646b54e7f892e39f62ba84c69cf71ebc73cc8651cef36442db4e75892e387c6ea85e09ce721742fe4e718b3617f2737c85d117d39b6518886a9cd7201424b8e699afa229a2d6c01b003e16b2733c34b0ed939961a78c5d0699242e48580709cc7125c2f24e619962219272fccf710c939663d78e591c3d39762c786ad1bd5396e038890d142e24f40e04c81915638641a74973990225ca72ccd3310d927de4fc89f69caf166c6094e55803a055c6f14e5381d20d3a728c8510a2619a41d58c249c9f21743004e4d909e1f52725c58f1bd5392641d85e29ae715d46b989d09c8f22341df889e9bab35dc4f74cef90b233ba57fc805114d29363988dd4943329345278a1895eb2bd457f4e4590621f52721c0dd026939066c2889e9c7f36144534e3d900a1e5c71dcd9b114d2bd63f88af49c73290c4f84e3790021ce43b34c6d8e9a31b271ac3e5118137ce2468df29c6302dc7184e3381ae0cf2718c4630ba138be70588529c5b1f3c1db4e2b8c36362a6f7c88f1bdd323664680709c531ebc70f8d3310c9389e30b88829c4b031c1934e238e62388611787689c3f15d438248f391e6288417e88449c3b08bc422876919d333a45114e1b869a38665298977946a25da70bca53141f28d45074e15818e334e66985b89c271d143ea4e1182da1c1a707c9d51c1b27e44bd4e0b803600743a749c3939e291451148e991d2270a61cc587092e11c42f08c390b6d38261b188689a6734cc51949c98772227a477c8ef1392379a6bccd791bcd381e24684ee9c0b273447989ef0e0d37fe2c38dfe9c0735dc5174e018b0e37aa6ffc0c71bce37f64e080f31bf723cc4e685e29be337c41924df98b0e16da6fbc5751beb1ab43824df38ffe1d9a6f8cd7712cd37be40188a69bdb16ac0ac4deb81e6178a6f4c7ff117d379e2c385b89bcb1e44602c845180a21aa6f1c5170cd132ae42e8caa9bc3203c3b34ddf8d6e229a6eec79110c9376e3c688649bb3203c3b44dd78b22236a6eac22f0ed5374e3418dd18b16163460f492392e6293c4914c47912e0c1442248dd947e237246fc8df08d6311a617cc2f00e1373e07985e49b9b0bf41a74dcb91e628bc4324dc981860c92685c0c71a15371e11287689b8b1eec3c048fb91f601726e1ccf710d137062c38dbf818e16e26dec36910d1309e1f283ae91b7236c6134dbb892e17826dcca39199e16e26dbc0c70649341e2d18d06936328f44d843dd88a614bc24443db87ba017c1ed4db58b3a198a6d9c887113e29044798a4d182936c605681049b5f22fc46183ff18cd120e29b84829b5b14dc2444dab9b562c943d38b8a9b571ecc3d28b2e9b5336a45538b2500fe1e644128b309b531ecc55b807f0f3620945c64da786ca012408d4da58d622f026d1c37903a204ca4b4c4ad0f0125364a6896891d323a44f887069b43) (ReplayFast.packedGroup 6 0x180a7c8cbcd0ce22f027c7c6ed0dde00627c6c5550abe13d27c5cf6f08b6180a7c4ca91179a2b3c57d8b190e0e1c140df81bd1f0f15cc2b68c2e9f0b27ac3f38a169f07037c1ec83389f0303cc2f34f7f86c60d845804f7d835607527bdc2db05be07ea7bcc23f0f153dde14a87d69eeb156c3ea4f73911a22245b24f718abe156c2304f6f808a01043014f6d836a042278ecd5916093c5e2af84c09d93222c4448bbe9bb31ce46ec4e979ab22d526d5c1b102b135661f588aa9a9b15d402484ca949b2f6c59c8a4d17c5344e2b18831195b01e437c46f58e9a0c4442946f18dea01ec3784c6b80ee01cc37c4ad7911a221c5b54ad58b3e1d2c4294ad1907620f42f18acd9c1e0d42565c7470f012b1e3d387b117ad2b0e188885303e60cda044c339067e0c4410e40578112015a55fc78d1a2636aa55dc5d10b9e14dc3528185026a139402b4ab78fc21fc45ea4ab38fe22f5a557cbc70ce22eea555cba90ce22eaa553caa30d4a172a551c5d10312172a54fc3130b42214a54dc88b111a2d7254bc2f5055a1f5a549c0dd025d298e00d831314c52a3e7238a8d8fe22d22542c7830f16135c3e24a7f80c2056253dc04500861e2a53bc9db0ed629ce2ee835094df1ec44334a6b841631ea533c6510fa9298e06b8a5f86760ce415b821c94bb064c4834a5b8b3a144c2858651090a172a527c623148b1edc4414a3f8a26118251ec5a51d2d28d63c78d4c945b1e44656402194fe0082515ca7b146928a65398a2c944f2a5c5154a25950a28a2510ca93144d287e54d8a24942f2a3c51049ff94ee287a4feca6b142d27ee53189fe93f32a344fe49eb951227ea4f0ca6713f1263e53789ea811b215c635403f94be2782016c02d007d00d652e80348047008c4c740318062356203fc2cf0119015e016805680a700b40294055805a0152026c0810099012e040804a809f0204027404d806e0132025c0370095013e01b804e8033006403f4017802e01fa00ac01500fd008655f8020946b2aec0104a2d95660082515cad5004128a65618020944f2b440104a2595ae0082510cacd0041287e55b8020942f2aac01049ff954600824fecacb004127ee563802093f32a9c01049eb955e00824f0ca9f004101d603a802080e701cc0104045808a0082021c043004100fe01f8020806b00d4010498f94b6008203bc07700410106020802080bb263c02e400d931e0032038c9eb00e1240650b890091cb285c47248e3942e238a48aca2d12291666516859891c328b44704945945a2512490ca2d1241246e516891a91f328b447c4743947e1d0a4efca3f13c126ce51f89b292af28fc4ab4919947e24624aaca3d12a9264e51a899293b72914764490d948a24324ecca4513b5260652289809283293c4a04905949e24124c8ca4f13b102864c880a0930b26444c2492d932224b2487c9f9121d27564fc89de937f27e44ea444f943e113a0f5ca1f03d521165158844932b28a44224993944a21124a0ca21108924fe51388448e8727ec3a1491593fa1d0a489c9ff0e8516664df8598889f264c227490f932a113a0f5c94103d5243649f81ea81432454050490592260282038c90f00e12406486807080bb241402e48ff91fe0172472c90100b90036472800c91c7238c00648e191c200326b6c8051ad9317601c8c5c981b00ec6064e2f816238ba74bc0191d2d39562d58e549b5f01146d748d980522362766c7311d99364e4498d929e1f0dfc78e4db186fe3c3a66bc35d19ad03ee01c80fa8383020c0e041c38106070a066c027019930564498c1485d7021417542138052084a107c029041d08460148210846f00ec11b449f807a127a251c03d0945128601e84a088ef00ac23b4475805611d223cc02b08f115de043857698d71d24635404d804a0132025c0250095013e012804e8197009c0654dad910e22a26acc2af1e2d102642c840899330dc46b4408d811a3db2241c0451ab100ce01984828b0700cc6d64581808236c22bfc85f1931130602284c08973011425c44bd808a12f225fc045097d12ee02284ba890f00cc2434057807e015a047c08f0b050be6047858081c3023c2bf402f805e0382071c02f01c5039601780e485eb023417a41d3811a0be2045c08b03a5014e01f805283b3022c0ec4055807e01520eac08b03a9319e0228c66820b0104082410980820422083c041020d091602182448483010c120410b8082042a073c02f01cd0bde04682f6844700c411141d78116075a121c0430485091e0218246891300cc244448580661212245c033091508860188220843b00c410e421f8062087a777c08b1ddd3c660178f189d7f14bc75f43dd80660f7246cc7310e761cf4006821111b228f44a14f6d855a0bda7b5c18b0d523da603183e29ecf01440994f658a2219827b1c5110fb53d862bc84ee9ebf12dc3c54c8b903a3d72511ca451446322a7aec5110fa93d6e2888745103a1f527acc5110ac93d5e1ad8c509eab34744344f5380a204d269dc85f1a753d466508eb492d728d44b54f4f8f462e727a6c85f10a53d2e3608b9899fb215c67e490990b6230247ec85511811fb64438f3d102601c44848a3f11fa1fbc3f6805c9e9306c41d84f478b1e2e5a7a2c28d075d241e48380709e87125c5194f4190ba1b6c4614f3f8996133421f84789e7b1a1c79dc3c7113d))) (q (q (ReplayFast.packedGroup 6 0x42a472386890d1623ec64fd00d0546327c4b350a985fe291c520896b12fe428c1c950a798fa2f1a852c7cb0501426e06483289f3f1aec35e86811c8e291c68e909b1f3e2cd284dc6392135428e17f9057064a42860608144a1371a047238a4712d6271417f83bf1a02426c1b38acf15f630244988c45028a032419485b903fe422a622c58d1889426e3408e47148e27146808a4913ee290465b8d1d12d60bfc1df88691d72415c8068325159e2bec0ff80c1213524fe508893e9a231b24688509f8a9a17826bec6c91afa355a84ec281072d426e234906b8d7641aa234c90708d2302284cc907181241048458cd30b6e11cc23588fb017e237284bc9071812410484b908b19a5425e06280bb08d323ec23488dca12b26cc60448dfa12625043ae830b11bd424e39b873511b9424635b905aa11f379c29385baa11b41046df908b8b16163446e470392de24ac667896d135a314c063804908e241f46d38703099942260dd82e50875421e0fa8296a10b259c6958cb71a822ed4841c5a310b2186c83a508184162f6283ac97514a20d3c4558ce581d23392160c869146234ac8069057147227dc5178cb7112607fc40a907507de0fb445282c0a0ff0134127506d8b0e2eda698c619095e180a160d06d038234c2125c2ff10d228c46958327018e03048069057193628e44fb8a2f196e28dc4768981115222ac35e86bb0496241c604893711f641040e0903c84970b0416382cb04960e6412681450f6a24cc47c804ca0fb11c43d685b7107e31da83dc2c10596093283bc2c7185d244e4ed85bb088a244a839c8691462330c839481590d228bc65b88ab0d761af44548a311a56415c4c08cc303fe00a417f90771302330c10381ff041600a417f867f208240d44818c0913b6205440c82c7122611141c883210b7541de83890770b1616dc83cc44513b541de47188e1126a242c0a282c7073141d64348a311a56415c5178cb71986229c45486bd0d760fb4839c9071216302447d904108d22384838c58d0182334a234c58b08d216da837c2ff159e2bec8378967183625fc1a78fbb01320e4a837c2ff20ae0c940608acf15f63eec83789749f770d3c79c8fbb01f541be4c083931a2a0e42836c9371272241c820906b9a5e1c12834c6171fad419e4028b78a0cb200c5ea506396262eb481cc37d10b240e2830c62f1fad417e7ea8fb70e0d41763a6828b0fad416e2c385e2a0b3161c4c9505785fe0ef40648324a0ab224c5f75027803200540214feb9fd62e9280cc32502ce0e4a7f5c6b7176a1aec35e86ab166e2fac2ce836710d228c4695903f145e306c5018a9515fa2b4c17f8bd90f5631f41de90190ffe22947f5902717ce2f843a2885f069e0d340748225150a1802829c93112ae0a041cb80950289414602484cca04f082c3988819204d3fae40a8fea98fb082c3d58c7d1d71413e4068c08a09b01744f286909a2b0b1c68a4ff5812a3fd2823d0470725412e39d90498e7a302a823c98514b141164028bc8a0870b9441b50418d0619fc616503f86ce403617f900ca07b15cc38645b3864e20fc2d9875ca07719bc61650398c36220281bc805182940d60ff82071ba124a64d68928a06719b42c482ff06ca031c6df89c1139626444b8864707160c92818c3651993031c6648dbe8a7b1134399873711ba003449c89b703821c2428d853d09fd40be2c5858d11b540b633f856e989f16243368c4ea0570af448350298b2e2382813c75d181214a461650258d622f0a811c43f09454086306885910f9407e57b8ac9185d40761058e31940634ac3ae8e31064d406e4018c14a03328bc65b8c14a02f203c60a50158b2a276a809c1c10e1932e665c8866a02319bc2b7c56f0e09403e72b857f1a76158c0da86f6a01b0eec1038322a017267c4cb4fc98b0e294c52b89c51af63f244c9500986c221a2803cd5d0b6d31066208a2ea00b201469c8e1ea0070fac7cb50019922229a7ffc0c70cda16e27fecbe11ff335641f58359045e3fe27fdce6b17253fe670c8f969fef0df44424ff5828a033448d89329fe70fac1a74ff194a2229a7f7c56109713f6e00688db134a245c2508e1f0ce619bc7ed820711f53fb617388369fd730243f48c2c9fd30fbc1f68c2e9fcf0d9c4344fd790ae3f5a7f2c3eb1a823f8e529830513253f860a08c1e9fbf0d5c1924fc18c4e3f027eec91b11fd3f6e17f86730cde23ec1dd83291d72024c1b280cc9fb315d42654fd78f6e21f27eac08701061c2a7e9c2fd13b53f46398873316c6206c5b24fcf975a1ab45dd4fcd976a2f3c3568bc29f9722645e14fc993ee17847de87049f8f11dc006899c9f7b112c29f85b90b6e030426285211f793f1618289da9f870bfc4ed4fc186fa22027dfc85511853e967d2814282cb064c04c816502853ece39887371f653ef623b8997133e236c39e84a09f7724844854fb993b629427dbc1c11f6b239449e4fb3807a1514250800d13493ec633f8faf88e616da7d6cb9b1f572e643568b969f5324dc0e04fa78b1219b438287071a5e240449e81c102ca05b432385b9138a27727d2c93118113e8e3d188649a631c1c698867f185d3e8668e8f9f90d23e761b0835d163d3e6e449889116b93e667cc8f9b17721b045d54f9b8d621adc5d44f9997a22edc3568bc49f2f0c141a64f95850e1f627c9c5d108a2) (ReplayFast.packedGroup 6 0x46c6938fe68e870d9435b86bb0d7a1aac335863911260bfc0338a91159e2ecc2d18663026e0fac454880d181241041dd88eb20190b0635b86bb0d7a1aac335889305fe0b045738ab917462e5c1b390b31fce168c5188a2f0cc6260460d813707d630547cb8f390732200c1138c090dff255c14042c18dfe1adc355863905fe0b040408afb15b22ba41b38fe707d6168c51b8a2f135a306c1a78f9701d208bc57b885f1a62181c57287b1091a132a160c6b70d761af4449903115222b3c1f58359182a41bc1dd9041209d07764498d5905fe1af435d86b705822b745328aa5166a2c9c7ce886907d630548388a31145e330c6958c1b1f763e5c79c80c71b7e302419381dd21150b0635d86bd0c72224c17f82c106ca1d0c5738ab9174636f485983eb182a28c45178d2b1302306c6e4834f1f2e3ce40758227181224c44ab8803028a43d614083988e870d9431c80c721e22fac033c6bb0d7a43bc1f6806685831adc35d86bd11260bfc1608ae715722e8c1b383eb182a21a45188a2f1a56306c7dd834f1f2e3ce4004800b0126026c1178c09064e276c401820b0e850b0616086b70d761af431c889305fe40c45488acf07d60d6460a906f077a0eec40689071f0e24dc0e0908d8e1a27cc4e28977188a3eea818c2ff1fce28bc60d83eb04963e2601c803b06a9092e1b38fe7146234ac64e824a84fb0d9444988ab07da0fbc45382ff018e43c487a8a91159e202c87389311f120eec103900d2062259c2c6908b12fe09f41cb805902893e265678a9106ca031c878810d1f1227cc4e2896b211a07fc19350f586ca031c87888931b7a43bc51c89f720d543ce14081e3049d372617f83bd1b9120564ab893105fe082c0ff8281211642341cc89c1028a2504005874280cf031c1b286bb0d7a224c17f8dbd21de28c40338d2b102a0c9a878c08701060204386811b124e27ca877c0c706ca0bfc6de90b3146228e46618d2b1256327419381ff212e00e401b81169f6b224c45583ef06ce42cc8758fe7146228e469589f7193a3ed2876c1c1127215cc61642c1810e020c57d870d1a663f9a125c36711260b0412550eb86ce21a462f9056a1670d9c85950139f0e404a874c3c105460e427f6c80d1fd9439e1f783ed181143962b4849309953ed63838705038214947da4ff3860a3fca871c8ab07da0fbc44f870520d60f042928c2e983b1e7c1178c1d10cd2b7e56f80150032005c4fe50a79c3e2e52796c6811e593ea61df90a717993d567ea906b0e0e241c0b68fa88a37435405c851a99ab166c2e8451b8d6241ac3828c09185a237428d85950c851fb65e08dc315d62b045408cd51eaa1fb2870c6710d62391c6c288aa9b4b1a047238a471482347465b88691b4a22aa54ec4ff136e017454e800c8333066404c8144a1bf370c72350dd8e621e543ae50db833642d264fc2ff077e391c2958c9f13c605ac0ba839321b30c944b58982929b0bfc723852b129a278c0b881751e66249408d49e38d1a23944f1494d840e4034153894d04a5435e66a8324a1a30d6c580507785fe28c45178d2b130232dc75c839111520aa483b501983f601e41224cd7802e288263ec59905fe0efc7238685193e000c4558a5314a2295c4b5898113ee326c75c8393072207fc7ea87cb9206435a001ce470cd60bfc1df86b71aaa000c57488590c1a3b0c83a80b71895000e35e83bf193e391c342859905fe43444728003007224d41a7814512ea26041c9459985fe0efc80c40078c720bfc1df8c7d148e29044b58d1d12fe32dc64d8eb9201a0c941c983911a8222a445581ff012a0b1c35e8145126624d448d895b019a0a043e589930b32001c8698dbd15f531f631c82ff077e391c3428c9f18fa335c86d50d7a16a257486c4cd7a1ae335c54850db9156294c528896b1302326c75c8393072223ec0ff90b512aa436603587e10501435e86690d110d22b3a841c35905fe0efc84190199e7a291c520896b12fe4062841cae714f218e417f83bf210622ac5298a5112d625dc5218981069e391c1c981990d0a42d2841cab915ce29e431c82ff0d6e43448698b971486420c58550d59e7a301c79950d38d761af417f83bf21a2291c520896b12fe32dc1928393072222a405c8d14a1a31aec35e82ff077e391c3428c9f185a302440688a914a629444b58981216a0e4a64fc2ff193d3f767ee80cca19f2b9c53c863917460d9c43490cd85fe0efc5188a2f148634ac4c08cb71c8e3cf41c988ab0d0a1af485a50cb949227dc383456f8d0a15ba864c0930b26178a860cc2d21823022863c80f17bd431649c8c09038215a438550c38c1a189c58650c18d7641ac69790bf8d0a3edc38547c98f920a0263ec3bf15f631f457950bd92de24ac08b47ed94a6260c72386851e7a0fb41f782ff077e3ae480690b503fe30b448183971812257435d82810fda229a858c3ed07de42c285dceb9201a42e60ff8c1ea16f164c04c85e2a16321a45188d2b201a30b460486bb216142d617f900d064a239404a8935028942c652989f3127242c460450b399aa40fa858cd2f03821c2a857c1950e0d42b60e08ecea1570bfc5238a4112d6264c4bf8393072207a43e5828100b2081c0a280c10651428e17f83bf2152325c5298a5112d6290c4c09057201a391c1c98689214624bc47d50a985fe0efc4808907126a)) (q (ReplayFast.packedGroup 6 0x2e941dd8b7e88d3186c77b43bb952a2b4c44982ff07762f0c35885890cda11a45298a5114ae3d544c989d913ee3cc43218647028204fc29e8bd888d319b43588afd15a6244a1ddca9515fa2b4c40a8a5307760d6423443bb94ae27dc52a8a1d14a226045298d7b12ee2a5457e8ad305fe3d5458d837d07763e7c5c985750f66387c81688370e161a0c17382e9185a43141f781931d253e7e4498ffd1ddb0df4522c85714890eee58d8a9515fa2b4c44982ff0ffe202c4068803100a2f9c5f0874507d63bb402b8b930aea387c816870b0d0606ec72d81930322416c1c98399176a0eec13d861b12061f74099895d0a2603fc14081db144d3bb642b87b71dda1e045da848d1f23161c2f04f5594a625ac17f83651a63031c8408326902b18e454a8afd15a6224c17f88eb0d7a1aec35b881516360fac1ac8c15210a2034806905718123e1c8208e5b2119205635b8bb50d761af454a8afd15a6224c1f588a90ffe203440188051812239c5f38be1134a1d147768b930aea1ecc69889a91a56260440a4d31809234c2776c7b71a75244e44982ff1156229c6f783ef07da40cc405891318113a4e1ac834e948b18bc5224da5844a3e5a225c44b094134c682884cb08ca128a40ac0c706ca0bfc82b900d102a0c9a532c6171825146e5bf851b17861ac40038d311636189c1be8da514a6295c4b589f71d26015c5c9857506b2420458d82ff064e02dc5324e93800e146c5e18d3116360df435888931ffa293e42b8a4e9b4b146c55f8bc29a631ac454a8afd15a616bc17f8365157e294c52b896b135635ec4fb8dc9201a34c45c980490aea1ecc7f59051099616142cd85a10b3e10fc5da8a27092e43942f181db01da3f6a698c97706ca224c17f83eb069e3fe407480f317c215fc5da4abf8d6223aa552c3651b9240346164a659dda04d24d7c1bd185d146e00382ff07d626bc5298a5712d625dc4fb8b7f0a362c6c313837d06b20d3c1a680e9045e2f8442b8a4f00ae04c47498bd88a372bf431c85af05fe0d941a7834d01d203cc1178bb517c234942bf86ab1726146c70f49af952a2bf4569859d11260bfc4558d411152325c35e8bb510b218344d78b1b06b241d48428981201a2dfc1be8abf101a200c6048bd912ae082c71883270e6e424c1408095073126be4498d41176a183442c88ab0d5639c469288a905fe0d9424680e9100a2f8472b8b93009215d43d989af09951fb66d586668a37403417f8c9b04963ed2033cd310cc1001e03387ed166a0d645e683bf11260bfc00383eb174636943408e47148225fc65b8393072222a453288aa800f2bec5678a91179a2cd41df889305fe001c5e08f910d62438472383ef07da291c5208a4912d6264465b89f718f60c9480681ff0a363d523f6c0670fda2cb41b38fa894cb0b1c7cf47ed9f3a328403387ed154a299456e889307d622ac64b86bd10d2224c2cc83bf1462290c723868520ed1fb6033903b11261fb41f590e1219e2e6281dc68121bd1fb6033889311d61ac400387ed10d22a0457590cc800f224c1f585990b5e224c1f58006a06b15b427f50318d0603246f344698d761af44b59057201a25dc4e282ff07d60d34113822b181241046228468a047064c1a74f318ce63cc2809c7070e0a064c8764feb86ca16bc52b89f714a626ac4b580490aea4044828870511fe118c335899b0ba63cfc749c0b71d25019e0338a531a3a2cdc7f3cfe717d53f662ba8e1f02e21c2a7dac52b20993e9e3d18b2e80cf019c5e74fa18e9a214a798c13b0c8d385627f864c80cf224c0338d58899301242644d318362199a68ac44b0bc132760bd80a5005d204e0bd85d280cf1ac403385af1fd62f0a160c0490996408c266427d807a00dc7ec8ab484970bfc698406780ce2f3a0eec2ff064a0e4c1c880c1033a3452033c89305fe077403388ab114e0fbc1f6824b15ba2a945958b35164e16243368def1016439c4d982c106d23852125c89311560fb41f788a704960d9413e8a7915ce2ae45d18b991b7a42cc5188a391a5627dc4058dc921ce30b47c3866f0e0909f644988ab206609f45e086830cfe204a125c8931156229c1258a7915ce2ae45d18b9906ce1ec4405886721ce28c451c8d2b13ee40fc64e86732075327655c8ae714f2224c45583ed07de229c4058901127a0bfc6938f55077a0c92125c8931156092c33686830cfe2a045608aeb17820d9c7f38d1d2161092e44988ab07da0fbc45382ff04962f045678afb1bde202c873891393660b062c48fa713e627c44e2899313b216dc32184450a3a13fa125cfe71f6a28e44fb8fd480cf1ac435e86bb15022b045758b2b17322f0403390b31fce43ac1258a3907da439c4fb8901208224f480941dd83ba0b044754813818e0d9444988ab07da0fbc45382ff1b7a42cc5188a39198634ac4fb8c9d064e3f5410581ff21de240c0348d57102640d44894d31877a3cc2693c1c11f0e1c2a475c8931ab10b0633582ff0d561adc1608b35164e2ca42d18663026e2a945328add0d761af444983eb115223ac7d0898291d70e641c982a1058e1d0e8208c0885831adc35d86ab0cd6224c17f82c106ca1d0c53c8ae715722e8c5cb90b31fce168c51886631a56260409b8dc911d622a41cc8d230ffe200c13d8b9f1db62e82475d0e70a5630b23a1c3650e02031c3a1808115f6) (ReplayFast.packedGroup 6 0x3dc706d0931281332e6658b7e924f01242c380c706ca0bfc4e2892712d6264c2dd8117064e3724806846d088a03b485c4d5988ae156425c4ccb83ba0bfc7fe8bd904163564316861f0c2618a458d8ba5176a332c5c94d5997b2082c467889305fe0fac1ac8d591ff2294c5f0896b12ee215c7eb8327069e220405b80e906fa2c6c06380f3174a2ed42cd8ec30ba23e4c34e848499970d940638471199534c666385ba8597229c6f7880517b9077659b8b7f03ba0b2c17f8ffd17d63f9c5c990bb06ce28c451b8a2f14721aac69589ad183632dc4958d31163638340e88bb50c2a1c9c395853507d60d3c7cb80e101d208bc2a98be110be1812867c5670e5542168069057210943360638da6810b021c0428836a197224c1f6909b901a22a2847c59b0b9d40fe01e80390bc93e2647a804c9cf70bfc1de909a85973ff40ee88d311260bfc5698afd17d63f9c5c98367146228dc5178a391a5626044d68c1b196e24ac80690bb1a6238341f5834f1f2e30541138c9703420b2c40180711f76257404c90f49c1b2c6c0e886ab06ce34ac8068b93152a2bf456988930d961b243608bc307d622a4401880d17ce30247068ba50b0e415c616846d0a5639ea706c6210b3a1a4c33087250a22369628580e09a630d9c80687b1152a2bf456988930dfa01246e48da5176a383469888a91a4620345f0885f1f122e940638da7032e240449e81c29f13012435586090b3639c4300848d01d2132c08c8571032e3e22706cd2f0a96132a6d2cdc90092403444986cb0d9234c4454880d1202302449e8aa5038615c470681189a633fa42b8852920a10c865178cb711d507767fe90bb11262fac7f383670f6228c451b8a2f198634ac4c088ed183632dc1f58c9711521ffc4018805101a2f9c5f087451a6207745da885f095e36943c541dda07e0d9c54a8afd15a61aac261889305fe1b2c360890b18122f0c47c8957009a07745d286931b6a2f6409b820b21e60e620eecc0912ae24c481f836705fe161c82b81dd128230b484782ff06420304127814503ce43d2698c3670d560bfc8658bb51cae34c45d250cb952a2bf456986cb18122a943f98bd8a18b031c2dd4c138c22304a85dc89307d622ac5298d1d1fcd42ce24b90b18ece20fc2f04e83901a0b9c74150ab8ff242343fb88faa11b1a1c1e1889e9ffb42347fe8a8c935f15d470f856f0e161a1c4d74eb79af6271475b905aa11b3ff45a84e839d0622a2842c7f31859420e1f58d22a10308bc7cb50778e7a08a43b4506f88a6414e2978484a09f198c64e85d29ffb000c7fe904d8fe22f6a819d0cb1c8d40b64fb87089ffb000c5f74ef79dee131a7fac705032e1c327f5c5890b6d123e247895a9fb703dc4704fb58b36182c2e54f89954a30227c3c2bf04a1349e1f48c088007000c3e4c6ff179d07a60f487c89a2b0bfc335863d1d860e4c05b90d8922703242368fe88b33240c4ae83bf05fe16623f1c6890d16349a3e5c3ed07de224c8738fe90fc6414a37fc7f1178d0eee60488030dfd000e00183bb000f1fc459740038776001c00183eb112643841df82ff0f96244c35e86bb0d6e34543408e47148e29045218977196e22a47c482c715d62b6457488590b46186c1ac9074858f0bfc520897f07220b1c1c98a4712d63a4c03889011812257449a90ab0b1a422c0a281ff2135345644990e121062e62489c893115629445218e470d023b5a3e5c89321c20efc17f87cb1156244c3408aed18fb301c723491386ca244c44982ff21aa438453c8ab921a51f2e1b2891305fe43541df8a5314a225ac52189811d2631ec8068e4707260e440ff86850f952bb61b28db69577422c2dc4aab980e0c92489cae70d02031c878459998f6436c489400387760efc003889305fe16bc0018aab0d621af41f58aed15760d642cc8c7d148e29044b5897f064a3fd41c94abb8d62224c1b28abb18f92bb62cd859d1f312aee44982ff06ca435435883bf148e25ac7498ae31562434a555c89307d643844558a5114862dcc2ce8f8692b716442f04003800e0eec1df889305fe2aac35880031f322bb42cd88590c1a256c68a8b0f11062aec05b83eb06b20c94695907492b71ac45758ac115021aec44982ff06ca43548698fb521ce291c4b5891f8fee2a92001c6b70d7a1ac41df889305fe16744ad83eb06b2000c2cc8a47148225ac4bb897f064a0d3c1c9809501f6247c0cc4f9f8fe22c4a749c02700520ca24adc59d0d7a1ac41df889305fe0d9486a83eb0006291c520896b12fe0c9463d900d07260e4405c81ff028a24d44ad8cb71152203440182809a4f1fe47f44aab87760efc003889305fe3e7c55588eb14a6294452b8977148626044fb8e471e7a1a1433887f915022bac47d892f1a4e0e4c0cc8e929a4f1a143388aeb150230b449c8ac107de0fb46934fb59126391c79e86850ce21fe45408aeb1fd13456449837d07d643845874aab877e224c17f836521aa23ac5298a5112d635ec52183251936391c05b80b90cd61a143388ec315822bac55590bb0b2234544c94e399c8e38e43824fa98ce2391a7cfc007077623ac5288a431126167431c83eb1f0f0d6463e4af984f61ffc406828112ba240c57c8edb15ed3d560438f869def35dc4d34913872e07fc14048158fe22e2a29ecfd51cb61c2a28dc7f117a50eee59b80070a36)))) (q (q (ReplayFast.packedGroup 6 0xc9a698c47118ee0c9c41f8d30a13b212c42886db213942f685e8326a217125c71b4df18b0e031c6f88dea9ceb161c73a51099a6e387a883c9db139e37aa882c07d0809440e425910187f643fe46588c2a1fb31141068205019243ee239846b183d2a2651387f1151143e64a08a40a1ef156c33350f5835e1012847c609211d3f6e117873b1fb60d42879c37721e3037419c50ef8bca3a2c3b550ed9416132a875c49b093a302a873c97d108943962c48ffea1bf114426050db8d6a3e02625cc4b12e9436642583b1076e0ac41f150d587620ac41db50d3834a1c92867c841064542ee2ce896f0d2632743318a5b0ccd022e0d5808aa16b22346118b5e95e32bc400b8015144942a639b830113b5428e01e8c2d1cd142766d785fca10b306c4a0834f069a1cec07580ef1819331e1df8677064a331c2dc507586de35a2823c85d0dda20944634ff9919640e27dac8cd1e813a8e0d681049d271d1c3a48a169cd3152c6d3c1a3181136161a782c906a1345679e883d1e65336605c8303064931c67c18c7098531ce46144ccb89023ed264fc0170032010262fc1d10269301e3628d5695f3180c2af848294b3021c04084cd15c927a636288a6929b1b045d649298b12191a492c0a3005d247e3ff878d197124560e8843483bb077400280069227317c192429f83be0a7c14047e39016124c734459989421792161c1e1042109fe3d7886483ff161c2f180699c0621a2002c1dd1ffa09fc16183eb06b21f2c2cc8d55077e224c17f806903fe16646aa800512ce1f8a002ce470d16224c3fc8689120625741df87e10cee0bfc4bf8cb715f20e44865800505011f8e2cc8e470d16224c3fc8d550d1223944f483bf0cee01a417f86fd064a16c43f190b5208e1b341c9803d0072260c6bd85e48fc7224c7514069912601b4034806f0d8a428a2cccd550b321f2e3f88af28b330efc44982ff0dfa16643e581ff948e29044b5897712fe32dc63d900d07220e4c86588a903fe0674401828112ba01c401c834e8f970efc4498e47193e1b0452c8ab91a2a2af22ccc8930d8a325c6c28c9e8777233c7e042c7823224b44eb42c3877e224c17f83eb1156294c5288a431302391c3fc839107261fdc3f887e115e60d644b582ff077e31ec0ff816b1d2625dc481895d05020b0c7cb427f83ba0efc4498ffd1ff216645488acf15f60eec3e589130fc60d9458c862b0c2a18845c88bb317461b2c364827f14820b1c66c427f8b0e0efc44982ff1c8e1fe434586890fe21f8447288ff185a24d460490cb14a629446bd899313020e441c9827f028a066400585e5092e2452489c5990f962bec5678a91077e0bfc3608a591766291c30a860912d62c645768ba28fc716643e58afb159e2a441df889305fe1f8c5238a4112d625fc65b8af90726432c64b8ba3033a247c60447e38b321f2c57d8acf15220efc44982ff0dfa391c64f868b0d122be44b38aed208e2c64365861517651f2e57d8acf152224943e58365163218ac30a862117222ecc5d186c91996291c4e287f90fc637e44898de6924b0fb41f78afb159e2a4437e86c50d82439c4838bb3126e184430a860917222c645d18929180e332a3e5cafb159e2a441df82ff124a291c520896b12fe31ec192900d03fe25345d18aed20ae2c6430a8bb30d921f2a4a6c60920ea1b245d9492587de2bec5678a91077e0bfc37e8e470ff21fdc4a68ccb0d161b244728bb3127a184430a81c317222c640638aed124a369a4a6cafb15221bf45d1861d0c422e4458c87b3009225321ddc35907d6166457d8acf15220efc44982ff210a1b143638a59148e29044b5897f196e31ec8068391219622a40ff83ba94b31b1c36283bf11260bfc72387f90c7a19ec33e8393185a26146048a59219542162cc8afb159e2a441df82ff178242145238a4112d62be41928ba3016e25ba842c59915f62b3c54883bf11260bfc37e8e47193e1fdc3458af912ce411c751c19d03420e4c7518982a08f0efc44982ff214642d482390ca95f30efc44982ff12fe32dc1c990cb192e06748544599877e224c17f83670f6229bc5188a37145e290c6958981143a32dc72387f91d260c8c865824b0fee1f840ff8599072222a44028af88b33092c17f83bf1d26224c452808511f616644aa863d213941d657d8acf21ce247e57d8a910c42247a7fcc1dd11260fac4558a531a3a0d645378ab2923f247c58c4ccb8fc6391a552c67b0cfa3fa24b6c985149507760ee8b36924f333c4ca48df83a21c9a0eec1dd1ffa332c5bf892717b2082c3d38aa5176a21645ec8a9515fa2b4c46786ab11260bfc67a903911022c6c1ab83eb1ff20c9c4b689671a56314c60d8cb720ea0d3c8658c970b0a166c0d080eb1812237c5d24ff990b202dc0638ba50b3639c47f3cec30ba21a747c9c4d11d0711442424aa58d822f0c36486cb119e249c5ec8a9515fa2b4c355889305fe0fac1ac8aa512ce306c65b834f21963e4a706ce0d18112a963d3820b152a2bf4569889305fe0c9c05b896f174a031c8428b1b181207448678e8292df167434985ce924f2a5457e8ad311261bf4316861f0c2618a458d8ba5176a2e4c49380c70d961b2452990cb1812240449e892912de333c4958dc11b4e05c40e149298f66031c1b29057154a070c2b8846d1b4e24a4828491192221b327c9cc090bb6) (q (ReplayFast.packedGroup 6 0x4a1600d802e92a301244a88e248e8720243a15283907e16e23b0c7611d694a06063835b064949fe35d8d56a4fb037493dc373067549e61b68336a4ef216c429527594e637aa939d13d142949c642a88cb1f8149be0f7821c893312643b3526d8c4a173a935c1fd0b7e02dc19f4cab8b4632aa934c3730c4a03747a95267920e127486d526587f62302931c01b03da3b2a930c01f0911497e17e8350a4bb02dc1dc8338a4b71aec67f494b903236b41649252849f0d444a5824e9eaf0bf47ab5259803a00ba92bd039020949562398e78a07b14ac81e52538e621da2928c1ed0439493e0798a531af6416a926c4570975492e4068836a493188472152478b1e1b046dd467b8cfa19ec616524590621f5a921c8ab2483067c2f1523f8b0e39e291ec68b113d48ee344846d0b6d48e6606876a9d0b3a1432152378b52214a91ac80d07e236b2367c8e713da1b3a919c7f91859427e2a7909e9a2335dc65b8d1098af16ac62b5231903236b2917ca53114d48b62898660a45706f4383522988b612ea913c45b098131864328c610eb9489624b858f1b9d488e0ab83b4a4433644432521f81a218d290eca0f0ecd486e5088a551d6948662c38e8ea42f1154244521582ae199a909ca0f1c4148464fb8e1ea41f1154242520d93b6482e4ba8c509f73163c7dc91829e273c4c1204c3f815e30fa904c3f1101a22b2903c83b114d48161bc8132a40708943c34789908e1e22900c133026a028c08551ff81ba173a8fec75d10820c9a8fdc4f521be13da8cfc85b233d29ce4218a72a0ff28bc60d883d06a203dc079834d033e20e451b8a1111da1da424b8f3921d6241c10088f520fd414e6019052a3f32dac7528b64a3ef007407143d587a60f5403251f58d6e229c2f0854d094147ce20082931046231c8f8c8470fad0afe15f909aa3df1ee465f51ed913e1fdc1e188faa3d7212c1d883b703160ac403250b198f235dc85851e986ea0ddc02951e793aa295a8f2c59b0c1a172a814c5952051478e0bc815a8a9327644488643125222ac2a4819b012a059c16689011216302449a88e12126050c18589da9f4b1934321819b02d63e928f0c23d0f05477e2b787050e0e15a40b78c2ea3bb12a43c351db87fe230a8ecc8cb19f9445e42c9116a3af14243ed51d58eaa433a6cbc3eb182a0d343ff8d96a3a7035c06f815aa1ef167487b8db495b72b6c00b8019002a27ea89fc2fd227d47462b9867f2355473e840834d069e08bc0798b14a1032ebc8408b5a8067138401951cd9132276a638c33b01523b2a4adc43f12b5003e0078c70993f003c64f5027801e409a03ac00f00e931ae0078c6a80e7003c0394041801e010203bc00f00ed010e00780429edf003c7b74045801e011253dc00f14f53e2e0078f8a9d97003c7654065801e01928e5c18b02fe0eca87ed0fd1bcd472644886c1114d471e3f988faa38b189409651c38126236a8e0c52f0a2900461588010a37f0abc14b51b5801e46d28dec7971b3146ee157833ca37311c473c4ed1830a07526d3c35d05fa3b4443345418a82369a8dbc74510b61e2a8dac7ff100a29ec4fc51b386720cf41ba821ca3631d148d7c85f0f1546b60f18236a3571adc38251a98bca152c2f1507b845a41ec3b4432b8b0e16ec10591a708d60c9c195830302ee238415588fea34f08141808326a34b18a47eb51a39b2216ea666c0c7199931f663e8c7aa3431d1440f9120a33f206c460519d8d8237ba666c7ad08e23334698519b892e46662c786ad0bc1465e3738600a32b12ec30351938d8e22aa8c8c6771cf1463e4688434a30f163c8c34d31841634c44208c769d3b203c74e518d88ce1cd43ae518b8ace13c28c4c22504e9461e36085e2a30b187c4648880a307224436088aaa303163c35685e2a2ff1584462517d8d0237e28bdc58713b545e633091778ac61f528bac8210dd2231a0cbc195032e22aa8b9c1cb0e4945c6184858d13b545be33b888b113d45b642e8852a2d7162433b85b8a2d315d441b5167818202828b2c6811c8d33563078cd4a2c7251410851618a961d9a8afc2e1081545761498401076d42e610390b8a2b71b2424985e0a2b3200c74e5157834e042a8aac7b91105454e4558c971221454644a87391329453e16d83b69bfb16246e086c11bf91c0e0638702a29b227c1dc89889247045c49183509a63082c3d68d30a29709043c54d2f9a5e15da8a4c3f3069e06844555147812a050a8a2c3f301de0d3a8a1ce030bc945062ce85d293131ac444888ab0c8e0f9409b83b087970f2c4728988a27f1cc475e4c5f8c5a317a89ec97d06a144ce2c49132a277105c3935139909222fa857c6b9215d44de07c85e2879323944c483c8a26b1bac33050ab911a42aa899c0c7198d44c6214826ea25f25045174d0d845e0d846868a6ea25b0f341d7512b90021ce470e512985aa0bd279ac89307de3cd2790cf21106d148e29085231bf105de0bb81731bcd2a2630c860080271ffc4564011873e0a5a007c0130022003c54447e38d921f8a893c84b07f62334892c6d51185448e1f88f391151448614987d6a23f330c4ed87530b6d4476193875b0b7d446e0df870ca23306dc0d883b2a22f184c88ac8cf1a59444e2388c1514a61fd45028a0f13261d747829111a05e250c107510f93561332886c7350e6e236a381c20b0e06) (ReplayFast.packedGroup 6 0xacc17a5369a6d22ed29cec6212652173a9cdc825104e327a9cccf8f0b4a181a9cbc4ab0c094c2e36b930aa72b37fc712882b0d021a0c33f820d07954e4e3c8939186ba21aa9c7c5871d794e3616882f4a287161c8a188649df7036419c46059df618129c5c6770c954e261ec83d700c94e169c28662a70f16746da93858cc2053c2858064a70725dc4c9873b1cc94e0642c860d1ce14dfe1b18b0681171cb40458722a6fb225c44a8b5ca00f19b423890071be90e561cc839506160c341e183c1183d4dee4078e891bb13fbe10b8336954b07745a149e98f063fbc3c3467b913228c45178a43196e432c33d8aa5101627a2552c3ef0ff22264552890723d919ee5178cb7219628c452187f9113222ac64b86c7120e302433d91eca6f3166c9bbd1b717694dd602984ee85230a4400b5373909244e446081b70dbe0ff400b537186ba2d0a9b7c84926db209c460536b8ce226229b4c7e117614d9e1e883cf00c913ee27d8c2ea6cb1fc45da5363909a1f5a9b0c4970d822e1a9afc8c111860b6c2b18014995318e454d8ca8a6bb21344238c12a6b703449365359a6b22cbc3cf8bd2a6b31e443d58b30a6af2f643d58b36a3d32f343368bc095eb2bd48f451eb95ea47aa84ecaf52139005e57a8016802b2bd400a401995ea00627c7caf51f1d36a657a8da89b5f2bd46d7405395ea014a02acaf500a9319e57a8c6680cb2bd4032535585560f229a9c587225e21a29a8c58b0b1a30329a7c20d05560c8a9a6c4ad0f094d2e5e1918317dd4d2657a9027002a006400b80450f094d1e57a869b0d3201929a2c8510b3e16849a1c33b042e01029a0c0dd0306061487888510b9d003e06e800ea67f0adc1104cd795ea006466b4ec195ea1ba43758ec0a67b08bc5e4533b8e4e1cac29a80e0a6732bd436d8f411cde100c6338e730c0a4cde2d3810487ab2bd41ea400f95ea43c419d800f056e062c1ef408981b20dbc044533595ea1edc27884ed0c5e014a999c5fd0c0e1864082507b8aba3d262d1866919561984504c17f258d261e0518104854b06dc7a4424d86b208bc3ca873104161d745008a0918f2306c478897124a61dac1a6835120f6093419183270a9a067c1528173120e261a998c84b109e1e1c565932f85be0902996c01d003612240318220a657173c2e9861d09094ca657a869d0d3e0192993c8ad264b385c92953238d32199a990d31f17de222c5e2531f910e22445e1531d8fb61f5416d8296931f2bd400b80150032263a98cc7d526321f6298dc84711761f5298cc74d262f0b6414b531583120ce28aac85722a9481e5088a55142626fc40286b7240e36ea755c8551d554c4e11787a10ed54c4624b910b1d16179a987c55908ae1452986c01f0a1e0a62985caf50a16019434b81490cc54c2642b87b90f054c1e61688dd017e04e40504c8f8f76323a982c317062a27f2981c827118d4b1e0d692c6a6031ea423884c6a5ff053c1da52fd900a36b297dc4ab0bf94be696e8b48a5ef0c1444c858913b54bd63ef8b4888df15c423784c6a5e7074439552f18fc22d328a3c0510c6506763258643033a451a977c48d05454bb61ff83fd15bd4bae0818072a5d306cc05a52e786fe3d4a972c3eb060a0d5275bceb70e0d2a760b38a9ca5c708ec13a52e18c2617f296fc9db14a222ba96ec7f116a14b6e28984b8a5b311442c152d7860a2cea96ac5310a2d4b4e3f88b76a5a32d841058b20a59f06cc20252cd8cd219840bf8158a597017c35452c98fe22d82963c0ab02b14a9657a88c3254a22fa73ec7a508e239f264fcaf5002a327a962c7310f1e1d9a796cf2d173619dc5dc4c218b16081461052c3a57e19a4330817f258314d435452bf8aa214b417c52bd87ba19a4330817f0a6e1aa295dc1010c0124fe49f8e36a573061c1f152b785b21f5a95ac6ed2567208445f52b19046230277bc5870f1e125c23885751dee36ea957c2e11059312e6258c50a55b2bd400b8019002a289a955c4c1255313cc27a853309114a9e3ea8ab6a54b06cc63351b78fe22eb2899c05104f144ae16f902795ea409a7ded29d17b1365e1828d969f1720fc7de4df18f3644aa002c24900091c0e1b28702998f162466341dd91420772001c31b000520ae17e8df09053211c7c5478995ea05ec03247858f121e12351c82900fa20aa350c6a100c21a8a860c8872181404e7ea9012800b22840024d318f5a34c2381c7ad0e0534363cf8d0ca1d700f48754cc785fe331a0eec31b03b943a644690e8a1c3223487040039142000a846c2ff226537c61ad8df09cb7020c72d501f9516407a7d9c88d21193cc644c8f30889b11347d94f758ac63dd26f0c7391bc13e2e4268f8a9a7f217469f510b8f32442a2a0c0870a81301e4488c069cd300f47344f798e923de2637c89318dd3ac63a68eb0a30b21548c242a3903646da0f4c2a303d1421e16b9086a49b1564926401183f200428dfc1ef237d3a8e0558ea29d271d1474952a38fc22f72950caf5002e005400c89f8a53f2bd400b8015003228a294ec7df17cd25a64b4929b95ea005400c801714f54a6606880b49a6b2bd469a5027802e409a94bcba517de42445da492d925a272a94ac7b10e723432949c0b706714a4642e859b10a54a3e35886710e094a366618df8a5170d74192524b857e492a944c6b71bdd4a1e2f38c911a81))) (q (q (ReplayFast.packedGroup 6 0x5322a65ca21286a287aa64c8ab1b362882a63c0150ab648562d59214a98b4e24719c3131c653a965f38be11d4a2cdaa61c6070bfa186c75151f996c647e459054c1905e4a6aa5cd4b916d144ee20c913aa103420459454bfa7120cf2a5ec0d701aa0f6c15c8064a9772da45f794b983ba2d42552caa516b54f769ee8b92a96f366ca4554b58c1a3dbaa59cebf08a601daa58d1ff0b9e261c06b93d321094b469688b3aa95f0d745a9531197162f545e98bad26222c4aa56c3730671452e3dc8857229552ae2d594a9a826289aa53c7df13d530a61178c28a94b2fd45be54a390de214aa50cb65293f1f7c5b0549d8dd21984a4dc5a90b5601daa4ccf85255929fe00c801514fe1222a4bc4130e59524620c9490a7730294a314f73a10a217c05593b8912f3dcc5b4889717cd52562d485ab00e9524e4409491882e1cb2a47c4dd0a66122aa2dc06100c60f7aa12c4d108a2121a3f6d4250fda51d400b945b2845522643b886f15854c460799310a8eb06dc0d78db4a8b71d3495b50c7851e07ea500c4010806005a3f6c7ed284a007c1f284630f1a0f742438eb109a228040db80171a6a1004863945b0f7a4ef4a438ab72539516e0db80170802516aa30d37f10cd516e75886ab07ca1e344449460a18f0a3c35583150f1a1edc3a481fb03fa2224a2d8bdb17d250b45f64a019d620c541f2878d0cca19840aa83a9109a212400b8d3505c210040fd8f7903fa431c3de93bd188e521c3ae87f114022f9ca3a8be0a90f2cbc5e98bd51d3a385c75250c7a18e222644494868fdb007c00d9489109a12241ee80610fda1982a46cad711262da2a45c8ab11522014a2052b785c24adaa44d42507ba520c00b82e10faa508aa43d45717dd431e3c68c4728a231848638bdaa90b28046298cb7146e22ac4338beca90706dc0d78664a90301ec03e840ca8f751eca3fcffd259151f610c8064a8c705ec0ac542580f6509403e9463081951ee7fe8b68a8eb32dc74e5463a8c61674a12807b00361ba433090f70a0605640bd947528f313842e7547785fe359aa3ac01f090951ce3f08b7aa347468c4325471826204cc0c080e4a8df1ce43b4546d97421ce45cf546b8fc22f2a99ed33d165951a62d18e72a8cf2d6c2c38b58a8cb138426885fca6f72fbc5f3937b17c1518ea12807d00f6007c00d848907ba01840ac9463081950c6a188b9ca8c71ba43325461a8b64ef2a2ecc4728b9517e5ea8bad17a62e2c24b8de0a8bb1d743f38b4d04162ccaa2dd43528a151667ce8866a8af221c4478be6a8ab0dbc878545197ca2f5c3f38beaa18f311ca28880f18c2431c5f2480f97aa203c5e954539156294c4e28d1d10ca2e8c5e686810b6d50e65f68bef174e50e45e854519152294c5028d1d0eba21945eb544f98c22f62a26cbed18c22f6aa25cab7221551261ba8fee849b2f645698afd17c22cdc5a882fd0499511e1179326a88b2fbc5da86b7179d510e3f89433a8662eb2a20cbc90d6e2ebaa1fc74918d1442e5c98bef176a2f9c5e78be1240e442aa1ec7e1162d311e6238bd50e722f4aa1dc24503f52226443888917d150e63408e78a84b5094a14543797661adc5e654359b3622aa3bcc7490432214c3bc81faa8671adc5e354318d022f1aa17c337067a0dcc071542d8e663182a15c7df162550a67589422a84f25d4518886516323d5c5d94d3d90b634f2a12c51128472adc7de54218fbe2f62a0fcbd7283b1fc45f551b5a36a20144018e9313f14fee03a807300ee335c44388a1105e130c3ff859d0d2609fc5178cb71b5a229c1f286ab0cc21f4428580e10e46234c66d86930b3a25bc0bd93fb02b210ac0e883af28370c3c64e508590be180a825d08512820fc4825541987f64a7aa0bcc0d069950561558c2ea8271fc44f554118a161f5297fc3d525fd503e0d981ad076d50360d680ab0215502e5f0867717795026030806307c14f063c88caf24a548b62d4922c9a4f0f9c693507f802e4f02646c5330a6e1cb249fc739127d308663b8c450b7e30842db454d845e28dc50892530a9a28bc60d883d20fe0d441a68f39093e067c6465407939e25d493a54058b3a43dc75f8666a1af174c05b90d6a807414c3ea54019bf216dc2c48ba8a7ff11ec278852d08c14ff603293891df54b8e10b92e2a7f71c942e5853301c14fe614587da995f32bc43553f78a6e4e229fac30d12814fce40d88c6a7e3169c0818606a7df1d1440d8d3aa7db0c4c18893d2a7d74de430791fea7d3086c19f53e7932228ba9f2c16d1cb5335606e8cd49fc304ec7f053e387ba13c29f0ce570afe1bbc3768c9ea7bf03fc05a53dd966e353658d8d4d179d4f6e3d88b2ca7b31f845b252fb8c164bea9ebc5d1154600ba9eac2f104dd4d36412934c998f031c5aa8cc716fd4f4e25a8044a7a327ac9e7c7df142d4f0e9df93c2a79b44ac3c353cb80923cfa9e4cbdb278f1fc45f753c5896a1e2a9e1c1b70ac60b849e0c0150032287a9dfc563036e0b8400b53bd97d21f7c5ed53bb8aae13ba9dcd3a30f154ede40f881d193d25164a288fea76b144c98e53b3896a12dc00a8044a763006400a801700414ebe9a4929b0ee2213430353ad91ae230a951c82325454eae3f88be0a75309dc13a82b305ed4e9e41088c6a74b01840c080e10e494e8e3a4874700814e8602f821c99070dac0248c82a73f) (ReplayFast.packedGroup 6 0x5132a88c85f0bf954361ae8b48aa170a343ed54e3843e542c349950d0a6e545446893470b9200cc4b6878d1f26121427287bb29c60fe41e782f32a22508c14695090572213c13383b5087650340988ed0aa234d1c1e7859d28460a34a84874d108e213c9118f6ea9c71a4c9a3869b0b3a508ca84874d108e213ca88951b081606cc0aa94e2aa370f94a11807905c23e5403a81d70cb202d407481091ea60d5ca8d8867283d546e5178cb718364f24a45883d069d54469a3951105c23e543288e70aa2b25b4a8a821f2a164d1c1fc83f70f82508c7ad94799ec651e2a8cc6e3193d545e42f8853062e0c547b75515843e25b4a8593472a1a16743e09423051a1d148d087d708161dcc4298317062a01caa89c84f0e9a538aa88c40b036606dc302550f976a2d447ab8b1aaa1b087c4b683fb0806100429b8f93090a1374a11929f1eb31ba44108f58a8d31b94a3447ed861e1fb2a85c583043d542695b828d0fae1f6ca83c511106154161d48668aa070a3415c4aa5954a2edaa80c6510faa158c41840338b8600caa7fcb671c8e2d3a67cccf910c953f618c8e991a0a00529e1c5a9278553eea138a2a983b0d8460e54f990a61bd41898072a787007428993c295db2ce45a98aed163953de5c18e1f173553d634b8064a9e72e942c38bb4a9e3212c18883131edd52d64e28d1d296953be5d2923f176953a60c4818b0679537e17088be882f105c20c872aa92f07ec03a549196b22e9c0ee8b40a84f363c6fc52f3919a4bca4b6c21f284625b40db8651299a509c601944d8ac60062a13d423043e25b432894cd036e509c9a38f63081a06dc3749478a84f14dc2c192171eea00624b6d4df2846087c231949109c21394a4b859d0d2617249a3847d12da51343de942700f601e40d981af29a2417403980b5062651eaa13c407268e167420682e1256e4174423942706fa3f0420f9200a89b1a4c9a3859d0cd61e34a26807b00f206cc0d794e900e602d418994b7145e32dca768b69179e2ed46c98beea9db28c452194eb951e4b22a74d05d10621eec3b994e78dea51eaa70d2c916d151362038693268e16741f2878d081a0b8416e82d3256e41743978745284e1f041bc944ca96f2194a0f4f638516005c3a68f62a89b09bc0fe944d291a52dca0f5427a84e10324b6c21f28465244a4b847d268e172426e84e509c2537c29b8f9312da0ffc1fe94d7a9c2208498dc01728f125b62ce878d263621543de896d05c222dc20292cf110206a40d7812d070219a437a87cd153e01ca4b6c855268e1a6c349859d0cd60f9482e88bf10ee535c0d981af00e602d4531884f05f61f5c13d8b7f167a4b241df8e47111a25b41c854d783ae101409a9427a56e533403a8109109e196405a531ba68e1a4c2ce866b07ca235c98d82e11176101496781a9035e04b433487cd284e2a7c37a8072a84f2dfc5aa888d29ca227ca6b8a43284e2d3aa72c3bf16794c6e82e88bf108e212c98d92b70cb2101496794e3816a01caa70cf5920ba51e6a3c92aca92314dca48848aa9bf087c29b8f930b46538442e86e50bfa1384a6f54e1a846087ca7081b70ca2533420654e18b46508c10f85371f26537c27085fd0c0a211c0d992b70819537e2d18537091641bc34d85c329b553769c48338a923167483794910909536e30292c70cd153669568f858032005c00a8f84a9af21945188a43113e2dfaa64cb9d247e2f5aa5ac865174637e45d954978b0616a41ee9491803a4f0e45e866891a72e945da923f17d522f60bf81af02b11fb61ea833c843f22f4a4b9475043e535c46994c728461fb43c693c308fa52a2a42ca1f144e221c03b86ab29214f0ea3a94c70d5616741f2906f2992199c3ff856327860ea400c92ad110e1f6c4ff94850e5e211c3a292a1115e294c5078d6b296a4ec245ed49728ea087ca6b88d3298e508c3f688bd0dd2300ca5ed4132559234ea6b949728ea167410f838928461fb4231807d05c20fdc20082d9256e4684a5e94c9108e213c0ab850b20de0ed427084d109ba4d6c1ea85cf130e035464286f90116234c3de92d30499535ea4b9475043e508c3f6922d18ae532e03a89eb00ee1fc49565497843e508c3f683e507ba520c90a9497297a532445e93c30ac60064355878d090e01dc5138887299653463db8830a9931f543ec884d0752199aa5ec2e1180601d2a4bc6610cca21341d487daa90b0054a644f658b563d9400a4a7f835e01cc2d58662843f087c3f6942314fe51d4a42840ca92350d466b5485843e1fb4a118a7f28ea167460c92ad0fda508c53f9475043e167460c801928f30054a0950538b3a1984331906f277251e210fc7ed284629fca3a859d08c601f417082d905a64adca668c0320a61cbc42387450a1601d427084e509a213749ad85cf2772035c05180d51b6a321403286ab29a21be4a4287bd043e0ae4a5e88cf292d52162ce85cf01ae0b4c16e83e50f1a101ca4887c104de07f4a0f94d514a65214a4688aaa90b2dac5f7888d290953565028d1d0eba219ca69c363162552165ed94af290a1d72a68c0d70b3a4d6c16982d907ca1e341fe94bd03fa087c3de94d117ae2d3c3ae8a03284d53466308b7694ff0f74a4194cd14fe526c3308f750ac6485c031931894ff0f7453f80190cce122442694cf80c64c72a66c2e11f2a4c62a64ca1f0d56)) (q (ReplayFast.packedGroup 6 0x1ffc2d1859d0b0a1e3440d9439291a41fc5b38beb286e0faca29507fa91a21945178cb7113a22a43f895288ef3056414885630cc910b6216951f0ef21b5ca92866309c213748694779885a1de43c6956d20fe507c35594eca90b1f5416d87daa0ff508c21687792ada1b4ca8f878d2a9a539c3e284e1090255bc00a8017131e41fc1f59484aadf1d1440f953b0fae0a1ca9b85ceaadb10b4a8f866120a60f7244ecc1516c11de6a8f86d52a4a198433184e109ba0f7439281a520a510b6a11878d0ef2539c21686ab113a507ca76c865145e53b465b93c92ad72014ab4c8eb16c553b65178cb7279252344535461a91a32e29afc2872ad201d2945c58309120f7403080630cce019c9638dab00364c7442386031a261be46d0c7d900fa0a5a44ed4230ef2539c3df84e109a251a421686eb09ba3d64272821f0f1a2274a0f928b109e36849a394fd263536863c694230ef2539c3df84e1085a134426e8f59043e1394a34889d283e120437585cf26be3682945d4230ef2539c3df878d043e1384272842d09a213747ac9469113a12043759461251619ac9a386512aca53b4956556590463e52945c78d28461de4a7387bf09c2134426e8f5928d210b4375821f09ca227424094610b9e368605b956500ca4a2c6d05569847207ea945c21f1a564c6c41182ed050e0b8c12c82b925ae0ee4ab387f125162d42ab3d28b1691559606a9561aaa6557e41194d5aa7601d2a30d35f0cd61724aaf9346a6bf173c06b80df00ca554c411932da0ba01d244ec6eb08c6160c24483dd00c2018c3339535258e04dc6d58e992a42006c411931d0fb21cbc423827b210e4d7c16788d7283e21945188cc328c24cb496b826f06f2226c5da8ba516a2342c58d489b90ca28c44c094ed2592227444d8396a8c30db419c833b02620ee40fe8c61289e5354a188a472ab510b6a11877929ce10b4a0f87bf257a120426884e10f1a535c33585c9268e5184ab0955f2ac70c4418994a8aac3507ca768b69176a2f845e78bef1126201435b8e3aa8c339c4423884b28c253b45b48be116a22fbca94889306ba348aaabc21503f5518610d833d067652fc1dc82b106e651843eb8a31145e1ffc5218cb72ab647165b48c1517dd075e8e2813106f2075aa99c079106254e2a6bc6610a22173c8299533240b01e4418442da8461de4a7387bf257a120426e84d109ca138410f84630f1a51a4902866b0d3617249a3941f085a211c42594fd29ae063caab87ff2abe55845ec8a9515fa2ed45f08b510e624e4c1ae8c61146e4f040fe82051422089411a876721d60244039828b03f55586a0f94eda9da2192aafc21b067a0ceca5f83b906e65184aaeca3114862dfcaadc89f2ab322349645557831e507c14e87d720ba54e415882af055a091c03980b5067a09bc04880e901fa4b5c1ab88672aae28c45178029148634ac60d8d7729d62da45ec8ad315fa2ed45f08bcf16a22c6c6c282051b921fcc87588fb21b6241aa7ec823050e1f5a216cf59118e208c216874d0f9a19a4a9094f982a601ca216c8c311ae0bcc4638823283e3d6442994f92aaa53f403980ad0162091c0dc842d04de07f4aabc8651462290ca75944f17b21cc45f0555585e607e410a81f70572109413754fd802e53f2a7cd4f929ad554e9569551802e504a902d4230cc619843bc94e70f7e138495e848109ca087c2e790532a661e2405281a5035a1ffc3e887cd00e60854902884b116207ec112825f04b604cc21c954fa83e4dfc9698bd927822f82902c1ad034a53e44618c9d240a235aa73c7bb1eb61d14aa6906f090a54943ea932300c2207c0d895208ef3508c10f87c50f821344aa694e70b924d1c3bc91bbaaa24fca3bcc7c10e8a51ec3bc94a906262a7c3b987d7056246ea9f9c85b27e5539ea1187c50f821384268954d2a9e120410f94e72aa251ec7ad86f90e8a173ca7c80d701be1dcc635905d00c955463a28f5b233e1bac45a82a310b61f5c16b929aa9cf508c33187c50f821384aa684810b9e414ca9980a500e61dcc40d94e6aa9f1d147ad885f2a2215fc3738c9f276e1f5c3c58287210d55363a28f5b0b0612241ee80630fb6019c148931caa97199439281a502b15526413823d0f15551e10d8336aa8b0bc4219477986221de410c9540aa37546ca02952d0b9d550e2ae8ebeaa830ac419e553f877e0e5aa9ec60301463dbaa9dc74d05221f5a9fcc74d27f154e60a481532a6201926efcb8116e22dd4a468ddeaa6f019414b80d500e954d6330952d0ccd54ce33190530f120294a98d05d00e554be5da8be11b762e4a96bc2fd25ad54b60d893b8aa57385c457552987d62da28abc13514c6455c098552789c21374391501796d22f8480b8be6aa4b41bc24285370cc1548e1058b50aa4300540ac551f8d26160aa8ed47316fd546e330905300f63afaa71cbd7173a2eb4a18923ea89b20144018bdc92db387c5b6421f92da513410f547986e20ce26afc6d30ac9087ea11821f0a6e538c4b683890cd60f942318f93091212142ce8693268e13743de87b7051a51e4a84884f0e9a357c328865927020ed41dc83d5049a41344438e412915357e3ec82e129a2158c6af8076a8f310042018f5928f154662ce938110b25464301551585b20b4c15c54e392da538ca26d42308aa114c2d487db256e300c1d48669036e) (ReplayFast.packedGroup 6 0x38be04583dd242a36aea1494a89a27431c00b4c7d910e32e2552c8651462330c3f095aa890f3ac403b842d8faa5214418408b83aa10b4243808b154a1ee4a3d87b720de121403085372b7a1ee42ce8c7d0b8e21eca1f8a5e995b01f46564aa5811610b424381d5154a41bc242806100c614dc2ce8c7d0c1a21c4330866700ce344c6d586f9003636847174c7d8b3a54d42e74aa58116075421687bd28f655bc2438481085a1ef41b8938914c62a942e49347067e0864a544aa589c2121c2ce85cf1c8a121c240842d09c216742e780df00ca035c268808b03aa535c55288590dea54f2552cc6b1a264172045c42d090e1674a8f861f12de022c3db8aa4811710b4243861f12de547c2ce808b154b41bca9a408b885a121c30f951f03aa13743de808b154a075421687bd01161de69e4945d202e4b22045c487090210b430f896f043e037c032808b06e24e2446791150866212c1598336811710b4243861f12de035c06f859d2a3e47fc24084dd03aa022c43794232a66562c37a86a380ea4c6a243c1d5085a121c3de86a328f61a8c21684870f6e1ef4270948f0b0607543bc8aa5919e1cb40e893c913c34b5ca2e940725911de6351842d090e1edc3de84e10912018c03083dd291e160c0ea89e125ae4f243bc9491291a569c397884d154a19842c386ab1326294c74b49e18f1a4f2475f8ea48ef3362c3ea931d0fb616ac83f87788d4710b424387b70f7a1394270848900c250941ee858303aa1a8c4f08847109a1984333928b1c5e36aa4f0c06300c20f744f083712b7a31f4ae283369d970faca434c7da8460dc46c594850fb621242d185ab237e31f476549e180c60184a2d95c513c11a8e21684870f6e1ef4270848900c601841ee948f0b06075410f951b28b61a8c4f081f30439546e3de84e106e2233c88a95271092212ca9a866714be006c6d546a38b060f74244806300c2516c0e989e1043a07bc0f6801b0fb641fcaa586a30da60b8c98d545da5ae2da45f08b3716a254a41178805182a0d6470d540783ba2d2c58f8b03045e20141af83eb1c363052a02ca5312ee3fca9ecce21163d3afe5c0901727b139162ce9535280a3afc03d93b89b1752148bc8e4498fb0dc46c5842b240256640994a078c5a44524f0d5bd2b7e0cf42d5953483ab10b410f885503aa1edc8378485090e018429b859d2b7a54d442985cf0ede57020eac21f085a2154231878d03aa1674ae384e109a21ef4ab794691d56232c938835706e2230c46092d70d561bac3748a070cd64d1c32889e117b22f8459b8bb516a231f458d49e1a592278428d4c7d8e62082c1178f291c62501a535c20b18f927865478a47140a25ac50789e128ba2f546148b2e93c3208c9fc801515be27ac53589e0940f230c37486eb11821674a8d85cf140e54d43e68852ab8f167442a906f090a5494030853726461bac37495351b5654842e78e2f1046570643a88c0aadf4b4c5bf4a078b3a173ca9a80a72ade0c64411801683ab087c216912510aa118c3c685830912121c1ee942500c2018c27087bd28d2281c4658d2d11862304a0486eb225210cc21b837d03a9281eae395c12b922d849688b6316b22d6c3988a06ab933b84ae48bd917c22cdc5da8b510e62082c503c587140d572644694e5148e27146fc91b6ab8f449477087c90d022dfaae0d45b00c256f403195c1109a54d419e81f323655706031885510a616acae095c5843a07bc3ed9422ab87514c5cf5571aae22ed2a29d45317c15706031806110aa56fca2d88cb06e234b4460833b1d9604a48948438ab7f0cf419b837701c556f6428866700ce3a62892c85511924492addcad7113d56e642894f0ab6f12ec30255b595ae5396a72889e9cff2f845da8bcf1cfe2e4aa72d4e516a956ce44f8839111a2d5c5b18d6b16b548fe5b7923f16e117be2f78852ab63224c833d067114d405e0ee8b3c9d4b3a9470b9016ab5f03cc7f955ad8c4247faad5cbe717622f2c8be8ba0ab53157c25d55a78b461b4433044218676108419e5279a71249e2ad2cd9b2b4723ac6f78b64ab43168c26e84d109c21b443928605039e4b1c331559f81560102670c5a319c156764248066ab372da45af868116b150e68369438ab3306d4acc5437a86e2fb2accc1ad0cc941b68368ba6aad755ac453559782f23a62135d18f04d610da8bcc51122f156561489496a2ef14448bb559396be1adc5ad559185d620daac7c5110faa56366898660aa67562c36b95330cc5562e28886d30cc1525e3eb912b292e20c2ac4c39103360512ac3cbaf1bd62c52153c2a7106d56161cb8393058a0a02ac1c14900c954fe446953eab032d6cab88e46aaff00540a6957da9fa0192abdcc9b14d155e61828ebcaaef2e7c5cb8dbb170555d606391a2aae73f54577557197561a045cb556f9d7e550c37488c4aadb31843fa954d928a083aa76d1a302ea39e2a73d12f10c9434e94d8f7914f5431607b90ea9227244c433489b81460102216c21f08c6508c216884d0b3a16ac2c18489090e523c1ee806100c6138427287d50fb6521498e8779113641fe36b954a913701ec8df827b0b56167442888490b0a1e3483f87c11062507c37588c30cca235c09b81a5035a226c07280e306da04ca44dc8651462330c09690d325ae226c5d28b51218a2c6aa29c6811791434e1b6833aa0ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1964288828921aa49141d954b3808a010430250178cd20a2486a83172965287e34993470fb6196414490d507660c5c80b8021144a1adc50f4aa58f6e122a327c2b10fb500ce01984d10ca214dc55286e50dc6193ca5a87b7242e535e2169422a96b193c2688e978a6e122a327caa50dca1b44019885909a2194c327821f0b864d1c74b847d0116435414483171d353a5e2688033154a194429b8f93241e3a5ca8c5211a6ce0eca552caa50dd61ba426886510a6e484490b84891d2e0062908caa509a24d1c37586e9043e194c328921103aa0064ab29422a42343544278cadaa16508a552c03309a214dc9088cad154a485c24587b72a02508a552d423242213449a38aa508fa00cc22a86ab0cd6087c6018c2522ee1ffc14682b1055a1be40d593052873377c52b89f712da2dd2982c43710ee10c2552c4d10ca6087c552521189a21944a8f845529ae3a5ea429422954b022c14490d5062e31aa510c2db05ae46ba2f7d451154a53ba019d42300661154268865108c61e346019177290a1ffca6b951b003217bc37586ab0cd650e44698887114e52d452945ef806613443288455290a45dc00c86eb0356535c60187ff184a1aac335821f0f1a11f42e49347051a0ac415682af11a210dc2f7833f17020d5ca468e9728c2295c5e69211172117be5bf8ad72b6a291c5208d1d196e21944538bec8067134410f808b006614dc2448653268e0a2486a831727a10a2618a8289076d00ce2688537043e194c04591eb006617bc328864f0cd6118c3c694292a66213c18b93050fb628847b7835d051a00849a394faaa67194c1db828d268e160aa63d4c716a1548e31391feaa371b8c3738018aa331b9ca71c60d2a31535e36986d70031532e1878852a98f2e4c5d28b3717b22f3c3818b1a9d4b3a945e554a7861e0f341b89497875e0b3c219545f90ca2df29b6c85b26d951763e2937b90b655228dac0f324bd440e1ea83ae89a3134422984551b56508a86ccb7116de38045834f858b0e36ea6d5c5a900ce45e463ed4850031318e5d68b8b17b6517c9038bc697bb2f745f48b8f17622f2ca2692071ad528a6444937a89a3508c2688dab0116087c5148c7d18ae1984331938518c6055415b8f8510aa230c46387cd29453e16288808b29521d347c295949d373dbc6354c7d843e022ca148a29236a087c04594292962087c045942909a236ac2f7852f0ab6197474d83dd20de4d9c27087b70b9e49140c390d910a528a62688dab0116087c77e8c7d18ae19849c2807500ee0a341d78d6128ba440c514545da9a241ba90ac3ab0fb531f610f808b1dfa525ca5846a38fb60eac42944d1a84613446d5808b0bde087c3c686a32852529c63e8e9b242a019ca654c7da8ba14bca148c7d236b46d4a5454a7843e022ca1186a32852529ca58d2152951529ea11821f01161a8ca1494978cba0ec4a43c317295150a6758865d142d3a6e427865d1d353bf618a8efc98fb517432e8a1722f21aac92283b7051a0a4c032818713f250a4a6349f9944227f44fc8a1f144e0d744028c7ca48b0c5c1cf80752489405e18b839f1442287c5138f9d0fae221c80b545d8cce0e8c3ed4a17862a285aa14c1b5016946d6375831702ae4574a6346a3a84613446d5808b043e315c3308663270a14440aa828d236a0ebc18a86a2a36b0a340aa8c5718c60adc8da949725171d34a5451b582aa47cc98d44d18116087ca118f5b2342134418a8295002e1dce0aa83b689a3508c268808b0e8a36ac2f7878d0ee61eec8379525242a1f543558a2113fa287c51387ff06ba31f23b9d42309a2022c3a28dab0bde087c3c687c509c246ec35591b510961dcc94587d70a5e0f7432e828d00ca173c0c383b0a36b1aac8da93fb862e214a8ddcc57295113467ad821f10b646ec40d84d11de612e28daca21143e289c7ce91b518f94a2e90a87d51442287c51387ff1f3a31f293dc55f0ac61e2a7c2c7491a2608fc00b4f0b90960c547494ebfaa462cda6d5c59d07ba16ac6d5808a9d2701d403b8073298138be4018bee942f0a541db45ef8116087c1878e2f0bde14dc2e4934707aa3c2c3f645ef9c5e1674045830f0bde285c27085c710f621c4837833b10a648540f994a8942f38bc2ce85cf0116087c75f906f0b3a173c06b8daa93f7529c74945ef811638bc2ce830f1f0a13842e3906f2a4a48544fd87bf142e4f4418787490bde18d43e2821724f5431e18783cd28a9285e0338f5b0e8a31242f786f893f738bc2ce8f8509c2022ca9286ab20de019c90a95ad0c121b4c86386d50f1a1f149458a2113d627ec0108a1f10ca1f7c07989cd142e3a4c74350c79f0a13843df50178ffe32e27c2ce2f0b3a173c06f90c723fe087c045901701ae4feca928f7d20de019c24293232852011403a8a2700ee52c437c91bb1f0950a63e2830f0e92085c11d8eb124ee07ec46883a304d654729fdc30f09020f5403283af1a2e0a24146828502aa289c03b8f84a02f022c717859d043e405a863c21f011638bc83f859d0b9e035c863906f0f8a549403386d50da64a2c4ff89eb144e287c9fd87df142e3a4c3ea528b861e1d2410b823b1a25431e2ce85cf1d7f035c06f830f1d7d41fe2ce90178b9e035c06f830f0f7e3afe24083d500ca0ebc14494a89c5f160c71745ef8b4617bc3304ea58d022e82722d4e317b1) (q (ReplayFast.packedGroup 6 0x377c28395a09b9b0d746e65637852a07ea729c83d0d565114451860b1ca61812b1ac1d51bbd58ce9d58bd29deb212c77a94f0ac63053c07145078436085c8ca8507237558be34a857d0e4558b611988daac5718948ff53f5a05e4fd446d5629843a07cc0f792feac4f0c541da562585b20ec277fc6632a4a3bfa6f6c6611bda1992142c285075d3bfe64e914095e3006457845b3940634ac2d989da9ba7006c0714c2186da086c137488f85fe08146108dd313b5021e4478efe8107021c041870cac4720fcb10cc5d0ed50206043808115d2125c265561f892e3e02b0ed3672bdd586e18f85baabe71ff4af953df81a24f7ab0cc23524a5585e92982c9115130862388a0319863082b0ac3d304360c3c19b561383462442a74c18929d2099c19c53b5803e1d2c9da542f8622085ca17561196be391c5a3560f842a0a2c15c560d80e601dc016804304de0db494f54398a163ac2512ca2b0d022892974c31728724ba400a52ffa5fe142c3ed52ff861e4bfc032560b909a1954a85560985fa264ab03c74b1d5d5816a8287d8ac0700cc6ef56018b46055c18b94391a0e0edc3738293002957fe3a68f76abfb065c38455fb9d623bf42859366abf30c5ca1c55f7902e12743b35213a426294a9c3d347270d535e3a5851329ad57d64758b5ea8c736d491695db228254e4a3155f39f663fa2af8c3d5061e57be1d883af029e579a51fc74b147d57b6116881924a557ae5d284730a56234aaf4c065039e4ff2af3c28d00c9578e01e803b0ed553265218cc3110e2e745628af3150e578c3448529299148f61e3923c9bbf167430e8ddea0ff167430e86930b9611f483f526f855e49baaf2c48d01d21812af1c6cb1812578461650998d7a4262af0c68b02ee227a224c54b0bb2112424f55df9c422cbaaeec4a70089576e06b9140abb30d8c58155d78d161a2447d45ff8b461b4430885feabab18945fc55d38e761d9a5fcc59d17f13d0e30384d70c01399e24b8e671e8557461828c1ca9eb167406f94f4ab9f0efc17f8390ab9b242c7edc73d1fb53e1e1168f86ab5b167434995acab970d8459055c9a0ce571e4438b7eab8b4d1c6da55c19726125c5da55bf874e143433455ab80f6102a911c317244556562d49542aa970f541d855438a2611843ea8561085953d69a385d2a9af129c23045078cc619840a7850700c950e60ab8c5721aa0ec43349347232a062ca1bc5310d514ff68ca9304a7a31c8c2158724a60b1ca42738726a5970dbc9fe4cd7802a335a91fc5a90b5601ca90bd19527093c7e95b8f1ea32b1a54a7a5103a49a181a80bc019193e46526efc6930b952a961e2889e943f172c2e980dd0c69254686a93468edf0adc9a344d18a1a006218cc0632595087e1ac82fd045e2542045c37114bd00ce0ea8033043e022c14dd3f32845022e0ea808b0f6e134429b8aa50d36167483780330cd20a6c242801d02b206947c993810d264d1c335821f2846300c61287ff05620ab498283188d471fc4a224319a8724b4ca22429b83aa022c42b84d10a6e2a942ce87b7241e41bc01986a28117087c0ea8033143e4fcc42d88c72a861dbc412877511864c0c26885370cd6405c0458f49003a007c2d48019053619a40a480651bbe1a4c23e885311ae1f14179831904364e2415c4ddf8f1a118ca0f8ddf0bdd405e65685830b3a19a40aa94d89bbf233491f4cad8b5200640aa8668943f075401984d10a6e19ac10f878d1f26287c045801d0b52114c334817f258e056403281a5242e508c6018c250ffe0ac41568cad0d2611f446884371bbe294c52b8d1d13ee21945c88bcd286e387a656c4630f1a234c3f8954a943f134429b8f9303aa00cc10f878d29ae16742e185c9268e54448818cad08a6196483790d5202e1eec4278a1e995b535c2ce81d5006613449a3866902ae32b422a87450e924f42a6bc4d10a6e565250fc28d143d485e42f8ce0a3d7544430a8a3c83ab134429b81d5091216a4019821f23d6485c89292bca91f2164a3251eb83aa134429b84890b52007424584e1291e0f747c980330cd6087c231878d257a19a434b921723d656ac0ac81a50e56233491f941ea42f134429b81d5091216a401992bd0d2e0f74334801d242e56ac0ac807b29ad56ae268853703aa565624485a900664af434b806507ba485c656554ba9922eb2aa4c8590c0d54ce21a82b5087121be438886f267554661f58b80a97b2ca45d78bb1045e51ba970c8510cae4352922cb9b0aea2e0a8f9c2ad086547ae7a0871928d10a2642c92e083ab00cc2688537043e118c3c6869323d6491442a8fbf118e232c3ff8f9327020a240ea847d25a62ed45c98be117b253bc5058e7e851347ac01984d10a6e3e4c922821f10aa4d1c2e4859d08c6440ca8c84dd08fa1ef41448659284605540ab91f31eb24fe4a5e428987120a2486a831728260932a8cd06f241e1a8e33486a32845512e10d833aa48b47ac01984d10a6e3e4c9c086930d361674922808b003a114c22a847d0cd2056403d842d28954916268821f28464d1c922828d1849440e3f6830f055e440aa77c7311ad547ae26880330a6e087ca8c87bf08fa022ca11934729de1a4c9a3828d2a1619648f5921127595466268821f0f7e11f40459245284553ee11c9556a48b4d1c92294ef909e1d3486a94b582ae52a2922d50b051a) (ReplayFast.packedGroup 6 0xa348f84dab8e96144c6d556459076398ab21c40108064a7a759c74d0fae1f540fc8eb2a9eb017ca7a432d865a2b52b20c84b067158f60c5884b29d158e61b9813504d20cfab1ac6e51cdd58c61ff86eb118928fe2d48a3e94ff1bac53f55a181fe0102ab6c58716e1532606d8e06a8c3372447d5457a026416a7fac809106a3fd460453dfaa6a4502936c34513b542662c38f32a12f4afc17c85570fa941fe59d836916093fc614692229f87294c4564f339126394c7f84e9582ae01da729c8931f8538ee31285ca9c0f16749364abb856e0ad413749f985f213ba3adc21b00c909ae13593c88a0f16740ab831727bd09aea0f878d0a0e1d6c5e98bd9100a221c13594331c7509ae283875b178e507c3e0878d04d62d244328bd9110e2f4c4028ac515e62a1c124878d146228dc5178a43143a32dc3fc8f3d114e496c35e9235139b01c47aa89652b2109aea0f878d10ca168c3ad8bd9110e2f4c4028507178e2344ab787bf0f821e345188a37145e330c5218a11196e229c6d686bd07ca273444e83cd1a2e3bbc13549cd910e2f1c92d831b100a2b145798a871a5e2e74a18889f246a3c1460a87f726aa05cc55d8c088eb7141ca0f878d0eb621943f88a2f196e28dc5088be1288a2ed44028d431e1a27323adc5072ade507c3df87c10f1a27e4432878d0bae381c3ad85a3146e28bc5088cb71bde1fc45f08b1b16a22f9c4028d4306d2075445388ad044a5184a6b83e52c02289c3a68efd052a0c541dc81fb03fa337a3adc4c327561cc440287f1179e2c6c5a886bb0d7a0da46de93c1146228dc5178a391a56284465b8c1b125628d42468e95107620f47298ee9018e468c3ad8e249d2b280c57e8ad3049222a4164834b121623e44d1804f093e112408b843f13b60c7c3ae49f98f821efca0f956f0a0e381c3c687f116a24e443e087bf283e55bc2838e070f1a3a543f88be1100a014430c85a3146e28bc5088cb703aa28d445388ad091a515ca4683e509de535cb0092bf1d6227e274ac4c30fe22a545698afd17c22f3c5a88731100a1aec35e835d05fa4f044338235046628c451b8a2f1216330c6958a111836268c9a78a35213212342248ba51ca6276a703ce070b461e34b1988050fe221945178cb703aa229c4569457291a0f94a6b83cd2c023bf45134d2f8c323354697847d29e1381e3c68e072756366c1b6831b0b46175c26182490f1a20143f88a9515a62bf45e78b1b0d761af44328a31146e330c50881d50fe628d46a18c151d2a2da45d2860b2c2a4d1c2e54e958e620d8c7828235212e242c02c89a32ada11ac24f4e078d56168c30c80511dea34bcb1986190d56168c3c68865146e28440ea8a352586381a697ccd52c564fdca2a4507a83e1e3474a8bd317b220144438e3b1d2a1f043df941f2ade141c5d68bd917a6201437e84c30f1a1aac7998b4920fe2c4c697859d0d2618743318c9d03aa1732697c88706d2219c5188a430ff228bc65b8a37143a330c3648af3150e2e74a64923d1b820afc3448837185a26ec697507f97b220143c68d9b175a1e344328dad07ca0de4315805103a204d409980a30d5641fc2ce86932c72036c03282f30862198c9b381ad277141fe4438a310ff228dc50e86c90d560394a648697057e1c942b388369e673a543e087bf283e55bc2838bad17a620145ec878d1e6621945178cb71b5a0f94ad0907f113956865e9941f17b22eb45898865145e28dc50886cb173a161c4028cb71b5a0f945798a87113a03cc7829235079a345c8a190eb026e0c2405d89049e670db43c695ad03a218ac0288b9d026a04cc4328587016e03a451b8a2f2346450c50e8cb708c612346d684ef2c7a0f942be825b271210c2283cbd9110e2f4c402878d1c76184436885a317b22f4c4028af3150e09243c6850716925684589836910ce28c451b8d2b14221fe417e8f332c622e743498cdb006632742e65631900a0da417e8f051c4a08444a387f7120556865a486110bae221c5628af30dfa18e41bc81d100a204d4099950d016e040417e8867122628bc1dc8cb7183636b491a914907ca2444218853b05e2327a283c6d10f1a56846cd8bd3100a2f646d683e52c6a22741b686d10b460f342838d172bf258c419f56359b5a068c1f2836d0c22175c5628af30dfa18e40e88051026622740809235079a345c48896350a76327a74ace9527555686b1c95a0ac6b0bc40e88051026a10c41fb93b89d2b55bca0f87bf0f1a1fc474a8865100a28dc5178a11196e35dc0ea8d43114e22b4a2b948d07ca59049b2834b20b658d45d256418b46535cb00963babf652a274ac7bf2c6a3a52b09c72509ba377a74ad41f0f1a3a5443253d584724f5274acee90fe2201457e8a950e6255bca0f87bf0f821e3431c8a31146e28bc6618a1d142232dc60d81d5146a350c246854b2c762d44b0993652bd61b2c2ef849b1d2a1bf41bc81d10c56014409a813309de02dc05180e50ace379c0b182a72c7f01744f2868eac272bf456986fd0c72175c2ff80e91b9a08d4b09563b844a152c2468ee90d56201457e8a950e62507cb1d93650d96177c24d963d1d2b3a5458d563d8c5658f274acc0d06c645c44518e94ac7b0db40e88051026a13bc06c85670afa20dc03282e5184158ee1b685a3182a2da42838d68ac7312046ef55a18c3a1a4c2ce8ef524f2))) (q (q (ReplayFast.packedGroup 6 0x1cc03282f32aae097c21c44ebaab60ee4a75836d09d610ca8bdc26b223a211c89a820f118a597c9695135a84644c64108f5ca23b09ac10788c3117e0b84722955507fe4b4a722c82128451e2617085a322063d0c633907b193d083e3c4826b041e376e4668b7e91a7352c5bb43df8fae0ac41ef478984d6083c46692d2852f06a40d98132841f508c46b820f052e1efc3e0826b0f1a1e243ff88231162376c5188a37145e28ec6618d2b1422391454a8ad315fa2f845ec8b69174a4ab439892530fe6063c3b381d511a60c14782823522f62ed42c3849d0936302462e89cd8fea4c1a469c48d147e2e943988b69183619ac88e8bb511a6127424d964d1bce02dc112818f15fa2b4c54a8c0d139a024405d8b5100e62c6c1b6821721fa0144898511d8cd62e945b485a329ae3d2430393f10a16040403986a916360c140c4818b06c643f45a880c7223939163df8297041e09ac3c488231162376c51b8a1114621ffc46b87c10a3644d49169551259245ec722944f8fe250c2722ca4309861e34722955aa2f7168c33181ad1e8544d633587ff09861e345188a3714862844aad9135259239161e183c119661fc45798e450fee23fc4cd8477088a10fc3b351358cd628c4521955b0772208c2d18f4328ca535c64f8103035a01cc334850b0d5206249648e470fe22d2487ec36d042e0cfa3c4c8d7041e0a5c3e0826b0f1a1e245f08bd916d22e944328fd10e6228c451b8a2f2caa231c6958a11183635dc5da8849109657ac2c38c932c9a337c91686630cc2142ca9c8b69060a2bf45698a95255a4ee415d8de316a20d749a7905711f630b44838d2701f237326f1c36d29b9273623583051399337e182878d10ca28dc5088731174a2ed42c38a2f1aee324c4238c1b1462330c57e8ad3152a19ac18c941111a60194235963d16a2273687e835d19be0e34732478991ae083c14b87c104d61e344e688471092212c42e88651462290c51386630cc2142c28d8de31e321e241b68ef387ae551a6f1ca432592378c39894312ab62a3c1dc836d0671378e964888d0fe22eb45ce830522f5289e335955b0772504435494e929d527361359661118d241634c869b0b3a182c482420f841e508a482cf4328d24b1c2538de289d7099419b420f8f7e083c3498cdb0c3a13ac0d2961289d707542e6420f8b3a16bc14b87bf09861f04124826b0f1a235c77984eb17c22da41078db50cc2142c48287ff10464ab40c7814900ca0a7409c49058b3a19842858db5245a54e4829420f97c21e347798865146228e44fb8a2f1aee306c6958b690b5e130c1249347053a289c3ff8823255a063c09ccbb5179e219451b8a1117b21cc43b3849b093a28743f99253145e2bf45698a95060a3c1411a8c5d181a273448385930272250c4cb890508ea02f4107944e944f3f445da8bcf17c2231c423884b226a063c03c93470faa1964289829d0d3219ac5b48afd15a62a542ce905d0fae289c8df8091298a2d441ae959d163603f494c559d860a03cc6e483511b0a3d54119870521d61ad48e1c5e50b22303289ad34729fa4ab27e8c3fd07fe4ab2275c26b0f821efc14b88d72cc213ac28d4e5f85e610c2275c59d0f1a397c3ff8823116255547e8922d1b6a44d40a981490a161f4403980650066076c10a82f305720ee421283d709d6089443292d7146228dc5178a431a56284460d92530ed22a1c5798ac516c22f1c5a4950d2ace1cec85591c324bd13ae55d84eb0b953f4672f88232aaa1e34432866b1462290caad83b9268e0bcc2ce878d0066583c7e885130f9a01cc54f94ea9fa328c4521955b077228dc50887ff0cd206940a9843100e60db43a58461151e12345b08fd10ecd397e46388472c1a397c9168db52b3a598e28595389cbf1e3433593470d321f542898e5f2ab60ee417980792c1e1f5c03991bf298a53aab06c8c7108e5834829d0532c8d58363c68e5f268e0bcc335955b0faa144ca9d87d729fa46fc00a960d2cb1598646b965f87fa0ffcaaac0192aa30054aa84ef38b3a21743058f4328ca51a4a6b84db2cbe3bcc4118c9f020606b4a5995c50e9a5554948565f87fa440c64f4297852e508ab26cb69174a59345da4d5f90ba4bea2e6c59d0d26336c30e93b90b990a5eb2f851104d6208403e807b0f7e1e343ea87d9108e2134427874d237e0a5c1588c190cd2017c33583190e3a4b1c9dc88cd1abe1c643908f43067a136c09688651462330c5218b0729d637065d28bb51b822d42b2fc51104d6208403e807b0f7e1f042ce8c190cd21a4c34d93471d324ee40ac88d70faa006c1798847118e106420a82470672167401987d90ba200c4275826eac87100c03995f98b5657e2a90c3fb2c8505e63318729034a05e4a905437886e10cc1b78eef0cc619a40c29436acbb14c4334565ba1020d84594565995be0efc4c755cf911a573ab2bcdb5228206bc9dc521da43a291ab2ac85d1de529de5178c1b146e28445188361045e0c1453b562d860a276c2c8859318ba303435c8ed495cb16442c9962c81032bdc0408ae4aca7005c00c89eaaca359445c549518ca625421a4c76b06922502752cea517cd59465e98b9d1f0a2eb2b27c59311b9440e37281b3035e440c334564d8b0e0c144a0510390ba3d0c881564b86f210e2b24d5ff00e9591e2ce86632772174a8f8d387117e) (ReplayFast.packedGroup 6 0x4e40e987bd198a1e341ef8033220659946238c6317ba1f9c88543df806604e43de966506ea1674a7a90ff289652a43a683110dea085ca2488710b961a649a3938926be4fe4a8383dea897576c18980d728964d1a87fca3f298a12fa0e9ccc502721f0c0e990ff28454ff61b88eaaa1ff00cc42a859d0dea188c88195d50b961744029869901ae27e49e190ff2add27e6022807713f1444e3f89097913a2f6a0e9ccc503a6508a439d44d10022fa20e9c03303a604e43e186230b3a440caea85cb0ba2014c34c934701ae444c423884b10e64ff419b82b1212e56543ed84ef0a2213029fec2192b2a52a2889c59d0ba2035c37a94a90e965652881c59d0d2643b630f85caa11343b43b34e8b9d161db26d9ca0f1af62e6c5cb86b7216533166628db3174a422409c87bd172609245ec87310f9a2fbc402948d15a62a545b4831b0f1a0c148895089a20633126d9ccc50f9a4b243f88bdb100a04e488187bd17160dd43e68bdb10b21e34ace9557113a2f1ca1888751b66295452b8575077228744fb88370e1a42245bb51038f9a074ca1147cd8b4604e442c87cd0f7a21deaab88751f7e53c47379103256a0b8480b47cd8b4604e442c87c30c2e3d0c7398ef5141212ac25392a510a6232c43b84070e9a4ff4a4444079136297a121c4711729074e3e185a30272216430b85fd094e12ac77a8f43291e1bd44298a0928b6090c44d87cd0fa6022c20382e303a60acc15a833c998b04e43c68639198a1bf4b3b8a9515fa2f645d28bb52bd2215446488bf0ffe53e45c986292cfb44545bf55e997b22bf454a86fd02721e3431c8bef100a53e45c987bd2bd2508aa7cc58708e253bc50687f50fe653e2af4c1390f8657a45bf5677a846331409c87f1173a59cc5d6858716c222345798ac5150e04e43c68bdb100a59dc3de8b8b092e1f8c44e83eb060a294c9c1cd7b141e4e0c2f283430ed959de09c87c32bd22ddab37c06100c6142c34a917b1bd957a631488cf06e24454b178847109657a49c4833704320abc1598c250fae1f6c219843b29520b8428881cb0029331609c878d2cde2f645d287430f7a59dca114743979e2ed42c3873115fa2b4c54a8b9308e2125c2ba8ef71cfe331435a86b91352269c5018c7918ee53bc1548742acef59bc5ec81390f1a2cdcb3b967b96fe59e642a88cb1f7e22fc4108fd0acef1cc45f79445291a201490988a6acdf508cb378139209a59d63f8967396ee59c642a88cb1f7e22fc1fe83ff1042594e00a9652acdf59a4964566d8fe22e2c5ce8bc7286250cc73a8bacacd71f845ea56698fe22a1c5ce8bc7286250cc5d688050b0e23ac6d98a5314ae1fe41e18d7b13ee599e6f59456a2af03741bb862722ad599642c860d2aad59864df8994acbf1a5c0724d5188e20ce419b80b703fa3542b1ec1ed008535fe24b8d7eac6b364c59455578b46555c3004ecb9d962d82b09c59d0d26187c01985caa9f3330ca7c8df8ac1b007408255eb87d62d62a7cd4f90b75567642c86130b4634a4aabc5fd249a2822407c80f17b5549e4109131108e22fa6c7cd8f1bcd53c642e8e6f29e2230aa7cc1752c7d53c683d92ae941319845048668a9d30dbc19c54dda9f2198a09cc139283d531603d801d0a1a0564334545b9e86516ca32c103193d516ea6b80411e8550de5a4873116954ff6a2d8516a66715842ae846100ed4c2e03d80791059441603d9104a3b723348ed517ba32a4c2c330513590464a7a83dc56120f5447625393329ccb14c4331490590ba241266fc3190cc5289e91689cd86324ed23c4c2af18491b3e2ce885d29ae182c7a192910ba22a8ca788c9f020202b401744ebab022d0a107c6610cc6142ca9d957f00e904e613588a10f1a18e43df820f02721bf427589cd152a2b4c57e8be117b22e943988a270ffe1e244328bb5146e28bc2c38a111aee324c92987671c8a126cb26823518ba225c82d8823255a063c3674a2797b21cc4b1a88c5117e21944238a2f2c9a225c7ae911c939b09ac3df820f02721f043c6917b1c8a21943c484eb146228bc52192d3139a508c41185cd03964ff498282f30cd610dc1dc955a939b0b841ff85cd931e4a8400c8017276200544468a2b13d60c142c38731128113ae3498cdb2a4e4c140d285cc8273083c3e087bf04d61e342758a9515a62bf45f08bd916d22f3c3988139174a219451b8a2f147628446bb8a270ffe1fcc9298767060a3c1411a8789176a161c24e849b18ba416c35c89cd18111e2642e87891185289e3c68865145e1cc45b496352272231445f964d112e337c60c911c827313ac5b487c104921efc135878d144e1ffc43283050b5e2f845ec873115fa2b4c54a84c30f1a28dc5178a11183607549298767091a44d45da849d0936317409c83e91cca37341b18b512baa2c6a09ccbd90fea04e289ac60b28d1289e275820f04d6231445f8847144e44767e88b7e944f3d74a1144eb841e1f04135878d223a2124425885d09d621945188cc31486289c45d92d32592513caad8e4707721fc45d68b9d1692379ca1b80b704ca1082513c4eb0f1a09ac10788651462290c88e88492846212c42387c1118a289c9168c190cc606bc95b955089d7508c3c6886504d64474423913522f6208caaa88bb1096212410787c11462290c96984eb0cd648b46da866102a605240d2850b0fa2)) (q (ReplayFast.packedGroup 6 0x1cc442a88bf185259e467687ff1726225c96b8ce89acf2dfc49fc7e7015a24fc67a92d2927f1f9c05692d30fe22f4c5b08d67175a2e2c24b8799173a161c5b0888d060a368449f967117a9359e4678629185222145ed837106f60ac2666c8cf0c5a3fda614c8cf0c5222141be837b00a621548928daf23b60ff489d841709e615ec00c951e8e3b1c7461484f6998b0f7427684570ab21302626c48d0ace13b2614c4f508a2547a58fc58715770d946664a4b83fa4622438c35b160d1f9e05687e710aa55bc4658fbf117e0f943ff8a4b16d22f845d28bd92cf21cc43c7887f10fa260c44b94f1060a0d5c1b8837b163659344388ebf12ce3892525c7e72ade232c7df83e514960d5c1b8837b06fa3b5ca2792c925ae2a3c523896b12ee146c7cb822f163e2c041df8db6952f232c7954a4b8fce2154ab788cb015a21fa4c1cbe10f1e186c317874283f321542d18617202e06bc0d981f90cd11f9e3f3898516fe261496947e7ac661f243f388d5015a21fc42c898316d22e945ec8bef18c647145da8731291a0c1482c8a5293071f243f388d5015a21fc42c8982930b0dc41bd947a8fcf58cc3f38a4b16d22a545698afd174a2f645f78c6316a21cc43c7948d05fe29ac4c28b1b018e0d6c60a8a5314a225ac4c985b3234e372410687f31ba129ae5f78bb5288a4262525c7e7209a4b247708681100a2a5c547498590b202b46c147e78fce260c5b48ba517b22fbc5da944518c61cc4a4685871fc6229a3f3c0ad10b2220c30b94230fce21642d186f5015a220c30b8319276a52a4189885314d614c435493892629260e9648979acd241320bdce5314a1038e052817b01c524161bf888290f70bec4218c4d067121de5ad8b2116ae2c1424b85750092422238fc87b09dd1c6e7fe8b628d9f07745ed40ad815a58ca0e9c3bf1ace260c4c28a0f149656ca09cd4bd12f24202056c139015a167438d88590c1a34949c081d30e3e523c97d84a70b961744482889b268e1d34a7e86ce83a704e405681d310ee1ef4b01947a90ef04e405696650e3704e4056859d03a61e3438d86230f7a580ca3d887716d22f6459b8b511d7e1cc417f8b7f06b259e47188be7141a30a243bc1d302721c6c3de80ad2c0651ec42a86230fe22ddc46596711b5e49c47df88bf255e014c01993ba90e34b5c58f93d912f2473a38dc13910ee21c405688770f86074c3f88b7716c204e4b388c470e3621543c688cb24e20dec7df88bf00aa0ffc3ff90531da219ac9a38a8f05e6291c21d8a0f1b8e2aea43bc139015a21dc5ec8b9317de2ed424b8a35240e2f3c0ea910290ef074c96b92c915ae02b409c878d0e361fc45c58bdb175a2f745e383eb240e331441f8d6a8e371674349910320a641bc03340ad827202b442a871b0b461c7c7a186171ce64a94465956e8e3f168c09c885510ed1c6e0e980ad02721c7c38d887197b259ec94e471b82721ef496b92c9111a1fc45ce8b2f175a161c6f8871a8e3f02b409c88550f1a18e438f8a9515fa2f645d28b93176a1d0c37e88c91bd253e238fc1d325ae02b409c878d0fe22e745b08b8b175a223424b8587127e1c6eb398bd483e300544f540ad82721c6c3de81f12b3a04e438d87bd284602b443841f182721c6c3de878d0e3e21c434a848b03e121165b48a9515a62bf45ec8ba5166e2fbc5da8ebf18c60bfc3988587291a394c4228a0d14a225c4af695f71cf61fcc7f488fb115e1b2c483487183a604e43c686390fce1c7c37e887125ae1e346d0d2c915ae1fc45ce8b8b17b62eb45ee858707d6331624b8af3158a2a1c44e8a530fc64e0a3f3c8590b46198c330924d29851c6e0e983e1a9764b24158904c83e307c4a1143df952a2bf43f38bd885631fc40ee8b4883e319ac0e981390f1a18e415887bd015a1bf4ace83e106f60ac405691950c721e340e9866b02721ef437e959d07c20bcc467869707be43fc0f888470e9a2204316871b00aa10ec21c8abb05ba091a1f0c3e117ba1fc4631c80517dd2f764028bda87c30f84ada8a97948232dc889465580f648120f8c69702721ef4ace9195119e07c442586550a22196443781cb03a24c6c08480e7016a52a410a935e8cab19548ca41f1a32a0bcc4678853110218b438d8055087610e455d92b703e2091a1efc3df23290f8654a8afd17b22e945c994f9176902b609c87bd03a61e3418c871f10b2555c43d8875015a0f84ab74a6b8e9a168c5049549245215846d043e1a76a1d34a5488592aae186c1f08511249a14c49f880651da24c6c0c582f108750f8642c95570c36168c50486692a9205fc777922907c2520421a40ad90b2555c30d8055276a168c42981f129524c7405681f9a49a55220f8c1f903e23acc0fb87db0aba09bc16a883090e32a5457e8bd9174a1f9e5c98bef176a2014a7c47799b822c6a38fc71f17b21d0c5d2471facda4132158c66b056204e40e9877906fa0d5c38f47cd8e964a2a38fc9e116a627845f78b6b17b629ac59c42b183a651ec3bc81390f8618a44678881108e2164aca8139119e46543e186290caa1444260871f119e0ac417792b708711c7e0e8871f26e90ac646787c329a22a5c98d87d703960ac421d4655885a1f6ca4082b123e50f7e2d585a90caa4fe4a5441d3998a074c1ef8033284604e442a859d0dea0dd43e687bd29ea512c87f94a887bf) (ReplayFast.packedGroup 6 0x13ac38d8f0f0d9d13ae3f8888d09d61ef438dc71b175923be44688cf0d563334275837b110a1c5431480550e364ec417884391a6a09da38dc2ff0b0e3af424b9399172913ae44683bf05fe0c6c0ee906d1a122bb20bdcb6f16e2161c0bd44c5a5b213ac4778baf173e2f245b1883f0d560c6ca298be116f2259c38d8d831c72391c6d88a47171a27146bd917d098a17824b3c8550dd21bac4658a6b254123be42088390d561cc44b388ef155a2d6c5368b5916be2dacacd8fc915fd23be4b388390d5623bc5db8bb5100a38fcac048ef907220fc4b3873106363ff46b386ab11de36c47934fdf907e20e47fd8bee9acf1aac5cb8ba7100a229c5298d7b1ace55da793cbd9286259441df8f272b7523be5ec943111de2c4a5c1c73116ed259e37486eb1706259a7a1cb6518ca263a6d9cbb118ca4ec25c1c85511961cc4b298a6b87fa23044118c46938751b46328a2a92cf2dbc3558b5516e22dfc3988b75107e20e418d868129ca259c71c8a47005627146bd8f8b0bc113ae2758baf173e2d8c5e48f4317c113ae96c86ab06364fac4e18a6b16b62edc4498805114e294452184eb176929aea708b8313861aac2c38a6b1e864e645e84a6b98c629aa5c1c9c30d560c6c5ac8ba7112620144538a531b662e0ca488d679b620c6c6b38ba493871bac37489c3131e232c42a83fd1182208ca5049c38dd21baca0e88cb10aa1aac4e18fdf20674ec41fe88c110464da27efc8cb10aa3f7c5e78af107fa2304411946a9fbf161c1be88cb10aa3d0c7e88a971d5623043c6862f0ffe3a3424b8b9298cb0ff495849c38dd61ba435582ff119621544e18bab176a55c49d88b0d077e0ff40638e472066230452381bb05aa25ac7ef84389387232c42a858718ca4ab47e88b1b1182208c4e18be698cb161c17f888d13b6273c7a18c64a83b232c42a8a2b07fa23044118f22a82f3f4c4e74f438b0e3d0a515c015003228aa0bdc17b170136c631780510f7a3e3437c81b5035636c20bdc17b2b614fe600a8019002e27fa9f5d3eb16fd28ae00b8a2aa7d72d545b7956d1e862dd29e1c59109363af29ddc55722714b663f38bd70fce5072768c62b03921c9a4bfc4f525b213da499c73117ad15a65e68acf15f62a445f58681077e1cf439d87311072161c44f8a47148229244e28d7b12fe27dc8be93af188a236c47088dd126e265c4998ed10a423e2c23b85e50ad2066469391c4a74b2e8c9d28b66a75f032434185b8a74b2f345d985871e862faa9ccc8051e6541067d887f5185a41048f6c0c90b7115262c485488a9b1e542a651eb8ff247b2733c79d1ccd075e02881d69afb054c6be4fb991223ee2625c2fd18953c2e2d291ea99070c5c78547b58f6a320a99cc85f267102261ec8088a72b1e4ca7752e78e964b9a957c589255d459e1819166a56b217495a538390361d148cf8d3f10ba22fc3779382a717206c42a88c9117e1d1436f88c1036e4e0e95b929aa1c70d3c07c80f7282d3f567ea90e28a93009c2a4432b9a1e0caa9bac35b2729477e7ea91dea60f422c9834395911a0e528f6c88d23d929de3cf8a76a5d3055c97441d78c4a075a803c587200d3e2e01e8f8a93f300b44fc4d7da26255fa38ec49d1af91c6638c871ca22300a488851eb896a47aa785c84f1e154dce1fb9496a6bf168ca6d535b80324c6a99ccc9f275d4cc614a9362a64706249d2531590ba4ce2044c05f0111252e3c8894a800b0c6c00242318e7a08c2986c3f7294d4c0e3ca95eca5f72164a6152e7909a544a689c3151a25339e4488ce6a55f222c9c5446f8f4a11ba94cc01f266137d63368df49e931b947a451678b1a459a77ac8511de94a2e34d94c89a5f166c6975205904659228edc6e123b530861798c2090e71d7c43951f38b52535a8f1c2ff2a7d473e9e1922ca38b2234a3b51c1862251228c5c8cd26e5462642e9398a26716849ad4c1390be304a897c79110d5442e2eb93eaa1ff168494c50f98b3a4c8a84ec85b2605323e42f8c8ea133233484e508980fa4c32839c8a1291941660d29596a0a706948f1500d88a647027fbcc2d11f6302411888da9e870bfc340888d21f2391a795c37922653b462c38dbf0e0a1c3435c81c09d6714a423b44998f2e4d3c10287f320e623ec403849911b508c640482310ed139ee4038c08921f26fc48785e10d6a1402660c731225e3772408c811046a51ba52cc0952b09223e40287310fe61fd4238878f112622a46608a5314a228144d58c7714b209f44474cc58c5e220c4248661257e33126f4c48d231507e642c80ad119621f442c8e6f29e23efc95a882303f1375e3cc879b1649371e2c98dd69b831fe434086b71a023ecca2b4db78ec60d526d9c8050f3236ca6d7c6811986290c4ed8de721561cec39e8da18176236a6c1d5c3162a23be4778e469acf2b5c5cf8ba7168257ac58588051eae38644544c4b818e0d6c6254d4f8c5e4b9a09ccbaf16521e6c09c4ce98ffe20da049c587138a35ec50789931bce179439d873d0126317446e876d10123022614d485237e1f6a4b3cd4f29c924fe88288c6908b06140dc47e7815a1f9c49f884519ea2dfa422c93f17b22e945f087e70dfa02b431c8bb50b0e359c614884517261e4c1ef484597de52344678bd90e622da431488850f1e0d5c1b8837b2c9a2d444228b3712ce4032614c8cf17b2)))) (q (q (q (ReplayFast.packedGroup 6 0x267423b4fc38b4617f43008fc309563fa27a1c5a30bfa18049268f42a4331fc45bf520989ea13cc29982f888d30dfc2345041a04e4ea26ebcdd716621ecc5c64fe99d4619a496a86629a6f13cc22a92a8810f1c2c69b80869f87168c2fe860108ae3d0e75186689def221c72095c89c370b5413b4d83856e3c7a6a8c7bd10f900b60169376998b386c4544aab9556227a493c9271b7d03d639887931aa100b6ab78863098a00b464c83cd06e203d446583fb152e4c342198265273d03d6b19956f005a3b843e4837110c6131418783cd067202dc07a86811bce270465b89838fe225fe5ed8bdd1d6903d6ab7802d1dc20dc443184c5061e0f3419c8c9917b22fbca228c630f1e1d0c4bf80f524de2cdc1d7822f07ca4c9a4bfc58701c62c6c60b8deb07ca35ec7e1404d95fa482458d402da84655bc43184c5009a215446583fb11863adc75e8fe9198a3d0c82086ab1b0645a400c8af11456327c3408015187237fc01693f915b60df43179470809b1f24770804d209a146c35b88870d0220143f88eb5150e2b145a482fd1f9103d63de862f12fd013677087c92ade218c262838917c22d445ec8a9517de511457e8ad318c63bdc5c9920916360df40268983166d013607a804d245d482617e85871bd6273c695937493071ef4770898312ff36c4441897f10924b0a478c5112936199a026c8390b0e0d64117879b15a21da490c8e8d01e603e45068a13142a284424e8cc313ee23c452a93af23a24824483804d05d223ea951c30911c148deae388a69af3161c6bc5205819e03f405a51699d7a005c5008f329307260c5ec51078b52144c6c59543290a540495e50c58dd6590a82ac79922d1410675e91751e664a8247ad0d50531081e24d95d2809b23d447d804d040e094a662c6eb0806230a07ac78f0d6e1cc42c38e8d093612744e28d7b141e1fd43f99041275e4244981907711fe302407a88e092ff1ef4028837f0c5e25fc6625033887e1d727fdc4971cf93fa675b8ebd1fcb4ab47f1c4031e653d0e75b81f183e23cccb298ebd9d7a0c5c0ab915c9e67055450b8f2683e310045008403003207c2793c0790dd632b4b214f1b8c5e24163de8904995b144c6564ebd90460a4c902874b0a261f7275bc6e922ea14444108c6d29365812729c48d09d938fe45387ff2bfd37063a592368a2f01e40aa86630cd214c47b583190d520ed40c492e91b82145c00f82989b83144c14a807295db1f9c36b86d30daa1aac9ad8aed2c6536be21d82d308692bb615d837127924ddc77085871b5e2bb44e84daf8b0e233c3148967110a1e346d74db38e624b7a6d7c9d111d61cc439e8a5315e62a1c5978bdd12ee35ec507822f1b661db461ec0f921892b8e5aa8b79187a1f9c6d78b6f16e21b545bf95190d5656c452889811486294c6bd8977108243a439e873b14e22ac45718db301ee236c47091eb0d121a2c47f4db3907e17a43b192e4987b1f9c3558daf16de30f45b84daf8fce1b545c04d09911a415261ec58713a3224c4e844c5898a507a049c6b90d6a1a0444685df01ee024c46d8a472155270e13c827505a2091a4bcc0f901ee1fd47fb44c5898a1f9c355956f187a20e441f884112f22e7ca2989c317c62bdc88f8bd295ef2944ab449c39a122f824bcd56f098a30f43988bd9098a55bc61e8daf0e622d844e18978959b08bc1af80f31599270e39c8731108220fc41c87e710aa1ba437588cb13862bdc7e88be725624ab257bd3fd0fce1ba43758855119636cc7a186ab15e62a1c5628bc7286239d45c5862f15ee2c4a6d7d4371879360e42a86e90dd6232c97692b115bd30f63f386ab187a2e7c5d78b630b0e2f844468d0917c62d8c7f195689a13215437486eb11964a841fe92a3118130f668494e1187a1f9c3558d83176a2e945e78a9515fa2fbc63195290b0e224c4538d7f0e3a294c5c98d7b141e4a5c6f585e101f203dc58d849b181a36c43b4879b166d360e9bb8c3d111a1f248268ee10b0e3f926b3c9c50b7130f63f386ab10aa1ba437588cb187a527c7a14c3d91964ff442a941d2066161c6c1888d1ace0c142b48c3d1d79360e2c388cb10aa360a6b3c587119621546b38d839fa24ab45ec88c11306208c58d88970ad1359e2c3888d0d0239d43f88b8b0ad218bc5894d098fce1aac59d8b43168e34245a98893100a229c5298a5114ae290c4fb8d7b138a2d045a88dc10d023ada684c7e710aa1ba437588cb25da2b7c460882325ea2d325c1c19918dd2bde6f58daf139d2b261ba8f1a9393330c52189db139221ea4e8cfe311d515a61829106898b4b640bd8ba317be2d9c26289330ad123be52980e913a115a65d98bdf0daa2fb42c386ab273113160bd8b6717be2ecc5d186390ad24e940bdd2d9098a05ec4778b630e622d82477c6d50d561b3cb1988ef15922bb6398883f10722eb47358b8a9593233c3148a6b83ba259e1bd87bd110923be3988bda8e37074431692008d9f2e0c5bc417ba5b2131436a86ab02f62f845cf8baf0b0e2d8c1df8be311260bfc4a08a411ca6294457b8a8b15923cccadd923d0ff222ac295880b1fd105ee96c84c50daa1aac0bd8b6b20e6519c40288a72c12294a0bdc2ff25b2131436a86ab1dc205ec5da8bef0b0e224c4ed8a5118c654a445744eb81e62c220bdc88d0dae1b4c36a86ab02f63b8446787f111de) (ReplayFast.packedGroup 6 0x142c1ea93310ffe3a4c25c862f10553a4e42b8787044a2e04ae388a914a625dc1a6877305fa4b7228bc02d229e145a2dfc657005a215c2df83f907ee4c0c74994c08b7f16fca118e939ed616a42d585a300e63a4a7b5c02d0f6e195c42b92e102aa055c1d48c251ed54b8601687b70cae215c33486630a62144c35492b703124ba40398f6b9d3644422dfc657005a215c9818f6b25c216fc641c5a90b56303a2dfc155005a453c2df866908ae320a7b5c155130a01cc2d58f6aa607391469a8c670f053dae016914f10ae198c3348f6b0a62144c3548c0f03120c5c22f92e8905f0b8441752d98b564fea607c043008a1e1a259c4b3181d4a064fd802ca29f0c3c6344e938b5200b442b9495008a29ec94094d12221195e01688570cae168c8a795f9257a4b649818f5b1d254cce18a943ea60700b442b86570b4657e496c92bd229e4c0c749ce93062a31a2749c3191d264f4c23085310d52472c5108298a60757e42d18cad23424bee00c80171d35453e2d18c570cc6215c8a792d98e8e1d2474d514f90ae214c18a93d325f5195e32b802d1eb6508a268c07d00f616a426886608ee70bf45a44657805a57e44fd95f9005a215c96c93030f6e4c4497084a919063a4c42987730cae453c4175311abf232b48d08019002e01149405303a84657e40168857195a468400c9110a5c31e1c3c082df105d4b66a1195f9005a215c656922d22221edc9408045253357fc40f8016a5034f3486951118972434c40f95529fe300b462b89fa9e6712a494c4ec790062e823b9c783047e07d43b9934890572dbc5b88b7517022cf458386b7105527ee3a4874713f539465ce8bad17b650cc7c84e458f0e44ac3c043df8f72215c25c808d07bd15662ae85590f011f9e3c185610f0d0f7e25c80430f0d00b601683df0daa1f9c42a88c9117e449472295209a17154c3954aed80c61a549c243df805a05ec42c86d10c261f9cab788cf20723d0c9818fc282f700b443183df02f5105e07183b487bf00b4ab788cf07be18a457683f907ee4d6c369857b0e46105c8ca8881108e3cca576caed28452c7e7cf8b1a95db55bc0168ae315da1b4c9ad829312a657ec96c4aed805a0f7cab78629119e57e4b1793672c3a3bf472894a895c71b5c6564953862e254a4f5cbb5174a2f645c98b51166e2c7c58d43df805a218c1ef817b82f62b8c97c8aed29c1121e16787d687bf00b424386d30dae3b1c46784bf0d561bf431c935b1dc20fdc98683df209a221c9bb85871fe23e7c6f589cf198634ac5468d0b05fa031c415835b08c6276c19383b90eae4c441498a3f1dfa488c4f54ff1919e33341be81d10c5a48043e1826d08713dbe1bd95448e370df438d4487a8463b1c01684870d2a46549b38ff122225424426874d1edd44468ca8ff11dfa4b847b744879d8e315c91694a90e9a44441fc83f7090e4d6a888cc57245a58ea883c2fd2501429ea8591949edf52a43a58513245a1a5424587d5147e4ccc25f44878a22121a799d50928453b1e01686390dfa3b8496983de9b4b06a403d94831b4a1c921efcbe117b21e3c1ef8be0995b26140aa95f9142e01ca4c2c07900f632b2016c02d0b46216422d86e50fce3b1c30b94690c0212ac4c28eb7193d3b961fd88c29d8f00b422d86e50fce2164447802d08b61b943f3898510b2168c80b8eb79d7a508a4c2c07b1866100c799930a911f3adca1145bf80f6145a22dd423005a116c3f386ab2ade21642d185d7111e185c4c28ee511061e34a3d93270dea441c4298a5f0e5e02dc8268ee10f921a0456b956b14a2290cb1995bb25920f0c1e085be911f55bc016845b0fce1b9c37186ab10b2168c2eb8ee126b61f244c2888f0dea3dbc883885322221cbc6eb8a5f016e4c9c56b8681214e58ccadd92c907860f0482685bf8d0255ac4e88a5314ae162c4e28a0f13ee34042df95e32ae614a461688fb134240bc1198f050ed6205c763849ea64f2f845f78b3717b2318ca949446a20f213c18991072951444617882490dea0c6c3e486ab1b82214ca54872f22222b5c34090a72b760ee419c833701a6086c7be80650862142c1709318a2232f845f78b6915a62f645c98c6320e654a4ab589d10f1e4c9c52987f504662814888922e9edf223c016845b0fce1b8c42c861b1ede213c88395b8911f116c3f386ab25f21f24770888f15ae1a048538e472591429e5208a49196e27dcab590a6a7334adc218488f97c22fbc5b48bd9172654a44474f6f8b46370442984bb0e9a3dba514cbe1166e08bc51453758c3617f296fca87158a2bcc617445b88b6508a74dc0450082181a22dc02d2ade116c98192df0c2e21642d18fa11d36546c3a5851329094c0e30b88590b4617f430084ab094e3e842d194b3113658041fb92e8a5bf1b9c371960107ee005222dd56f005a4b7c22d802ca5bf1b9c371935b25be0fdca1452ed96a20bf45a88b1b06b6389296fd35b07ee0a4cb0092d9984a52a2958c24704ed116e42c85a31f42116a772c8591dc9116e01685a3257a55bc42c845b295258040ab83f907ee341c80b445b88b65652917cbe117b21cc4917445fac4a0ed222dc45f08b64ac2381cb7516da2c1c5918b77167a0bf438152d5974a2c6ca638b5117b22cdc5c9884315753dbe7b780ff0c054ac62d192fb0cd148be3c98c769f430c547d04fe980ba)) (q (ReplayFast.packedGroup 6 0x4196a1182d50dca1ba4375904120ca142c89a84bf147e45045bf80d101b601949969550a0cb16749ef50418dd61ba475e929e9913219451b89ad010232247b74ff18f3a219451b89ad010228c46958bf525ae55ec5b88f6f8f3a21945178d77146e28444d684971daa123c6dd84c72162026c07c883f0a8648e246fc62111bd3dae5f9886490571e5c4154f69945e3772793c0dd067d20ae3d78b8c85ab20aca1182d50dca3c9c3498f129e4f4fcc3a2885b0b3a30643319657035e00cc98142d590361d1437282d51eba30cc99c482b8b3a508c41586930daa336c60c922d27e606bc25c8d35054520aea11882b1e27206c42d88bf27e61d140588f5d104e235c76cc3ff253531ae76c82a29057216c37486eb18d6508c3a2881b1caa02c478984b9003a20aa789c85b28ba3912757d37f10d13a5e3d78b8a9d2b1e945eb42b98f462f6212bc2f30862095c15c482790b6209c84e8e93917e0ff446b4e7d86c22cba72ac85b0dd21bac94d44b38e8e12cc00c4e41a43e172a70dd367075d1fb618787ed07a60abc1da493f904a24fa705c5c5016936a686f92089aeb1674a9285c32459341637486eb003127f62ce86e9104214447ae86690e963a520abc9fd1d7a16740ab8adf0e9644c24fec07b1e4d055e75e90c513fa2b7c0ab8d049aa341048958e1a9a7b0a1c17682e299db03442e84bf98c4e0ddc5fc8033110521de37486eb26b502c6058956e8f9b41bc3ec41d38c463542058c8cb1aea02c409c81f900320054813801703a6011415141f98dd234f20e9c8cb016204e46ba94d882730ff49b640b19c8235d493888cb10aa1674058872f0f9a006c705807d0dd244047df88bf03f202b41f287ff104215746768a9710fa225ca4e866925ae0d5c1bd86230cd604dc09c8da903a62f8459b8b931b4a2c6a0e9d2d710ee2d8c0e98b4a90ef4b5c97881d310ee2d7a705c7cd016235d44658855002a319470547cda8461f340584e418d26187c36a912522764612058c855119635d4058942318ca005c37492b28163167442a88cb1aea390442980b12846319400a8d058dd23412720cd7510aa167472086e900ee143488092cc9c8321546ba88cb284631949ad4db19b4a125c41f8dce83070dec465885507fa3dbc17888c30872060c7be4da5892e08bc1af80f324e64c4a6bac8cb0dd60ffc7df4d5b903e4782532c85714c928f642b84b526ea28f2651c5a90a264b32641c87f0e26220a62bc81f0fb905fe334866102fe5312026c02d009a315c3758403053531ae00f80170972209c7bc4a7ba04e594c02282a3279d29161bb8a4492a72ec47528d78862f209c03a84a915950b56200909c825b14d417c404d805a29ec02640e780f201cc18b82d4809b04b462b8155036e508c50b923f025a315c0db81552846285c01686e70dae215c02687b710a60c5c635851301ce1dd43ea404d825a315c37394230dae01ec355804d12a6123425c845700ce19ac3ea87ff1905254e0968c570dae1b9c02681b702aa508c50b802d036a1aac42b87810ffe3b840738073062e254c05a82a50fa202dc1dc80670cd6356c6458bb717a2328c5ca4d5b976a2e4c5e78ca39aea379a073c51308c23a5c033404d825a315c373956f036e0554a118a17005a305c36b81b50d5601340398317016a0a94b0e80b7030e0ee428580e700ce1f546d8866b0b0614d43ff9335091a328c6458ba71af22eda651cba51af22ed2645c8871c82229a641cee12792320c5ec8b93179e39f46ad8e1e9907221c4538a531af61de63f88e50809b508c289812d18ae1b5c016956f036e019c3ea87ff0cd6055460b86e700f21aac42b84a90f0e1184231853726ce3c4c7768ee119fa01345db8b531bfe2c72026c3890ef2229c4438c2319462d445ec804d17691de652989c51bf246dc3bc4c57805a508c8d08f5b26b5312e2af85630f0123d64438b8085ab23d41db42d185aa0b443c14ae385ae0b6c3c1412d805a04b453dc745284527ae5a48517975a3d5c589412d805a04b46459422825b04b4a114223a0ca2f6a096c02d10ae145c00d801f13d61edc99985a3097204b400b881f21a504b601682230a2e27ac99985a30f6e1ee453d8295062a007c00d8155076a0ee49988777025a07ec1e9962893d700b428b8a7b10ae4c0c1efc3f92add04b60d481b307ca00b41ef805713d618b46d2965f025927ae4f587f1173a2eb45a48c4b162529ee65692988a2f145c32bc5a92955145e01685170f6e088c42b8aed01c2195c53d91a1002929ee4158985903e4d6a415ceaf14f5195e90b805f005a453c03c898515c601cc97481a9062e039ca51862d0e55145e01688570a2e00b442b8c83130a4fec0394517a6064c4214cc0611ed1088e016822300fa145c42687470e921d1403b815718ae19a429883190d520a640c592228a2f088c28b802d2846144440e8c6c8a2f195c111802d10ae145a2dfc07d2b55145ea4d92d910a656fc03b4223805a088c426874525023fc40ab965d1ca9088e32b85bf04460fe41fb80168447508c016882b0f6e1ee42df8315003e006c42b82950a2e168c8888155076a4cc43bb81fb056e4bfc1114517862a00b428b92989057195c2df8315005a215c98183f90a2e508c0168857260605541fc831507ca0a541da87db07722354016885710fe0d5c43e85a3003e) (ReplayFast.packedGroup 6 0x217437a955701624ab495a8c191a0e14440bf917500ee235c34d86990b8a3a6420c8de314c5020616a80b117e60084058847905aa083c047846f2aaa063c4d78081102909f607983631b0a499a040c59d10ca28dc4d6808110ca28e44fb8a37142226b45188a4325921bfc65a90ab236e15d413e8497098e118c50f866b1c3e1ad44838809046a1db24d7c2d50a3611be058802108f20b54047820f0b3a2f849568a9515fa2b4c5e78b93176a1e5c0c78575092e2fdc51b8a39135a28444d789f71cfe132c403880908c6242c4838a1f11f219ac9a3870d053a2f64398846f262623ec0df804a88f30084107942303224e1c1e98063061e57bc20183fb08ce4a7a0f8c7f103e1119e410851118da27f2010c20f0322508c16a859d0042119c42e95570c1e11e43ff8821202e58cc3cb8865146228dc5218d2b143a28446448a329aeb48b433184bb035a32aa644d42305aa21740c895570c1e4b246ba9135156b16748274a338f2e063c5a88a9515fa2b4c5e78b9316d22c6c1b48dc917b222f62ba82a720aa1cc49e087f30ece0af447d8495120d11e623382d5004221740c895570c1e0154ab780ad041e508c2ce96551cde58cc1ff841d08321e5c80b88651832341c2888a31146e19ac45e8f49148626b400d848d048e09dca7593dc88cf008416a84670ffe437c3cb8865146e26bc40a879710ca28dc50887ff0b5e28cc3cb8865146e26b40408a1114ba21945188a431f6628dc50889ad0aea32d43f887f7175a125c103847894bb2eac9ca8bc694671ffc5ad939516c126be5088b93176a4e545ec44678042023c058956f05aa064410794230b3a58cc3cb88651462290c9ad83ff118e211c2338a33167e26bc5ab4a338f2e219451b89ad010228c452192d7097e1674964888d135e2d0c5348b470aea42ac24b84c708c644d451f8a6915522d0c7208073286e076c6e389da935f391c33587d5245a26ba233d6330f2e2194518935b146e26b40408a2f1aee284425f8a95179e2e4c5da8b691cfe125c2318a3f146619ac7148bd90d6a1cc42338d472c5a3174b224a338b3a19844d7d6630cc5023e0c8942305aa167460c851102fe1a6425e808f1eb10086107819128460b54058859d270e018c4d783fb079e32b4afc8efd2bde27f40ab884b25422bc400c93f906ba3aec80b8797007e008401188690ffe125c51b8a2f216228446bb86b5040e1db462e8a32935f508c10789af104227fe7f1929e935f02c4a11819111ae47c22b7c9072155083e2b781912846208c1fe88c7108e083ca7e9346841f508c411807900fa06442ce922d041d15be05881912846208c46b88bf118a211c95b4191816206445c886d5179a15d416a8bdf0f32508c7608ebd16ce1b945d9849705762fac57d8acf15221aac2ce85af135e131c2b78463169e23dc50f49af9352269c4d68a431aee42c44fa90ab0bce201c52e870a8adf223417f853d0aea38e434386850f32125c23cc4c70ff223fc3f8899b08f114f639d93c283231b9416a86eb0dd21aac86f879710ca28dc51789ad142235dc04081911a0a00549fc8017276242cc01184971daa36ec2478ff083231b9436a82d521be1e5c4328a37135a02040c88a111462290c5018a2f0d56508c15d8ebd220214f453a8b8916ae42ac2b788f7a68e18d632895648adf1b945c28ab514ea3dbca1188230f2e02c436a82d50dd61ba4355859d143e118c601856f093654ec4ff80910626035c46d85cf0e7a18d41b7833b03fa1d745c5456f970a29d40408d770bce1784858883f0b22201cb10453d8d561b9436a80b121be0aec3cb94231d7a208c0c88865146e26b416a859d0a7a41943cb910110ca28dc4d68081147227dc5178c1b1462290c2318c8914fa2af45d5856f1f6615d43fc870b098e1334616849511ee30244d7819500960924b2d4c898f2e322229ec79716be2d6c24b85751c52131c3358463143d064637286d521be1e5c4328a3913ee28bc6bb8a37142228c452186eb0dd21aaca11853d03223414578898f002a4fe400b93b1255a15bc7d9803f004600d476a8dbb091e4444859419185761b9436a90df0d56440440a86ab0dca1b5486f94230a7a0aec88082d510ca28dc4d680811462290c8928191218a44d63358a8e8323219451b89ad010244048928a3913ee28c44c08a4308c6322453e8abd17562d0c2b78fb30aea1fe438584c7185a1254604819503224712862d42305aa1b9437484bf147e1b5405888230dd654ec862512590ca28e44fb8a2f1aee28dc5088b5f14da2ab45ad856f092e3b548588dbb091e3f64888c575100e20fc2c9870b0ff2064c7fb510190ca28e44fb8a2f1aee28dc50889ad15a62f3c5c98bb52166125c76a8fd90aea201c265870b0326044472d453d8daa1bac37486e50d563af46828af1002a4fe400b93b115be00d41ae879d092e3b5443580f30aea03e45178a39216227dc40388091fb214f286fc2d52c65431603a8e418b3a39048a04f6f81623dbc5be5065943e41069a386511f293fc640396229edf1b543558b6d20821b5437280b11fe2167450f846305aa2de45b6879d0d56219451b89ad01021e744328a37135a2dd45b88cb51edd3fc636a86ab16da3fc483290418cd638a45ba4ff18dca0b54a11904116f22db435584631fe1419605886e50daa167483286350b95))) (q (q (ReplayFast.packedGroup 6 0x5e4039821b0e9a0c44145833b04ba07ea531c9f90a361db43b3803b10821cc454249f997b2352c5f0407580f2328c260807502f1095ea118ebd08ce45a47f18a6282af07c40ac8ab5004216740ab825710ba357c30594650c01095e010942303e205647898157003a16744fc8ab519da02b412b8afb1c71095e2ce85c5193a19a428892bf04ad2bee058942303e205647898bf30b3a00840ab89f9156a33b40489347053a19ac3ff88211d26005401e818f1dfe2a4457d8b4f17d62f7c5d98b1929fe126c24e8a4706b603cc6068d149c7302c4a1181f102b23c4c5f9859d0042055c4fc8ab519da4d1c14e866b1eb2063c0a9941f0ecb2fcc048886519ae38e45188a2f00760f945218d771dfe231cb19884b016a03a43b28a8f15c235b23b2c765152a2bf45da880723853d66a118ced016200547ae8847118e0f94a0f8e39a5ae21945188a2f1486306c71c8a8f16762d6c7ab8b049c732ed458d8b5106d23142676c4671fc600524fcc62519d9055e0ac859d284607c44fc93d70042182c0ab8e4101623c4c55a9347053a19ac5f98aa9031e38e43ff8e93007a507c77fc865146228dc5178a431a56287460d8d772c6609f696b8e992c22556c547808514da2cec5ad8b0516c209f41e391c69d334b5c54a8afd179e2f645b48bb516362d4413e87f306d25182749cbf31cfe21945eb8beb17be53fc398921c9cff28c451b8a43142258cc3b387311cab2d845478bd89c7305640f88ab502ae1674a118e41155236f69a396072a6134564bb925e99af21945188a2f1486306c56d8a8f16762d6c582907f23692b6e5da8b1b16a20da48da4aa9802e298e95680192825055e058942303e205647898ab5268e0a74335846722d23f8c1468adb02ae335c9568af1254200649d88dbd06d20bf40118035007e03cc5188a37145e28e43cb8a431a56287460d8d7713ee3454628925f1b0a0f94857822f14c609f47aa87ff12be56424fcc1f102b22ad4a118f130d320084058859d0c4a17444fc8e4105f238e45548e4d90ba4aea720c07b0a224b3271ccbf3015a02dc17c84ed091a130491385130faa1ffca0f92d710ca28c451b8d2b142258cc3b392c5286e382e5b08bd9077e559a4fcd4230042119c8b48fe313f12ad6a118f130d320084058859d00fa01e475e882305f202b45548ab5003a2b7c423884b10ba1f5408484c10cb2382c2764adf9d26231a55ad42300fa01e475e882319465352138c38504e12aa605680210b3a18942e884ed09ee034408f8ca31c9e13020acc1f128460084058859d183248b433086630a162aa4b1594f52bb601940ac8ab52c8e595c03993f30e9a0c4410c828b287607ec93c822528c61ffcaa74ab5a8460554a0c95f082b301e475e8158955307c455a8020950b2a1c57982d5978e2d845898bad050f09f48554257898213b20f8c1f10ca24d1ca11956510ed07c60f886e5284600842ce82d504ae58aca7a95db228254d4289850b257e11bc03286eb0dd2508c01080b102f24c6c03ac075050e1d3418894fa8a434b5c5548b4716062cec5a88b4321563144176c3e904f9095e0f886eb0dd20084058859d0b96189412b8ec1255a263c56f8adb2cb20bfc290425784ae211ca11882303e216748a095350a16144c37586e9150a535212bd42310461b9416a81f10b3a4504a9a846f257e142c28980b70042172c31280b10dd61ba43558bf302f2535406a80a71efa019442982870e5e507c4328a37145e284460d8d772c660bb496b8e3907fa0b8c11282570ed60ee4720835d2bb1390686b8b0324ea2d0a16ad4230e8a206c72a81f105a92a1606a957c85ab508c40d874510b60084058859d0b9645046249535014e144c03a82d503ee2a120f8c6eb0dd2508c75e81f1255938e64328a3913ee55cc5178d77183628dc5088a311a564b5c5fa957b16ee2d5439895e3167a469c5b88b071f0212747ab8deb0936593c6934e2386260ce26a4d30b035e231a644c3791ecd2ad62ce8e3b15690a16200828493f300644fc4a639d76212c46283af079e235a519c2ad0861287e6d38b508a430da486b4479837a3d5216ac85b05a911be22b8f16862f149c290870485ab1eec11e83170e921e0a107cbe70e662f620c8c4a908c105e63e0805309e1023e212842b240102061fe882311890086058941f0b3a508c010869318320644330850b01c248b466d808100f23f8c8bd815302f201cc145874d011e1bd445887d682ff2e4c5da8d4917b1023e0c880210b3a508c3498c190cc2142c0708cdb010206943928621245a3bfa040c191004216743498081011e508a040c02128461a4c2ce8c191d7a55540404077a0ba167403e851102fe01dc3ec8e4d01ae46fcaa0408fa45a5494b234081a8463af42338fe480430644a1182d501621674107802108f2020442e95570dea183c86f879710ca28dc508808f08de01ec6ba866b268e091c4fe87ff102a1e5c4328a311486556c51b89ad143a01542d792c907860a7404287f10fee2ddc5438bc7162623fc610857513364f2c59749fdacaa39bc4d7c3ff11ad11bea11819105aa167442e95570162405c95a8c191a0e45d446b869b0b8a3a6420a84190671023ea11819105aa167442e86f52aae183c02a808f00f635d49a3824716fe3f446109655166e2f643ff8e22811f508c0c882d50b3a) (ReplayFast.packedGroup 6 0x2a0c5778bcf216a2d7c182841997ee0f6e2c38a31145e276c6bb873d1f2230f482d42eda8463af4372802104e6131415d86ab14f22b9c55c8b9b172e2e7c5d28b5905ab0c144468bf7146228bc51c8d1d1486306c6bb89f71d4e1fe485583db093a241c07c83e90bc62b941aa4273a84609cc5e68beb1d7a2d9c446802117461a043728bb30b0e2b3c15d86ab05aa273c4f8905b1bd61c1438380f90ada396c753816d1acd0b5675e8b67060a1b94446802117462ecc2c3911f17ad09f644686810b0e28bc51c8d1d1aee27dc75387f92ccd09ce372937728461d1442d882304e621943c6827c84e70bb4a11885b00423af43558b9b174a2d64139888d10ca28bc51c8d1d1aee27dc75387f900421b945cb8ab915ce29e43a2882305761aac16a83db8bce3e0407c90131eaa42fa1c2c463147d0e0e398849885db508c5178d770e8a208c3558f9105ab123463542738e8a1e343d88d5b164d09762c38be1179e1274382870b1bd603e43418e5a832712740c993e484af1a0c7088de6821f064c0878e5a83ef593451741f190ca28e44fb8a2f1aee37ac07c80f7181224644cc80cb23460c5c23b41599f62055e24d897882a700845b7414d8f462dda081c85b0e8a25a2058d35910cd01de42d8aca80eb0144139402f87f6449cb0e4021805e1b540108cdb0c3a01d4052896e80eb508c2ce802f0daa1a4c330850b0042336c9168c190c3a01d4ab08073034a1bd439388b12a7101d6a11802f0daa336c010859d0d26306491681570c3a01d49ad807328ea06949f9872509be00bc36a859d28461a4c60c8fe30042187466d81a50e4e23341ed87250ace02c4a0f8bf3035a45ec330850b245a4cac64e8bf50266219c1c18a37143a41743ff90432c1d01d60178ddf004100bea1180210162167403a8481005e05340ac8bf303e20c4c06b82d5015a07dc03b807b02a62a143319205016a19ac2e181031b5209740294077802a3d944108077268d07de0108075090207c4a11814d01620bb20f8c0b1004201d40a68159005e120423e942303e2095c3ff81f700e62a143a68311051608640fd943b044a49e493e954e83ef01d40a681f1284607dc9ad425780ea05340f89423004211f424081f726b601cc82e8a8483e3508c010847d03ee055e03c955e829b00bc01080750902508c2ce86e50dd21bac0ab831301ae0054411904122663db405a865d029a3e54032402f84ae00bca118021016216741c2885d1abe182c300810303e200521c2c385016201d412b815908c60084a11802f05aa507c0568bf30902167420c87ff104200540c78153150a198c14e866b0b8636a420f805119ae00ec77f441fa8b228c45018a4314c658ca20cc3850162095c0ac8bf3005e508c20c841f1eca19ac7ac441f816201d4010825702b2508c01782d5283e12042ce818f02a62a14331829d0cd617243b24419a8460b5401080b10b3a189489980d1099e211c46388bf11ae0ffc20c841f002a04bc2888a08899f508c0588f5d0faa005432c80fd21fe212c4638467935e22fa1c2c0b100ea008412b9423005e1204176c82315be211c6be94fd2b890b5675e8cec84fb2b8c3eb425780ea0084a1186e9005e1bac00a8ebd01621b9413e825717e6507c4328a31148658cca7086ab147227dcab98a2f1aee306c411801b25ae55bc1fe82ed11ee0b52176ca87158a2f1c5a48b1317b22eb428b82ed21550b56ab796330b3a075416a835d25b90b56231873118c207f44328a311406329451c89f72ae628bc6bb8c1b14861484105828705e20b5411287f115b50b56240847d1a7a0b8c139953707090a1e3f88b3684af1ba43758015104600842ce885b0e8a312453380a704ae173a13ec02100ea508c374802f0dd60054240928b226618d40324257899e13843c0402fa846055c0fb802e842b2f6486e8b3683ef16742338e40805f02c4010807502ae05645f9848108fa508c2ce82571fc601cc056874d150a017ca0f8287005e09f43058e7313fa4a442e7848d09a61ffc0fb866b042a39fca2c42878b3a508c010807508fa095c0398fe302ae056405886251c9a21da13ec481150a0a74056818f17e616744328a31146e28bc5218d2b143a284460d8d772c6641743ff82d5044a00ec74c827d050e19ac10a838589c6173a143c03b25ae3dfc99e92c92af608bc5948add050e2c0210ac21507090b5696b925315b62a1c5798ac505a90e16139827505e60e12542d5832b8921de0568bf30902118c312928b1b520194028941f28b228c45018a432c6641743ff8877016e381c3358a639caa1cc43ae92d1151e3afa43bd459146234ac96b88771c162d2243bd459146e28445188a031f3a4b5c39893d90eba244c96883bf1d7d095e010807508fa5584a1141f190462b7a0accf132845055ea118075004211f437586e92abe21da03ad423004202c42ce81f102b219ac9a386991e26055caea8075003a035c2e8860b04ae2fcc12e8a63104201da531c2f9098205e212ec0d70626086c6f18e3307725574a2f42578b3a3af423392e880eb055c0f894230042167403a885d0c1647cc37a94b280eb00840ab95d5284607c40ac8f130d324d1c058859d04ae02b472082f900ea2aa40c78dbd0ffe298c27685c504b9298e5f9848d283e21945188a37145e290c5088c1b1aee298a12eca3f09e2)) (q (ReplayFast.packedGroup 6 0x508c40d804d27e6473c3a2819303f212e4151878122960d560fa87d683f32154010804d005a07e4465893e85ab115c25c4179937e1792049c35b1555020ea0f81f10126020c0bc907b2caa168c01094230a220b520bcc083012621744474153861e0ce2041c093284600842d181f1257a064c42e81571fc6119c04183ff02a612648f996550ffe2fcc961818f10ca28c451b8a2f148634ac50e8a11183658cc7708355007a12349f88f4919c205e474d850b01d206b4331866b0d52058c0c5818921fa4b5ca708a8f010a2a545e78bd925da2d441ae8d8520e20e0a1aac8651462290cb198a371422330c3b389f90eda0d5441f87310e761cf401d8a8715e650c4589827d1b4216e224cc85d004218dcaab41539fc621742d180210202107c6558d75139a12ea041c467284607c40c980930b4621740ab8fe3275a473c0d98cab091a12ec20f8b791d5e28dc50880830ffe2fcc46940838126168c0f8819310ba055ca118fe316aa024c42e81f10b46064c0ab9423275a06cc7f191cf08ce32ac25d841f00423abc51c8d55035e198c3358a310cd2142c354818913ee058c0a98b7906322dd4041849903b62ac45bf8b77111a0c1439889db0ffa1fec6e84499835e06cc97393170fad107e0808a8886ab2d846588b6282af005497d40938042508c3a18093098a3d6ca11874303e2008404984c50e8a064c0ab8b7c81271d0ca11809310421bac8ba8355109a44c21aac5111042008416acc1906324c6213ec7f92bae47aa139c3051e0a081c6e3863311b608d41f380f706a9055e42d93f310363b62049c0210e86064c233890f01260ffc7e892a12ca617347b44093a6ee119c01081930e862fcc4328a31148658cc51c89f7145e35dc60d8a371422330c16a85210b0e343c24c857329c2055c2e6868122fa556c7d9818f01060f042948c2d181209f47fa8231060a349c11a820701260d520abc0210e862fcc4328a31198658cc2c3849929c228bc6bb85731a1e28dc5088a3b147214840f880ad28461f1c31c8afd17b20e347d8854302ae239c60489b704e6450c24d85dd0ffe231c42492bd2586107a2eec3051e0a209a2a1c8092c310b560c9802114f22b9c55c8b9b172e2e945ac8a2b173e2e744468305031e1e443988ddd146228dc5178a391486276c5088c1b1aee27dc7d985430ed617742ec835507ce0b522a1c5930b2208d41198c0d1b8e43ac35a90db126e1d9c0e085430e15243e5b88b7916de161c5bf8b7716aa223447bc3051981126624c8bce88cf508c0c981f110b64fcc40d874508ce4a6a43bc1f50481209e3fa93068e87508c0f8874310ee211c42488bb104e1444a8287dc90ef508c0f8882710423aea413d5210e87508c3a18847226207c4a118cad03264d6a3b2d4110d511d0e0f89423195a064c8ba935a8dd7211c7ae46e99e5607b412346e5860a2d920fbc1f717c118d61ae86348d7323fc47d88e10c6603dc6c24397828a0e5a32ec74914bd15ce24e85728c6b0bf49a94633920e236c07b91a88ae71ad47c84521807a00e48a18abc8a2f1ebc3d88b2489c711c48d144e1958e3e9c59a42ed85da3a545c844d3973630445e3419383e200840c9802d213a134ca1144df803a4472269c745256d064e0f894231046064c56f885d26ed133e1ee92bf0406451c27642ed8f463a5a0c9c0210bae0bb40c984c51d7a51420fbc89717ce1ce40fb8bf687b72234182911e83270f6c2c382ed03e23adc05685d700420aec31c8bf310ca28c45178cc3148635dc6879633207e508c3e3882315be212496192bd083e126434087f116c22bcc8f58193071a1ad44834499a16a2d7c5e387311f89107e2eb858717e621945178d77207e28c4b198cc31a1e28dc50889ad14722bf45e78bd90e863fec7d88731071a324cb2688e7136e055c1399143091a126c27884ed0c66014459b83610a990f6e0108b9d00423ba21c6c6b9226d0bb60f8882684e71ae439885870bbe03dc3b58c0d08d6243a101d2bf27c507c637586e903e2005c6828015008a09cc0108203005909ce37586e903e2005c682801515e21b949d880210d563b0413992ad144a4a840108a2b002e005401f8023006a05662c38bf70f2e38a45188a37145e28e473c8cc3142235dc4fb895b062e379c82d8f911bd6432438380f9093a05b472d815904623f1a0acc49d17ee28dc5088a3119861e5c2c3873102b109ce0f886e90dd6005c682801514f5080e81382a3293107c61398021284607c40168203233e0b6646592d284e7508c0f88021005a080c8cf825d91962dfa12bc7450f72356a101c021005a1d1442a88230dd61ba437282dd05b24c0c15187dd0f6e4b6a0f8c6e526ee0bb4a118ebd0dca008413984c50d56107c0c9c2bb02ae1a040c9888d1ed6043e3408587146228bc51c8d1d198635dc4fb8ea71bce3e4482d903f0e0a1c1c29f810e8327161c5568b6317ee28c45178a39198635dc4fb8de71f22416c6f581930e0d055e2c38afd17c22a545698b6917ee1e5c1828a31146e28bc51c910107b6330c5088c1b1aee27dc26188391f22416c649849b18ba03dc07c825d21d6241c2b982030636095c5fb8a2f1aee3e4424d8587146e28443cb8c9320b6055c0f84203952a2bf45a8835d275e3e5c47d838d0406287a20fc2ed28463af4372802104e6131415d86ab1792) (ReplayFast.packedGroup 6 0x7dc1bc805125c6189431584d707720f349c4810305e2095420e410380421eec0748277047a040c1ff81b527e63ef4290c5fb148e35ec3f884e797762f1c8c08bac8207008464f939b095a15e408184f108c63ef479685fb1dc2291c4e2940089af09943dd812103ee0de402892e3024a1864233841d04aa1ae4218441da69a327c07e807327464772132c5ef06f218bc31581210c4a186409280510d6a2fcc19f8021083a10c413284211e5a2acc4328ee11462148466194012c661fc40158af317762f1c5d686ad02b110865f08bd917d62e945da8bcf1786377433686ad0841107601086d50d420cfc10d90fd117222dc1fe83ff083a327ca0684c1031a139c26b80650aca1414a1146d5886a1ae61ff8e2302151ad62f780210c321894315862f01d20ee41e68bf3296e18ce5188a2f148635dc2fd8bb5179e46045e145fb9e5a556a2f7c6190c4a18ac31780e90b9b2fcc9bb8ee10f92507c4328a2f1aee4a5c848904c89ab3cb43368bc2899f0c4c6f144c1a562119e03e807905e209dc69a843088270de40288f5309ea13cc0e6853308234e249f4806485bf091c03e8079098107de1bc80512c820b7c13b8429084e3c3c7a986190826218402883792c820b7c13b842702560bc44258de30676085c20884291e1e49a47a9841308ce327c30c810b003a07dc78b917e88cf18ac30c8849108e03f4430804100424ffc22884570d42135429c441386f2590402882df04ee109c09582f110960cec10b8de3108e21242098c9f01fa119c0204413895a15cc3c242df86f2212c19d82172c820f346f188471092014412a82df1a9e3d4c315841310b608f43bf93ff0b9a131420688d10871104e1bc884b0676085c2f742df86f2212c19d82172c820f641eb83cd1bc601440e881c7082610ac78785fb0262075c30c8633099e01f416f886100421bcc46244cfa10e211c81385790d6a13c42b084ce8d6b0f7431bd31d284518ce1bc9641108e0f5c1e690870efa133a2fdc051024a17ec11e877f204e15e427a45fb848e01f490485fb098313042f8c01d021517be1bc964107ae0f348438847048e0b7c267c7d7284507de1bc84c52c820f5c1e6884700a20bc42148427002a3c3c934812b1ea615e45f985f10c5613c4267886108c6008498e94510bde3cb40fb45cd86f20144020963d1e2a109c13b4573903a508a262c0fd0933071c78a446789524ffa210ca31145e28e46618d7713ee37e48cc870508c637a2202c5570ac61caa1cac09702e6307a139c0df06ee189c9a08134848716245e241578c0204040ab413d916a22dc0dc40858f124ed2041c08314a6021459c8be30e7221cc6864085a89a30545b192951641020e68e91bd20122cc201fc195204500d602384cc805f2fa4ad28be480472e9c1218bda8043020c0118021005a4e2ca114023a83e508c04186d50ae6549ca1185730042020c36a85dd080a00bc3e384c5121e0e544238849109659bc040846709321ffc45d85cd004645ec14e80350a361e5c43287970a424b5c0c787ff111a1f1c31c8a31146e290c4c08a1d1422021401f8a7d26e22d0c13e8f05077e244c91e892f12aa4284ac2403f8f2e1ffc51b8a1d010a28bc6bb8c1b142228c45218cc3031e343c139827c806b020c36a917b039602042ee8021271210dc21a82f305660ab4210836f2876309444d80e30371008e4468019002a005c95093b1007e008c01a87970b0e0c144328a31146e28bc521898113b6284460d8d770ff209f43fb873b0e7a255446d827300d60fa409e45cda84615cc0108ed7098912662628467111a020c36a80210bba00bc202890f01022314b1883e5239e28ac00a801725424ec401f8023006a1e5c2c3830510ca28c45178a4313b6306c13e873b0e7a236c07b8db72285119e04186d5004217740178405121e02041ca8849098a2d645368aad15c22d6ca338b630f2e2fdc5188a37145e330c5218a11183635dc4c7818f07fe072cb18917b0ffe0a741038f0508ce12641ab95cb05e610e224cc5cd11f61ae418488da88cf1a2c0bb955a872b008404186d50bba00bc202890f098a1f1c45f88c318ca12648ed87ff07ca473c2338587131e005400b92a117ee223401f8023006a1e5c1828a31146e28bc4a08a431302284460d8d770e761cf43fc827d0fee255413988db00d604f609e82810729131604186d50bba10140178021174a2f845b48bb516fe3f4446188c510921ffc411966f255a063c0e5917b098a0d5ca9944c5853a1e5c4328a3714223c141038a2f1aee306c5188d2b060a161c5698a9515fa173435c905716a24e2421b8bd905e61cc47108b36880b020c36a85a310ba3d040fc8157036606bc6948cab0cd21844926402f81061b54262802f07f6101457645dd90b63ab22e6c5290a56509a2b9c083119a55ba262cebd13fd12669d891db16e1119e51591db16dd101642488c287072c8c1b58b0686ab276c6c6834c83f33d041708e6e83e3161c1ae9393146228bc6618d2b1aee4d3c8188fb10ae60e346174193838e592a041c08310aa07c4010802d2846206c45f88cb0e8a4fcc026819321ea4b3c0fc85a30cc618041c188750f0507e60108083009a064c0f8802d28464fcc42a881b117e232c20291cf0e8a07e43db878307060d5453f43838632421c3eb41f98042020c42a81f1005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc312862f00a209949ad82032952525423d86610a6a13c2021c04106f201440988da3191202dc06e80cf0376071c07e8043024a023c02282df010e008422d826524110b7e0228043008232240e3805106f204c406e87bb047a00649544087a4121ef416f4045808201441bc8131019e03f464481c70086049404781bb01ba02dc2608da3008a12a422c845709aa021c3de84d6810f0104644805106f204c40678da30982037407e8043038e049404780450952116422b84d520a60064178848d037602dc8fd89c304ee159c19a83311a6a44ac16b83ad0fb20b7c6238897152e3e649bb87c91dc2161cb198953010e55e45b544d58042116c1328661258247ea047c605094e52ca021c0fd00824e5c26a80fd00a20de4020813101ba02dc2608da3011e008422d826500860bcc03285790a0613dc23185370cc2507c5f98ee10b0a468a021c4d5008201446d1837902620374010845b04ca033c26082771e5607b4021821b2936129469b93ff00c9135626080510f7612b427a857900ca10be10d82f31e55023e03e80411912071c1bc805109aa1ef4787808f085e470495844d5808232240dd805106f204c406e80b71b460b7e3e48bf305ba135416f44d78f1a0b7c3e482dd09ab21945188a2f099e330c6bb8413172e2e642ef919885bb2e8c5e08bb323d2104c35688e881fb010402883790262037405b80fd1f1a157c2aa878d0f761ef413284ef08c60b72267ca311472330c4fb84130e0e3cb45d242dda83e3b848d1858904d72f0c090c7f1177503f60208c89038e01441bc8131019e368c03981252bba01441bc80411912071c0928da30262033c26080fd0241049610b93d5002d04860288379008204c4081c0cf295103f6039801f0b4a20a4842860310ba216437b826b13864ffc3ad40ab894e1294039c6f300421be2020c103284603f408080ff00e604843de8265015613040ad837900a2133c26a84d705e20b741378c21042e0194020847b0a12129c092846089af327c20684ab079a0c3c1da828d052a0194020847b1ec1135608080ff06f21694020821727aa41d420644cf87fa327c25586ed099e4ad477a85a5082a3fbc02044cf8dda39ca260c37901b2106e0e68f52824b03f42d284a7020201cc09087bd04ca02ac0288847109e115426f84ef0aaa327c69a83fd18421bdc2be92ca820703f408080ff01560de402881250836129c2d284ef020614b4230874b2845040e055837902063d4c0e6841082070de406c811d0205106eadc8041042e4f5464f84ab09de15e49c48336824b03f408080ff00e602ac1bc8051024a04740e6841b193e104423d8041042e4f5220dc07d0836007c23d82471842019220dd5b92685049607e8d2f0242509423187bd00e60404132878d01560de40288f53016e0364081847b1136076c10b93d5193e106c770941f2642049446887c9086a21941e691a329c23664517883f0b12162c5238bc315822bac54093f52155049636c81248837217437693a7284503f6055837901fa49a406e9345038e1744b15810b0a6e133a07ec07302421ef4132878d015603a41bc805101fa48040dd81d105bf1f2416f8b9717462e646e5918085bf1f2416f8bc1176647a43568e0523010b7e4328a2f1aee139c9b28865147227dc5178d771462330c8a19181091a2f0c796917d1dd61c32132c02104d503f609087bd0f1a02ac074837900a203f40e38f5301b209942468ee1283e450c9bb42658366040c05b87bd0f1a03a4132889b08f613bc2b3857d05bd09960d98103036a1ef43c680e9003e049413284ef0ace0b7e95f85352b321f2416f8865146228bc6618d7708262e5c8c08b98882707dc26a85b885bf2e8c5e08bb3230237546fa4265803e03a41ee85832b321484a1741f78b12161c5d441258afa13bc2c18724824301cc0558051024a01ec08081c724d2048400f92aa824302ac1bc8125038e3d4c06c810100e6014403d81ad0366226c09089c309e60cc419a922708ae0ec46149422824b01cc05580e906f201440928f5303ee104c0e881cd1a36099464f84ab1f1a15842a9810b09ee006c4e18247043609dc032842f0836120446285cc84cb02ac20981f700e60de402882f11e5609dc10b82df01fe129c2fa85f91d35049603980ab06f2014406e80cf01b20474092889b024213cc253810a824b007c10b8d9f002e042c25592a88243226c23d938900ca0bcc260407381560de402887bb047a01cc64f84ad082613d406e80cf0aae34dc69d810a80e71eec1bc805125c602ac07e81b3038e01cc7a984a901b213d4279853302074e2472f806481570de4028862f0c56189430c82650f764b8c055807b0d6a0ee41e684d7271102ae028837904ca1eec11e8103024207dc092862b0c5e327c25680ab271218cc19f82550f0e213c6f14633a712234421d40ab84ca1eec02880ab0c6508f611e82f104ed135e07480fd00e64e8c25493ff0b52135a35ac12104ca1eec0fb837900a24b8c092833f08ce327c07e81b300e64e8c21884a904aa1e1a319c4ad0bdf15e427840ab824209943dd837900a24b8c30c86250c5618bc23d853700820c4c05780ab06720f741dc83cd01d2199c26b41038c321894090862b0c5e03a41bc802102060cfc290c3b9079a135e3198521083b2f647d18bea8207186413287bb0242) (q (ReplayFast.packedGroup 6 0x2b7629687d4829305243334adb83a218ac6444acf818e082c1ac82fd1c4a32f46984acb974e19dc5e24ac78d822f0a55cc4af26f64f8255ac22f1d992ac65868b29170a2e5c55d8bac955b2f643d38b3684e3233409c407580ea09c2156c2ad05e9115622a801f299d2aa665088ea807b54d4a0d8666807320fc01e80390bd12a261828b5a950b037c032487390e628c253fc6b11e6e27f48ef4a7b996e306c47585db1fe529de6728ff294cf460c648918694c74d1cb154a2b840a00248d3832302e63f72512cb8100422dca21fc8dd211610fc2dd4a239af6436250fc7a910c9282637786ed26b500ee01c803b24bd27fe425888093fb229c16688aa939b1ee40ee49c390aa476c4648c6526b61b7c95949af86e2233c442499988e22c224c7c8051159105e19c926f082d260e402878492f3183425787b71cae254e7c69208927f32dc4c88988923319b4487ce1f11d3357476248d390b2232c63292b526b60ffc3778fbe83f31b6c0fc48bb864e0c8c0b982ab0795225e18b85b6911f0d8411790028f3f210c41f879f1c42229460e4873912a288a35fc361145e306c1178f9707ce0fa41828d770d7e573453b419f945e306c1178361146e28443cf876910820d441a6819f0e761db483b8d7711da399c07980f721d6236c7c48f8690df163c3608fa50bc2111c27f4829a0d6209e72d87068f1319b42c48cc88e7f214439f46f98d7e1e5c2c78dbb092e398c36186f88f0b461c36090008eff163c44886c11cd51dae4f989c521c91d6e117835905fa03cc6d887439c1e497a39fc3fb07611ca62c8873f13b519462e5865108c11c8e2e885371d851c0630884af0c091be607b8c5d0eda1dac40490488de7062c35346eb8a6614dc39446e98d3a3c0a36acba70d022fba35cc30516d11ad642f85f9036a39122a4c8910a92229a327c8591c5518de9fb85d08c674e7c21845f58fe22f0a2f7d32f0f0d177e42c8ccd03a21c6c03d886e8b9b212caa545b5a6f2173a2d5c8cf0c52259a2c1c18b0e9614dc229864f00c915e61b696148a8f222c0058095255e24a42a384fe8aa7221c40287990aa61adc41f8e6a8ae706d40994553a43635aa139c59b10b2189c1398bf919aa47fc290c5370d49140e30f896e89e3017c35244e79cba2c4a26bd02517dd135694689ce89a72eac5da86711751133e42685a90b56303c11d89e8898b2dfc3388b7289832e6c26985b6895b1adc6a08c911f2112963608f90890741b401081f7890607dc5cb4499a2d616ec24acb9308e22f62241c1f71c91119e36e86130c01116e496811a88b308f4241807b130d10be9908bef18c6229a213c22f092a201c3b64421a1aa4ae41d843ad8da615ec39142f1910e227c28f816926a90b7e111898685bb19ac8f24275aa8e019212acb5f1c3e2d5a11ec60d0b36216457c8d24844701ec0da84832701028e2cd88590ba24f5c051801d1a4a56a43014221947e37ccb0341318fe630c2094c491092a302a092cbc9177230dc57f8bd0819f3cb45e18bcf0cda2e92047c6d9272d010e1119096808306d4039401984ee09d41798220802b010c31281250082011402883790f7608f431580190626033c26280151e2a12b4101812904ee04c41e69087011e014402287bb06f208f400c80cf098a15cc00a413186f200640678e228253109c19c401985ba0494032804506f201443dd92e30252006425494a8825311eca54401985ba0494032804506f201443dd92e3047a0104a5480190932010c09482dd024a019402880450f761894315820306f208f4317874700320644424878702620cd412a843108760ffc4684131824a01141bc80510f764b8c6b48636824b01143dd842e810f213c4288460808b011405b83790082010c317862b0c4a18640288f15037604c404381fd17e604945f08bd917d62e945e7842110ca1cc40108a3918c251144fb85b50e0d0496021862f17e618ac30c81250042507c9bb87c910ca28bc65b89832c6504961bc8045016e010c3178bf30c56010431286191e2a06ec3e4941f10ca28e44fb812482631e3413287c9283e219451c89f7024a2e945da8bc30cda3652092cf2d0e0e1fc47e7401988f6006425285ee810f01041bc8f15067e109c7954045808a010c312862f0c3218ac0438bf31dc2507c9bb87c90b0e2194b198a31146e28bc6618a11196e35dc2dc86810e022f645f78c63252e3c346a1408780861864312862b0c5e00845f987c9010e2fac5d288651b22104a043c7c917e62acc4328a311986104c76b404580861864312862b0c5e0114246808717e60084770941f26ee1f244328587146228bc6618d770b723e443409444808b0b74098804500fa010c30c86250c5618bc028812485bb01041bc80d9039a3c52098c05100f2010c30c86250c5618bc092c12501fa0494172808717e60084770941f26ee1f2443285872c6628c451b91a31986287423185b909e21a042b38c63106d03f61bc80510dd209da022c0430c321894315862f06f20144022801505e203f4092c265010d03f600a827722560b5c101808f8fb2508a022c0430c5e0114047826526b60104028837902560bc423383351e55023e02186190c4a18ac3178086808b01441bc812500861864312862b0c5e04a42088045010f1f245f982dd10ca28c42678cc308263eaa022c62b0c32) (ReplayFast.packedGroup 6 0x15d44f989f113ea27144ec8a1d275e16dc622864308ca11b400688db136e130447d45a78d6219b43b54255912219b43588b0921ca27046618cb713e23ff46f782551c7e2e3a165c6b10cda22442cd8585109a0dec2f589c1196e264432184f90596023665e808d0bda4552165c6b11122229c74382ca89fb2d145a08b3f16a61ac448c8b4889831ecc3f282a7101613fa17bcb3d0b3604e417b85a30b0a2e045b78b0716e619b45df42f783062dd2133c3eb21c1060e309956f119e0bdc42c888106f633d42d385a5109a1f0c0c185f30db2099c9ad41838b4e041430281830eea0b6e16d942285ef01ec0e586dd2675099e869881f2845060e03d84c08273166c2d185a5197a161442681390306099c38182f70c2607e436d9315259e4414adb42f78b46166c4268585197a04e40c182670e06166c2d180cf197a161417b84fd148e4ad45bf8a0110591c0e46488b7019e1c0c5238b7f105a3ddc27e482d95365392381c8c905ed17ae2dc85b7018e266458942f7967a271406782f6897722545e142f798962dba133c1830272166c2d1858510b2099c3768fbf274e232427e4267830604e42cd85a30b4e169465e8585109a216425d82671f7e231c17b8605020a3a8c9858a1710e22dbc5838b3d198e2dca17bc8c900aa21e443a85eb105a1c0c5c8963d03ea09e417b87db00c61452381c70316dd17ae464882309fb2dfc06784fc84cf04e465e8851109a21642f586ef26b622e4460887d11023dec133838091731b6c2cd81390306168c37786ab0b0a22d406782db117213f697884fd1dcd22e658d8b51179e25b45d244fd924e50f216dccbd05224d8a14dc82110464d6a0c1c859030631ac823829b043f169c2d2884d0be61bbc45a90d2830732f44268183116e087c11d9308843f060c45b821f1192168c2cd80cf117204e42d38cbd0b0a4b5416d8a010806130625b81050c090b6e6be8a9b29ca291c4e284c1167a21c427e8ed7211a2c1a10fc84d10b221d42f6878083074e0ca114139919604e462d88cb0b36168c65e88510b0a213442c818316761aac2f586ef0dda21f4755935b0f1a0d5c1bd8c6507fa23043ff82db1ef607f410f897117422c5c5a682fd0f11087e5878bbd17322e1c5a2821f165525c697a889512e20bf46474971912a19b44b88b050e720bf463349719382272c667899112e22dec4948e25026e0edc96b4b3b90b2232c7df83ff07fa4d6c95a8ee50b36316c0c185a30b0a35cc96b8c471282270459d92f5193e3c8c872942a96772cec5d04c6793b6250450689c11c424f6458090e51655316e46585a7197a21648ed8fb50c261b6c8c5925718cd060e46585a30b0a21645e48bb9168e30dc17e8c5b141231940c18bcb1be22cb262dc8cb1f7e2f3495a8c5a88e711cc5d34c8f964e2e846f88b9e977f1ac44b6487190e22cf259dcb17177e43945a64b05962a2ef45e48fff169517be11d8c8e89fb2d745ac8b0521ca2cea189c31327a617ba27dc4fd09f536963a2919f0bba06dc7ba80729b47124c2634da196561b0459c4cdb87d6336a577caef1731367e5dd858917393666421883f0b1e2e1c5958b0f1b4a2ef26c8d5eb174d36366238d7313b535f65dd8b8716562d145878acf17312ac65588b42816b02d4a544d7587fe10da6b9d37d16ca22645df424384862e9a618cc311629359e1ba83389abb2ebc3608bbc929b25345dd4a658c2e1edc2578a650ac61ad269fc8551196499209cc1391a7e31ac6a8c3ff26b5353e4458a4313b2227c32383b9026e0eca699c27f1a66359269ec1d10c561cb24ccc999161517be2f7878088f31c1c23c87049a6f15748064d3581e60d7c6f58e0f1fe534c607987849a531ab473a4d1592a648242fe860500f64cda069c0d329511b8636f86e09a0b158c0394c6798ce1812676c18119cb10d421d82d305e91b86370935a82f305e44ca49e9803e1d244f44ce1a01a15743eb42378e621cdc11b4cdd861e0ed266dc30521ce3e5a66bc84d19931f5c2ae87da998320747af4cbd8b4e1694a544cb18a6e1742656c0db0316173a239c66d178907966b9919a813b1cc423584730056283c2c488911a86201451a89932bc6229c0f28a5113b224a4321809d0a8a23844da87df09fd32ae4f989f1138a290c24c925d22dd329635885f515d9328e40a8b92921f2e344878bd2993f1f7c5dd440b876a0ebc0d7840a825b04b48fd4c9196da39d45bc4c89900a4722638cb71167a37fc583496d9b7e330c4f8896c8ed71dac70f4c6b9a7e3efc9b686ef26b52dee5878b1518d62c5a493cb7916e62dec39c82fd112a249a635c2fd22a1312e6df8b06987b0bf449340d581aa52a2618c02d173e2ef4a058dfc8adf1af42b74c21a45a46ea60fc889059510be2178be098332e9c5cd8b99248a4a3a608c5a919b9303e14a962697eb20641f688a897d31cec80a4bcd87fe0ff49ad4b91a75201e46a84b678dba45ca11fc749047e3dec3c14b4f8e8e12d4a8886d90d6b421435a9510966b069c3924b2381be1a7c2e74b19a6b6090493d4afb9896391257cc85118e12bc63d18bba95df1ac45cd4aed97b62f1c3588bba95d3212c19b4ae787f20eba4c2c81d130909663c082590f152b961fc935a95c70bb44324adf9f46534c434427586da3e0c9c48274957b2af45748a7d176a2edc5ad867b1751))) (q (q (ReplayFast.packedGroup 6 0x19440518aa30ee212d494280a710a53a5e3b884b51d2b558c4294e938b36184c42c82890c061b74743c9872c1a12142e84e858c26216488a956e850f0a1c59746518ca255ba73dc7452a2d342e0c383b293871b6c7398d0b267520264048e7a91932324a1189c32431399e46088bf08021b82464ce67119239fa740c22f24e63882733cb7707fa1b847334e7f956e2f6273bcc6914be2be405493a123ed399e57794229cc70fec5bf4e5586b20d7c58141cb8396393621a843907ae0bd2724d4e111420ac4a5d42dd88c60b72361c58f0d8603c42f14d8d860a3632722c537241d390e11a8f969c8319f479d48dfa652237a71cc58f180935d642f8d749c671624238919085a70b4c9ad4e2b8dce1b8c9ad4e199c32364a712c69d1d8503fe42f8c01210a17f408080ff15f5300642f884d180232f2711c4810ba1385636592429c27033c61c4e119c2206b45df4e11ab3e06b40ad4e0f909243b26bac609096e17f26abc1cb1ae921be5178d77146227642c7886f216e002c70a48179aae205c8b04e0b832e070a67bc86519ee48f2703c35d05fa45226d2d3831b49345642b861720d212bc4678d1500a60dec8aa4cf38c3e33ca522c5ed0c9f29143274e058dea035a6fac62724b137ce3118fd69bdf1edc2d184fc9bd3558c778492d81da02ec08bc5bb125a045a6efc8cf234933fe3648cfe9bab12bc2d186d12a21310e3cd8c4310823882694c66d1a513746358866d0b121e3c6448a53138a02742db4ae195c22da26e5c62711051d8e420876306a116ce10285b32151371eaac8b689b7b14ac92a4db19aee32dc1c6883b1e6d2b8653685890cda16e4445889f02e616dc2948ae1055623ec4d8892f0c8611043f0806d8b12222c32386430a8e050c03684fe9b171b7408087009afb1a2c0628cd29ae71a2429489709abf1fec4a58c2e9aa31af40cb87069a931af491545b3907620fc42185b29a731d1c3a4889a9a13233469e4ccf836a4eda663d1850c1a01ca65dc0e510a5116e22d85b8993f15d45e748bd8f2222f2647d5e31fed31ae4438fd48adf221c2b74af78d6e2bda532ca6517dd104e2d7841298cf21047ed44eb8bae13aa60fc8a1183d0e56013839498b71adc9434c4b80425652620c0211b152b8e4318ae2987f06c46a44407aac6101a580c5a5160100f6428803c97eb224c5fa44cf8b46133a26fc5a509bd039e0a880e697f732f4a9e45df8b3a177a165c31105952d3e2d28b4e94c7167453145438f1e150a259c5a9096505ee010817a8b43166c6af41619036384a072c59f01c9035e06b94a88297052ca54415182a252a2068c0d12951029e05394a8816702cca5440a9815252a2072c5a12951029605294a8815f02bca544091812252a200ec01d01c9056e00e815a82bf00740b04107803a041a00dc01b02bd2efe00d815a9743006c0b0410580360412085c01b02152e4625586190c092dee2bd84ab09d92d4e631885d0ffe3c2446086db11ad2d362c4867508da39e235fc8990d7d2cee5d2888b173110be26b842e962f2fbc5f08bc317261dfc5da4b05816e45aa580cf8f0bf92bbe465885518ca22fc46188211aa12bb661f810689d7561c2f18dbb09d5232646488551f7e230441186e0953f2a7c56a94a895d7502c5cf4ad997de2da45da8b371a6a2c6a48cc43b123210d256bc3e508692aee5f78c6319762fda550ca2118ad2a068308eed11a924de6ad89368adf2fdc71e8a31145e1aec5218cb7219615ba532c805179e51145da8b931fbe481c7404a3d94f2488468749fb9a122b5c5b4401793f6005a500c587188221a24fdc29118ad272e50b93bf18d926662c38d1092e3161c73b886892db0c54a43496983a218ac3924937a6b620744b4492787e23ce445641c19f2237e4383870512b6070429f8937133e128248cc2d3273d043e517810f196e27f247ec48d08fe118245cc7ff11f9194646790388bbf036c34d85ce8ae721641be81d10e3615cc2ef464f80ae455c2cd86510c9d22dea8593468f2b0bf439883590f2a4072438c3cd1ad24c349cf843a904f1adc4e08cc3138a32dc68889f11d4e3b4c4fe882683eb215c3a2881b18ca0a8c3ee878103ea452a416c3fb08691f9631787b711091c86313888081ff03fc9d1465186ee186c8ff82730e42390a283c61b06fa215c441876f0b4e141c999951727a628f401986508edf27ec3b880ff21090dd61ba859d17f2189c06e91ff109652b43b7833a8ed7183442c90210e07220c1bd88d48dcb213c75089fa803327a400c45ed8c4e17ae1bf91548b4f168c30d8101232d13f65328d3a8983213c189c311062512ee3728305293d0bde42b91ee85970dd45fd41bf8306008444441839d9212ec5f3408d811a55bc81c8139919e1f22046c1830f92166c09c808d174e168c27e8bc5163a439466189f108e62e542ba8705209a135a046c5a30b36060c04681bf0ffe3b1c0678b9911222bbc2c2884d29ee27c412ac9d91d0906fe5cc889115de033c69c94f6811b168c2cd813909fa0bdc0c18255161e033c2d18b870aea2bac5608a810b0a36fc4e089c7198631e450e89f10e0a1c3435e86bb037e0b2c595837b011a2bb45de878f100a350c098902b106d0b2e55d8bba84ab161465e85a30b3604e427e82f703060b2c358866d1122076c12a85a715422b645308b011c3e) (ReplayFast.packedGroup 6 0xfacae78ab704f6338269bc00325a6233c090861f1302290c18d8357110a220442383eb2b9e09ec5478ab70cd61f6c3eb8e0f2c2634da795c31b1caa43424f5c35b0d0f501447540038fe2000a158c06b0289000e5bb8bc70006290c44683bf1142227c343838919521f2c4c08bd3150e2f743f087f9215624bc4aa83bf0712227463783eb14a60664ae7897725ca08cc11a828080072284090831b10ae2f1c1f589cd00063aec3b589eb1c322eb2090ca4302423b5c3f89165178d048676b87f125a604840168d2b06363cac3dc82b09e573334741ce8316250486791812098e70df46394e47819e391a791c7f1173a290c1df916e85871d54161411983860462221c44320f13c5e33e8cfa8d4f018c02f86a6889b11143218f910a3a11342a284a188ee402c250419d985a147c294819d0b7904b64328a311986311473c93af21f503f63de805101fa01f40964f13941e0882787cad501ad3aa64678cfc9d3746849ad4e7786c22ce218ec31d1d51134618c84d098ab055462a456d8ada1abc38243bd877a56126dac74b0a2606446254db3844e0d42549c6251525367e72b857f036a0412652c3f7290a142cb0e4aff9986290c91e883b275d2bce03380730cc12a7639b89af861625023bcc8e511fe24d4470844103390f2e3fa83ca8293195c0c581870292144c05a46a38d26055436b8db4823705bc0b9811a8bf703442e845f5803e1d342ae42b7856e061c03243ad8f06448412042158fe2025e4a68b131c022eb201cd56f2792025c88b88cf1bbe26bc01681f7075a3c54770937729c200e4104c94d0d8217d201cc30527920fac9bb803917b22f847428db280730c143c688eb13a2294c5288a051af6283c52189d91b0200e43f88af317762f4c13e86770c8e20147828be90282236a04bd3c90d461e343db802d1e2a3b843e480cf0bf61de447794230f8e025c016831b0fe22bcc5dd8bd3165e2b145438d9f100a322c45383b914a62944a3c89c5141e290c4ec80b720ee1fdc32386430ff216f417884411fc1025e54a8b3717b22f0c5f08e85085e16243988a5314a228144e28a0f132602744ec821513f241dc2de86470c861fcc10484470a8a025c54e48ef994a1f223bcc61710b2213c42895631dea129c30181b50dee3dd4a1145fb8d461e343db8f15279200b457f80b71dc200b406793c91e2a508c7cc81f706e217eca3c833f109e0bec187926f2ad61f6c528911f09f227643218bba8bf70ee41e6956b264e294452185fa8d470dc49e48e2728463c54351884b10ae00b4770937703ee3e643bc8b1f0c5e221457f80b728f20f34215956b11de04ba57fcf992c663c4c57f46a39e2a0dc47139423110618bc351802d1dc22c7c0fb87799f324ddc3e493c91bd6273c6bd8cc314a6104cab58e3f1d351a8e1b888830c5e389ca1193c91dd239dc52989c51af63c3c3ff87790d4650ca3bcca531af61d141b88f17009a3bfc63492630b0a1e1c56c848d0ef13c5e06781f727923c4c05b947907720f346458ad89e27033c0fb8a53138a16e47704f0f9dd21d141b888830c5e389c3c08783091a498c0458eff016e07dc7cc80cf0bc216e45cb4e779dd21d141b888830c5e3c547138f0f0ffe1e0c9318e769e1f3c4c7874f15a64201344fd4f13a7923e640268c1529c13c3e45393c8935f18a44d74f0da5ae501a784cf4b172d338667087da989b37e42318705189a3e42781ccbd10a53bfe016865718d13bae4b6885289fb1edc2cd84fc9dd33cccab14d7186ee00b453180dd1ae243c2773c9b109fe4aba743c59b0c1a21649c08603036a3a1a696c795141921c606885ce875b18a4696884b06e2326498683cd10e249bca3c8cdd15ce074407191d326b61a4c1d64ed9835e2efa764c30f1eee2a7a15acccd06fa074421c843528120ad4032818b030e1cb462f84e900ad3b1e4678ffc8abb1f5c3ed855d0a29302e7bd883081e301f403c86fa81db03c40768c0a89ab13547c84ec196e6163c5b84ebd81ae0ce275dc37d1b953ade42787490e8e035c32e4e458b3618347618e450ba12a5e1b88a969d5f27046bb91869d5b1d1c3a480d6858f0b1c8c34ea18b1e0d6c17e920c9d3702dc187808a9d33187c88a480197c220045f34e938c3e584c4414e8598c62f825f8cbf110ce28bc65b94e1212e219c5178cb7182a4f1a144c6130b4a216414486030dba5832741c3bf220d39be88789f29c4b1d146f4431390b21d1477895630626144c25a8033010d385e06980b498b3316422f86630cce344e2ad935a98b3055462c423980fa08e46894a9386de2a4a512c6ad0d6e289252cc0cd00122962641cc891c2e350a552c89110161b1465c477181e6123490192e48d3f19c455244678e92214a22cc85d1cde23042008a08814f166c32886131d0a029c22c87110d3a1a7c6929381124a3a0c2e844599d0a166c328885923ca423c22c8451090a0184942889b047a119c9d9877104ae508a3b8d1e508b2114484786511d0a12140309285113608f405388c92792233c692885923ca11441c08c830ee239242cd86132a2d1166328908f0b36184c42c82890c061b744c340a78b3619443098859014e0a2430186dd1d26261c71240a7a042029c2cd86131fcd029e30990211d0a166c32888c9014e114422c87b90ee2545c1f040a790b2184c8108e850b36)) (q (ReplayFast.packedGroup 6 0x28745b48b5b16422d6476989991ae61ec447389bd0aee34844548d2322b21ffc5b18b650e8a121c9cc4d2187ca2294821843099c321a45178cb711d633844554d15880a1aac36986d726b634547de8bef15522da41e683f705263be268ac36f0da61b5c9ad862b03a2480402386ab2b5a101400a904d110e21a45178cb711d622ac67083cd259133861f28869146e23b4655843116b62c845ac82e503fe1ec41a58250964f1ec45934cab87ee3be4167843097cb0e5c4348a31198628f46b9817782ee4d52549cc9b28a910161b08be4821f221c087432f8432040a085c57d0d2a1c92057c1d11a5e0374a2a8a9307ae06d42f8939d021602ba169c1d12ac6212c1b78cab117e04bc202832f05a5333e274872a86eb558c428862506e932b63c68ee926b132ae425909923b617c264dd56310a20dd606e837498f71a9c67242d3909623348ed843b05a610d2569c1d106de1c9c5698d3d0db215f49ad93891b5d3196423884d066e2b0c10e4c2f8db21b749ad4bed8e92217c2578d9d0f0d2f9600a828697bf34e432e406980d246625e0cd9b19cd03fe3dd84af0c3203fa5d9c7b71dda345257ec85d079a0c3c772937314112b4e36e8ed0958b2b4c3f88ac4958f0c1c951419d872e1b1436388671462290c8b782ab0cee28bc65b89d9111630240ce923d158d06761cb89310b122764661819c958f0e5c15585891cf2334c2948173185a0f2456386c70d8a3022563c647071622aa560c61525e519d61cb8d7720b603dc65b8999115627f41a38e0c86570e5c2f08d79139e19d46618d2b06552ace5f58bb5174a2fbc4a38a0094b32d645b4916f16b927966e38a9b1f95278e5d68dcf1625270e14a828d02a2051c284806492ab311407b8eae928f2b1c5da4945936e13fa13bc42904ee09e411d933e9267387c40a44d5819e2ed47e68ba5092a1352497d1d916fe24768ec92d28d132dfc4458b72806f1a247d74025872e009401b8c2e922b23344e148df9126420a0c9c05106f2074456d9201036a06cc46f82f3032523ce0a58064911b19dc6fc47cb86f22452346c68d0d9349f410b80e48d1b037493e821b273918fe4698ab68b631624655452188fa172a20cc4b505110fb6432866d0b1236e21cbc7cb15f90dd623e85d086d31d1425a878b0bfa333c30143298a0a1f62162c6c90d8a2ea2161c2bf05d50ac65e18f2f1769092e00283671cd90846ab1827483d31d2c28990a71b55077e1b68d68833718744248d2082eb23cc517416b86fe037487891ff06ea05162e88cad0a41027e3088dd4807704a46a3400582421f2c4c08d2b148622341df82ff113e1f843fc852b0fe2027c2d781450cfa001475c8329004e2394481891d12ba29641b48bd6800b05144c08a43077e00ec3f0888d0ff2227c29587cb0cfa00a4481895d058a18fc4a387f105fe276c161800517b5051604f85af148622341df803b113e14ac3fc87cb1a560c6c0a28175005205ac12483671ffa092c37e89e282d705140ba8a430fe222341df889f0ff21f844c0816a828b0484559409f94861f2c090819b152200ec5d1827d12aa24bc446923d17da3c8c1df889f130234ac17f8005013e0ca42d880c1028a276c0f4839283373c8c521803b0fe222343fc83bf0fc2227c4c0817505622e9c002816b813e05ac8f182c503be458c4ac409f8052290c3f8888d077e227c29587f90fc21f2c4c082ff11ca240c4a28935128e25744ed8211058a027c0cd42b182ea00a452187f1111a0efc44f852b0ff21f843e589811a560bfc91e827d120624bc4aa8947058a05141928367042200240cdc1df2b110516521888d247a0efc44f898105fe16c406089db028a066c1584175948622341df803b113e14ac3fc87e10f96260469582ff06363ae41948369004e05d44728903126a24744ae8a590b6203044ed82b1295e07a61f683ef03d20e5a158d5cf238a0ac40f442c5911a0efc17f839323c60b1414f403b80764b4a0fcc8cd18ca1a32040c6db119a020201dc1210076338446681f90db61f845f28081810210620fcc7e1007633840908be50bba07e45ef45dd919a216c40d88be83f300ec090802117822ecc2c7888d05fe24cc4ed403b99c223343f0835d03f21b8455b85dd083200ea346c8cd117e476c41095548833233442e92b523b64d6a01dcd2b05fe326c4468a430ff21f2c1df889f0a56092c02e89e5064a31ec67086fd004200ec560868d17522ef406086350e7642e44a2403b877e34ac4468a430ff2227c125898105fe326c29587cb11ca2474192890312ba45bc52c8cd9021a23fc63d8869145e306c6bb803b1c1e276c0f088e12b0a1cec31e958683f32adc1fe82bb00fa34ac1df82ff111a290c670835d1936233401087cb1046467c0408c6503f21aac424889f1a6e19dca058419175134de0108981148622341df82ff113e19ac69b900d21ae3b5a71acb9d0cee2eea45fc8c1117e0ff43704ce18042290c6704aaf8fe22aba707c63f2052077c8f14d378fb21f5413d88471c6a0e42090c121148625bc4648ce18fe22f1c7d48bba928b0aa44a282c2800725bc0018a43077e33845e2916f174d33864b78a431192391a4b7c00300424132090d04d0007000c96988cf0242187c4b7888106f607724b7c0030242187c69583bf05fe34dc19280b712de260442388490ba2) (ReplayFast.packedGroup 6 0x14c4614866b0b0a0ee44348a31148602bc18280aa815f290c4ed889f041d02160ce80850c4a298c1eb8a92810b06740578405002a0dbc08684c3279221a45188a2f198632dc0428889053a55c475280cb0e520d1c9448b9a868f0e5c5628cb71836448c7698d7726a626642c38d0f0e821ce4473890b134a15ec47040cb9d4a55c44448d77196e210c68883471736032c5e7434790861adc6a083470bc5032e1cb8ac506120c1c4218ed3021a0c6c687868b22b20fc41a389071812179448b80cb087d0a764448869147227dc5178a311486347414e8391060a11cc055c3b9079a227c5b4408590d228e44fb8a311486347451784c3010a0ee49c483cd0a1641cc055829d113e1ae41c840aba0e621a451889810cd6566c18283eb15520e4c35581370cc902164348a3913ee28bc65b8d1d0986148c0428b9717362e9414e86b71b26221c455959b07ca0c3c62a8e3f2bde0ec461094b5015611ec51f4085958a0e5c2618869147227dc5178d77183632dc5188cc3063611ccab885871a1e021441e8887186a41cca2292970cfe1a0c6d8892701ee149c06585bb12b61634483899711f61fd423b458d861e315429d8ecf26b606ec6554527958a0e5c48b891b120e24ec85640858986148c2398527016e021419c4527aae221a45178999196e3b4c5188cc31a1e161c6bb84c30b76149c2c682fb060a566c62a859905760fc44fe935b11521aac28887ff18da30822ccc397158a0c24183890b18122b1c21f846b1ca116361cb8ac510d228bc4cc8cb71da628c46618d0f0b0e35dc60d912326a6110c48388e71812265c4d2847721261cc42bdc0f70b31148e4348a3913ee3474517866b053a11ce4348a31198621ec1c8883b20e6334c187929287232b141cb8869145e306c65b8a311486330c8a4912307222eac5e78a83133235cc44f95e128290e461cb8ac510d228bc65b8c1b2246452451c89f7146241ac483890b1812265c490839114fa2ca4222858d211603ec6d94445998616dc88f84431d650e461cb8ac510d228bc65b8c1b2246452451c89f720d6241c4cb8a3119864d4c8d585871a1e37e435b84450a4619d423b429d996e2e5c5cd8ba51b621adc44381e8810b0cfc18780852ac507a656289fd1d4e20a20f3cb5d16b22b845af419d815e101400a84c3033a0f5c0f386251525079e1b7810d053a07a41598d68833b02bc7cc8405002a0434261819d053a07a41e6830f05ea0fdc16783ae833b101400a862501ba431c64d8a9303ce4b2c1dc93c9090217442ea884d0cd614c4a42819c83d33e641b78869146228bc5218cb703d10a761cb8ac510d228e44fb8a2f1aee28c44ec8cc303ee3e6414e8a9916722f445e28473174e2edc5b581c19e620e3435f81c0853b2b141cb8a3913ee28bc65b8f9b155222ac45389fd2bea2d745ad8b5907e6202c40188e723a226dc43741e990c64c8446893c9155222ac1f2843307720f3452c41e7880a00541b7862501ba431c64d8a9306764b2c1dc91bf279212042e885d5109a19ac63a819dab46294c5288d1d1486219cadd9356815f101400a84c303a218ac0f3839100c614642be829d12d21aac07882f5033a326c057419da6420dbc18d8869145e07a465b8389079a15ec218819d07ca22ac565457b872e2b144348a2f196e4c845e18b37176a2fbc9a58ed313fa1ec4552919d212a21ba0cec869145e32dc51889d91486330c990819c853b0e442be851903ce4c8431581d1080a00541b7831b0986218c335869d0a6e21a45188a2f03d2330c52189d9196e0e2414e84ed091a2acc0cec89f033a15ec0bb8b268af71ec45944177872e343c0bb419da64206742bd429d871221a45178cb71462276466193210f1a15ec0ce829d176906761cb81f719f6067453c8f0917324d540b48646833b0e5c5628cfb17ca29f45d49355246a05a40ce89288af70e5c54c8bef174e2edc0bb8cfa890f2ed46c78ba4872318ac9c48a9303ce0744202836f27924ddc14ec869145e28c4661932103ee3b841358ac51a1e32dc7698d770d82461c33a80e917b22c1409741e9945e32dc5188a4319864c8455e829d03d203a409780b7072236448c18b988723306c65b8d0f13320e445ae916b16d10e4656283971da60c144759123128e241c13e429d872e290c9908a99178a2fbc5d38b6b0cee45bc3fb89710ff21fc418283c308863fa20f4cd7718363fcc8c38b5c83cf18ac0e88d15021656b437e840510d228bc65b8c1b03d227ec0f393c91da62a248a441e983a23454315829d002a101437e95ad02164e241c8935b0af61c9433588691462330c1b78487016e07a45da8de71749121e187833f025e49bca0683b483d346549ad8ab70a223d8c0f4960b296a19a21c8d389031e079c1878c5483cf2b141cb8869145e32dc5188a43198627ec0f38b6916d62d6c5368b59246a26646b98c092bc248ca0f3c397158a306c65b89810c720dbc18293c91fe6448c1f5900303ce305214ec62b03a23454202836f00f24804023836f03a218ac0859389195656b437e8015098627ec9e48397158a0dbc9c48cab057621a45178c1b196e28c44c0863919c2121c1828ff320060fac60a914903cf03a464b9153025e24040388a7b01b224d44ae894100ca079c14e90a503330e441cc81690331121e1cb8ac5057621a45178cb7146e)))) (q (q (ReplayFast.packedGroup 6 0x158c93d87dd068d00be042836f005e214465e833704324b2a017c0af010a18641b782ad02ba0474177802f038e1bdc7c68123024e5904301402f85de047404280af055a057430c836f005e04bc30180d910962ba403282b3055e086421882bb036e056c17c86f6805f0bbc08e8085015e0ab40ae8d2f0c3200541b781010dee3e342aa811f09da0cfc20f836f067e02bc0428405002a017c15982af1c2210c401782f9876a5202177c11d010a02bc156815d1a5e1864202801506de3bd40f395110c0a040419c83372596036408f81fd055e0acc70884f326b210c41da846307ba219c20694cd1462311c9de8a030eba3b2a08ec085015e0ab40ae8619080a00541b78863091a12bc25384ab05de0be40e68065023a1804b20832f15d1047608e95a104320cfa17cc8630bae0dbc08682bb053a0be4080935b07ee463a17cc12f0c020364a3e8ae885df0dbc37b81c7050b06dc8c7415d8c3234bc1b7885d07261bb450486ef05de073403282f9087e129c2fc9563050a05742268127091213da226d563067e086405a443f8c32180c091895285df28241fe86ed0c3234bc00a836f08620bbc17c806501b204bc19f85f909da107e930821c8727217430c8d2f002a0dbc739841f09be1804255935b07fa122417c84f7024610c41778391a252231a156c0af010a101400a836f10c60ab40e68065089a10fc42e81cd00ca1e3400a836f10c61bb450482ef07fa10cc45a886705f228bc60d839305de0dbc0e686190722180c157821901d2048c70882e32b4213bc60b8225180612ec1a8444d838e1e3405780850c32101400a836f10c64c844338a2f196e4f24468843f0d561bdc45584ab07ca0e441598432887f079c1c9c4af0f810e4619f8ae9023a180a167ce110c050ab6042861906de0ab425384ab09b60aec0998135020203649ad806505de0864a8a8430855b1e3405780851a5e1864202801510c6219c5178cb7055a54443e042ad8d420dbc43186ab055a28241fe8435086222d4177938d00ca03640c68f730f810ab6990815390c64f244688ad7115502be042861910c6168c1569389019602bc13281532a2102be0428619015e054c77a40af86de02bc1569389010a18640658393059e0aec1c8935b195634bc0a9843e888b3bec032443f87264e242d1836f06724b2c9dc8cde8723186469786e31dea134496542cf810a186401080af055a4e240658d2f0bae101400a836f021a007c0ed831117da122427682cf068e1d341c882f88727040437386048723155c7ae434793f64d644338a2f183632dc51b8a11146247e404d93bc859f168c6558e2b2585032e01080850bae101400a810d091a12bc2539563053a3154065429d93f60a72156c0af10c6008404286190bae101400a836f021a018c468815319ca0f344fd82ad091a12bc14e42bb8206568409742ad80c2168c302935f258e399214ec397158a4d644338a31146e28bc5088cb7183629341478305182a23ac1f5809b2292153c0048fba851f2d8c5b08ab51641026e1cb8ac513020c1460a88eb07d63fcc89191490a9e3eec038809b013225744ed8c6f07320a8485241e78c323bd4302811d0671032e18783cd094e12ac9ad83f708be3be414794b4815f071c04285a300421864697836f10c623440a98ef52586079c25580cb015e4d6a0f3c5a30c3254443028265024613d2065c405010a071c01081bb1a5e005408684af09564d6c15d8397158a4f244fd80cb26b23b843e494e117e2219c35e830507d63a145188a2f1472330c5218981196e27dc81e8d011f6643a48604153810a38ac355802110c62344202836f02a6079c1e6830f26e5079e01093c90b4618644fd80cb210a5384074868682a7218c46893c9010a10141b784af094e558c05789fb01973284ab540af879a4dca055c07d290218ca041c82f086100be30c8863109e214417d884b061e558c77a8cad094e1aac4338603145e03a40808c1b06a21bdc1128f7524f6020c0174085880a0214055801506de043426180cb10d228e44fb8a3113b2290c6618021019e054c05781e7079a0c3c67583fb026e0ebc0bb843103761c1c5cd8bb9186e24a20bbc2cf055902be1cb88691462290c01080cf03ee0c6c7e680af14fa2e5c5d48cd322de05cc3fb9354815f21a45188a4319860084067831b0722334c05b80af113e1fdc0bb40af815e371a0e0c397113e1fdc1e44153872e28c466180cf03ee0e2418281c102a63f3454d87f907861fdc14e83911a1e0d1a1c8cb990d5a2e6a14ec3970721054e1cb838903820c1451c89f7145e35dc51880cf03ee054c54d87f907861fdc14e839194fa2e5c1a3c05d133a111214eccc30bc635141cb87f700ba404c4ce8445173507065188a43019e29640ce8fcd02a5067654d889e82a70e5c5628a3913ee28bc6bb8a3113b2330c06781f717862cdc5da8a95174a07045e740cb872e2b1401080ab03ee00541b784c303a218ac46680cb10d2054c4f28a31145e0ee49c48a4313b235dc2be8a5925e6342418286ab0cd6276c44f8bc3166e2ed454a8ba50d7e191c4b881410899054e0108ce5123210d435395150dc21c9a065c3cd105902be1e68152815700841b7862501ba431c64d833b15264e2424085d10baa21342988c29030603741b7862519362a4c9c484810ba21754426833b218e) (q (ReplayFast.packedGroup 6 0x57bc1fb935b0a22211c45b4013843e216442b817b03b6188c121942310aa4f24425884725f24ddc3e486b702424d1c17980fd163e03cc4f594e126ce3154af783e507ee3d5c9ad89771eba294c009412190aa4f2442b885902f6076ca1193770f921adc311821f25f21ef442485cb0b9e07b4a9a94e113f655ac28883eb14a629446d4897702420144a87421f90b2215c0bd81db0c46090c4258275043d090e42486991a3d087e42a93c910ae21640ed93770f921adc4258d71163e508c12194e104ca27ec10f4265955a4c9a10fc8552792087c52989772b5e094e1af80068487216442b817b109621241e68c9903da51e493793470b920ed410c8db52969087e42a93c90d6e215c423956b1d6a32643ff926f0fad07ce5ba8a2516e107be52981e7941e35ecb0f93951625076ea11885710aa1f2442c93772792328c0bd81e703b6189c58f80f32ade07b4a7089fb07d6316c24b963283db215c424884703da142c62041ed90aa216442b884b1092211cb0e83f707f2563c9ad41e790aa4f2435b885910ae05ec425866b0d3244246c994e12b9258741f288ad1156221c74241db90b2215c0bd88551092211c2e5940320de56320cec3711ff905763d08d6a82a7158c37d412f8d2605ea093ceb10a6217d208ed329150a4caa085d329211d032e0d88d04815f55a45f140ab912655aa044c6f10fae288443b40858f761d1449b404780c2157200dc0850c32006c0238d8b095e020c36d88cd2a221c049cd91388107021400d8619008e37542578d8b06de34bc20280152642020c1dc9389079a15f4044870127a203a4335853709da4f243c6886719f628bc5b48c1b1fe502266ea9321095e1b649ad93c901564214044884f17bd022642f86b50f1a219c5188a2f148632dc60d8d9714b1020e042801b0c32011c6ea932110be12bc6c58405002a020c35586d926b64f24055908501d2022442782fb1dd21e344338cb9145e1ffc60d8f070f15022602380850c3212bc842836f10be0222055c6ab10be213465e8afb123e3de2044c3391a72214a041c4af1b1618646ea836f03a2005477a95110e024d7465e8337011208645df926f24a20ed48d780ab22524edc041404786de021400d81d10c3234bc00a8863008e1b44132810b1dea4e2406585ff06720cdc08f891909e61c641ee95a6808f0dbc042801b03a234bc30c8405002a218c02383cd061e04bc4669321015e1a9c63293590f824f244338a2f196e508c78f82f508620f941fc88a926b61ffc5bd83dd0fa902be00d808506de011c1e6812f119a4c8418781d11a5e18642028015023a15f49ac8b670e4a219c35586d9146228bc9ad8cb707ee02bc2188bc517de090c56581771a9d047600d808506de011c1e6812f119a4c8418781d1080a00549ac93c910ce28dc5178a1d196e02bc4b48567023a049c4548e851a46146a093d3591a41047618783cd06de22ac1f2844514660eba057c6ab0dba1b6460f88ab26b60a4c6134047810a006c30c85d7080a005408680af2712011c08e8867145e306c093812f119a4f24a70829d2bca3fca097c1d10c3234bc00a836f18f62b4a093c6190e1e1c5c569411d802a4d62023c01526b210140428d2f003627940e88c7f008e02bc9c48619002a0dbc4338127023a1aac4b48ef50d4e1112093c8671462290c0238cfb14b22b2c8418aea815f006c4f2808503a234bc30c8405002a15f463f8047015e1c94355935910ce28bc08e8cb719f655ac565411d946228bc4ec8cb72ad62ce45e28b6b17c6090c5658647060a0e2c60e40af880a021400d81d10afa31fc43186190bae005408685370f82394c14e404796d22f848418bee803702146978405002a02bc00d83cd0772033c08e88671462290c0ce8a5917862264023411da7b62bc49ab8dc31951011e18283b9019e219c67d8a3117862e945ec8589223d00be1178be0803702141b780470036129c093401b86de011c574833f003600bc04286190c06047c08e8127aac60cda08ec47b09de14b40438336808f00bc0318015043a07f400d802f010a02bc202801506de0c440f781f3023a04bc7a680470bee214a023d3590d56186443180472642219c5178cb702ba1f04279812702a505764338a311406118c29787db188e4ef43ae880f1971011e42e8a0907fa011a097c31129d1011e431861926b21f04433843f12a628dc218804711da0b9412982868247071c080812e823b0c441b7833903e607bc188801b010a45b4188801f003600bc03080af010a34bc202801506de2b0c091885f177e0ed40ae401b805e018405780851a5e175c202801506de043442685851092214465e85a5066e0ce40f7811d0036071c0f38bbf091a12bc25583b526b60a749ac83fd118e219c14788231b1a28c200dc1ed03de018c03081db043e0ffc0808ae7003606e210fc61910c6087c3e08285179a0e4421842858c3212ac5c8811f2551087e25791af273618120edc86311a224620aec8630c32175c086829d091a181408f87c12551048e30c85d7021a04045738605091a12bc14e411d997a07b40f78851109221342eb810d10c6048c0ae828503b62efc1da811c82bb1bb43778919116a0b6a091c5f3197a076c2d288511092213430c85d7021a218c0e38127177e4aa41da811d0dda28241fe87c1043e4dba08ec6f70ab6) (ReplayFast.packedGroup 6 0x7dc16281c114fa2ea45c28b43161a19dc36382fd018e012449185b901d613dc4e040f18492375c104406d8d720034117824901ea215400993212ade233c42c815303ee4f24423862900da0df466681d10f1a079c97c880505fa37c414384e91a7a1cac35380f119ca0bd43798439281214c41f2839b03b61f6c5ea4287aade01b40e8837d0c52003412480f5119e054c42c884b0e36317c14b8f19056a10e40bb83b680db1de435c800d045e03d400988552792216472a81e725f24ddc58f80f30e863802006c1531dc2004c135956f001a16ac143400d8d7203d442a8859279200345a18b51167e1b0433b8c391691003642c9377194621549e486c105fa1ae4009932110b2054c0fb84971f0a44fc9c7853d139e1ce439e8bd91986343c4ec86c10cee00148b5923b12aa0324006832f136e24d4036425187d6305ca7041c18d8236845c3870f161d03d642a81532ade1d0407a80570ae61de418d8013264221640fb93c910ae375c36e84331aba251c117843b14fa2ea45c28b0d0cee20141af8049038227144a78977141e45ac91d825118861db406282e905ce11120e0c35f148e294c3fc889f182a07040b780c508b510ce42b885910aa4f2400980f502a655bc3a080570ae61b746eb9321086608245d7443390ae216442a93c9002603d40a9956f0e82015c2b9877906364c8446781f709d6273c6bd8cc314a6343c3d08371131e55ac1f28c99079a4c349cf84328f434c845de8be115d61e2a2b9c5732add1e2e4ee8a4714a6191c32188eb05e103d642b96330ef221540a9956f0e820dc4009932110b207dc9e4885726ee328c0f384971f0a273c6bd8a031986294c3c594e119320f340fe80f5245d1e2e1f59579115e1cc45ee40f59096004c6b380f5016e45ac5dd477982a63b823adc7312af115ce31685728e8316ac01c472985b6087a387c7a10e1d17ce63b82a90be51c66157821e8ddf1bbc59b470f892e08bc079835f1b9e43bc4eb884122791bee5f08bd917862d44398858f2c11054e0a9956e8df30a3478f840a8ddf2ed45c98b1b0eb62d4236ecb2916562cc43bf8b2482a7054c1bd828702a60dc442b92f90c3e0d5c42c937706fa2c7c079963305fa004c42a93c9109208bc1a8897512ee1e545298c891775054e0a994228d7f2ebc5de8d311629076ea95925282a7076c30f88cf110a004c42a885910ae211c35c81530faa09ac27c88552792201442b885910aa4ddc2c7822f2792004c0f382490f861e3499088cf0c3e21244538a5314a225dc50789d924a61da43b6864317b21afc3358f9f0b96137469e4153845e4f240f382490f864ddc3c69321119e1ffc32a88a702a6294c4bb8a0f24a61da43b68bd90d7e3e7c0e88ccf0e351afe079835f0ec51ae642b9632887736643609361161e373c4028e8a8413201411788a714a625dc6bd8a0f0ed23c143b6883f108213ac53e8b85161a0d7c66291450ec60fc4075812883b70a1c30f88cf110a1e3442a80132792216442b89670cea079c0ed851a83cf08249bb41db90aa4f2440288552792215c30f88cf12ce2214651885926ee125c009878d0cea4c8442588a714a625ac6bd8a0f03ce35ac3b6868d03a215cc41f943704da17a43fc843b01ee0d0c1dc81db219d19d69908be1128e3a14ae08e8913f10d4e079835f06a50e5e562867486572b14195403b958a0e5c01d412d958a0e5c09646a3872e3eda350cac5072e1de21e5c397079503b6562839701d91a1e562839722a51a0e5628397101115be56283970add13ee1cb8ac509f519ee1cb8ac51abd1996562882682630e5c0984633872e28aa30ccac514fd11e6562847882532b141cb8128833f2b141cb819e8c0b0e5c56286f8872b2b141cb83948a932b141cb85488bff2b141cb90fa85e30e5c17845f9872e22ea2fbc397158a22f20acc397158a05622f9c3972a9907c6562839703e109f61cb827c8b4b0e5c8714599872e323a2c6c397185515f656293f48af70e5c56295f28acf2b141cb8ff48abb0e5cb1f43c9872e0f222a7c397158a24422a6cac5072e15322a0c397158a349a293cac5072e3f82291cac5221913de5628397209513d61cb8ac50cf513ce1cb935489bf0e5c9a844db958a0e5c7d244d1958a40a225dcac50a8112ae5628c6689130e5c7344473872e42aa226c39721d511161cb90a2887f2b14845441f958a40ba206cac5212510165628e5a87272b147aa4391958a31aa1a3cac5072e3eea006cac500190cbe56288e285f32b1446e42ef958a238216dcac511b50ade562839718110ace562839712150abe1cb8ac5120d0ab6562839711cd0a765628397120101c6562839700e10a3e1cb88e4850b0e5c481405d872e0172132c39711fd090e1cb8c2c843f0e5c47d41ed958a3f220edcac511b105ee56283971ad904be1cb8c5c81fb0e5c6064013a846216442b817b0026440c0978849108e03f4620906f024316acab740fd8026215c42c812f1092562c0bd861f0a062154425884701fa2c8c6d58c4101ae142c03282191816417207ec01310aa4f2497c81dd29c2215c42c812f1092562c0bd86a326b60a4c28188551096211c6d58c41256e3c7c65287d70a16108415b8c0b0149004eab7942310aa087c0098ffd29c207b4a11885910ae05ec0ed86230486087c42a80131ffa53849b3884b18aa))) (q (q (ReplayFast.packedGroup 6 0xd7c5a889cf15a2057c07a89da820b0414b06840683072dfc0c1869f91a6508a0c1cb7f03062f6434f873117261e94464802104d63f345da95c10b1e3a3c3ff8d3f2af253820c1cbd90d3e1cc45c987a516fe00844f281831076232446588d307f63f345da88b91d1d1a7e5f0942311922dfc4658da48447088c722874b0e9a0342111c69f2806088c14d469f9192008434f91e50a621f54a42882114124d6c0808d248f63166c9e295168f572a5c5bf47438e8607ce35581f315de510c9e447a1809a289a3c5c3711d6e453a3bcd563239e304482c84348e871f843a14761861e538218cc0c101921ca2143c319210e0a1a3a1cbcb17621d0635b86ad0e734f241a1c02104d505e60bc8a0d0686351a395c81108991c7641a93008e370dbc793470f971229745e444b189623b7220dc0db08350d9e72b885f095e1b9c57d420b86ce082a37dc84d0b9d106e1bc841a8bf71d342fd420b8f56082c668453d900a310a1ffcaef11962a5c1b893fd0c461f0c8cf83ff0a7a331a379c28d2365057e06583711196057c03c83ff034a39320afd3b91742057cab1808a81970dc446588c9001a33ac7728afd019634fa20bc30f001a0dc41e68c99140e3a6420b46efabfe32ea36ec80b056d1b3e157813082a727146bd81528d9332dc6bb88ad1e223e4235cc04b11f20aca11ed1e5047a3b0a353c00d06fe372a34fc59b0c1a479455186a48b331fd42cc4637a64a22a22d6c3f12135160622b85808b433fb450c90ca8b0312c42164573810e25b22a2c30f225914f62ad81608a3f16b437a400f908620f463c8d77001d0b7e0798d7b230e2dca11ec2df04790b0616084f793460aca278d051134e26b465b89f5251e10ba274c05d13390af65078a1d1a860a9c15e90548447088c11e44e78a6e3e4c74344c9801a0c3c14a8cba857b0af42c644c58dda1682233c06309e10ad615a942286230c4423344a586e64fa222dc85f1d2d10ee06b85ce8873139c5dd443381e61d0c72e43df801a01cc9ad94df1f7d0d263a38190865f214436442e790920b9c07242e98c024c8c49242e7847627a20aecb93176a57040ae8a0b09910b160da8580856b1d343ed4297976a18245e742878ffe3b6ca1141df842e077a0a4c28702921674289874b116e019a143d51d28460fe40a481550b3a144c03390f9268e08261469210829305540a4896d2b8a0f7c86a4149a84625b42ce81b7036a25440338155076243542858a17029201920f4c64d0c921344339826483c33c142268d4a81eb0bf41828b5119d62da2022c841145e306c1b0819f09563ce41594013945e35dc51b8a11001f0d242f2400d801e2dfc007800d16ea07840868045001a21540078013264221647cc93c910ae2dcc5bc84c50b1e03d45b7866503ce45ac59e80b706ee59041dc8ef682a727dc62640f58026003c42a932101ea2cf417e815281eb0784313800d0026212c42480f483c32154007804500264c849e4885703c22dcc0f48b7883c3003c58341458b1e03cc8c08a711af61e2a07ad0f301ba0514a91400f801e011642c9376801f00340228bcf001e0c6c42a80132642215c21786fb14a503362d786230c4e2c245888a610199011642a801326420784022858f2792003c17e8859001a3e6410480f51aaa03dc6448a5314a2264c52189d917d21cf444f864305de0f1c1e2851f04c903d6007800d03c2011410487c90b1e0bf442a801326424f24425826729c203d44ed8995132629444ea8a47229903d62c7885510b2004c0068f99279203d44e78a510ec217a207ac58f10aa004c9908859001a3e649e4884b1486276444f8647077204dc4c483b114a60f944bb8d7b01e90826022800d0ce21f220f6c28b00c907a6079898283c3215c28d40cd8ce203344e78d7b148627cc529889f0d3e1862066c2fd0ce204942c7848f22b646041c680cd14a2295c52189f71e7a1a7c808905e819b03dc17e8d4113fa07a41a082b312d6246c17781e1219e0c9c1e380cc83d327cc0f441e792aa163c38e82fd0a7a04943328d010e7a1cc40f682ef1da627f415941258b1e3ee44ed899307e6273c4f88a511cba07a2007c00f008b004c135400f801a21549e488570b1e4be40078e85008a04948228e5d050e20143138b14824b003442a8013264221647cc93c910ae212c4e78d7b13b2294cab58125079a4daa022d2f910aa215c0078e85001a163c009932110b23e649e480cf008a37ac4e78d7b198635143c5404590ae216442a800d25f2004c067800f1d0a163c9908f992792212c4028a8b17921e845cf86651af616e425280b7041251e41e68af6801f003442a83710b1e004c99088591f324f2442b88a714a635ec0f38be1179e36ec72e8b9316360114317800f00710a1e1b88f9f001f212c42491ff218e0374658800e83cf215400993212792003442c8f99114e294c6bd8a510b1e212c4248f2f1aaa079c10490f301ba189c31b95228413276452180cf0fc2227c32386430ff21fdc0b484470a8a01744a241e790aa2164009800d1f3237ac7cf41db85de0aca0e0c5090fa9054e42a8859002600347cc93c910ae419c5298ec10d9e264a07acdb70bd103c65a1858f168901b67928b9e801b215c42c8855002603d435c800d00da092402b85732792054c99087790dde39540e0932101e24f220e0c22f0492) (ReplayFast.packedGroup 6 0x3b0a076c59b091a12d46a6951713521cbc71840e796a20bf407a8bef29722f6475f8b3701122c6c1af8019014e166c3068033001a03b407490850c0212d425b86f708124ccca8b874501cd070e6ef897881db2ab459b80190b3618340448b1b01ea2e4c0538049193e2f3c85e84d7016e3b0c2e8866b08c639bc70f40198066022458d8bd901ea2fbc0068bb500321bf40768b37155a2dfc6ef8e9917262d4475f8e55009203cc17e90bd049e02dc061822b0a0609ac990858f14ce0b1c3f183f303860a7449e40ed803200cc00687b919e62dfa00cc0f517de2ed40198089163616bc0068bcf288a03b459b87b916fe0dec0458b9300aa0b9c079815f03aa2d4400c82fd06b608947948ad106a2124c4bd8977137e27dc5298e5d1fb2387c79b89fd0a561a444ef82b683ab00341e686e52995057e3dc80f517de0034a7089fb2a52364c62d8a53091a25dca1192e50e8a480a076cb7f01ea51145e78bb50066022458d8bef001a03b43ff94230e8a057c2ce835f01e605ac5b481491dd6144c60187dd052612ca0b5ce191fe5057e01980f517de2ed4a2280ed2846202c40687ff176a03d4135858f26421d14124808916362f3ca228bef17b22a54006835f01e6397456c8a67139e0fcc69595ff056e039465d914f05f62d4475f89db064e02e420640ed81122c6c07a8bef01e603b413593210f0903b60448b1b01e60d7c5ec87a7049203d45f780330b5e2a542ce80ed14a628144bb8d7b2b5e179c2f187f316d229cc41f88430b2616441158227228a0be416d878b056e265c75f849308ea1d72076c59d17b21e9c124808916362f3c07a8bef006600349448d93114e2f9c5b4883910761d140a48deb0f163bac4e78ebf14061d7423191a1096500ce0448b1b17b203d45f78a9517c23a14398878f006609ac990816b166e057c5da8c891906294c1168229141e03b20afc0f502be328c3118b7f02d62cdc5ec8be10f1e3a14006859b040e3a640ea420781ea05ac59b803317b22f843c787311d0a2f3c909842e82bf05ac59b80f500664c845f0808916362fbc2618b17014e2f3c64f88ef02bd03b6afb820701da1e120e9c57700ba26f20b5cb7f049203d4019932104d62f645f0878f1d0a2fbc54a837b01162e4c58b80a7179e327c477842f200a294c52a86730cde0af2045c00d0c463b8a019c0f5001a00cc651862302d6022c0e987bd0e05022e07a80331946188c2ce8bd917c21e3c7428b37011607565a887311a5a3882045cb3701ea2fbc2ce8bd917c21e3c3988e8501122c6c00681d50dea2dfc1af822f1c4228544be900316d20c3c56a80d7011507560b580f50066328c3118bd917c21e3c044800d14521aac7e1944482d73ef407a8bef0066328c0ae910308fa118c281859d001a38145a881dd049905762d58b7e80672f645f0878f0e6203d474280891636130c0b587c9014e440c231815d166e440c30f800d284600cc65f90ba82d703d42618be10dfa299430680890aea2f645f7800d047a19ac34c8e87091a28d450989f70e0a1aac7a1408981ea0034313808904923c6c35385ed17261e345f081d506fe2f3c532859b02d62d44283942315aa3bc401985fa8a0f0bf45ec8be10e6203d47428a9504d64c842178a5314aa283c4c98a1d0fea150c78284d10a0e41520eacbd9011217b45f0873101ea1a9c742800d0f1a3c6c5c98249152a0bec1bf8bcf193e07541359321085e294c52a8a0f132628742a18f0509a24154153850792c60baa0eac0890d4e003478d85ed0f1a0dfc07a8be114ca21444278bd91d0a189c5f794230b4e07546a5848d1ce2538c52d948483ab284452a81d5182a2da46258eea86ff03d404485ed001a1a9c3c6837f1e362fbc3288e930ce90da699485d481132cdc3138bd901ea2fbc006808917c208bc5bf83bb179e350c5068a1114aa10bc2ce8bf90f2a2d42044cb7f0f66193c044858501ea2fbc2ce932128422f9c2cd8947176a03943db8b930f1a2cdc086800d07763f047638bcf193e2da43f18e3f14a6295452b8d7b143a27dc1c68fed1fb2101438540898c9e2d4417e8b3706b22f6475f87b30f1a03d4313800d16fe3f047638b69011234ac7188323064e1cbc107817306d23baa044c64f01ea2fbc0068b7f1f823b1c5b487b307761edc5c98c9f179e2d4417e8b3706b21e34313810d12ea26a44f88a1b14a23fb4404876f0a0e4c8426b88a70ffe508ca8b87b1096a02247384809979e2ed4a228fd91c3e1c2c335803f0b9610142318da286d31e345ec80f517de2a540068d2b13b238c41938839107e02dc2e785d10cd6300c3bb813106d200cc291826b128e025432347b3801a3aec5bf44f1801a584c67942dd96362d441ad896b12ee4bb45258f9684bb2f3c07a8f1517de2f8401680cf09ae40120c1cbcf019e135c70f415f84d61ecc27882dd2009027e04f802c81eb060c464802110122c6c0af80f5001a0972404c0f503060034317825d84ba21f20afc6170c463f345da80cf02be2e92401c7450f57206c219c783080f1f5c16bc2d710ed057e07a8dff0f562d4207ad42316fe060c3de8b370f6e2f8411788c9179e0084135800d1196234c7e68bb501ea3aac9fe8d8706fa2d442198b1a81eb0084135858f03061ef459b87b717c208bc5ec87311192188c31780cf174a2c6c6ff8e0101e6)) (q (ReplayFast.packedGroup 6 0x2adc01c87451c9202ac4538e3f0ffe0eb2055c5af0dfe4f2401980391c9201343a187b70d02051431787f101ce2eb2019c00d0232054c07a803302a61bfc9e485af0156013413586b102320c6c3de8f15001a0dec55b8745010a3c6c43f888307f205144538e3f0ffe1e0425484d912da054413b83b08067054c37f93c90b5e02ac026826b0d62162408c87bd1e2a1a049bb82fd1bfa079c3328f9f17a618bc019911f13e2313207acf1b01e9054e37f85af01560134135811902a6294c4e290e5001a3c6c7cf4153822e1bfc9e485af0156013413586b10f7a57241bd8e268157046437f93c90b5e53840018a5102a602ac358826b005a508c3a28dee815753849e481170155054e08c93c90b5e000c528874311d504662d78f1527921bfc0068f1b023200b402694230e8a53846f787430d0246dc2c381531e3a2c4c182911f14a1054e92788ea8233003478d87bd0dfe4f242d78f1504d61ac408c837b1c4e051445583e502ba054c546415da7921ac447594e082a7305c1e6830f01c651e20a2ca531af6085208ccb3d0dfe4f2413586b1001a3c6c3de85af1e2a1a0465f8617160e05145b840f586361bfc340874318e1027e4fe8478813b0034497880280ab47dc02f8cec805f058455b40258302076200bc6570e8a1b4c36b865b002d00660128019174a2f6407a8bef005e01545e7811717c200b421788ef013e1e3c13580cf14a62cdc01c8ebf140a027486e411797662354834409f804a00bc30b800d1a362d4417e80f500aa2f3c00c8f15174a2f645f0802d085e1cc41358a530b12264a02ac02502ba00645d280f5005e009404f826b0b123c545ec8b3700722ab45a882fd00aa2f8474287311c3901560129069119e2dfa017c055003200bc02680f5004a045c01c94ba822f05740124055803200bc026802d01ea2ed4a798025179e51145408b1b15b203cc0af402f81ea2fbc5da801929e6009478a8ba517b209ac4a38b7f005e1ef42d58bcf019e37445f08033056238042468b1b00aa18bc07388a68067273c6bd8cc314a637e42dc846b0a9100be07a8bb5004a00645ec8b3700722ab45a8802f1636045c1b280f305fa00ca08bc019004a03d401c8b51174a00bc58d80c7166e2f641358bb529e62fbc4a38365065612343db8055176a006407a8bef04d63c5469840e794a6054c52b402f805e2dfc07a8bef04d62ed45ec80e719062f82073ceed004900be5bf8019004a03d41358bef176a3c545d28bd9001a089401788cf179e3744a108be117ce1edc3a287870f0612343ff84ad06961e12017c02516fe0df459b87e5005d02260a883b080ab00343ff8d89284501265d280cf1d89009600c8ba5092a2e4c07a8f1517b22fbc0448055166e0124316861b176a53cc073804d29c21f8c01240e78112012431680f500322f640738b9280932f645c98055166e022407a8bef00322e9458d8acf16a2070c30994f30092251c56c841716fd012600c8ba51636015459b835f0112070c30994f3092a2e4c0248bb501e6045c06280f517de24b437e8bd91e2a2a5402694e12a522b641828ff3241a1b2c4bd840d125624e408c41c397b22e4c00c8ba500aa2cdc58d8acf16a2022431881c3040e00b20e1cbd9172600645d28055166e2c6c3d6849504d6033c76289c7135a327c8284055972600645ec80f5044e0154073c18304d5015600c80e70112089c31881c30f7201540069423099e3d6c12b935b1c562dfc006801928461d1442980f517de0134a9494e10f722e941bd87a12ac60b745298c150ffe4c2411d828729b9089e0e18ea916fd070e0448019174a2e4c5ec80f517de2f8401687310f2609ac2c481c30c262ed4ae0894718c63a320e1c01904b9039e0448b9300322e945ec80f50c5a186c5da944501ce2f840168e1281cf022431680f50c36511400c94f3176a2f3c5d28b9317b22fbc54a800d0f72327ca1190070e8a2f0c02694e12a52057c4e886c901ee27bc2918fd90261022604480e7038617ac59b41c396fe00640e1804d011203d41358b9300322f640c188cf03a9060e0c18ba483ab0df40ea41c38386092404480f516fe0df4a70831b1d8e0756006888083870924073801916a2070c5e181d529e6081e189942283ab006402694e1001a03d41248bef174a12545c98f1517b2508c1898bb50fc659f4012cbb50f5a2fbc5e78c9f288a364c2d08a5314ae27144d58d7b13ee1fd47d884cd071a3f6401241c381ea00645c98ba517b218e40e18183819e23a40c141c3801a59f45a840e79726070c59b80e716fd070e00c8ba501ea00b4135858917b22f84398808917de125478a8249045e070c5a8824d06b2336a0e1c00d06ee1f0c4414089963602245bf4105901a08ac662408997260224073c37b003200348aa8881119e0972044cb9317b21e9400c8ba5092a03d45f7800d166e01245678b51222a2f3c12e9423193e13344d389ad196e27d40c1804d062653846c98bb480a7148c098403397c23a143988e808033022407a80330032183402987b90ed640845a780a71b3e395c27e857f11361c4437d405396fe0064019808900a6070c2cd860d001a039c1b88cf101db116c2cd8e71210a06d408240e7966e022458d835f01ea2fbc00c80a717262ab42cd860d00662f645a88ebf29720bf4073814901da3a1c8428699130e) (ReplayFast.packedGroup 6 0x235a0fac1730791079e0f388371a9614fc15b41e7906e0aa4292824283b31cf417741d5977600845ed41cf90d228bc4438d111ae61c620e5c3f5053a26320e1c3152c6d057e2f784af02bb32f43034153836a2cd20a2c0e50b96173c24080d500c9050e072843a824305246d5896d296a0edc87b80f585264d6a073c6711c51032eab18a9e813b101c151403d807a0272063c88713e6291c5298ea70e0a227c1c8852509e5027e5f58e091635027628987450b3a48b48a08f7508a22bcc550935a812f208c504409585fa3612046c07112c9015651c89f7145e32dc6a8404d852a3bf414c85f4802f156416a4003800600340468017140e4b4a01cc7490e8e040c32e4017802e010c0468039009a0dc49694039800623242d7802d04d619dc2c4803919463e7c00b872f1e2a291c52089c5132626440178499247616dc1828309060e031404e404d800623249e480390b5e00b41358589011a19dc78a80170e5e2724528884f001a45bc55b83b90e9a1d2c19c80b701c6226c24c89c112820c14a708d1707ca460c9bb86130129005e001808d25a616bc3f8804d002e59aa026c08d0006445c5d68587001a281c543831b0b5e232478a93c904d6253471a804d13ba291c52989290c8645bc8c1838b05e101366bd8096802f233c0168cfd009a003488a8a0706e2005c02a8919039e1c543bc94791ba63bfa00bc3d727120f648ca850b2b7a214c00b8ded00f2520c0e54055867e0cdc02a9562812b213430186010db248a2046c003001a4b4c4678c7300064b4c467803911924f242d7800d011a0dec67e8881005a328c97c861304d64ddc3bf8c30811b000c96980390b5e23249e486fd151a0774a70804d018e184c0468cf50f86106473d8ab680734b4c2d78003119218a401c80950b560f8204ac0030c5223242d7804d012a00e404f92f9018f000c464826b0cee4f243f88bad1bfa2c4a04fc00325a6233c31481d4812b000c0908ab70b5e000c04a800d013e1edc2578ddf0e8a389c69d8787070220746c5912a813f16bc001809525f2001c28d8359000623249e482fd0b5e175c026826b0cee162478a800d0fe220143cd822f16ee331446783e520c640e40638aab07723bf465e8e1d0e5e3bac2538288812b18a44648039801a346c01c402f8056009c2de402589f23ac2001c09f25a61bfc001802104d600bc04a87430d024ff4012862f236e243c73a8814804b025400193fd11961bfc010802f004a53842d7800d0c622b248db851b060a1fc45898b2f159a10e2012c025012a000c0658743005e1bfc3408c9116e1009655b8025012a000c065830f0e86008413585890dfe1a042d7800d0a3e039c07a81430b7216dc05b8463067246cc57a8063051a1f6495f930f0e3e080a0a1c00300421bfc4e08d7702331fc4055402580062adc411882126b6100c00685af0042025428f80cb061e1d0c13586ff01ce03d415283af004a1bca07ac5af11161a041dc889f1446291a012c02501c606e4083889a81cf00342d780030042025428f830f0c5e0ddc482888314be02dc04a800307121d0c18d802104d6222c2c486ff0d0216e44e389c518a6291c7538d8122de1fdc279409d8ff21a8204ac09f005e000c010826b0dfe1d0c04e810d26ee2a343f88bd3150e34a444585890d02025466189d915fe16dc3fc87f70c8611042748476812b222c2c48681139e27c404a85b9138a3a9c3fc9456812b1a044f889cf0192515c1e28094813b000c010826b0dfe1a0444587430b123e7c04e8b431c02273c4ec8643198616dc28e85b9018a02ec534802f286e2d244ed8569060e1ff4350409d800600841358f9f0dfe43944e08d77013a02ae21c8bac813b000c010826b1f3e1bfc87289c11aee1d0c340888b0b1200bcac38731187900be017809d000500be07380ab005e16bc04f87430006008413585890dfe1a043db8ab11f3e37fc54640e7813e00bc00185af25a62a5c9fe87b70c6102ae48e8002813f000c31f92d2805f000c16c802f0006467c55b409d813a2ada017c00305b2000c01792d315de2ada017c003036e00bc7fc83df0abe156c0fa8ab6805f06dc001809f08024d6c2ad802e813f06dc882807327062ada04ac88b0b121a048b78a47148229244e2899113ee16dc321856d062e387c2208477132e26c43f084fe80871d1455b4033812a059c0a140038dfe000c13592d3006602ac9e486b10b5e3c5404f88a713fa010c340889f0556202c3f887f716923cdc79e92de80874f24358868100862922055d3c90d6216242d78f150d020dc404f88ab07ca02ac52089910c8e04dc12840ab8fe24f2434085af1e2a227c15586b111562e2c543861907d61d842d8409f8d02295c021c9f71265000e3f885af009a538401680330dfe1a040068b8b0086294452b800313ee2adc5a487451c3e1aac3a187a11bd1010e9e485af009a538401686ff11d61d0c0218b491ffa45944e68a4712d611a47414043a7920134a7088eb0d5600b400680430f423892019c6ff006602ac9e485af005a09ac3588f150d0200e497c82fd013e043400383590a361fc4402822f150e322c4538cc50ff21fdc1e38a5707e20fcc35183932059027e17e86b10b121a0458f8f2b018e36fc6aa87891556270466182a9078e32dc4f8809e8157045c3db8033279216bc78a800d0e86))))) (q (q (q (ReplayFast.packedGroup 6 0x17f42ef80db273a2c0408085630ded023e006859b1f4200ec023808f00ca0e6c0a4818b035325b47168eea831700342cd8fa1011e01941cd814900762b543a5847f0a120c3c8f285730962521487c9259265212d49ad81011a4a025c1584149814a2b543a585092429050e427896d08a6542a047c00d008e166c306808f01270f3c1e2408f851a0ebc1d9884f12da542c6128457059d00eeaff80e5011e0a3401d884f12da024c30687d51806142455180648127024c1e241258de206e2049c08f00760eac4b6830f109e003402395ff01520a4c14680e51a7e024c37881250c4e2bb40a19259030206e476f935a8287003401d884f008e57fc072808f051a02a44b68093024a189c5768d3f0de20eac14981430ba61f54284850f00ca21149ad41438076300c4b641259806172c55385310fa9024e30f93291806172a01dc00d008e57fc04780a905260a340728ad519761d143e981490762024c1c9803b0286172c2e78145241e14cc44d823d097a0a6469f81af024a1bc44678c8c824b15940dc935a8077187c306801903e6003402395ff011e02a41358cbb15aa024c1c981490e5e039401d80b51c0a108469f93c9024a4ddc066c88b0c3e03cc0668b02824b187c306801903e609ac44581248077187c306801903e6003402395ff011e02a4135888b19761d143118ad501260e4c0a4872f012203a408481b5031e231c01d8c17024b049433884d3168e0bf4194403ba79200644458b710b1e178c1948a6713a60c1c1a283f116f228446aa8b7716da1e4c01d4093808e05241d883b9001a57fc65d872f01ca2b5404780a904d60a34335818b2652019400c888b0352024c05a839b01d2010446393c9024a0d1c44f4125a79200640f9826b008e305c09243298b1e59842f1412591161f249bb92f905fa0492049c08f001a011caff80a904d600644458149076219ac1dc80e515aa024a0d7c00d084610ac44041a9801a011caff808f015209ac1468019111605241d8818b00ca19ac1dc80e515aa01ec0d48093816e381406892f9163e0bf404941a981ca0f6405a4149811e0034aff8cbb0e8a1f4c39780e515aa02a41358293051a052c05283a302a201948d9935b073606a499485370a6a00640f985d11116188c31384bd029106a600695ff19761d140728ad5014a023c146814b00ca0e6c1d191b3052605449ad87d30e5e02a413583930df6174c30f8623003214cc0f984bd111605262b286f11a7e46dc59e858f282e13aa054c293051a05249c3934726b6156c87b94b107563702047c0472bfe003404780a915aa02941db40a98152023c02395ff01ca213c187896d0fba114c2e5862724b23274685408f811e02a605485310fb102a602383c526ce3582047d5ff01ca0e742e7404781520ea402380e5001a0e9c56a80a5197606bc04783df074a052ca5a81a90b7e232419486a4874b1bec1cec5d30c461f320d4c08f01520ea400683a715aa011c07294b5014a06bc1ef87d901ab145480685310ba5023e00680a9074e011c65d872f15aa52d413580e50296567c052839d07ca09441fd9479011e4f2497c80d526ed023e3068ec31c8a0e6c04786a481ab0bf47dc4047801a02a41d38ad507523e843a6859d008e3b62054c00d07ae02a406a8fa1052a303c2fa8cd704a20a62093c295024d03561e280e501520f5c13583e5001a0fe41fd9321074a3bac06a872f082a103c390888119de042430f86f103510e96128800d15aa1d2c28783a50fb503561fd93c907ae4c841fc825101ca02a41f2800d12da3bac1da872f051a1f4c06a80b501d20f6403283e30212042c97c8b1f11de0bf41ad8c8087c700341be86270776372c0e68aa7026a139424243d981ca0e6c084862719620e4a1cdc60d0e450356990826b07ca003406a889b01a201940d485550abe0e6c99485c517f61bc21cdc00d0a72171c5fd86f1119e524a0d4cd2525f22c7c7509376815300341878ad503520f34a3c8c0f015238120d4c3d704d60064445800d07ca0e6c426858501ca166c2648c0f07aa3b243ff93bf07be06a420193c9115229444ec81271d6213e429683d903e62abc32143d98c3e1c921cdc00d061e2b547d094cb1c0a02d40d983d907be1f64146839b23650f7e14d915e87b31f4c66e83d50a6214bc2e943d7801a16747d083c50793167412888f10a221a649a3866926ce0a3413883b5109e3d721e2d2d300310eb60c583e287270394313887087231d340e14347948e35ec8c38b7084fb172c6fa85d281371134181827c8013325c182809b00120d1a1c5c83f0eae468a1bfc7630bc90dde14d87d486cb217c3c0435987f64fca195c3930d461c2a18bd1ad0331079e2c681e6862b1da43b6873b093d0c4e5fb8a371422150c0f842f1854e0baa173c8070acd0b761f8923085b30f34187833d06720db410e42d58e961f52163c2570fa90af677e8a17036205f45df42b18ac6195437b42a9a7da17f2144c7eb0fd2087a0a2c0e50a420512143c0e50a42050a13ec59313b509c617081b7836e158c9ad425d9fe6451407580fc84af0a4c14689c326b6141484488f284a30fdc572424f8fee1c62009c01310d508b642d88cd04e2476c45f882526b508ae06e868d10a24e741eb84a4845303946818142844f432c157827c842b1cc440b867a840f03dc22642038dc2) (q (ReplayFast.packedGroup 6 0x144e792470115045e01294e1003200144ba88c927920f140068b971f82187c586888107d60d6c1bd908081b709ac045802529c22d1c5e48bab0b1e00643a18005139e36ea045c04701b6328c08c9377022e006428d93c9004a53841f58305078a049c6978b1f0032022c0668007100a08bc1af8cc4824f022c31192f9279204e4093408b878a0dec0454139878a009476394e0824f0f140128a6b29c1045e1e28ddf022d04669bb869f0789036e1e2802529c2003406d81191712232400c88cf07763a6430f93c911022c2496b8b3f07d60d5c002920a82330f1401281191be6293c465837b06e20f8208cc1191192048601d8bc682330f143118119004a0dc496b837d06f65384a0393c882330f1400681391101036e3a083c5019a0094a7080db24e24f241f588ab14a2290c65183c5001a3aec00c862724e21bf401287bd28fe2a4c5fc83b9195209aa06dc11901b6188c1e2802529c20c1437e80cd00320484093802104d64ff42c78671151e291c6bd89931cba10e43988b14824f006401294e127922c7c079825302d504861e2802529c237cc52788cb0339036e08c802529c20c143a083c5019a2c945848a7501e60d7c06d826b0b1e460469a89cf13ae4f244ec897d11963cc462883511b0a0f941f4822f171a467c5c780190ce2190c3f784fa81b7009406d94e082330f141bd808b00762e2a06dc02102d64f22066c02529c2226444987388007000c00c40a98a4e021a051d5631dea129c1628c8481270cc4787408f827a0a6a043c1e90cde1922033d511058a421201cc84f007100f6289859d00ce00f2026c04d26ee23240108025001a166c3068223047a119c03081890b921a9405185310dea38143a5931c809b021c9b4860d011e3aac1bd804d1665023ea398018810f0924043808f16e2166c00687c319e2088c0308381065a3812047c08711a64dda012c025010f2adc00c407b8e86392c5d540618c1a166c1cd85d1090a1144743404d8fc20062012c025008f00640018ed680771fc400c4025810e011c03080e5142e167409b82bd04d61614047803b003200940268aef1d624f240f9888b0ffe13e406d864c804b021c047801903e601842ce826b1116011c0728a17026e0af414a858500761ffc006854500f6230c9e4923714a22764012864c80f7011c03080e51dfa0f4c14a8545010e023c00c81f30b3a09ac4458a1702fa2efc03d81370b3e21442c2884d001a3ac427c864d13ba35ec04986230c4e170443c887509720b2c19d92510f0e13ac5b84093808e01840728a17026e1674135888b0b0a021c04781f31d6213e432689dd141e35ec77e817d177e01ec806884d024e01e401d87ff001a175419980dd066a220c0e18777048a346c08c870e810f011c03080e5142e167477e817d177e069409382bd0c3e1c9439388cf009a0f542968eb080c3023c01d87ff008e00347d08061010e25b477594b502a21f3c14d83af015203340499328819b19ac1dc93c91f32322c00c40a9801a3e8403080871dd602942e986fb0c46121403180a905b255ba054c00d1f42021c1c98061014a3bac37d808f296a00ec0a8829b0c3e3e6413587ff279222440668018810f0184023800d15aa1d2c1d587db08a6021c8e58812810f01840068ad507561d2c3ed84530a123e84054830f010e1a9413e40dba3ce229a043c061001a2b541d5874b0fb6114c187861f0ba2021c92c4061801a011c01d81a915aa3e8403080db024a17442e9861f0c4e0482092c47f02860192090c623001a02a413580191116023c0f9874b15da2b5401d87ff008e19ac2e186a50a1252142b9848d0ac212fc40d93c9029206ec4538a5314ae35ec4fb8f2f0e0e2eaa06dc00d1f42011c01d81a9015209ac0308ad5061e0bec21e808f24b2189c043801903e6036c092828d05261f44032851908fe15cc2e5866b0242158424687ff001a060475d8775106106069e4858f0032222c91b8a5314a2322c6bd899313b20aac5bb85e90c8e1cdc6aa80f702d21ca2092c74b07661f6c63a84530b9502a60548c24824349c496940db811e46dc00c4087801a0eec1e24061801a011c01d81a915aa1d2c7d0808f0ffe018404381870312036c0c083b302422bb414987d104d60064445812508fa171c0c288c92792062c9ad81b90d56038439688cf114e294c8db82df160d062e2b185570e4906160c58149803207cc135888b0ffe4f2437881b926b6207445386bf26ee07bc6514125801a011c01d81a915aa023c2b98aa30ac2187c31184bf26b6206c0924087801a011c01d81a9010e114c3e891cb0ba5021e0068047007606a456a874b011e1f6c1cf81490c4606140b0829b1042006425f80870b8606340e292d2830b00340478047007606a43a581490c3e3e843ed80a904d62b541878f9900324f2444886270ffe03369bb80cd0f0905260068fa1008e00ec0d4874b0fb602a4135805f15aa023c3ff8aa30b9e11f43359329030a00640f9888b0292062c9e488a70f924424651418b803200340b0829b027a27fc43e87c306f64b4a0a4c01904d61d2c047803b01d217c4083807b036a59d43ff800d0292220c09a80570f7210b20a4d3c90032222c1be878516e1023e01d8047001a166c7d0808f0292052c0d441498b361834551805f00c200343a5847d08a6114474394850c06) (ReplayFast.packedGroup 6 0x31b400e403d804227ec4b6803d0a221f441db8251004223d45bf403d804227ec01e86691d62195a01ec02113f625b401e85631396195ca58866b232a4d1c13883b7052638ac02080b500860136443904c807b0a3486a82e10fb621340db8668807700844fd8659007a52d43a587d5004227ec01e94b50e9619640aa8c7d004227ec01e94b50e9619640a78561007500f632c80211d6227ea012c025004227ec01e94b50cb231b201ec02113f657fc01e40258006011c32980250b52144c3a5866b107620e45f582b910ca28dc508804d0d262e9473c8463092a08840c88be0809b000c0108beb057221945178d77176a16a441d8bcf288a38a42f08b93091a28fc23e92bc808f007c01ec01d16fd0096289874b004a3044a428e2a804b00844fd814f00060084289874b13f62fbc5f58bd90572219451b8a11004a00ee51f85372a160192012c48d096a28d45f0401d804227ec00e803b007a009201dc65711e2199c128850b0a2625b4b0e402580062e940748657004227ec5f5866b004a00ec12883f90a22341c0848669176a1aac36981ff179e0d747148b5101062e4a01dc003004227ec4b680e90cae2fac60b83b72c3a2d4414985310cd21aac7158bb506ba07fa012c74b0a26304402381b518f9007601089fb007600f400e8024807b4d1c1e486990411007600180b70cd600844fd883b17d62e9400e8cd31a0e094460b803c804b195c01089fb004a00ec3358ba5004227ec3a5851318220134a428e2b00c22ed2026c02113f6011c1288c11009a0edc1498e2a80c3000c5f5830f12da2d44608835d0d5628044b8848d07090136001803b0cae2ed45d2802113f62fac05a874b0a263044355804704a20ec460b858308c2123401e8a00808f30443a59176803b00844fd818900861d2c608801d182e094413886d30ec9010e0018ba517d62ed405b8de7198628c441d8cd3007a040c04f403d80062fac1ae8b508077195c01089fb0cce142c289896d18b200b69b38b7e804b25b405a40199c063772006c5b70b7203142ff4003878a000c023803b284600349e491d907fd00361e28047003200f41358003004a00ec522804d0086003474c80cd29c20fac4558a531af600b40668043004a53841f588ab14ae27dc00c803d04d6022c3388e1e807b011c00683c500063a643e4808b0aea009401093c9008653844758a5713ee1c143359423008e1674001803b148a00341e28e990e8a31a401e95628077006401d851a809b00ec00c851b078a000c023860d06e20034678859b148a0bdc0764043808e0f140018371004a0034355804d008618342cd8cf127024ff49e486b104d6116c056404d808e000c00683c51d320482021c00d078a000c0238e99008500ee00683c50006011c74c83710116130c01d804d2186220c9bb9379163e0374139839b00ae09a49c4871a809b00ec02693c9001a0f1400180471d32022c030826b17f200642a98b1080c300ec02693c90efe022a026c08b001a0f1400180471d320dc4010826b119649c49fe8cef1622430c00c87430ce2079201dc04d107e1614086875f001a0f1400180471d32022c066807b2792029c01d937700321f2406d800d078a000c1b8804719e21e349e4875f0116130c06680252846018411e956b1c0a139c7898a528077000c1e2804700f64f240068e990116033401294e1092e1f241f5803a80f70f14001804706e2008413588cb0b1e33bc9bb404d8ebe011c04584c300f6013405540dba00a19c413540ab801a0f1400180470ebe01ec9e493771d32029c3e4810d0ebe011c04584c3019a049c11e40a78d564f2400683c50006011c74c8371004a00643a18cf1015a23ba03dc0a700f64f22053c02104d600640538671001a0f1400180471d32175c3a181e50115029e00683c50006011c74c85d700321d0c0458497019a0094a70875b178d01ee04585d7001a0f1400180471d32033473580438e86006201dc0f318b5000e0018046805b01ec5884003814e000c1e2800d007617b43dc91d919e64f2400c8043005900ee01d80a7078a0094a708b49003200141f089cf0042232493880ab178d029e00c83c50c7e000c01294e10116130c0538ffd0f721daa016c74300060094a70800d11d6294c52889771af600145a18b030ee23e02001c02d0006009401093c90f92036c00c80cd29c203c497c402d805a000a078c96f14a255aa016c02d09e20f1206dc00300424f241e280190dfa00b4012800d0d561d0c0568ebb0ed62782001c00301b61bf40788b41022e0f1400c863f000603c45a080190232036a093c66b2009046601294e1000a27c437e808b0986306208bc02529c20bfc5cf808b019a07dc5cb8fad1b76273c03689da81e303c49e4808b0986013408b826b01b6006433886fd0e860f1407893c924e2022c261858f09d635ec4f98df681e3045c06d826b0116033401294e107d600641338b43169603c46bf411781b6045c9e4826b004a538400c826725f1045e2eb808b0986013206dc0db0f92011c46493c9078a233c01294e1001a33bc7e0837b1e19036e13580db078a0094a7088cf119600645a38bc917564f240028a511911036e06d92f911924f2400c800304d6022c26183c5004a53840068005139e045c2c786c102322e7c7e084ea823309ac46493c90006045c01294e10032))) (q (q (ReplayFast.packedGroup 6 0x1de424846080eb2124375846080e70074990801910464624001801d04d6222c5da93210032206c5f08beb0f2e0a6c0c787ff152a226498f883d10ce4f0451b8a2f046a284460d81e113f203dc24e81cb069d01860e48b1a808f000c00e826b11162ed4990801910362f845f587970ffe2a5441d88390d5644bc74693c1145e12740978dfa80870074135888b26422794001807b17d50106001801d04d6222c990801910362f844f2829b0806208c5f583b1026e06b40a381a5231201940218b5100820d5c1b18b7f163610d4a2a801b119a570426a40418006146400e826b11162ed421e93210032206c5f0829b031e1ffc5f58a95107a20ec02095c1093a11ec230859f167601849e08a2f147608d409780fd183635dc2f1834f014202fc3fa84448087000c00e826b11162ed421e93210032206c5f0829b031e1ffc5f58a9506ba0104ae0849d08f611842cf8b3b00c24f0451d812f22ce03f2020c003003a09ac44593210032206c5f08beb0f2e1ffc020402d8006008400e826b11164c8400c881b17c22fac3cb87ff13ca212c187857316a20d74018802d008332bc4fc403180060074135888b17d627941878b5106ba118c42893210032206c5f087970536063c41187ff152a20ec2eb8097231239cc0808b1b013e55d451b8ba5143a28443058297024a2e4c0b185f6805b000c00e93210032206c13588991116118c1268823003e091c0188b5117c20a6c5f58a95107a2ed4ae0847d16760c4c61b91db00fe01d2010c003003a09ac44593210032206c5f08beb0f2e279414d8403031e20843ff8a95107a20ec3e8900d08ba00841d783b32232212c1878137035a181c5a88bb506ba01849e08a37147608cc11a8a1113f20784ae0820722ce028405c8ba5016e30ec58d40218a120074135888b005a279200cc003003a09ac4458beb26422f6400c874b0faa115c010878d0f2201dc5f0402180060074135888b17d6219400e932113ca010c00c874b0fae0a4c50486e10faa156c039826b11160a3428480650042212c04540218086007499089e500321d2c3eb829314121b843ea855b00e606ac201828d0a12019422b826b111600840208be10f020a8c023808b854a0f445bf4047873e090412f825b0862011a020c0030086007499089e500321d2c3eb829314121b84355883b04d6222c5f58bb5145e35dc2f18c232332306c51b8a1114621f542ad8073031e117413d843d17b22a5441e8839192603dc097925310a60c3c5a8835d1e721134102890c8033000c00c80430d560074135888b17b200845f589e5264225b48ae86e1141201040b087d517c221343c88ddd145e35dc001826b11162ed45f589e512da20ec2f18deb01d22c6c05a80b701a2040c0678b5106ba121a020c003003a4c844f28043003225b4045826b111645745048bb517d61b8461186ab17b2008454a883b0fa6156c806851500e601042988add080606ac05288b3015628c45178cc31aee466424680ad17c254bc8cd849b1bd62c6c0598b3700a213bc3128b3b019e0562059c3610a9902b61359199091a25b48ae8781054609ac6f582411636097c3dd8261172604ac06880488157000c00e826b11161072052c00304d6222c5f589e512da4c84460890910922f8405a8791016e2194135888b176a2794611883b146228bc6618d77082654bc6f58ba51c762c6a045d15d076e1f642018d128033000c02186ab003a09ac4458bd900422fac4f29321107604dc053884d0e961d140528be10f2200643768a090db60a4c3ec84f901aa033c43293e70c890066001801d04d6222c5f58bd913ca0084053874517c21d2c4238043176a022c355883b0032178a053c2c70fad022e001804303621aac010801d04d6222c5f589e5264220ec05980a5011601cc9ad8e670e26100414991a105721c5c38885cf0fb211bc43283dd145e35dca9784ef09da1f04136826105c5022e0018021014a00744f2814b12da09ac4458bb5008606c43558bd917d64c8441d853b0ab61b7c0b087d917c20e8c6ee8a2f1aee54bc045835706ba0ce45a8408b80062794611826b11162fac5178d772332126c8cd8c1b01d22a5441e883b1bd616942a6812f16362cdc9e094ad03ae0b345a881f11675010e00e826b111627949908043108e398c463404380060074135888b264227940108beb0fae1f5412b804300f70d745bf8ceb16a1010e001801d13ca1f5c01087d504ae01ec99088c710960ec41dc826b11162fac5ec93f317c21e4442e8bb50526091c462883b00c228dc5178a11183635dc0458b7f19d623342148b511f9a369c2a180430bc5022e135888b152a4c8441e834d069e08cc11a80f9040e46646ed8c3680f700744f2826b1116398c9904061800609ac445886917d5013601d8c22808f000c4608203118d010e0018a37142207f45da8bd917d62a5407c80f316360d2c766817f0936125c103854d040a2cdc5a8805106e609ba01ec003233e080c9f9403ba3022ed2012ca95107620e45da8c93025d008600e95ff13c9007601089fb003a0094a5a82950e9a1f5c00e802113f60094a5a896d02aa053c01d8eb10cbe1d34a1c917900ca4d6c6c18f7a804b007401d8daa803b008400e804d008d007601089fb12da00f400e8c0f0cae31640268024803b00840268b7f007a00844fd93670a16) (ReplayFast.packedGroup 6 0x81e517873b1aee31e4302404581f20112101c525106d07de3d484e282f300640bc400186020002007c841001d058e25a8162821f1adc08741f38b121262051c60b014507c646682d2814f57fc05341ef90961302093c6d9024d048642f812083d318e435241e78c721bda0f2c639177d056e31c815a83c3199c13541d78cc209aa0e5c66304d50726a5a826a838b143413541c38d3209aa0dfc69b04d5053e0a7826a82ab055413541b78cbe09aa0d7c6e704d506b636b826a83571b4c13541a98da209aa0d3c69704d5069634a826a833b1a4c13541938a2209aa0c8c6e304d50636289826a830f142c13541858cae09aa0c1c5a304d506062ce826a82ff006479e417d8032227a012c793004905e655d808a800300043194047808e022a021c043011500c6018808a820b0fc4082416b8c72060a0b1c74b0b010576312819282b3109413b41538cee151a0a5c7fb0af502d6ab180b481470dd405140498c7201220a4c367201d051e013831882871e6c213413d805617fa09cc0630fd904de312841a80f301e411c412f919a355a093c59b1ae9049642e8b0082431d1466041198a5e115208bc61d0dd104261b68410820f1d146ad40f18e8a315a076c29504ad036e3a485ee812328f4048407f9e9e01fa06ac2b9011501cea86807281a732d404840d1945a0242067c66904d503363cb8768818b224c45540bf8032022c71e8be0817b1d141b240b580ca034ca5f8de30439000e00194a48167000c5a940ad80060bb2055c0032759029600184e08143000ca0f409f80060e1a048c0031521023e00188d08117000c5f540898006235a03fc003174501de001886080eb000c3df407380062f5a030c0030f8901360018bf2808f57040214017802e1e02021cbcf176a2e4c8cc89bf1472287c5ec40418f5246e201dc0fd1a8d00c600c8be111ee2f62012c7310b1e38e424b80248027125c009402593b605e2010c00326fe2df200ec03b179d00660df801d04d6222c990801913ca0a6c201802500422f62012c847109a1d343a581510351008600e826b11162dfc00e89e52642006414d840300423bf4016808b04d6222c0128b51061e00c42a2402d92da0222012c02d0042007499080190116279414d8403104610f48c48025075e00c614687d100810096001801d04d6222c990801910362f845f5879705361ffc4f2884b0122476c51b8a2f18460d745088d77007600949e0402d8042007499080190116279414d840304d6222c07481ad00860ecc1d8873f0fa2212c048846123b628bc0188c231aee00ea010c003003a4c8400c881b011600843e0824904d6222c5f08beb0f2e279414d818f0ffe2a5444c931f107a0ee403f802d008e03a4021843d10ce4f045178233046a306c1a7804d26ce0f341fa851916a2262c03082f8809b000c00e826b11164c8400c881b17c22fac3cb807f13ca0a6c201808b0086069c0da940f0fa2219c5178d77051a06b407483b90f7e208c41e807507aa2d441d68421122601349d680a10006010c00e93210032206c3df829b04d6222c08380730c5603040a98ba509ba1752026c019003a09ac44589e5264221744589305009901d60018043003a4c8400c829b036a022c4f2840300ea11ec03b93ac808f022c010801d04d6222c0238b7f00060074135888b2642217400c807f0772206c3e0824917c20a6c0c787ff17d62a544f29367079a14645a8807300c31e5c41e88672782244c6d38a37046a02f41068a1d1422079a023c00300fe0ee400e826b11164c8400c881b17c22fac3cb89e50536100c3ff806126ce0f345a88da710ce4f040fe8a37044a0e4450889f9008e230c215808f0746475c0a84061803a1a22023c01d04d6222c990801910362f8404b8bb50936011a016c0030116008403f83b9003a4c8400c881b0f7e09ac4458be117d61e5c4f2829b0806063c41188210ffe2a5441e885110960c3c4b6839f074202445a8843d0fb628c451b900d0a1234ac5089367064a027c8c48bb5008e00b40dc93ad19b2018204fc00301160074990801904d6222c40d8be113ca0a6c201818f10461ffc0da93ad013e02863088b00813f000c05b8beb0f2e2a545da8107005a18ac06085d1174901fe00e89e504d6222c001807f17d50246001801d04d6222c990801910362f845f5879713ca0c3c9c88b508117000c00e9321003209ac445881b17c22fac3cb87ff091a27e45088a3700f7000c4328bea8043007499089e500320a6c201802112da01ec77e808880f7000c00e89e504d6222c5f5807b00ff0d745bf83cd16a101ee1dc8021003a27944b6932100320a6c03d81510746000c00e9321003209ac445881b17c21ffc5f5883d107244bc68693c114622cdc1128d2b03f607f410b832316a101ee021801d13ca4c8400c829b0806285c048807310ba025c0ae407380060074135888b2642006440d8be117d61e5c14d818f0ffe2a540394043800600744f2896d04d6222c990801910362f845f587970536063c3ff8a95281e06b414a804301224bac039cbb5225e28dc508802d8a860782010c003003a09ac44593210032206c5f08beb0f2e279400f80210fb6542c01680410746010c03980e910ce28bc6bb807b184600ec42e8f0280f7008403ac01d04d6222c99089e500320a6c0da81a716fe4d9c8ed88cd00e9)) (q (ReplayFast.packedGroup 6 0x32dc60d87f90fee48d4703824304d64b7c1398bad114e1b14176412180322a5406a8bef1636219c17e80ff146228bc4a08b371d7e077469590cf0fe606bc10540f9a5f203e417680c1006e048455b40c1803221a45188cc3190e0c645178c1b196e03545f78aa5018103e643484c30ebe03e43d1803681f300645188cc3064628bc65b8bef176a266407c403790d228c46618d2b0ffa00dc5018027028d00de420803685c700645e78bef196e3cdc54a944505c62ed20a3c01906bd00de41f87370e6a00dc0a340c980320f1c34580c915550d9e00c88192c2d0d966f08dd91d3a0b24226413d8686219c09e8a3085d70064175435f90ce28c452185b30ff61ff491e821f083e3f4a1adc731102e381c33d41cf803221a45178d77196e38540e7411583ae063408a401f831a007a176c1a905d90c9e0799186841b306cad740539986276c9d780528173103412180b9041a0c9a0e2c1c5178d0a261448bac869b0dbc0e680d9026906be06483ca81b71d1406d87bb095e217c0d78afa86970acc268854e81f70c14449873117ea539c8b8858b01f50d1ea198aa8840341f40208201087d0cce5af830515062ff45188a2f196e306c61a8b5f066645241f58c150bae0022199d5f517561b04199408d8aea0232138c18303220a9a019ca2f196e28c435888910cda3cdc138893100650d162c4866d127d0cee2cd8ead1e990c5e5e988052bbd057e449903720063fcc18283eb062d036e0c180db0e8a217c0af80851d464bac0c680ce866730d419942a7854e072c0aa935a817b1eec05e4333978e095c5af4163830606340b184608663217c3a28e7b10a612d403342b183020ac2196c2750657212c05143298f761d140a44325909625b42548dc480a7014c2dd431f80a607da181c1a30a9600a2060ce070b5a1b3a029c0c100a50bbe2c48f4684af21a45178cb721961e8c60d914907d62aa460a8ff30d0e09cc07b85db04ad03e617e80f90f464d4c2d685b30e6a0acc4d182ef089603dc8a142e990be049c304859b1cae0ba201fc6b3007e1c1a141c2330506243209eccc30632321c44a813c83b32fa40ec89da851319b42b685b70d5a46646fb895b05121282096c66d0fea04b20a3c147064e1d441c5406d80da47345ac42b98d5e0ae2144c67f112d00ce2c48cc3006504f614487eb19861ccc2d9841f13b60c0c09e85bb063e50b2019c9d90b7200cc494402989be49b2013c02b004e00a48fe8a688647343c53e425588da119412a821e8633162433c91ec862705540d681ca86030bf431a8be90e7a0bbc07b837e85ef101c101c4af23610486308878d009a029425787450242300435a40bd895e02f20e9c20303a50bc6294852b1bf1026e2ec809a85db060c60941db88d6076a154c85f10a20aa2175ca031986276cb0d8c7685cb4e5424b871c85c7161c1cb42e1835a4d6a0e9c1d3106d07fe2388041099a53b42b8868e81f31b2c07c81fe85bf53b40984237869a276c1aa82370492018212bc40d29cd04560c2825681d702e4075811485ab0bfc268852712b20ef4132402d853639cc253802c85a719cc88d42b1831a0ac204dd0a901350b3e005844709b5079e0b9832280fb01f40f341c18e960702095c59b10ba182436d812a859b217c18842cb9942472445386b1175507165c58bad23362f4a0c5c1c50315005e0b0881b002d06ee56a8e05067904ae72792a51ce500d62ba8c9513ee37dc385866b0376174c095846300690b1e3988807194d0b160d19240857b22443588cb885731acc15b42b188fa0d22153c19303ad022e04583ed179d0a66ab18fef01ad09be427874d0e963af2122cc29048a0cfa11ac8511fde03920d8c3cd04d24684128935b02aa345a07dc0fd05664b9449080fa826f063416a411787e2206411a863680a3189409b80ff0f7601440e8811715b505060c3842c827f213c3a581c9076903c61348187263a07840eb81b101e101ce1378073011504a678281290e760bba094cf050ed21d9c11a812882771e6409f813b0282090c13286831e0a0bbc39d84910ecd055e30a95ff234232f40ab42918b5a229c25d88a884fb5214758935b030a06b40eb406b92c2279c175806b00de1b320dcd1a104ee2074128935b038e04040aa81b884ef46843a295ff0faa064c0c6818704a24d6c9b3802c84e7203436e42718b5a3cdc36e88a684d31d1440e826884df0d741374159830e019208bd201036a06cc08b806502ba056472f4157985e055a137c07316a109b62ba82f120a909ae65b89991da60ada090c6d9096e0484a88823b197903c69ad829101e109a60c987d484cf01940a781ca84c3064c0c5c1ab03ad038639280e10aa2062c3ec41958c2a2d3a0b8c3e504fe28e44fb8a2f196e28dc50e85750f5202347148d65037605c40ca843105ca20dc3fa87f3101a0caa046c6bd0d76228c4528837054e0afc04682c284bf061c0eb40738fe201ca12dc58f112247244fe8e1523ea427c27b42578392072a12ac9af0af9007e00f8747096a32f42304253834a069c032424d82aa033a123c23325c9079635880c68207056c0f28102832306bc0c8935a848b075ca9681e0807b216c083803c84831aac110409d8e8a206c04e423d893e26844d282f904620ab211cc5751aca18ec38642238cda0102110c6770b120952104c0f705f1) (ReplayFast.packedGroup 6 0x1f63f8805280ab03ac5b040538006014497c8bd901aa2ff45178cb71f7a014c5e7812100aa2e4c64f8b7f003209245fe8a2f196e496c60d8a37143a28c44c082fd0b5a4524038829d1292259449a815f16d200643fa8277058633a202ac019179e0ca45da94451a8232e43ff8b7f04ee54a2029c05125f2000c5bf8019033a1bf45ec8fbd152a060417e825700aa2da2028c01925f21d7c001805100fa02e43f88a87178e19c43588e590fc22e2c5ea8329175a0b2c406880b10d232845188a2f09ea27646bb80528173006405288671462290c72087f90fe200644338a3913ee28bc65b87f7150e2f1c12186710d620af413988352bf901f600c805125f2000c54a8bd901aa2f3c5fe82bd154a1ac45188a37145e1ffc717880d13b226b465b8d7717ce01f405c8b931c5234cc33981970d9d02e63af84c3017a2ed46c9805280fb00643a289d9179e1ac454a875f1ffa2cdca5c8e3f00fa2e4c7148c9f1a6619cc0cb840501720b0203ecbcf0ebe130c0298bb510be395c2bf81b500fa2c62029c01919ce1ac42c780532331014600c92f900a202b44338a31146e28bc5218a1d196e030c0028e410ff21fdc0828107150e2d84121942301922eb400c80030c12258412480ad02a20b0c3ff8291106d041e3f880c2820b030c3f8801900a202b406187f725f2219c5188a430ff239045178c1b196e2a945438b2f043e1dcc0829149055d032600c8cb70b1e1b044fe80c881870144056886717263ef40618bd9145e35dc65b8a310dfa4be4001812d176a4de414b885f024e051c5b4810702a2207c3ba8c2f1ce1054600187452806049c42f87452342055c3eb8c2f05d20a341b4410790be2d3c083896d185e4d6c30092eb052a503a0a3cc1b196e0fac53b80c4825b2a5405cc6c1091e02e2061c05117262f640568867145e35dc65b8a3114064be400180611d7e52e43ef918d17ce2dfc3a28a950dfa02e45da9379052e049c5a786b504a225b46d383b907620ebc77e815105264eca05cc0190b1e47248c190a9058a461c104827280a302e43f88b77000602e43f8812d0f7618740288b132cd61d140a3859b0185051e5d688691c060c9a05cc0b916fd030e09384af0d6902e600c8bd917fa28bc65b8c1b14620354552812d25f2014458d82fd0b5a381c15982af003234ac54a81311b92030c05c91a70eaa04f626889da825b4be405281210fe22cbc00c88671462290c3fc8e41145e306c65b8a37143a2a9426186fd00322a1c3fb821f048626ec2bb8fed1c0e0aba090cbd9014a219c51892f91d7e34ac0ee80b9952a1fcc05c40eb862603361348e9a819300646bb8cb71c2a344496f40b985fa17e202ac277234226140d682a680a3000c1bc805080a70b3c12d403782de13ca001c0a11dc20064029804d000600dc5438bd928622f1c5a48bd310ca1fe467b8a311986290c622889f0fee0c74132806f068601cc02a406f803216240ec4055803228e44fb8bd9150e090c17389a1145e32dc51b8a11143a2f6c4bf80551a46496c96f82c9057e017682a8314806f014c02e807325ba013401b405d80064b74029804d00f628c40398bcf152a013402e83430191014e770800300a62d24039801917b250c45e38b7710d240ec51894e115fe1fe43fb8ab70e8a01bc5ed81d506b2206c120406f80322f645178cb724b60154035d23525bd014e3f880730006035403d8a31179e2a5496e805d0686014a02ec0190b66162409640538032035400192dd00f628c42d98a2f196e34ac6618bcf152a4f2492d805d05fa3cdc2d682b7087e3ec49d7805313b6125405c812080bb000c06a807b05c628ba001cee100ba2ddc02e92dd00d61e8c001803680d72dfc02ec05d25f201ac116804d17a601cc00c8bd9068619dc543858919f6219c55b87f70ff20f1c5188a2f0102099460d8d7706022eb2035c07300de017497c87f100d50306040942280d72f84398801900d6020431a8bb480df08b402e406b81aa04f45f3405d80321bf497c80c1009a01ac0d78a8717b22e2c5ed8bd304fe2f7471e8cf7146228dc5178a39198628744d68a11196e24ac3fc87f71b5a099402e828f0486068c47c89ed127a051c037848909764b7c09484cb0286012c1ae80ea80df00646d681a300de0afc1648837019a1db424b8f8b0cee1b320d7c0c125f201cc0d7406b8032030402692f90dfa130c0398867035e28c451b8a2f150e2f645ed8bd3148628745088cb7247a1fe43fb8bdd1a46090c45381a30372122425d92df04d61db441b8c07045e01aa0dcc01900de0afc0e941af809a00dc06440f980320852064c019009a219c5188a031ade28bc65b8a3714223a145f78be1278222a44fc88a70e620c0a060c07300321bf40608bdb17b2032405692f9171633dc13f8a2f196e28c43fc8a870fee090c49c8147000a2d8451c892b183628dc50e80f90bae48d470392df04e615ac55288a7106e06a40358ab7219a06e458941478032382a07cc01917b202b45c58cf704fe1fe45438a2f196e2eb42c39235039d030603980c9015a4be44338a31140634ac01380f9006e006442f86fd1f7a2fbc3a282fd0182060c12b81a910a62da44b6818d049a3c2a07cc0ad10ce28c45018d2b004e00dc5c9849529e653b418f82ea81934be403980f917b22f6c3b980c910d200645ec8a87145e)))) (q (q (q (ReplayFast.packedGroup 6 0x646b14165803208820afc0192869009600c8024802700640094009803200220aec01919fd055e00c8a9c82a30064221414780320b0a09ec019033104b600c95e0824f0064891412180321a1a089c019102d044600c927e820f006470a4105803238e207bc01919f103d600c899881d700645f440c98032539a05cc01919f502ce00c8e3c814f00641aa40958032522a043c01924b501e600c914880d7006464b4069803241aa02ec01913b5015600c8d22805b006445440278032192a002c0190731000e00c8f36800300045bb801900aa0d0c0008bd91692009c5e98bff146200145b083fb005a3ed45d6858f119a2a1c52187f9009a1fdc7208265145e35dc60d8a371422000c3b98c0517d20764255860501ee2cbc5c5876302ba278a016c01900022f64013804d00aa0d0c3fb8a8716922f4c5ff8a3114861fe4720828f126a00145b08a3913ee28bc6bb89d9000616bc5e38671156e4b4c67d83fb077201745c5802d26ee46046ca81651ac5017600c8bd90ce22ffc5188a43150e1fe43fb8e4104ca266c1218a3913ee28bc60d8a37135a039c2ba86b305723cfc38686a302220252016cefd01ca182c262805d012e00b202ecc3301ea358202ac0011692009c001805516ed016e3a6807880ab00645e9804d17b62f7402a8bc717b22ffc5178cb7114e1aac3f08bd51a460f94518800516c201745d68c890302016a02ec01917a601345ed8bdd00aa2f1c6918bd917fe28bc65b88a703461aac3f08bd507ca28c40028b6114861fe42cd805b0fee3904552806a80b7067402882a7031a061c14980a680ab00646918bd917fe28bc65b88a7034628c452187f9146e284450e8a8724fe3d440bf87f725be099415f82c913460172028c181033a075a000c02727561fc402a8bcf004e01a497c800328461e444338a31140635bc0008019068619cc02d879110ce28c43fa8a3913ee28dc50889d91a561cc43e382fd0a8601444ed8be9040a165c26882f9136a0ae4059891302d205bc04340b3803219cc02d816d02ce021e3849035010d00063c888671462280c6b78a3714220d0c2d794230f8e02cc3f980190f22219c51882ff17d21cc44ed8a030fea28e44fb8a3714222604695826504860b544cd8205046200043ae8475058e08e40de82b6816700643fa873106861f1c17e854313b61fcc17e873104ca0a14268895d040a0a0a034c0272756006402a93c9004e01344338a2f196e28dc50883670e62205c50e8a3125f21f240348c63197227e435e82af055a257c4d282fd1a1a276c136844880d300649e4804d10ce28bc65b8a37142228c45018d6f1836290c3e487fd02fe0d6a02ac7f10006009c03492f927561e4405c8867145e306c51b8a1100aa1b6c2cd860919c639cc074848d1a9602cc1f28dcc8187020455b40b98fe201a401392f927560bf406080190e620d0c5da858f1bc901563988343176a163c02a912e80d31fc403440a792da386a04dc0190d8e0fcc455407d80321e444338a2f196e28dc508807d07863c5a03ec0190ffa1e4439888170cf60fac8c94069804e2d4400c86fd17c21e443988867145e32dc5f78a3714220d9c40b8a31152a01f42eb8e851a4632e40d18069056501f600c8be10f221cc44338a2f196e2fbc51b8a1106ce28c454a8bb51d0a28d46918cb90346026a034c54f05fa3c1409e40538032210c1868e15089a0ab415b8f2f136e0be4280844e80a30bf40f38d52804f01441a1885b004e01f45e380530e8a206c05c80a70f1a02b43c080bd091a01a45d640a7803202e4013805100a6206c3a2834317b201f45e3867125f233ec1dc83bf16ee2d841ac83fb014e1aac1d880e7064a2e2a05cc019004e0144029881b0e8a0d0c5ec807d178e19c497c80a5165e219c1258a3116ee4a9c5b089d906b2468427c86ab1412190c2c78bac80fb009c02880530bba2dda029ce7f004f1fc4013403d90b61eec04284030079009e3d18bfd1462280c695802700a24be40018053017201f4a1140a98e8a216c151937b044a282474f407d8032206c3a287c7179e2ff451c89f7145e35dc51b89ad1462260469587a3068616bc3f987f502c21f5c27c827b00fa4e0c55c80891726327c17e80a9107e165411c80c305aa2da48d08a0906b1030e4d68205234e00040f58113044a4bbc26540a980320bf44ec89811a5642a4a7387350eaa47543a98d530bf2131c0b980a90a4e152c1218541073101f600c816109f20d0c5da807d0b1e1d547e940b980a61e8c5fe8a31140634ac0138a2f1aee014497c87df17ce206c3a28ebf10b60d0c0b087d709f201f416b87830406018203ec019179e276450187a3176a163c35691992152190c3268673216e04c4291903305b5014e029805080ab00640ba40538fbe2f9c2ee8b7e80a34f2497c800300a2014c02a94230e8a01f45e380b90f1a02b40a48bad10663d4205cc019178e219c5188a37145e290c0028a1d196e1fe40bf8b6124b602e45c5857501860064925405580a6014497c8003284601f402a80eb16c2001452880c881d7000c0ce818101d503260ce8181106603ac44e405580fa508c0018051033a014c0c092f910ce28c4002805481871fdc06140b980322f1c4338a2f196e0ac44b680b913fa22ac71f83e503920ec41dc8cfb0d0a030e96f818f019902e63558e572865) (ReplayFast.packedGroup 6 0xfe28d8009006201344338a3125920d0c30e8a031ade00ec01f81f9284500fe000884b03361fc413a8bad165e0c14022403b946e284442e86db010239c43f8848d1c6e2f52018c009008e01bc5b48b1b16fe2f843cb886d147227dc5178c1b14622f3c54a834300622e942c4866d011615b405d830501d6066401f80ef07ce0aca018cbe10f2e21b451c89f7145e35dc60d8a3714222f3c54a834317b21cc40188e5d060a16142cb859500762e4c64f82c70fe608e416981bd0b3100ee5da8bd9179e2a541a184c30c16024c2e5866b0ada00fc11e803a812700042408fbd2712024a037d2d300120d0c026886714624b240378099102a1bfc02688671462280c6b78a3913ee28bc60d8a4300120d0c3388fb319520aac3fb87f10ada039c1218bd30a82390c15c406f94864b240268a031ade27646619633156e1f1c37f86711f6632a477082ab0b1245ac73c8529043e09944d8815300de0c2c1ca838f08824aba04cc009009a219c5188a3913ee28bc6bb80470dfe280c5218343259201346b789d90ce23ecc6548ab707720aac04993770b1e460435681670132561c382838f0a4a0664132409380020d0c42e859b0c16028c0dd88530dea09bc143809306da174410e848100be07a2023c17d16fe00040be8be10f2e2f3c5b4810d00120d0c0238ba500f619b40458a37145e28e450e8c1b13ee15b400d8305172600fc64f870d02d205b42024047800203741b7817d17c200241a18157008e442c3078cd5024641bc29b8fbd241e0dda0dcc70d0d661a8a0cbc7f701a105f60be935925924b4c0ab8815032e0004004834325a6055c1b781b9038905f6969800102fa20ac1b9800906864b240e281b9102a065e37f88671462280c6b78a3913ee28bc60d8a37143a290c6618009068619c46548fb31dc20f042c4923b1cf2065c70f8575048621040b482b8838b20ac4338a2f1aee1fc40e241b980020374307910b19aa048c29b8ab7241e0a6ca01417d8002005496940fd974a21ac2c4887281df0c147cb834f01de03f20abc01b000104ce5b092f7173901162c78044822f00040e8836f0c2a04ca089c0c501ea089a088c001031a091207cc32314f102be04b81e4801300240578be116d22fbc5ec8bb50e621e4407c410792e656ba07cc30510ce28c45178a7b00b9014e0ab87910e622844afb830d020e36f45fa836503b6014a057c7f117a62f6c46f8b6080d3510405740518d160f0c0be4009801201442eb8be116d22fbc5ec8117174a1cc43c886fd060a219c5188a2f00ba162403e40098bae01a437e87f117a62f6c5b08a8710d228c45178cb71836002403ec3eb060a32dc60d88eb024e01ac03e40d1812e45bc0fa916a80d301a45e98bdb178e2d84543856e80d34f244348a3913ee28bc60d8cb71462290c02880d116c62f245cf87fd0d023ecc00187fb00d20c1410240d190d228bc60d8cb7146e284451885d70e621e44068894b0ffa044ca7081b901f257d4182807d80f2153a006c5890cee45ac0ab80bb0019014603e805117c22da45f78b372a525742028d04d00fa4d644338a31140635bc088805109ea5382028c0010c12166c2eb819d035216d42e58ab700a201cc837818d039604741438ef527720864145874d203101f6088807d17c22fbc5ec87310f222da454a86fd0bae219c5188a37145e284465b8c1b17ea044c18288eb200601e402e8233069501f6026904d10ce28c45018d6f29c213d40f34009815601f46039097060a0fac801800901d609720f3c111156e00040ce81a900a201cc0c6821125a504462eb8117022253849e49359016228c45018d6f145e306c65b8a371422079c5e9888f165d079e52187fd02a22f2405787fb1f663cd418281270d761c620a8c7fd01f2223c5964117952a2f845b48bef17b22f3ca9487910e620c1408b8867146228bc4c08cb71836339c016806b1d3a3cd48018ff300e20a74004825d12ba24d40a8813d053e3182088d4e103ce04440268867145e32dc1038bdb157e2f1a103c8671462280c6b78a2f196e4f240dcc07d17921ac4057411180020444415832d0386332a088cab727921f1c4338a31145e306c65b89810fe22f4c5e38bf502223cd418290031fe60fac15b823321d224c44ab81b8840b049c80f41eb8002037488581bf038604220c8c1c3032201ca0f2c67103c9079e5bc8a7116ee2d545c08b750f2237745188a37145e284465b87fd01f1025e18d80008113022404b41dd879e3d12000c001014107660c181a904a601cc13340ab87de02aa0dcc281027905a679c8f20828f340453c4129810e093a022c22f146228bc0cf805d1836201c0228350804f1e5c0dc820710d5002e4338a2f196e0b7415789b912be0adc4d982b3146e284478284d10fee287451889d90fc207540a3867d106e02e42bb81690252009c00584fe828b4ca430e814483af0fec7da41d58f2e201491a818e83a70c4c130935a818b1b2c1f780c480e7060c12f400180e600020c7c2430b1a063c41b40f994863ecc79a80f880271e7400941cf8ce22e6a0dcc79d020906d66e1817c835f21a41068a2e835b043c5b840ab8d8e031204bc85d256a1164a9080970155006600c8256833300640ec4029803200a20cbc01904a9063e00c829082ff006413541178032045a0bac0190b5905be00c823682cf)) (q (ReplayFast.packedGroup 6 0x2f82021c00127920054415807910ca28bc65b809500d20fac021407d97c254a40bc40798002175c00a882b021a4f24a7087c907d621940af8bc1146228bc35d86bd03d6280c65b8c1b1dc235bcb19802d01f62f72038c0271cee28bc65b83612c69019e5f7952917b251145c987a902bd018e70b800080bb0d8459b4059966e0dac58d405380a60322024c3631635011e0d582e080870024ac98b5b16ae057c1a08ed4804f0d845964023a12e00b435d814a80330004307827523fe14dc66a400d86560002004c019001a2da400483050046009c5bf80d506862e4c5da8105041e163c5ec8bfd147227dc5178d77183628dc50e85dd179e010c64f8e5d0d5a3f641c6849302d210146b24027800200340118b9317b22ff45178c1b14622da40048019060a009c03081ef008e16146249422808f330c5ec885b06860174397820f1036029c94883e500921b6c9f940278012003400c802317262da41828b7f17b22ff45178c1b1462330c013805d0b0a508c00080a927da3122013c0010bae2f641a1872f041e1774024937925224fb40544023801a2f645fe8a2f1aee28c45b4800900320c141a18023176a163c02e820f16fe00041a1801b0bba2c6c72e8bce8047002400c80bb28450066006801917261ebc5f78b69152a00245ec8867146228bc4c08cb71836432ca948305203623ac60a90031fe601e403587ff053a01c41598935129225740119183176a217c0b7864109a2078c0024023860a04f40f18281054201645c14019801a2fbc5b4800917b22ff45178cb718360064a94901b182a400c8c18be70ffe08941018bb4803300345ec8bfd145e306c65b8bef16d22a540048fbd182a400c3ff822504062ed46c98018802f28c46618017190e024a006cab7001a4b4a00bca79015d00465ab8b591c662d82006c00d0022018403180090e8a011c42d80168023018c00680ad0012219c51c89f7145e35dc5188cc3004e1d7c00882ef2592008c2ee881500623b8402082890dfd008e5188cc301f213d401140118002018c004800d015a009c3a2804710b6206c2ee81610fae03046ac832f26f6096462480110e35018e00680090e8a217c03180610f56011a031c009001a02b44338a3913ee28bc60d8a37143a28c45218cc3004e1d1403392c900c6206c2ee881500623b8405c86ff060a01440b28b4d055615b43598c4f0aea05a496f4063801a02b4433802700c64132033c0010012166c42f800d015a1d144338a2f1836011c94882cd01960bec25a80a8808f00340568867008e009a011cba7004622345db40318cee073a013d2d300ce0d0c00680ad10ce28bc5188a431986020407c80270dfa4b248268cb700fa03140ae8227173a00661828018804f003405688671462330c07c8a2f196e4f24a70802700620d1c6c98332810300241a1800d015a219c5178cb70102028c05e40818002002404093890302019c1a1874506da0844088819d0115030e071810880cf00040c1800910be00343a2806700c207bc4294067800200240c1885f001a1d1403380c31d29036e00081830e8a217c74a40c38686058c08c848a80cf00041b6818310be0d0c3a281eb0102214c9c48211096a058c08885c300cd02f6000874501021f5c09b926f2ac652fc06f81ed01ad02ee40d8745017a0bda006c00d25a5027607f80da801b0004004800d00360d0c04e80c3017621a204ec4af01d6027455b40eb8f764fbc55b40c38bba2ada060c867017728bc6bb80b58dfe1fc45898e5d175902be5d384f516b1003655b800d10d2011e6aa8046812734749e480af09ea2d7a031cd5509e900360368009012621a46aa8a2f1462290c3a2800d014a018c37e92c9209a32dc03e80c502ba089c0838b0a80c700244348a2f183632dc9e494e10116217c2578d96801b0004004806d012621a45178cb701b600340319563026e028e3ff911280c700041b680990012018c779825280c71d14051806301e1028e000836d27120cdc0888217043602d204cc001030a085c57c400d90d235545178cb729c200c40064093800200243a281810562558c429885f0102022c30e811d033a0a1c14582190fae1df40fd408ba7924b243f88346810306043a28063038603c2037d3c9015e1bfa036c0830001011e96487f109ea2f6a018c8691462009c0d78bd117b62e9c36a848307b5009e4348a2f183632dc5188a43176e2eac5d68a890ffa3cd43fd8fb307d6049c121806b056d003658e8b111b262c32004c00d004e00c45da800916d22c6c1a1858f17c21e5c0798305008b21ac5188a2f008a0172018c00d16d200c40048b7f17c21e5c1a1808117ce011c18280fc808f23340954027801200c40068be116d22dfc54a834302ae00ec5c980271769011660d8d7706fd00ee0e888cd0db6185448a8ac127764cea006d2d3001a013401d803100120d0c45092c910ce28c451b8a2f140628446bb8d6f0186120c01f86770fe239e49bb8b8b08ca18145e9403f860a01b2006c04d007600c400483431142055c9648867146228bc5018cc3183635dc6b787f90182120c01f8bd3162a00345cf403f8fe22c4c0998bad13c603cc3b14027860a009a01dd2d30a360024018803f008a01344338343145e35dc7cf803b0fe22eb49128b8a8077182401d40458002188406e836f03a207c409a868d00ad) (ReplayFast.packedGroup 6 0x18540d4807305260382001c001000a003400b801517de431c5d28bd9166e2a54052836f079a0c3c5e7807b011e28c451793731406330c65b80831f7a021c5c982e3000605d413882b70cd6080200bc00106de0f341a18ceb07f615149378177067e10c406c81c7020500560008005218e020c00a80171dad005604b8001001a001404180a5218e0e2476b8ae3146228dc6618a1119661fc45ed87f7002a03dc55b84f3036205cc9418316802b2adc0008005218e003476b868b0fe2020c5718a2f196e2f6c0ba87f7165e0d845c58c1b146e284400087f903622f4c29e814307e64b7a008c097000a0e245438bc7286215d407b87f7006e1c32006c001000a431c1e680151dc200345ec8b9300220d0c1fd801d003100460008005218e3b8400a800d172612545ec8a95015a09241b783cd17de09fc5188a37145e280c6618a1d135a284465b8fbd003e00442c48b4d03e653b405b833f03fa48bc8c6875f0fea04c40ba8243031e267c0bf880b106a128c9804011800200545c98bd9001201d45f08e8500224e549b2401f80022fbc00290c7002a2e4c54a824906de0f340868bcf02d605c40048068801b000400290c71dc2005400680170685007646687ca8037330c52180d0801b000400a8005218e3b8400680178cee1624056800507122b8c3f88e7914622a1c5c5846d1986290c3fc80d0801b2adc0008015000a431c0068ae3145e32dc51b8a11135a28745188a431986280c0568ee10492002403a8ca31ade00449bb8587002e04b491d851b0ff20752008c00106de0f3418786150352076402f81dd051a086c17984a507f20ed45748279023e3c02006c001002a00148638ee115c628c468e8cc3156e00340048c8700dd00360008097000a431c00a80ad15c628c45018a2f196e28dc50e8d1d27923b841248ca30f9235bc34080c70fe2023497e8bd2801306c40004005aade0014004805d000a00243f88e7c800b002403c8001002a0034002834300222da45ec8ba517260c1400c803b176a00941168be0803316241118bce8023000400a810d001a0014008822d000a0d0ca70803115c63b843f88a3114721fdc3fc86ff150e2e2c52189f70aea039c02881b88023000400a80ad001a00141a1800906ae004400c803b10ca0bbc5188cc3148600fc0f9916f016e0ee455b964103f100660028343015a00440188ae3156e3b843f88a31146e28e43e387f70ff21bfc5e98a871716290c4ec8133142227dc09d84730e7615b4773400d801201e40008005068600241ab801501ba0cbc045800d015a21945178a391aee00645da8b93179e007435680e9006900660028343102a1fc45d68bc70d5a039a006c001065e0374002800906ae183c8858cd5003214dcab193890212114438d81cd069a049413183fd08610016ab7800500123dfc0008005001a0024a708e7700ba020c0518001000a020c030805700120d5c00d8039003e074430a81ef032a217c08b813505760404013800126b64c0c168823f066a10c2013c85f00c21f9c2ac82d70569006e000801f0dfa0034002800929c23b84013801b00ba328c1b08094804f3b840528091279221945178d77196e28dc518858700ce2f640298be0803f00140048f7f29c200140528009003e01c44324023a7921f249bb8ee10d6e043c05f401f80020034a7093c9000a00241ab806d00c22b8c5188a37145e330c5218a11196e306c02e8027156e0c840a380230ffe007cb19803910be10ca00fd3c9014a05445ee400d800a00247bf8005001201740048357000a01b402b800d2792145c4328a31146e28bc52189ad196e53840138f351f66432c3fc812901a629d2006c00103a24922002c00900f20004049800d0dfa09240868015015a00140538ae316d22fbca948bd9174a2e4ca798bb5146e28bc0af80f5135a32dc36086cb182a05d413982b313be23e402581fe800b000400a807d012600340568081152a2da45f7952917b22e9424a8b93060a09fc0af8a31145e260465b8fbd02ea01ac00f858901562d3402094ed055e18f410f8005054231ba053d2c9209a028e5718a31198603e45178cb714861fe48658ee10fee0144121817f236d02068268001002a02b4049807d001a21949648cb309ea2adc00fc1a90002005400f81a500e501f60008093001a1bf4124800929c201e47708015194601f4040809480fb01f45f74095809a09fc5188a031ade146c826809704fe13d45178cb7182a23ac1f58a311486014460d8a0317ea2f7409087310ff6068412385f2812700340048079011708ac00040538e62014a040c04d10ca28c4517904d00cf01345018d6f196e290c0894043800209840c981a7034a030c067401797c62f6c1728b94801b003400b80ad10ca28bc65b806727925384a2188ea802f0004004808300f100360048079001a02b402193c9049200241ab810d01022b8ca708a37145e26b465b8017179e54a45d28b93092a327c79a806b21961ae42664017801a00241ab804301022b8c00b8ab7003e061c3a28a2f196e028c3ea401f8916007c06d40818002217c2cd80dd0c1e442c66a8019024614dc427956305524e2408484b515f60734b1c400d8002010c00480830092003456f8017013a2ada006c0010f7612bc600860b001a05247568e2304e9010e004804300f30d8c58f406982f2))) (q (q (ReplayFast.packedGroup 6 0x2f3c9378865006228bc0008d770041002e0078015000e000c58d800517de002c37e8011166e01645378a2f1aee0c9c5da9379052e0cc47de401197b20014019929c8017001c5f7800f002a000c58d8005004a006c4328e2f145e2f9c6bb800b0021003e00a8005003e001c5ec8003004a2f84398801707f6009c0eb8049176a163c007801317ce2e4c0ee8efd0289009e002801707f6019c0038bd917c21cc400a801f00062c6c0128bcf10ca28dc5178a111aee009c59b926f1c4239744008bb526f221740404027800a000c58d803b004339745da4017800e2f645f08731002a00145f78e8500361bf400b8021004a01ac02b869d00e5005e14b86c1017d00560038015000a00247de4015868600145ec8be11d0a1cc400a80170043343459b4017803e06040ce8021062601ac0e4818b1f7a00ac9ad40158686001400f8003011e05e41f28067006a3bbc21b8435002e05da007c00717b2000c58d8a950b1e03cc8978045146e28bc183800f061228446bb86c30029006e0038e91179d00461938bb4800f001c00d80110685001e002801b000e025455b4023803e009400b808300ba49da00dc01b156d0086012845f008e072a00dc0230022006c01080030046027c1c180070e8a00140128093234209a40aa803701720ee420582a5181e0a340c28115004e033c0c48158806f19aca27803704fa06140c3803f181d00860028009000d006e55b8023002200140038019030a006c00180230042009404991a102aa00dc05c83b908160a941d8828d022a033c0d98253030e063403186a8806f19ac0e9944e80331d140128019047658da016c0090009006e55b80050046001c770801b0011008e55b8023000a0094003800b005900ce3a28025003e005c035805700a6020c03a869d00e601ec2e3850903821dec230402d800641344328a2f1aee1fc458983271759008e00280070e8a02440c08025012600248d081550046070c0df803f0df20192011c2a703c234640c3805080171d1442f859b00d201d2003cab7000e0d0c00892d30016000c4328a2f1aee00140038343004a007c03083fb00563bf40ee80e500de0bd410e803700be02040ad885d025e02d2003c007156d004600d8ee0800f001c0018b1f000a002c1c48f7f016228c45178a03183635dc6b7801126ee0c9c3618b3917c6067c117817b06a5004682680070016000c7bf80b10bae28bc65b8a3714222c7c28d809b180e0b7415782ad128626943f88b2f17ba08bc3fc9077062a00cc3da4007aade4134008800726ee219401180050056007c5178cb7008219ac0e981851dfa303c1f281b7005a1ffc63640118016001c002956f0302009400f807701220204937808a800f55bc00580431dc221945188a031ade28e44fb8a2f196e28dc5088d1d000a009400f802b04e219ac07b800700220762003c003209a3dfc1558b1f0f92352403687f102ea001c0948bd30f3e35f2021d56f000a009400f802b032209c40df806500230774146825101163322005c0110686006c0058ed680833b844328a311486330c0968a031ade00141c480f705e20102008d2d3156e00140158003001600447708017004a219400d80990046074c0238253008609440ee401180222ada015c3f70526019a008c00b1dc2004400dc5890cee00141c4886501ee39e451882ab005614a400d4011800a012c005824900060e248268b1f00f2219c5188a2f1472280c65b892b13ee35bc0ec86ff289e352404387f1036a1fdc0ba82b30022010447c804f0235012e00f801d05e6540a01dc85d004a4a441a1801f002e01ac01d806100fa1d3c61f815a80172adc3f8800b175a21945178cb71aee012c5bb8bad0686163c0028003004a007c00b806b00ae01841fd805300ce020c03e807b13c603b447e404b8fe22f4c55b8005209a25fc64480b30f920604355819d03a6045400c805a80171fc45e98a870ff22adc1248003000a012c03c904d17ba01541f98b77011a2a9415e800a8097001400180250b364a4442e874b0e9a01c402980890216338c751804a80a7014c037408d8302009400f801700d6015c029806f00fa070c03d81411e3e0a9c23f8f708007000c0468b7e812b216c012874510361bba049c0cd28450246012818110a5023600192d281171d3409f400186760002041c235000102060dd800080fb09bc000407b8532000203aca9f000101ce114800080e33814000406f85b20002036c097018d01ae0ef800080d30c4400040678a8a0002030cceb0001017e06b800080bb1b94000405784ea0002029c579000101462e68000809704e40004041812e13ca01fc3d5000100ee7c180008073345c000403781be000201acc17000100ce04b821280630cf4000402786720002012c30f0001007e1e68000803b086c0004019842e000200bc36d000100563c8872a801b06b45ba400380020014863836f001a029400b8015152a2f645d28bef0006162400c81d100ba020c4338057172612545178b4d03ee53b465b80b70fea05d409a82430c2a05fc5da40198002000c002800d002e00545f790c7174a02941c48bcf006601ea001c001000a431c0068017002a2e945ec8b37014a0dbc1e6800303a2020c5718fbd172612545188a0319860064935907c80332e943fa86fd152a001433587f30aba53b42c294f303a6) (ReplayFast.packedGroup 3 0x2e0068b6e801319dc2c4916f005e0aac0cb4007807e009401c83af029e579a000c007000200245bf8bd90fbe000c002806101c60fec00f802517ce3bf40ee806e8013001c5bf80071f7a002c002801f000e2fbc0018b1b005621945178cb71aee003c0048049013605d41938aa5055e2ed4617801118261c0465e8ea3181d00460038001174a16245ec8a95092a0b7a007c00700022e944328a2f000a002c00f8bef004a2f3c1a280088017001c5ec8be10e622fbc0008ba5152a02fc742817910ca39840d18a31146e152c50880291a8500060038b7f0006001c58d8005004a007c00a800f00160fec116802300ce)) (q (ReplayFast.packedGroup 2 0x2adc00080ad0006004403f8adf1462330c52180092792001c33b8feb0eb22dda003ca2f1aee000c00680050032009404e8185001643643558115034a094c01f8007051a0074a8a840a801300141c48009001d004600080ad029a0014006801901ca009402b80530902017c2848348801f00b4006c04d0001) (ReplayFast.packedGroup 1 0x142000406a8003014a0002001c003000202b455b800d10b60014012803d010a007c15283588007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459140 : (runProg 6 (evenMask 217) (s2459140,get4 s2459140 0) p2459140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h114 h120 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z2807 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z849,Z3775,Z849,Z849⟩,Z1575,Z2219⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3101 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3921,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2341⟩,⟨⟨Z507,Z3376,Z507,Z507⟩,⟨(R u57 Z1225 57),Z4015,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1876 u5 5),Z2439⟩,⟨⟨(R u70 Z670 70),Z3591,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1422 u91 91),(R Z4101 u32 32),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R Z2061 u120 120),Z2641⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2846,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z896 u114 114),Z3833,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1624,Z2262⟩,⟨⟨Z391,Z3211,Z391,Z391⟩,⟨(R u6 Z1065 6),Z3943,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,(R Z2376 u126 126)⟩,⟨⟨Z557,Z3425,Z557,Z557⟩,⟨Z1286,Z4034,Z1286,Z1286⟩,(R u6 Z1918 6),Z2477⟩,⟨⟨(R u7 Z704 7),Z3644,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1460,Z4118,Z1460,Z1460⟩,(R u121 Z2100 121),Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z3873,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1647 1),Z2289⟩,⟨⟨Z431,(R Z3259 u125 125),Z431,Z431⟩,⟨(R u7 Z1120 7),Z3961,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1798,Z2394⟩,⟨⟨Z599,Z3483,Z599,Z599⟩,⟨(R u27 Z1328 27),Z4052,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u7 Z1967 7),(R u57 Z2506 57)⟩,⟨⟨(R Z760 u32 32),Z3707,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1490,Z4137,Z1490,Z1490⟩,Z2147,(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3050 u91 91),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z3903,Z987,Z987⟩,Z1687,(R Z2323 u125 125)⟩,⟨⟨Z468,Z3321,Z468,Z468⟩,⟨(R u71 Z1156 71),Z3987,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,Z2418⟩,⟨⟨(R Z632 u69 69),Z3546,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u27 Z1384 27),(R Z4083 u114 114),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z2003 71),Z2606⟩,⟨⟨(R u1 Z802 1),Z3743,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1532 u126 126),(R Z4156 u126 126),(R Z1532 u126 126),(R Z1532 u126 126)⟩,(R (R Z2191 u44 44) u59 59),(R u56 (R u54 Z2755 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2813 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3783,Z858,Z858⟩,(R Z1583 u91 91),Z2250⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3110 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,(R Z3926 u114 114),Z1035,Z1035⟩,(R Z1744 u114 114),Z2346⟩,⟨⟨(R Z525 u91 91),Z3384,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4020,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1884,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,(R u57 Z2070 57),Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2853 u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3840,Z902,Z902⟩,Z1628,Z2266⟩,⟨⟨(R u65 Z403 65),(R (R Z3233 u59 59) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3947,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1775,(R Z2381 u126 126)⟩,⟨⟨Z566,Z3436,Z566,Z566⟩,⟨(R Z1294 u58 58),Z4038,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u54 (R u6 Z1924 6) 54),Z2485⟩,⟨⟨(R u71 Z720 71),Z3653,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1468,Z4123,Z1468,Z1468⟩,(R u121 Z2107 121),Z2661⟩⟩,⟨⟨⟨Z161,(R u121 Z2937 121),Z161,Z161⟩,⟨Z951,Z3878,Z951,Z951⟩,(R u1 Z1655 1),Z2300⟩,⟨⟨Z440,Z3296,Z440,Z440⟩,⟨(R u7 Z1127 7),Z3967,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1823 u44 44),Z2399⟩,⟨⟨Z610,Z3505,Z610,Z610⟩,⟨(R u27 Z1336 27),(R Z4056 u114 114),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1974 7),(R u121 Z2529 121)⟩,⟨⟨Z772,Z3713,Z772,Z772⟩,⟨(R Z1502 u32 32),Z4141,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2161,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z993,Z3907,Z993,Z993⟩,Z1698,(R Z2328 u125 125)⟩,⟨⟨Z474,Z3331,Z474,Z474⟩,⟨(R u56 Z1176 56),Z3995,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1844,Z2422⟩,⟨⟨(R u6 Z641 6),Z3564,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1391,(R Z4088 u126 126),Z1391,Z1391⟩,Z2016,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3754,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u27 Z1546 27),Z4161,(R u27 Z1546 27),(R u27 Z1546 27)⟩,(R Z2196 u59 59),(R u54 Z2759 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3789,Z868,Z868⟩,Z1615,Z2254⟩,⟨⟨Z368,(R u57 Z3117 57),Z368,Z368⟩,⟨Z1043,Z3933,Z1043,Z1043⟩,Z1749,Z2354⟩,⟨⟨Z532,Z3390,Z532,Z532⟩,⟨(R u121 Z1251 121),Z4024,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1892,Z2464⟩,⟨⟨(R u7 Z688 7),Z3620,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1450,Z4110,Z1450,Z1450⟩,(R u57 Z2078 57),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2857 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3859,Z911,Z911⟩,Z1634,Z2271⟩,⟨⟨(R u65 Z411 65),Z3242,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),(R Z3953 u32 32),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,Z2385⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨Z1303,Z4042,Z1303,Z1303⟩,(R u70 Z1940 70),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z727 71),Z3661,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1477 u125 125),Z4127,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2124,(R u56 Z2665 56)⟩⟩,⟨⟨⟨Z187,(R u121 Z2944 121),Z187,Z187⟩,⟨Z976,Z3882,Z976,Z976⟩,(R u65 Z1670 65),Z2304⟩,⟨⟨Z451,(R (R Z3311 u120 120) u126 126),Z451,Z451⟩,⟨(R u71 Z1142 71),Z3974,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2409⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4061 u126 126),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z1988 71),Z2545⟩,⟨⟨Z784,Z3719,Z784,Z784⟩,⟨Z1510,Z4146,Z1510,Z1510⟩,(R Z2167 u122 122),Z2742⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3086,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,(R Z3913 u32 32),Z999,Z999⟩,Z1707,Z2332⟩,⟨⟨Z481,Z3339,Z481,Z481⟩,⟨Z1194,Z4000,Z1194,Z1194⟩,Z1848,Z2429⟩,⟨⟨(R u6 Z648 6),Z3570,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1414,(R Z4092 u32 32),Z1414,Z1414⟩,(R u56 Z2023 56),Z2623⟩,⟨⟨(R u65 Z826 65),Z3759,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1552 27),Z2206,(R u56 (R u54 Z2764 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3826,Z876,Z876⟩,Z1620,Z2258⟩,⟨⟨(R u1 Z379 1),(R u57 Z3124 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3937,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1758,Z2360⟩,⟨⟨(R Z552 u44 44),Z3413,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1263 u91 91),Z4029,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1905,Z2473⟩,⟨⟨(R u7 Z697 7),Z3633,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1454,Z4114,Z1454,Z1454⟩,Z2086,(R u56 Z2653 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3863,Z925,Z925⟩,Z1638,Z2276⟩,⟨⟨Z424,Z3247,Z424,Z424⟩,⟨(R Z1105 u118 118),Z3957,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1794,Z2389⟩,⟨⟨Z586,Z3470,Z586,Z586⟩,⟨(R Z1318 u122 122),Z4047,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1952 u118 118),(R u57 Z2499 57)⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,⟨Z1481,Z4132,Z1481,Z1481⟩,(R (R Z2140 u44 44) u58 58),Z2682⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z3028 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3886,Z981,Z981⟩,(R u65 Z1681 65),Z2311⟩,⟨⟨Z459,Z3317,Z459,Z459⟩,⟨(R u71 Z1150 71),Z3979,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,Z2413⟩,⟨⟨(R Z627 u69 69),Z3521,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1377 27),Z4079,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1997 71),(R u54 Z2553 54)⟩,⟨⟨Z791,Z3733,Z791,Z791⟩,⟨Z1519,(R (R Z4151 u114 114) u126 126),Z1519,Z1519⟩,Z2181,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3097,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3917,Z1003,Z1003⟩,Z1718,Z2336⟩,⟨⟨(R u27 Z493 27),Z3353,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1215 u120 120),Z4005,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1852,Z2433⟩,⟨⟨(R u70 Z661 70),Z3577,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1418,(R Z4096 u32 32),Z1418,Z1418⟩,Z2038,Z2629⟩,⟨⟨(R u65 Z835 65),Z3763,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1563,Z2214,(R u56 (R u54 Z2768 54) 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z2808 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z850,Z3776,Z850,Z850⟩,Z1576,Z2220⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3102 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3923,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1741,Z2342⟩,⟨⟨Z513,Z3378,Z513,Z513⟩,⟨(R u57 Z1226 57),Z4016,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2450⟩,⟨⟨(R u70 Z673 70),Z3593,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1423 u91 91),Z4102,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R Z2063 u120 120),Z2642⟩⟩,⟨⟨⟨Z35,Z2847,Z35,Z35⟩,⟨(R Z897 u114 114),Z3835,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1625,Z2263⟩,⟨⟨(R u65 Z396 65),Z3227,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3944,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1772,(R Z2378 u126 126)⟩,⟨⟨Z558,Z3432,Z558,Z558⟩,⟨(R Z1291 u58 58),(R Z4035 u32 32),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2482⟩,⟨⟨(R u7 Z706 7),Z3645,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1462,Z4120,Z1462,Z1462⟩,(R u121 Z2102 121),(R u56 Z2658 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z3874,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1649 1),Z2297⟩,⟨⟨Z433,(R Z3260 u125 125),Z433,Z433⟩,⟨(R u7 Z1122 7),Z3964,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1799,Z2395⟩,⟨⟨(R Z601 u5 5),Z3488,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1330 27),Z4053,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u7 Z1968 7),Z2511⟩,⟨⟨(R Z763 u32 32),Z3708,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1491,(R Z4138 u126 126),Z1491,Z1491⟩,Z2154,(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z989,Z3904,Z989,Z989⟩,Z1693,(R Z2325 u125 125)⟩,⟨⟨Z469,Z3323,Z469,Z469⟩,⟨Z1158,(R Z3989 u32 32),Z1158,Z1158⟩,Z1840,Z2419⟩,⟨⟨Z633,Z3547,Z633,Z633⟩,⟨(R u27 Z1385 27),Z4084,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2004 71),Z2610⟩,⟨⟨(R u1 Z804 1),Z3746,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1533 u126 126),Z4157,(R Z1533 u126 126),(R Z1533 u126 126)⟩,(R (R Z2193 u44 44) u59 59),(R u56 (R u54 Z2756 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2814 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3784,Z860,Z860⟩,(R Z1585 u91 91),Z2251⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3111 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3927,Z1037,Z1037⟩,(R Z1745 u114 114),Z2348⟩,⟨⟨(R Z526 u91 91),Z3385,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1234 57),Z4021,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3608,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1431,(R Z4106 u114 114),Z1431,Z1431⟩,(R u57 Z2072 57),Z2646⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2854 u120 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z3841,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1629,Z2267⟩,⟨⟨(R u65 Z405 65),(R (R Z3234 u59 59) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3948,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1777,Z2382⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,⟨(R Z1295 u58 58),Z4039,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u54 (R u6 Z1925 6) 54),Z2486⟩,⟨⟨(R u71 Z721 71),Z3654,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1471,Z4124,Z1471,Z1471⟩,(R u121 Z2109 121),Z2662⟩⟩,⟨⟨⟨Z162,(R u121 Z2938 121),Z162,Z162⟩,⟨Z972,Z3879,Z972,Z972⟩,(R u1 Z1656 1),Z2301⟩,⟨⟨Z442,Z3297,Z442,Z442⟩,⟨(R u7 Z1129 7),Z3968,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1824 u44 44),Z2401⟩,⟨⟨Z612,Z3508,Z612,Z612⟩,⟨(R u27 Z1339 27),Z4057,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1976 7),(R u121 Z2531 121)⟩,⟨⟨Z775,Z3715,Z775,Z775⟩,⟨(R Z1505 u32 32),Z4142,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2164 u122 122),Z2713⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3908,Z995,Z995⟩,Z1701,Z2329⟩,⟨⟨(R u27 Z477 27),Z3333,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R Z1184 u32 32),Z3997,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1845,Z2424⟩,⟨⟨(R u6 Z642 6),Z3566,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,Z4089,Z1395,Z1395⟩,(R u56 Z2017 56),(R Z2618 u59 59)⟩,⟨⟨Z814,Z3756,Z814,Z814⟩,⟨(R u27 Z1547 27),(R Z4165 u126 126),(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2197,(R u54 Z2760 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3791,Z870,Z870⟩,Z1616,Z2255⟩,⟨⟨(R u1 Z370 1),(R u57 Z3118 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3934,Z1045,Z1045⟩,Z1751,Z2356⟩,⟨⟨Z538,Z3401,Z538,Z538⟩,⟨(R u121 Z1252 121),(R Z4025 u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1895,Z2467⟩,⟨⟨(R u7 Z691 7),Z3627,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1451,(R Z4111 u126 126),Z1451,Z1451⟩,(R u57 Z2080 57),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u56 (R u54 Z2860 54) 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z913 27),Z3860,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1635,Z2272⟩,⟨⟨(R u65 Z412 65),Z3243,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),(R Z3954 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2386⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨Z1307,Z4043,Z1307,Z1307⟩,(R u70 Z1944 70),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z729 71),Z3663,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1478 u125 125),Z4129,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2126,(R u56 Z2666 56)⟩⟩,⟨⟨⟨Z188,(R (R (R u121 Z2945 121) u122 122) u125 125),Z188,Z188⟩,⟨Z977,Z3883,Z977,Z977⟩,(R u65 Z1673 65),Z2306⟩,⟨⟨Z453,(R (R Z3312 u120 120) u126 126),Z453,Z453⟩,⟨(R u71 Z1144 71),(R Z3975 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,Z2410⟩,⟨⟨Z619,Z3515,Z619,Z619⟩,⟨(R (R u27 Z1347 27) u59 59),Z4062,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z1991 71),(R u54 Z2547 54)⟩,⟨⟨Z786,Z3721,Z786,Z786⟩,⟨Z1512,(R Z4147 u114 114),Z1512,Z1512⟩,(R Z2168 u122 122),Z2745⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3087,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,(R Z3914 u32 32),Z1000,Z1000⟩,Z1710,Z2333⟩,⟨⟨(R u27 Z484 27),Z3341,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1200,(R Z4001 u114 114),Z1200,Z1200⟩,Z1849,Z2430⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1415,(R Z4093 u32 32),Z1415,Z1415⟩,(R u56 Z2025 56),Z2625⟩,⟨⟨(R u65 Z828 65),Z3760,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1553 27),Z2207,(R u56 (R u54 Z2765 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3827,Z882,Z882⟩,Z1621,Z2259⟩,⟨⟨(R u1 Z383 1),(R u54 Z3166 54),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z3938,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2362⟩,⟨⟨(R Z553 u44 44),Z3415,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,(R Z4030 u126 126),Z1269,Z1269⟩,(R u6 Z1909 6),Z2474⟩,⟨⟨(R u7 Z700 7),Z3635,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1456,Z4115,Z1456,Z1456⟩,(R u121 Z2093 121),(R u56 Z2654 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3864,Z928,Z928⟩,Z1639,Z2277⟩,⟨⟨Z425,Z3255,Z425,Z425⟩,⟨Z1110,Z3958,Z1110,Z1110⟩,Z1795,Z2390⟩,⟨⟨Z590,Z3471,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4049,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1958,(R u57 Z2502 57)⟩,⟨⟨Z739,Z3690,Z739,Z739⟩,⟨Z1486,(R Z4133 u114 114),Z1486,Z1486⟩,(R (R Z2141 u44 44) u58 58),Z2683⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z3036 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z3896,Z984,Z984⟩,(R u65 Z1682 65),Z2313⟩,⟨⟨Z460,Z3318,Z460,Z460⟩,⟨(R u71 Z1152 71),Z3980,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1835,Z2414⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1378 27),Z4080,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1999 71),(R u54 Z2560 54)⟩,⟨⟨Z792,Z3735,Z792,Z792⟩,⟨(R Z1529 u126 126),(R Z4152 u114 114),(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2183,(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3098,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,Z1720,Z2337⟩,⟨⟨Z496,Z3372,Z496,Z496⟩,⟨Z1216,Z4009,Z1216,Z1216⟩,Z1860,Z2434⟩,⟨⟨(R u70 Z664 70),Z3578,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1419,(R Z4097 u32 32),Z1419,Z1419⟩,Z2042,Z2637⟩,⟨⟨Z840,Z3767,Z840,Z840⟩,Z1564,Z2216,(R u54 Z2770 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z2811 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3778,Z854,Z854⟩,(R Z1581 u91 91),Z2221⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3924,Z1032,Z1032⟩,(R Z1742 u114 114),Z2343⟩,⟨⟨(R Z521 u91 91),Z3380,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4018,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1881,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3596,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1424 u91 91),Z4103,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2064,Z2643⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2849,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3837,Z898,Z898⟩,Z1626,Z2264⟩,⟨⟨(R u65 Z399 65),Z3231,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R Z2379 u126 126)⟩,⟨⟨Z560,Z3433,Z560,Z560⟩,⟨(R Z1292 u58 58),Z4036,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u54 (R u6 Z1921 6) 54),Z2483⟩,⟨⟨(R u71 Z714 71),Z3651,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1465,(R Z4121 u126 126),Z1465,Z1465⟩,(R u121 Z2104 121),(R u56 Z2659 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z3875,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1650 1),Z2298⟩,⟨⟨Z434,(R Z3261 u125 125),Z434,Z434⟩,⟨(R u7 Z1124 7),(R Z3965 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1800,Z2396⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1333 27),Z4054,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1971 7),(R u121 Z2525 121)⟩,⟨⟨Z768,Z3710,Z768,Z768⟩,⟨Z1499,Z4139,Z1499,Z1499⟩,Z2156,(R (R Z2699 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3905,Z990,Z990⟩,Z1695,(R Z2326 u125 125)⟩,⟨⟨Z472,Z3327,Z472,Z472⟩,⟨Z1163,Z3991,Z1163,Z1163⟩,Z1841,Z2420⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1389,Z4085,Z1389,Z1389⟩,Z2005,Z2613⟩,⟨⟨(R u1 Z806 1),Z3749,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1534,Z4159,Z1534,Z1534⟩,(R (R Z2194 u44 44) u59 59),(R u56 (R u54 Z2757 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2815 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3786,Z863,Z863⟩,(R Z1586 u91 91),Z2252⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3112 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3928,Z1039,Z1039⟩,Z1746,Z2351⟩,⟨⟨Z527,Z3386,Z527,Z527⟩,⟨(R u57 Z1235 57),Z4022,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z682,Z3610,Z682,Z682⟩,⟨Z1432,Z4107,Z1432,Z1432⟩,(R u57 Z2074 57),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2855 u120 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3854,Z905,Z905⟩,Z1632,Z2268⟩,⟨⟨(R u65 Z408 65),(R (R Z3236 u59 59) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),Z3951,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1778,Z2383⟩,⟨⟨Z575,Z3439,Z575,Z575⟩,⟨Z1298,Z4040,Z1298,Z1298⟩,(R u70 Z1935 70),Z2487⟩,⟨⟨(R u71 Z723 71),Z3656,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1475,(R Z4125 u114 114),Z1475,Z1475⟩,Z2112,Z2663⟩⟩,⟨⟨⟨Z163,(R u121 Z2942 121),Z163,Z163⟩,⟨Z973,Z3880,Z973,Z973⟩,(R u1 Z1659 1),Z2302⟩,⟨⟨Z443,Z3300,Z443,Z443⟩,⟨(R u7 Z1130 7),Z3970,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1825 u44 44),Z2404⟩,⟨⟨Z613,Z3509,Z613,Z613⟩,⟨(R (R u27 Z1344 27) u59 59),Z4058,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1977 7),(R u121 Z2532 121)⟩,⟨⟨Z777,Z3716,Z777,Z777⟩,⟨Z1508,Z4144,Z1508,Z1508⟩,Z2165,Z2738⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z996,Z3911,Z996,Z996⟩,Z1704,Z2330⟩,⟨⟨Z478,Z3335,Z478,Z478⟩,⟨Z1190,Z3998,Z1190,Z1190⟩,Z1846,Z2425⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1412,(R Z4090 u32 32),Z1412,Z1412⟩,(R u56 Z2019 56),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z821 65),Z3757,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1549,Z4166,Z1549,Z1549⟩,Z2198,(R u54 Z2761 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3792,Z872,Z872⟩,Z1617,Z2256⟩,⟨⟨(R u1 Z373 1),(R u57 Z3122 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,(R Z3935 u126 126),Z1048,Z1048⟩,Z1752,Z2357⟩,⟨⟨(R Z550 u44 44),Z3410,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),Z4026,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2468⟩,⟨⟨(R u7 Z694 7),Z3629,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1452,Z4112,Z1452,Z1452⟩,(R u57 Z2081 57),Z2651⟩⟩,⟨⟨⟨Z88,(R u56 (R u54 Z2862 54) 56),Z88,Z88⟩,⟨(R u27 Z916 27),Z3861,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1636,Z2274⟩,⟨⟨Z417,Z3245,Z417,Z417⟩,⟨(R u70 Z1097 70),Z3955,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1786,Z2387⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,(R u70 Z1946 70),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z730 71),Z3665,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1479 u125 125),(R Z4130 u126 126),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2135,Z2667⟩⟩,⟨⟨⟨Z189,(R u121 Z3026 121),Z189,Z189⟩,⟨Z978,Z3884,Z978,Z978⟩,(R u65 Z1676 65),Z2307⟩,⟨⟨Z454,(R (R Z3314 u120 120) u126 126),Z454,Z454⟩,⟨(R u71 Z1146 71),(R Z3976 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,Z2411⟩,⟨⟨Z622,Z3517,Z622,Z622⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4077 u32 32),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z1993 71),(R u54 Z2548 54)⟩,⟨⟨Z787,Z3722,Z787,Z787⟩,⟨Z1513,(R Z4148 u114 114),Z1513,Z1513⟩,(R Z2169 u122 122),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3095,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3915,Z1001,Z1001⟩,Z1715,Z2334⟩,⟨⟨Z487,Z3351,Z487,Z487⟩,⟨(R Z1212 u120 120),(R Z4002 u114 114),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1850,Z2431⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1416,(R Z4094 u32 32),Z1416,Z1416⟩,(R u56 Z2028 56),Z2626⟩,⟨⟨(R u65 Z830 65),Z3761,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1558 u32 32),Z2211,(R u56 (R u54 Z2766 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u114 114),Z3829,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1622,Z2260⟩,⟨⟨(R u1 Z385 1),(R u54 Z3178 54),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z3939,Z1057,Z1057⟩,Z1763,Z2366⟩,⟨⟨Z554,Z3417,Z554,Z554⟩,⟨Z1275,Z4031,Z1275,Z1275⟩,(R u6 Z1912 6),Z2475⟩,⟨⟨(R u7 Z701 7),Z3641,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1457,(R Z4116 u114 114),Z1457,Z1457⟩,(R u121 Z2096 121),Z2655⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2925 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3866,Z931,Z931⟩,Z1640,Z2280⟩,⟨⟨Z427,Z3257,Z427,Z427⟩,⟨(R u7 Z1116 7),Z3959,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1796,Z2392⟩,⟨⟨Z592,Z3472,Z592,Z592⟩,⟨(R Z1320 u122 122),(R Z4050 u32 32),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1962 7),(R u57 Z2503 57)⟩,⟨⟨Z746,Z3696,Z746,Z746⟩,⟨Z1487,Z4134,Z1487,Z1487⟩,(R Z2142 u58 58),Z2693⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z3037 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3897,Z985,Z985⟩,(R u65 Z1684 65),Z2317⟩,⟨⟨Z463,Z3319,Z463,Z463⟩,⟨(R u71 Z1153 71),Z3981,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,Z2415⟩,⟨⟨(R Z630 u69 69),Z3524,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1379 27),Z4081,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z2000 71),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3737,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1530 u126 126),Z4153,(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2185,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3099 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3919,Z1009,Z1009⟩,Z1721,Z2339⟩,⟨⟨Z501,Z3373,Z501,Z501⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4011 u126 126),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1866,Z2435⟩,⟨⟨(R u70 Z667 70),Z3579,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1420,(R Z4099 u32 32),Z1420,Z1420⟩,Z2048,Z2638⟩,⟨⟨Z845,Z3769,Z845,Z845⟩,Z1569,Z2217,(R u54 Z2771 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z2812 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z3780,Z856,Z856⟩,(R Z1582 u91 91),Z2222⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3106 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,(R Z3925 u114 114),Z1034,Z1034⟩,(R Z1743 u114 114),Z2345⟩,⟨⟨(R Z524 u91 91),Z3382,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4019 u32 32),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1883,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3598,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1426 u91 91),Z4104,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2067 57),Z2644⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2850,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),Z3839,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1627,Z2265⟩,⟨⟨(R u65 Z402 65),(R (R Z3232 u59 59) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3946,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1774,(R Z2380 u126 126)⟩,⟨⟨Z564,Z3434,Z564,Z564⟩,⟨(R Z1293 u58 58),Z4037,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2484⟩,⟨⟨(R u71 Z717 71),Z3652,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1466,Z4122,Z1466,Z1466⟩,(R u121 Z2106 121),(R u56 Z2660 56)⟩⟩,⟨⟨⟨Z141,(R u121 Z2936 121),Z141,Z141⟩,⟨(R Z950 u91 91),Z3876,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1653 1),Z2299⟩,⟨⟨Z437,(R Z3263 u125 125),Z437,Z437⟩,⟨(R u7 Z1126 7),(R Z3966 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1820 u44 44),Z2398⟩,⟨⟨Z609,Z3495,Z609,Z609⟩,⟨(R u27 Z1334 27),Z4055,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1973 7),(R u121 Z2528 121)⟩,⟨⟨Z771,Z3712,Z771,Z771⟩,⟨Z1500,(R Z4140 u114 114),Z1500,Z1500⟩,Z2158,Z2700⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z992,Z3906,Z992,Z992⟩,Z1696,(R Z2327 u125 125)⟩,⟨⟨Z473,Z3328,Z473,Z473⟩,⟨(R u56 Z1170 56),Z3993,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1842,Z2421⟩,⟨⟨(R u6 Z638 6),Z3563,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1390,Z4087,Z1390,Z1390⟩,Z2011,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3752,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u27 Z1545 27),(R Z4160 u126 126),(R u27 Z1545 27),(R u27 Z1545 27)⟩,(R (R Z2195 u44 44) u59 59),(R u54 Z2758 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3787,Z866,Z866⟩,Z1614,Z2253⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3116 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3930,Z1041,Z1041⟩,Z1748,Z2353⟩,⟨⟨Z528,Z3388,Z528,Z528⟩,⟨(R u121 Z1249 121),Z4023,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1890,Z2463⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,⟨Z1434,Z4108,Z1434,Z1434⟩,(R u57 Z2076 57),(R u56 Z2648 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2856 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),Z3858,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1633,Z2269⟩,⟨⟨(R u65 Z409 65),(R Z3237 u59 59),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),Z3952,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1780,Z2384⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨Z1301,(R Z4041 u114 114),Z1301,Z1301⟩,(R u70 Z1938 70),Z2488⟩,⟨⟨(R u71 Z726 71),Z3658,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1476 u125 125),Z4126,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2117,(R u56 Z2664 56)⟩⟩,⟨⟨⟨Z164,(R u121 Z2943 121),Z164,Z164⟩,⟨Z975,Z3881,Z975,Z975⟩,Z1661,Z2303⟩,⟨⟨Z450,Z3309,Z450,Z450⟩,⟨(R u71 Z1139 71),Z3973,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,Z2406⟩,⟨⟨Z616,Z3510,Z616,Z616⟩,⟨(R (R u27 Z1345 27) u59 59),Z4060,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1978 7),(R Z2537 u114 114)⟩,⟨⟨Z781,Z3718,Z781,Z781⟩,⟨Z1509,(R Z4145 u126 126),Z1509,Z1509⟩,(R Z2166 u122 122),Z2739⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3083,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3912,Z998,Z998⟩,Z1705,Z2331⟩,⟨⟨(R u27 Z480 27),Z3337,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1191,Z3999,Z1191,Z1191⟩,Z1847,Z2427⟩,⟨⟨(R u6 Z647 6),Z3569,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1413,(R Z4091 u32 32),Z1413,Z1413⟩,Z2022,Z2621⟩,⟨⟨(R u65 Z824 65),Z3758,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1550,(R Z4167 u126 126),Z1550,Z1550⟩,Z2202,(R u54 Z2762 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3823,Z873,Z873⟩,Z1619,Z2257⟩,⟨⟨(R u1 Z376 1),(R u57 Z3123 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),(R Z3936 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1754,Z2359⟩,⟨⟨(R Z551 u44 44),Z3412,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),Z4027,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),Z2469⟩,⟨⟨(R u7 Z695 7),Z3632,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1453,Z4113,Z1453,Z1453⟩,(R u57 Z2083 57),(R u56 Z2652 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u56 Z2884 56) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3862,Z921,Z921⟩,Z1637,Z2275⟩,⟨⟨Z421,Z3246,Z421,Z421⟩,⟨(R u70 Z1100 70),Z3956,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2388⟩,⟨⟨Z580,Z3469,Z580,Z580⟩,⟨(R Z1317 u122 122),(R Z4046 u126 126),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1949 70),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z732 71),Z3670,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1480 u125 125),Z4131,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2138 u44 44) u58 58),Z2681⟩⟩,⟨⟨⟨Z190,(R u121 Z3027 121),Z190,Z190⟩,⟨Z979,Z3885,Z979,Z979⟩,(R u65 Z1679 65),Z2309⟩,⟨⟨Z457,(R (R Z3316 u120 120) u126 126),Z457,Z457⟩,⟨(R u71 Z1148 71),Z3978,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,Z2412⟩,⟨⟨Z625,Z3519,Z625,Z625⟩,⟨Z1375,Z4078,Z1375,Z1375⟩,(R u71 Z1994 71),Z2551⟩,⟨⟨Z789,Z3724,Z789,Z789⟩,⟨Z1518,(R Z4150 u114 114),Z1518,Z1518⟩,Z2170,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3096,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3916,Z1002,Z1002⟩,Z1716,Z2335⟩,⟨⟨(R u27 Z490 27),Z3352,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1213 u120 120),Z4003,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1851,Z2432⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1417,(R (R Z4095 u32 32) u114 114),Z1417,Z1417⟩,Z2033,Z2627⟩,⟨⟨(R u65 Z832 65),Z3762,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1562,Z2213,(R u56 (R u54 Z2767 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z895 u114 114),Z3830,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1623,Z2261⟩,⟨⟨(R u1 Z386 1),(R (R Z3181 u58 58) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z3941,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,Z2368⟩,⟨⟨Z555,Z3424,Z555,Z555⟩,⟨Z1277,Z4032,Z1277,Z1277⟩,(R u54 (R u6 Z1915 6) 54),Z2476⟩,⟨⟨(R u7 Z703 7),Z3642,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1459,Z4117,Z1459,Z1459⟩,(R u121 Z2098 121),Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3868,Z937,Z937⟩,(R u1 Z1644 1),Z2283⟩,⟨⟨Z428,(R Z3258 u125 125),Z428,Z428⟩,⟨(R u7 Z1118 7),Z3960,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1797,Z2393⟩,⟨⟨Z596,Z3479,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4051,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1965 7),(R u57 Z2505 57)⟩,⟨⟨Z752,Z3701,Z752,Z752⟩,⟨Z1488,Z4135,Z1488,Z1488⟩,(R (R Z2143 u44 44) u58 58),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3039 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z3901,Z986,Z986⟩,(R u65 Z1685 65),Z2320⟩,⟨⟨Z466,Z3320,Z466,Z466⟩,⟨(R u71 Z1155 71),Z3984,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1838,Z2416⟩,⟨⟨(R Z631 u69 69),Z3545,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1383 27),Z4082,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z2002 71),Z2594⟩,⟨⟨(R u1 Z798 1),Z3739,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1531 u126 126),Z4155,(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2188,(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3100 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1015,Z3920,Z1015,Z1015⟩,Z1724,Z2340⟩,⟨⟨Z504,Z3375,Z504,Z504⟩,⟨(R u57 Z1223 57),(R Z4012 u126 126),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),Z2437⟩,⟨⟨(R u70 Z668 70),Z3589,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1421,(R (R Z4100 u32 32) u126 126),Z1421,Z1421⟩,(R Z2060 u120 120),Z2640⟩,⟨⟨Z847,Z3773,Z847,Z847⟩,Z1570,Z2218,Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459140 ok2459140)
