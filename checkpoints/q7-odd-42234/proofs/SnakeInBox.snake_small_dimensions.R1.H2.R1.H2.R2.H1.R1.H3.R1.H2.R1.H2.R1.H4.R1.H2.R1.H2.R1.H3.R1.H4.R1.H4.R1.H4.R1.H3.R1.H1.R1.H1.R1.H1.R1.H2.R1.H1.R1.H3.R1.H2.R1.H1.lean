import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2438848 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (lf 1053944579064422562) (lf 12101532530700077023240) (lf 15772442787)) (node (node (lf 117110136316053) (lf 3391835) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 16040845519) (lf 7181459499)) (node (node (lf 12684894365) (lf 119856968712216) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 136903761928345) (lf 132507192074417)) (node (node (lf 12148056227) (lf 1917034) (lf 12148056227) (lf 12148056227)) (lf 12685025441) (lf 8265136760400524181660) (lf 141304359002353))) (node (node (node (lf 630813) (lf 3375413) (lf 630813) (lf 630813)) (lf 3288719399) (lf 113813212455107) (lf 108202919607636519910162470)) (node (node (lf 10330428900450345582600) (lf 3260771) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103915996881045) (lf 123709085556937) (lf 8389533773)) (node (node (lf 10805829787) (lf 131952670539816) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 122610379350171) (lf 1859763)) (node (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 140202699612367) (lf 17249018097))) (node (node (node (lf 1543675923) (lf 3211583) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 5436448837) (lf 66527500755017)) (node (node (lf 32437673631771) (lf 3391859) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 14295916739) (lf 69826438291535)) (node (node (lf 10805829789) (lf 116560715481146) (lf 10805829789) (lf 10805829789)) (lf 16980091061) (lf 68725987057755) (lf 8523849851)) (node (node (lf 89464347826477860678582280) (lf 139654889193596) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412161093) (lf 123710025212113) (lf 3547567))) (node (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 5302214727) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 3473789) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 121510599237829) (lf 140203773485231)) (node (node (lf 12013838499) (lf 131954818023496) (lf 12013838499) (lf 12013838499)) (lf 2089151) (lf 123709890977997) (lf 16980345020)) (node (lf 58827831894059) (lf 56630151028807) (lf 9445746396616225063072) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 401453) (lf 128107132035269) (lf 15637979301)) (node (node (lf 954862087519273109) (lf 3342685) (lf 954862087519273109) (lf 954862087519273109)) (lf 31339638579221) (lf 62127843434569) (lf 131407411962027)) (node (node (lf 14832607389) (lf 131951596797976) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 1117012018828214424) (lf 132506789224625)) (node (node (lf 12148121765) (lf 2080894) (lf 12148121765) (lf 12148121765)) (lf 17248493745) (lf 53332690034767) (lf 141304358969569))) (node (node (node (lf 1679517) (lf 3506485) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 129206375243971) (lf 128108608643239)) (node (node (lf 119307817394327) (lf 3424615) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 1008921229322191048) (lf 1957999)) (node (node (lf 12819095707) (lf 102266661453876) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 122610245066955) (lf 25233924200)) (node (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (lf 13624713411) (lf 1144037465621479582) (lf 3162371))) (node (node (node (lf 1812127763) (lf 3178821) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 761933) (lf 66528037642281)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1405189058262794264) (lf 981901281160872082) (lf 140203907735787)) (node (node (lf 10805813401) (lf 126456320278586) (lf 10805813401) (lf 10805813401)) (lf 139100905971869) (lf 51133398294557) (lf 8523833451)) (node (lf 128104984289447) (lf 117111478853827) (lf 123710025179297) (lf 3178765))) (node (node (node (lf 46732801155093) (lf 3457359) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 7449731143) (lf 16175145129)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 990910679573217428) (lf 9372026984762366017710)) (node (node (lf 15235080355) (lf 1736788) (lf 15235080355) (lf 15235080355)) (lf 12819325087) (lf 139103053766869) (lf 69826438225983)) (node (lf 129204361732267) (lf 127007083520195) (lf 6913024035) (lf 3277079)))) (node (node (node (node (lf 1122313) (lf 3506473) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 7969930299079227113608) (lf 127558517031076)) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608782372) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 51133398278171) (lf 1153054011731607728)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 1153025970829459616) (lf 69825364451407) (lf 17249067233))) (node (node (node (lf 647199) (lf 3227961) (lf 647199) (lf 647199)) (lf 7449600047) (lf 129207314800843) (lf 1071984270166999238)) (node (node (lf 119309428072601) (lf 3309933) (lf 119309428072601) (lf 119309428072601)) (lf 12819161239) (lf 1728595) (lf 62129856897071)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (lf 16980091067) (lf 999920078253867210) (lf 206716307046456)) (node (node (lf 31338833174565) (lf 136355146301546) (lf 31338833174565) (lf 31338833174565)) (lf 14161600707) (lf 53332690051105) (lf 3227907))) (node (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (lf 1369155862660497452) (lf 14027432133) (lf 16175145191)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (lf 16711622837) (lf 1531274456545771540) (lf 132507192058063)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 68725987057749) (lf 8255266875)) (node (lf 6789194545579406164104) (lf 14295802051) (lf 123709890896033) (lf 3293453))) (node (node (node (lf 10182981059645553156114) (lf 3342673) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3959840803) (lf 14027448519) (lf 136905372803273)) (node (node (lf 6241394717) (lf 3506559) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 136904298930389) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 128657088397396) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 123709890928845) (lf 141304358887647)) (node (lf 102816082649251) (lf 126457260597442) (lf 1892579) (lf 3522841)))) (node (node (node (node (lf 11275534473) (lf 3309867) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 8560262142083443753096) (lf 61029942616163)) (node (node (lf 18143619751945) (lf 3440993) (lf 18143619751945) (lf 18143619751945)) (lf 11363464596172608667668) (lf 114912858317001) (lf 7584178253)) (node (node (lf 6375596059) (lf 119858042454056) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 104576584825608357357961242) (lf 811091)) (node (node (lf 96218610196643) (lf 126458870415456) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 140202833862875) (lf 141304224686305))) (node (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 1679437) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954029718) (lf 6107586627) (lf 61030076833871)) (node (node (lf 53328528793625) (lf 136351522422836) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 999919527894007962) (lf 140754200363192)) (node (node (lf 57728185999397) (lf 138554572243056) (lf 57728185999397) (lf 57728185999397)) (lf 8338874188302428700867) (lf 12986944728738600452128) (lf 3416479))) (node (node (node (lf 14161240211) (lf 3375433) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 1695823) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 119311307530437) (lf 140203773485287)) (node (node (lf 3422871587) (lf 119860189937736) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 68725718556749) (lf 141304224522429)) (node (lf 8560118009301034123400) (lf 14295867589) (lf 8302034753247350751392) (lf 3244303))) (node (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 14966972619) (lf 9150666052579047833768)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665770) (lf 136903762026649) (lf 7584210993)) (node (node (lf 99517145063587) (lf 139652204838996) (lf 99517145063587) (lf 99517145063587)) (lf 17248542909) (lf 139103322218653) (lf 140754602934462)) (node (lf 837765199746654370) (lf 44535120453701) (lf 15772475619) (lf 3277083))))) (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (lf 1417261) (lf 12101532530700077006856) (lf 15638225093)) (node (node (lf 117110136348821) (lf 3440987) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 8781650092566125297862) (lf 7181262891)) (node (node (lf 14832378013) (lf 123155503644696) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 1117015867454554312) (lf 132507191877809)) (node (node (lf 99517413531813) (lf 1966192) (lf 99517413531813) (lf 99517413531813)) (lf 17248526513) (lf 9298167940976811344028) (lf 141304359002337))) (node (node (node (lf 630829) (lf 3391797) (lf 630829) (lf 630829)) (lf 4228259887) (lf 120410416455883) (lf 13208337187768711561254)) (node (node (lf 88520954929301) (lf 3309923) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571364) (lf 132505178579145) (lf 8389533741)) (node (node (lf 10805829783) (lf 136350717116456) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 121510733439179) (lf 1728691)) (node (node (lf 15503532199) (lf 139653010145376) (lf 15503532199) (lf 15503532199)) (lf 5570617411) (lf 140202699612319) (lf 17249018081))) (node (node (node (lf 1812111379) (lf 3277119) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 663629) (lf 66527500754985)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 14295916691) (lf 69826438291503)) (node (node (lf 10805829785) (lf 1523770) (lf 10805829785) (lf 10805829785)) (lf 16980091053) (lf 53332555816989) (lf 8389615723)) (node (lf 89464347826477860678565896) (lf 1459208065542299714) (lf 141302345490653) (lf 3383707))) (node (node (node (lf 46732801122323) (lf 3195211) (lf 46732801122323) (lf 46732801122323)) (lf 16174686381) (lf 6375989323) (lf 128108608430249)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 15235063971) (lf 136352864600136) (lf 15235063971) (lf 15235063971)) (lf 17114325167) (lf 139103322218715) (lf 140754468700348)) (node (lf 58827831861283) (lf 1468216364308684866) (lf 1859683) (lf 3195157)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (lf 368677) (lf 128107668906181) (lf 15571108036)) (node (node (lf 1237015) (lf 3162463) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 8117414157133615939732) (lf 136349643374616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 1117015867454455960) (lf 1153054011731804368)) (node (node (lf 810742502202319010) (lf 123159932829786) (lf 810742502202319010) (lf 810742502202319010)) (lf 17248493729) (lf 69825498701915) (lf 17249067257))) (node (node (node (lf 1679533) (lf 3522869) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 119307280507017) (lf 3457383) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163456660) (lf 1080978823360118984) (lf 62129856929895)) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (lf 12685107381) (lf 122610245066907) (lf 206716307046456)) (node (node (lf 15503581351) (lf 138553901154406) (lf 15503581351) (lf 15503581351)) (lf 14161584323) (lf 1144037465621381278) (lf 3187075))) (node (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 14027432139) (lf 62129453998121)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515701) (lf 1744981) (lf 132507192090831)) (node (node (lf 15100813469) (lf 128655343566906) (lf 15100813469) (lf 15100813469)) (lf 9298010295745849426076) (lf 68725718605901) (lf 8523833435)) (node (lf 128105521160359) (lf 13490495683) (lf 123710025113761) (lf 3195149))) (node (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 7449862223) (lf 16712016073)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 972894631594852500) (lf 8855513644349823500462)) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (lf 17114325179) (lf 121510733455517) (lf 1720444884832075870)) (node (lf 102815948431523) (lf 127007486189767) (lf 7181459523) (lf 3408153)))) (node (node (node (node (lf 40134926082057) (lf 3162411) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 8560226109437932765320) (lf 15168209060)) (node (node (lf 10671546515) (lf 3342687) (lf 10671546515) (lf 10671546515)) (lf 11363464596172608782356) (lf 12396644407632502292552) (lf 129207784521898)) (node (node (lf 6375612447) (lf 109962437656616) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 52232909905995) (lf 9445818464106941382832)) (node (node (lf 56628003266595) (lf 136354072559706) (lf 56628003266595) (lf 56628003266595)) (lf 1153025970829394080) (lf 69825364451359) (lf 141304224751857))) (node (node (node (lf 647215) (lf 3277113) (lf 647215) (lf 647215)) (lf 11879702699) (lf 129207314768067) (lf 1071984270166999206)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954128038) (lf 6107603027) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 999920078253867162) (lf 141303956185305)) (node (node (lf 22542605918217) (lf 138554169589866) (lf 22542605918217) (lf 22542605918217)) (lf 15235342531) (lf 53332555735073) (lf 3260675))) (node (node (node (lf 10403111059) (lf 3211591) (lf 10403111059) (lf 10403111059)) (lf 1369155862660481064) (lf 14832771277) (lf 16712016103)) (node (node (lf 120407060603027) (lf 3539321) (lf 120407060603027) (lf 120407060603027)) (lf 1515689) (lf 1531270608053633044) (lf 132507192058031)) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (lf 1432179320012783646) (lf 53332555767837) (lf 8255135803)) (node (lf 8560118009301034123428) (lf 117111747322053) (lf 141302345441489) (lf 3326221))) (node (node (node (lf 86321931657363) (lf 3277139) (lf 86321931657363) (lf 86321931657363)) (lf 1482931) (lf 14966989007) (lf 136905372803241)) (node (node (lf 4093878293) (lf 3539327) (lf 4093878293) (lf 4093878293)) (lf 34638710399027) (lf 123709622493337) (lf 1974385)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 17114325151) (lf 139103322218709) (lf 141304358756543)) (node (lf 129204361715875) (lf 126457663258823) (lf 1925347) (lf 3162395)))) (node (node (node (node (lf 13423018121) (lf 3178801) (lf 13423018121) (lf 13423018121)) (lf 846773498580123812) (lf 1663051) (lf 61029808365607)) (node (node (lf 10330428900450345598996) (lf 3490145) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 99517816152213) (lf 123709085573325) (lf 7584178221)) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 104576584816600607743361050) (lf 679987)) (node (node (lf 11342766243) (lf 128657893703776) (lf 11342766243) (lf 11342766243)) (lf 5033730115) (lf 123710025195679) (lf 17249050865))) (node (node (node (lf 1695919) (lf 3506491) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 5436448843) (lf 66528037642343)) (node (node (lf 7969822190145161576584) (lf 3457393) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465551376534) (lf 6107586579) (lf 61030076833839)) (node (node (lf 53328528777241) (lf 138550545711156) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 1810525) (lf 140754200232120)) (node (node (lf 57727112224777) (lf 139654083887216) (lf 57727112224777) (lf 57727112224777)) (lf 1613893) (lf 1585320401457250336) (lf 3449251))) (node (node (node (lf 7748434236364146507923) (lf 3424585) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 5436465223) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 119311307530389) (lf 131407411994831)) (node (node (lf 6644129827) (lf 123158724870216) (lf 6644129827) (lf 6644129827)) (lf 17114325179) (lf 68725718556701) (lf 17181941980)) (node (lf 8560118009301034107016) (lf 954875284611965122) (lf 9445746397716005191840) (lf 3260687))) (node (node (node (lf 117110136283283) (lf 3490133) (lf 117110136283283) (lf 117110136283283)) (lf 1532083) (lf 16040714443) (lf 1925227)) (node (node (lf 12684861595) (lf 109961363914776) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665754) (lf 136904298930377) (lf 13577312605488242360368)) (node (node (lf 11342749859) (lf 1785946) (lf 11342749859) (lf 11342749859)) (lf 17248542897) (lf 139103053717709) (lf 1153061708313116862)) (node (lf 1053937981860438178) (lf 12101532530700077023300) (lf 15504007363) (lf 3178785))))) (node (node (node (node (node (lf 548899) (lf 3309861) (lf 548899) (lf 548899)) (lf 3020251173) (lf 128106595147973) (lf 15638225061)) (node (node (lf 810733705035423890) (lf 3178845) (lf 810733705035423890) (lf 810733705035423890)) (lf 1482805) (lf 1712209) (lf 61030076801067)) (node (node (lf 12684861589) (lf 126454038577176) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 1008925627771322520) (lf 141303419314385)) (node (node (lf 11611218085) (lf 2031736) (lf 11611218085) (lf 11611218085)) (lf 17248526497) (lf 9298167940976408625308) (lf 17249067261))) (node (node (node (lf 147339658756124) (lf 3424565) (lf 147339658756124) (lf 147339658756124)) (lf 7449485359) (lf 129206509478091) (lf 13208364209916567142438)) (node (node (lf 119307280507029) (lf 3359079) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571348) (lf 132506252353741) (lf 1639371844128178220)) (node (node (lf 14966595743) (lf 138549740404776) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 121510733439131) (lf 15168323762)) (node (node (lf 11745419427) (lf 128658296356966) (lf 11745419427) (lf 11745419427)) (lf 6644359235) (lf 1144037465621479630) (lf 17248952545))) (node (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 6241755205) (lf 57731273269289)) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 14698569923) (lf 110620845065368920025317422)) (node (node (lf 123705863954585) (lf 119859250413626) (lf 123705863954585) (lf 123705863954585)) (lf 16980091037) (lf 51133398294605) (lf 8389615707)) (node (lf 92919941079177) (lf 1459212463857246274) (lf 123710025212065) (lf 3178761))) (node (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (lf 16174686377) (lf 7449731147) (lf 16712081641)) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 11476983971) (lf 138551887888456) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 123709890977949) (lf 2089087)) (node (lf 10994736874783114616866) (lf 12027736546106405347394) (lf 7181492323) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (lf 499757) (lf 128107668971721) (lf 15571108004)) (node (node (lf 152834129715218) (lf 3211615) (lf 152834129715218) (lf 152834129715218)) (lf 33538930286613) (lf 53331750395977) (lf 130857656139978)) (node (node (lf 1302559) (lf 138548666662936) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 1794139) (lf 1153054011731804336)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (lf 855787295642878112) (lf 69825498701903) (lf 141304358904033))) (node (node (node (lf 13691617436) (lf 3178809) (lf 13691617436) (lf 13691617436)) (lf 4228243495) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 119307817394325) (lf 3309929) (lf 119307817394325) (lf 119307817394325)) (lf 12819308711) (lf 1080987069898670284) (lf 69826572574827)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 122610245001371) (lf 25233924152)) (node (node (lf 1035923583082487970) (lf 139653412798566) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 15235326147) (lf 1144036915530023070) (lf 3195139))) (node (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 13758980293) (lf 66527500509225)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 12416622761) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 15100813465) (lf 131953878499386) (lf 15100813465) (lf 15100813465)) (lf 1564735) (lf 68725718605853) (lf 8523833403)) (node (lf 128104984289445) (lf 117111747289283) (lf 123709890961617) (lf 3244301))) (node (node (node (lf 10182836931263069331474) (lf 3211601) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187619) (lf 100949364644900102929465414) (lf 16712016041)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 990909030104334484) (lf 9372026984762365821102)) (node (node (lf 8338730055520019054755) (lf 123159530176596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 139103053766861) (lf 1720444884832075838)) (node (lf 129204227498147) (lf 127007486173379) (lf 7181459491) (lf 3424537)))) (node (node (node (node (lf 145140366901257) (lf 3195179) (lf 145140366901257) (lf 145140366901257)) (lf 11879686309) (lf 8560262138234951729288) (lf 15570862244)) (node (node (lf 86871620378770) (lf 3375457) (lf 86871620378770) (lf 86871620378770)) (lf 11363446580124630417428) (lf 12396716465226540220488) (lf 1071985919098699946)) (node (node (lf 2080595991) (lf 116559507521576) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 52232909905947) (lf 1153054011328954544)) (node (node (lf 1324083581899038754) (lf 138553095848026) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1153025970560958624) (lf 12913153249393756454942) (lf 141304224751841))) (node (node (node (lf 148439304618014) (lf 3359035) (lf 148439304618014) (lf 148439304618014)) (lf 11879702695) (lf 981897982156300482) (lf 1044962122311188646)) (node (node (lf 7969714099905612644488) (lf 3285391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465954128022) (lf 5704933443) (lf 69826572574767)) (node (node (lf 1318945) (lf 128654940913716) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 999920078253801626) (lf 136904835801273)) (node (node (lf 31339370061861) (lf 139653681234026) (lf 31339370061861) (lf 31339370061861)) (lf 14161633475) (lf 1585320401457348688) (lf 3326211))) (node (node (node (lf 14161207443) (lf 3227975) (lf 14161207443) (lf 14161207443)) (lf 97318524526761) (lf 14832738501) (lf 15638257865)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 1515673) (lf 12544200348022960848916) (lf 140203907735759)) (node (node (lf 6644080675) (lf 116561655005256) (lf 6644080675) (lf 6644080675)) (lf 1564859) (lf 68725987057741) (lf 2072701)) (node (lf 8560081976655523119240) (lf 13758963909) (lf 123709622460577) (lf 3162383))) (node (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 16040730831) (lf 132506789159081)) (node (node (lf 6241361941) (lf 92369177608216) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 136903762026697) (lf 7584211049)) (node (node (lf 1315075283132653602) (lf 136353669906516) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 12819341489) (lf 123709890928797) (lf 140754603065566)) (node (lf 129205167055019) (lf 126457663250626) (lf 1859779) (lf 3195163)))) (node (node (node (node (lf 13423149193) (lf 3211569) (lf 13423149193) (lf 13423149193)) (lf 1433647) (lf 12175256455500821782594) (lf 13208364209916567371846)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447589) (lf 132505178595529) (lf 8389484621)) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 122610379350227) (lf 1666398938913718322)) (node (node (lf 127004935774371) (lf 131956428636256) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 140202833862863) (lf 17249050849))) (node (node (node (lf 13825851550) (lf 3522875) (lf 13825851550) (lf 13825851550)) (lf 12819226795) (lf 5167996997) (lf 62129454243913)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 12470404363979179180050) (lf 69826438324303)) (node (node (lf 1297054836638056472) (lf 139650057355316) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 12685058221) (lf 53332555817045) (lf 136904768684216)) (node (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734143692867) (lf 1585320401323032608) (lf 3482023))) (node (node (node (lf 1220629) (lf 3457353) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 6376005711) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 121510330785989) (lf 131407411994799)) (node (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 1564847) (lf 105180088500219139439820828) (lf 17181941948)) (node (lf 1400875) (lf 1630279) (lf 9445746397716005126304) (lf 3293455))) (node (node (node (lf 99516339658901) (lf 3539285) (lf 99516339658901) (lf 99516339658901)) (lf 1466531) (lf 14966972615) (lf 7449960491)) (node (node (lf 14832345243) (lf 116558433779736) (lf 14832345243) (lf 14832345243)) (lf 94905178115550791936065562) (lf 123709622395033) (lf 141303419363561)) (node (node (lf 99517413499043) (lf 1835104) (lf 99517413499043) (lf 99517413499043)) (lf 12685090993) (lf 139103053717661) (lf 140203706269886)) (node (lf 1053944579064430763) (lf 99135754491495030974873608) (lf 15504007331) (lf 3211553))))) (node (node (node (node (node (lf 141841429446674) (lf 3227943) (lf 141841429446674) (lf 141841429446674)) (lf 368683) (lf 119311039013061) (lf 15235326117)) (node (node (lf 954848893111279762) (lf 3277149) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538930286643) (lf 53331750412361) (lf 109412288176132714901618730)) (node (node (lf 14832345237) (lf 128653061865496) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 1117015867454554264) (lf 141303419314353)) (node (node (lf 12148088997) (lf 2064508) (lf 12148088997) (lf 12148088997)) (lf 12416589985) (lf 1826911) (lf 141304358969585))) (node (node (node (lf 1417373) (lf 3473717) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 101715631349911) (lf 3408231) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 132506252353737) (lf 1639378441197944876)) (node (node (lf 10671579287) (lf 139649252048936) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 121510733373595) (lf 2039929)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 1008928926708908190) (lf 9482770506747171700960))) (node (node (node (lf 5570207763) (lf 3547567) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 630853) (lf 66528037642313)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (lf 1405154423310975000) (lf 14698569875) (lf 132507192090855)) (node (node (lf 15100813471) (lf 123157785346106) (lf 15100813471) (lf 15100813471)) (lf 139100905971885) (lf 68725718605909) (lf 8389615675)) (node (lf 128104447402149) (lf 112713432342723) (lf 141302345490649) (lf 3227913))) (node (node (node (lf 46731190542357) (lf 3359055) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026328744) (lf 6375989319) (lf 16175145161)) (node (node (lf 1946378261) (lf 3359103) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 990910679573217476) (lf 9372026984762366017742)) (node (node (lf 12013854883) (lf 139651399532616) (lf 12013854883) (lf 12013854883)) (lf 12819325103) (lf 121510733455565) (lf 69827243532351)) (node (lf 102816082665643) (lf 113812943986883) (lf 6913024067) (lf 3277077)))) (node (node (node (node (lf 13020446866) (lf 3457321) (lf 13020446866) (lf 13020446866)) (lf 11879686315) (lf 8560262142083443769540) (lf 127558517031076)) (node (node (lf 10268893331) (lf 3277151) (lf 10268893331) (lf 10268893331)) (lf 33538661720085) (lf 62128917192781) (lf 130857656139946)) (node (node (lf 2214846491) (lf 139648178307096) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 52233044189211) (lf 1085498367650955440)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970829459632) (lf 69825498701855) (lf 17249067249))) (node (node (node (lf 385055) (lf 3211577) (lf 385055) (lf 385055)) (lf 7449468967) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 119309428007061) (lf 3391851) (lf 119309428007061) (lf 119309428007061)) (lf 12416508055) (lf 1080987069898653896) (lf 69826572574823)) (node (node (lf 14966579351) (lf 1474612) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 120410684874907) (lf 206716307046456)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 1843297) (lf 3219847))) (node (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879528) (lf 14832738507) (lf 13282196226605860044872)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (lf 12416622745) (lf 1531274456545771588) (lf 140203907735783)) (node (node (lf 1008894837821505688) (lf 136351925076026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823216705583) (lf 53332555767885) (lf 8255266907)) (node (lf 128105521160357) (lf 13758931139) (lf 141302345474257) (lf 3260685))) (node (node (node (lf 10182981046451145187346) (lf 3293521) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187603) (lf 14027448523) (lf 15638012073)) (node (node (lf 4093911069) (lf 3473791) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 123709622493385) (lf 9372026984762097385646)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 139103053766813) (lf 1720444884831944766)) (node (lf 129205167038635) (lf 113263121064130) (lf 13060772241828601151522) (lf 3490073)))) (node (node (node (node (lf 110512261243017) (lf 3244331) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 1253401) (lf 3408225) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 12396716473473078771788) (lf 8389533803)) (node (node (lf 4228112411) (lf 1376296) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 104576584825608357357961290) (lf 1007699)) (node (node (lf 1324114368627269666) (lf 139652607492186) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1153024871049330848) (lf 123710025195727) (lf 17249050873))) (node (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 1053955576194228418) (lf 1071983720075411622)) (node (node (lf 7969822190145161576596) (lf 3309935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167016493206) (lf 5704933395) (lf 69826438324327)) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 990912328639266970) (lf 140754200363224)) (node (node (lf 31338833158153) (lf 136355548954736) (lf 31338833158153) (lf 31338833158153)) (lf 15235375299) (lf 1585320401457348640) (lf 3350935))) (node (node (node (lf 12013756563) (lf 3342663) (lf 12013756563) (lf 12013756563)) (lf 11879702701) (lf 990906280989769924) (lf 15638257833)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 2039993) (lf 1531274456545656852) (lf 140203907735727)) (node (node (lf 2886000675) (lf 1638472) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 68725987057693) (lf 1711436586065559612)) (node (lf 8560118005452542083208) (lf 14295834821) (lf 9445746397716005191888) (lf 3211535))) (node (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 13893198023) (lf 136904835670185)) (node (node (lf 10805813403) (lf 98966247473176) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 119311307448473) (lf 7584211025)) (node (node (lf 95119098552483) (lf 138552693194836) (lf 95119098552483) (lf 95119098552483)) (lf 12819341473) (lf 139103322218701) (lf 140754603065534)) (node (lf 129205167022243) (lf 1646665) (lf 1859747) (lf 3244315)))) (node (node (node (node (lf 368669) (lf 3309873) (lf 368669) (lf 368669)) (lf 3288719403) (lf 12175328513094859710530) (lf 13208364209916567371814)) (node (node (lf 10330428900450345598984) (lf 3195235) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101716973625493) (lf 132506252353743) (lf 8389484589)) (node (node (lf 6375858207) (lf 128654135607336) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 122610379350219) (lf 1859795)) (node (node (lf 11745435815) (lf 136354475212896) (lf 11745435815) (lf 11745435815)) (lf 6644342851) (lf 140202833862815) (lf 141303956250849))) (node (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 630859) (lf 62129454243881)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 14698586323) (lf 69826438324271)) (node (node (lf 1297089471455674396) (lf 109963645616186) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12685058205) (lf 53332555817037) (lf 1153058409375531192)) (node (node (lf 89464347826477860678582308) (lf 139654620758136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734412128323) (lf 123710025212121) (lf 3514795))) (node (node (node (lf 29138736029715) (lf 3490121) (lf 29138736029715) (lf 29138736029715)) (lf 16174686383) (lf 7449747535) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 121510330785941) (lf 140203773485263)) (node (node (lf 11476967587) (lf 128656283091016) (lf 11476967587) (lf 11476967587)) (lf 1564831) (lf 123709890978005) (lf 140754468700348)) (node (lf 32438613270563) (lf 56629748359235) (lf 9445746397715736690848) (lf 3326223))) (node (node (node (lf 117108525703317) (lf 3359067) (lf 117108525703317) (lf 117108525703317)) (lf 1466515) (lf 16040714439) (lf 7181459531)) (node (node (lf 10805813397) (lf 1245208) (lf 10805813397) (lf 10805813397)) (lf 94905178124557991190806554) (lf 136904298930329) (lf 132507192074449)) (node (node (lf 11611185315) (lf 1884262) (lf 11611185315) (lf 11611185315)) (lf 17248526521) (lf 9298167940976811344076) (lf 141304359002361)) (node (lf 1053944578930204834) (lf 12101532526851584983048) (lf 15772442819) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p2438848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bbe2f8860a95db1b3c3194aeb94ca2322574c21900592b9e16e873a95cb296c46c480b91ba202a421c03506a61f6c45a884295c717c43924ae18be61c9256fc5690ec12b762f9860c956711745594adb85be2a6a2b9c5730ec5222e46a888a95b3096c1c647df84ea0cac15147b7806a1edc3ef4ad7863e0bea56ac4910b752b4e390868e95a309dc50f4acf8e36134a566c6c10ed52b2e1eb84e6866f0cdc3b04ac981ba0c5a406c8cd10192b1e01683d90c252b161b08a7a93ab27544124ac393aa21e227ac4f5158319ac39e4a9986aa2a6255fc1a30c65286613d8a18957b1b8c3ba4a6f834629ba55dc76b14b622523f5caaf0fd52ae6120803c8f771eec44c47bf90f61d5c3df88e2956f196439b4ab58b1a16ec559c45f0ed52ac6171873a955f23744114aad894e19d438a47ef913a1fba555c9d10d5e297a554c3d70c212a9e35b8626954b1eec46547f391aa1fca235c76f08d61db2551c27506212a8601a80cb0fae1fd646b87f4953f09ec15a837f06212a76359876a953709941ca4a9984f60ad254bc8cf1156187a54ac3d90059203e13982d105691ef63de880e952710c429c4a0186622802548c3310eb90f361e684e6951f1984546c2ed0e712a2e2bd875a95131cbc543c757150b232446dc8dd11b52a0e3d1873695030b8c39c4a7f86b6277a53ec58b0edd29ee13982cb056929e60c3860c905712fc4154a778f2e1d72415c55f0a651f063e0882a90ef0cec3b047b98f7221da53ac8230f731ee4539c8c90e5929c61a1802c94df09cc16682b694db1efc43d4a6b852a29a643d8a67913a20a2532c8dd10ed298e52d885894c30f5c30a4a5f8eda29764638a5b91d2239a52cc61d114b22944634a578a821d5a52ac3e10c39294e42e88bd119d29463b687c391ce1f0c463872c900f23144034a4f8f2e293616b873894970be441ac7c31069292616b873a948f199c1eb841890bf1efc42f4a4585c6290e3d0873890ab231442a4a418bca1c7251fc5f11391287650e8822947b09cc16882b694771e1451cc3410eb928de135831f0521229647488a4946b11540164a3387b2138c518c2a9145f0cfc516c33d005928ae227875a945311fc3444a278dca11fc01e4a2583ee1a52344c24500790c2e344899b0e8626843a489a30616288e3c2875a93e71c8c1828532861709ec344899b0e8626843a7898b0ada15bc016833906160c3c18881eb0a4a0374502800e861727cc344899b0e8626843a7898b0ada15bc01683390e92268c1b68a1306160c5429280dd144328140078a1f8bee1c9250ec8dd1191286e4818069126122ae45e88aa940b17d4392430b83d60c2c4fd853893e71a244cd874313421d3c4c5856d0ade00b419c87491346149c50c49e780ba1342344c9f31346279c0fa8a1b007a0dbc50289a10d121a2c3c28776943728144d089f31346279c34481f703de1094217802d001e0cec068828314330dac1884a1589861c924f9ca0513421a244f381f503ee07bc3a589f3131610cc218842b13f6003c01e802d01ba0a0c2b78a14940b1a244f381f503ee07bc3a087451346262c2198431085627ec007803d005a281406e828306de04241884a15862204c42994a058d12279c0fa81f70e821d144d1898b0866284c007877381ba14ca344c9e703ee1a244fd898b0e8a26843a589a3140a1e143ae468993ce1dcc1868a150d121c9250ac5f30d191dce50a87730a72262c3a589a3142f0dac3be4a15940a1dcc29c898b0e96268c4f7836f140309ec1884773940a279c0fa81f703de28044c5874b0e8a268c4d087730d1a1dc43ae47738e421d743b98310940314dc50989a30e822684500856f005928164f381f503ee0c1c50289a3066226843a2898b13f614e4509c5a30b4200f2508c5f90e49283e03184d0941b184c305866d0315282e31c860a9413187c0c682ba940f1c7c1d58612940b279c18381f703de1d043a589a113160cec0168a018ada14dc4fdc4c713e3131400749e793ce27ec38f8721062a28044f889a30e821d2c4d0898b06760ce429b8a038ada00b24f8ca0113ce27ec390831706de27c2500c9e713f61c8418a831713e6268c1b7836d007a10942188a0093f727ec4d18a0313de1a3a501c9fb1346279c1b78313062e0a04141800f0d2610cc2148a0193161d144d089ff86760ce401649fb93ce1d2c4c58693086627cc18a89f9850227de141800e93e71d044d0833b13ed279e4fd80fb13f2036c06e89e70d1e27bc4d189f713e527e64fc89fb93f60374141898b061e1d2c1b589a293f7279c4ff89e9001e0a044fd49ff93fe038407e898b0e8a1d844d049ff93161d2c4d1836f13fb09ec18749fb861e1a3c0948245007a11ec4f949f993161d1419889a093ef1d043a589a113160ce44fac42b005927ce34986910bfe180400780dd01ae262c3a589ef134527c634889ef8dc21b7c01e49ed8fae1ebe01287af0f9527ae355861e8f531ea400349e98bfe10cc34949e78bfe180400749e5800e00943d488d50f91278e19c876093c310c42d0853093bf09d4195831093bb1c844e749db87ce10b41dc49d9800e00d43d688d70fad275e3eb803493ab1eec46f49d3875a0ea434649d18c761caa4e7c1a30c6927360b7861293970f4430949c987ae182a4e3c63b0e512716499863b126d270e4b7863b12e5) (ReplayFast.packedGroup 6 0xe42d24c2f8e8e1d044a94bc3825e025250ac3d3082128062f98bb091d325ec46ec54112f9235e1e8800e91ab13ac08384e6919b09e450a48c58e8a1d1c4a248c384fa003a45fc68f117b184c440c15f110122d6324872a9147147c34648a184fa09fc007489f8be612fc1e8889188660ee2440c211031521fe3ce8b0c908b0d545004025908a0092003c845000d00d6448803490df224443747dd916a1f723e7c8b50f9d1ed645a87b48f6722d43d947b1918a1ec2418c8c51061200e46288028fcb23143f247c7918a1f1a2f7c8d70bdd218e46b8862902b235c40a47e391ae1f8a409c8d510251c76466871c90e723745e1486991ba220241bc8dd106d219e47488668fa723a43e9484791d221fa41ec84710791fc642387f088db22f4236471d91861c72433c8bf0e3917be44f85ee8fbb22842f747db914617ba25ec873097911b6434846c8fa7219c23640358fba00d23e7c7db006900963e980248f9b1f3401247b58f9e0092003c7b5000d1ece3d980068f631ec40034c2d8c7618e43218921030e19045308960944b1804512462b8bf618aa615c72d133d2cde2638b3696e3131c5b84c298f362c1a603c5f3180d0abe13e82ae953f0dac54f4aa78bca2a9a613c66d15192ce613e8b38978b0b545e24b118bfa2c42612c7410ed9308e3cb8a90977311345dc4c2184f62f2a60fc017017530762188692948317742eb814d0a11230646e88c11481306e218868c8e271204239871298331c3423a8714982f10c42fc86db0d193056218848297b32f644b94c13954a1cb2608c0170179303e4638a5b16793036430841c904b23344124c0b830a1832457c8dd115d1f5e07b83908f971d045fe86bd006a1f5c46b87cb0d3e1a740124c0987960ee2603c68d180b11343054c0382560c42600c05f01352ffe0f7830e8fab1f5401a43c588aa184a1ccc40108060e641e24bfd8aae2fee193875697f3163c3b7406580ca0c9c1494bf781ea0a4a5fac15f061d1f4601288910fa12fce2a0896a8f5b1eb40034ad395a60c3a426c8c510992fc6093853897df0c64187484b91ae212a5f6c0170165059e0b38165061d2fae39085f30bee07ec1874be18bea2f825f4c6a90ef9183e0bd860e97cf128c38a4be58d6e1daa5adc58b16b52f8e0fb830e97c30f2c3054bdf824203dc0a74bdd8ce61ce25edc2650e192f6634b897097af19b439e4bd583920e525e9c6770e792f46217868c893b12743874bcf805a2f361ea860a90a323544284bcb83460aca59cc1a9057503be46f88990aae03bc3ab457d8bfa2ce22bcc57d0af600b22bbc5770af200b25e4c37f06f20aca5e3c2a7054604140434bc586be024415a4bc391821c725e0c6d706da1dda5dfc6650c292ef61b98778977708dc38843b58a6614d41da84368fab23543ea4bb9875210da5dbc26b05212ed63bf8774976707dc3494879919a21e25d8c4330d191fb646687ec974f2e9c477473b8f161cea5d7c71b09a1216e466885a975b1bf434640ef81de16da5d5c5f30c152ea62f986f0974f22ac30e4b378016014c59b4ba58f1e1dd25d1c3610ef92e863a4876c973f09fc06f4b9d84f61c925cdc6a90d1d287e13e8a1e96b71d2c5ad4b9994ba1daa5a4cb490ed52e5e5528730972b0d341594b9394ba1caa5c8c5f7143e2e3e0b08612971b1e5c5244b8b91de1bec45dc8bd11752bae3948aeb099d2e2613c872494cf199c4e4487b90f6299c1494b8791921cba264c009001a13225c2c6570c151f663ec803494b329643944b83950a1ca25c0c5f116ff19443054b738c8e2dcc5a54b7d8e6a0e525bdc6530e712de6333871496ef00d43ed88b50ffe04f25bac2730e492dce3dd8730913b1e14580489b913a226a5b8c00b01ba2cda5b7c6c90ef92db646489d096d71c8c2198539061a27a2315c60b0c560ee25b4c65316cf17c43064b658e8e0c7c3ab48e786d61dda45cc8e711d222e25b1c08101792d86572875696bf2b943b54b5d8d5e18ec5adcaf30ed52d6630282a296af236c44b4b558d56179430e4b5380f60aa259ec74916792d4613d8ae0969f191c5a587bb0e512d360348294969712442da4b4991da22a646688a8968f01a43dcc7b909a12d162fc868c96870d843bb48cb84e62b8a3ddc7bb11952d0618c8756967f19343974b3d8d5a1daa59dc3190ec10b9e1738738967306a431a4b37886e14e23c0c7810eb92cd63c0875a96671adc30e4b2f85a22cba598c6b70c3d2cbe13982a2965b12d425b89e4965715a43ad4b298d521c3a3d6c8d70f5927b64f68034964f019414947c98f920092592c5870bb92c8e542872c964301a426847ab85861cb23d4c7ab0f512c7e394806914db234453684d0963b0d841ca48b780d20a4a362c0350d8a1f7444888b690c3235443042af82ba0abc1534b1b897e14ca58cc79b15171d745458a70962f129438a4b1585a6068c0ec4a71868a29c2589c4510c152c4636981a70c652c3e16982b2961b2c342bb875a961b1d6c3ae857914e12c2e22a83da9613255c27d897c8c2317c43084b078eb61d741a18a02960b0afc00980a09607162c4c94a038ade280a580c3610ef12bfe27e85de95fb0d04152482387d618c2405c80b10452bee0bd8af98bee183257bc8c90e512bd638f860c95e723b4552872890bb22f442e4a5f94be1ca2578c273054d)) (q (ReplayFast.packedGroup 6 0x22643fc87f30f9e1fec2c68cf5956604f42dd4249931221241788c2f049233d44be4c8d84d60c7c35a86bf0d8608ac4ce899b13320be42fc8659191a20e2342c26b11be2364412871d106a0bec17c815b0d0a079400f81730196018c14b4cef84d60c7c3e787d50ff233bc5b285590ab61f24525cc8b040e292c4104cef84d6237c46c8825106a33bc17d4ab5923609ac18f899f058230ac46488c7106e296c17c876d0cfa07743548ab50d1e266a67ac55116ca236452d876f0b1a163c3b6831f04d620d417c822b05f6237c41288790a1a23843e789d70ff2032c035829709a2054c17f4abb80d60a5a400c58d0b1e15445b288df104a21e4286826b063e2aec3ea89d710021fd447080cb003e01ac14b815302e92aee2868aba99df09ac669829300c6032a55dc55116ca237c412887904d60c7c4eb87f511c2032c0358a0f852e13440b882fe91c312dc507424985e221246178cef12fa245c67582bf057a15445b288e31136238445d834d1576293431c866b0cca194c47d8909120a124435782489577238c44d88e111760d345248a4d0a0218e455d89570cca1da44c1849104931bec12485bc99df245c1a783510a1a33bc4cf82c10e5a33ce160826b063e232446388db155e20dc5b28cad176e334c149844902e2018c26687c90f9a1ec443387f3102617ac0658cf183ca0bf2677cceb19db0b044c2445f8b6e1dac2da813508be0e441ca87d5042e1fec1a580e3027933ae2a88b6511c6226c46c8a5b11be209443c834f06a209ac18f8bb719a6322c149817100c60efc66cc58d19b10efe3ea83bf13ad33a662885b499cf24dc357893299cb24d4356893699c31f544eb8caf19c20bfc3dc4ce180ce01841dfc7c9077e1eb266dc60d156b17c42f989990f8f1adc4cd47c5933a1ab44cd448f995e2c8417fc4b5096e1eb2024c049011908be0b281f8844b1cb44648aaf1916334c468889b118e296c3a681710f6633841a8834f0ed206f666d813d15690056135872d11922abc14a806900c6322c66988d11136231c52d88cf0f7a20dc3b6876f0b1e16341128cdd0faa275c3e287fb10361f243fa8caf027a032c2de82ff091a123c0ab801504a206f2112c225045608bc0de82ff037e032c32687f70f8e005266fc225045e06fa3edc22b13d9134e43984d3073e1f6a66ec72d1192299466f47b38e5a231c52d876f0b1a163c3b688c9155e334c41b8a6502e209ac3d9883714ca05cc0b8826b0a9e32bc59687d113ae21cc35f86c304561f6c1cf82f9051e134a3d9ccdd0f6612d42678ce3873e21ca3d9c7b30f621fe43ec80cb04560bfa670c72d11922abc66988c714b629943b5876d0b1e16341a78cdf8faa1f644eb87c9195e0efc3d88cdd896e018c3dc43bf896a0efc2674cdb8ff61ff43ea8caf19b32acc2da4cd78cca1ce266ac60103da1a3a669c26b063a01ac1494cd1900605d2667c29301ce0bea666c0130381332e21f868699931fd440a81e505fa010c0654cc7902a275a662c5f30c25330e0098402998317c4328860c97631c9413e827f1762003a65fc13d0b7121264248b07130d32f64dc86af135532ee1158aa0997311e45dc4cb78ca6182a65ac83d11e532ce526876b0ca61994658c9990d5e2672657c5530a9e1eba656c2c1191709ac6454cab8a7e1eba654c39f07852cb60b8817316590bde29e84b304d60afc0348b2110ea21f442387c10a320bdc1494a6b857e01a45358b20994f12d425b87a8897712ec3d84ca5888e1eba651c5eb194312e44394c9f827a16f264ec191031e27625cccb990e55326e24685b499330eec3054c97962612a2645c31b02e60a4263fc9af0922257a637c41f10c21f22632c6530cca322c24889a6909331fc4c3898918de316c4248969130a245c4bd892f12fa12cc29e82c10e5a232446388d114ca21a452d889b09a214643b78069018a319264ac89b0b69324e4b88b3d12e531be4c48c5b109225a44bd892f12fa12cc135853d1576324c4c08c6f11da23ac38e88690cfe145a55dc6650ca619ac4c1897f12ae1abc55d8b4a992717cc3ad875d0c1611540848580992301a4647c53d09a132364128bb702de1832645c6530cd62572644c2ef0e7d321e3328736990b11fc1f74c838ca62932640c5f10ca618c263fca8b130d31f632486ad16b531ee32a860a98f313041e883b898ef12a438a4c7584961bea639c351069e27b2638c2c10e5931be3b58b3d0d6e31b64c182d712fe31ae32c873898d3031c4f24c6789f22b9a124c249026a0e521fcc65f0e6d001e1e18007109d0f961d2845b09a2133c03183f908820f92428c2dd0e7121263a68753132d0f961e1884910a21ea42f483e498cb0d3c4414c6384fa06b2630c13d0f6a1ffa62fc7fb0279220e259853d0b6a16dc55987cf0ffe04f407280ed0a32134443c8882956b16dc55a854f13d931763a6874b1289316e4c4897d0b1625ea62cc1e90d21315e4cf8541132531564cf89b71216314e2db85b5027604e4628c48f091627b2627c083067e0a92626c12b01c1312e4d18541132d3126092814e988f08fc121816c988b069c31b4c4383ee1a3a620c4790d1930fe3a38743129530f634b8908987711f41fa4c398e8a1d0c4c74b318bca2cc261bc99b0a82263a61ac12b01bd30ce24086ef186300dc2d545a98c0209dc39245a58b52) (ReplayFast.packedGroup 6 0x1cac31c86430c9a266451f895a8c230c7c4cf898b18da2edc0b7868311be2a9439586390c8619344cc895b07ae1842341c31f176e05c40b7826b0526322c4cf898b069e0d445b284490a9a1ebc3e889d7103222c42c88ccf0d06341465186a50c921acc5cc4ccf919223ac395876b0c72336a341c8370d0531b64b6854716ca237c5528c2a811b02641788849185e023464d897a811b02343e088e516ca304e2a0897a811b31b4609834f06a209ac18f8bb719160a4c0b8808d0a82162c5b288d911c6211c52d889b19762d94471889b11b2296c62fccd90b6e1f540768c5e811b342c633808d1201304e1a78351069a09ac18f875505e229d42a08b6511be23644718825154a211c52d889b176e322c14981710e5a304c65dc8ad00be10ee2c58cd90b6a275c3d787ad087612e428b4c138b16242c16a845e94eb264c5918a751826341a636c26b063e31b464d896b0aa22d9446c883514b60be43b6876f08d608ac2c78cee993715042c58c8d96ca2b943b74b038aa22d9446f88d9154a296c3968b030edd31b64448ceb12d615042c58b6511b2296c3b58a4d0ca61994550c96f0d5e25ca444cceb12d625d4443c541110b2c8c5b2409981322622405c11b0222027a3f5c11709791a0e021804705fa21cc1148618813302644be40e784d60c7c3f5899f0d06237c46c8825106a296c14982fb0eda1dbc23580e70086323408c8aa08d0709ac18f8b6508921a0c2ae80eb01ea0bec149882510711fae135831f0fd21fac46c883514b60bec08c876e8fd709ac18f8b6508921a0c609855d107203ac17d41c384d62d9422481c30aba03c407a80650fd602822aec55d0f6a221a0e1c1731916082440581c28fd32c8c18f826b16ca304c41c824901ea1f7653a829284931124135831f0aba221444488870fe6009464582070d3e20843e082fd11a6032c39580010006012c32187dd10cd0266124884901321fa448b4c6199a21f32525c02f03c91f6e13588c9118e2abc41b8a5b176e0be43b6820b0fb51fa61788c2f12d21fa416082bf11e5275614b804300dd23ce63089848fd31434135831f0fda1fa4018c0310fdb09ac18f88f2822b1434135831f022a1fa646f88d9104a20d452d829305f61dbc021858f01961fdc3f2880900dd0456286803184d60c7c5b285550d061fa43b788ed11d623c43f68825106e226c5db829305f60be43d787c90f6a05c402184bd10da204c3f3802f00620454087806f03ca1a5c2dd809f00261252479cbfd11be23644128835199d22b65fe89d500c920262c6858f04d60c7c3f488df11b2209441a8a5b05260bec17c876d00be32ea3f4c58d0b1e09ac18f8b650aaa1a0c3d787d113ae22c43f4876d11da23ac4128837097a0bea3f4c6bf0d6a1a92341c26b1495193e4ba82c10b631cb4135831f1192231c46d8aaf106e296c5b28bfd05f61dbc2aa858f0979026604c89168367155464d4049869e0d4418f85b10e5a232446388d111b62abc41b8a5b0fde2d945fe8bb70aaa082c02487af0fa21dac4eb88b1036516c618f872d1192231c46888db155e296c44d8b6517fa2edc2aa820b0c41026612482f1109230bc04c85b112d20afc63046218f5e186c4eb45b38cca29322d8c84905e230bc1248ced013112360b9829688db024401e409981322ec20cbc2d709e9026628685b119ea023618f826b104a0a4c0328bb702e2322c4068727069e0d4404688d911c620d452d889b03761dac04c84bd0f920bf44098d110fa902663b5834f06a209ac18f855519b216dc2da803513ae0264628848d1012207c4568197199106ee1a7835104d60c7c2c6864e811b0c7c13588250526017c0328c8b176e0d3c1a88b650aaa12f43e487d11a0a1f54458858d011a0bf441e88f30ed606ce3e58cfc811b209403285550f921f542c688130f6a1fa40b888a90fda18640f2871d0f961a5c34183a30ed60234477846d0b66027c0d981bb0c4231b267ac96918c32924600c4f911fd186e2c68cd91566155463085ba8c331a040f245b18a1a20e446f88ed1a16209c41088290f7a1fbc30c8b650aaa0c7c5fe850d00921dac28685b1159a1acc63645ef8fa222c435245b1869e0d443e789d70ff217ba024c34f06a209ac2c685b10f9e275c3fc87e90f5e081c17e80cb0092300230cc50d1a16209c3de882111be2d942aa853b17fa23b441c834f06a233dc6848cf50ed617be5b28555063e2ff41a7835104d61ebc3e58173040e082417e80cb0096000400188670bde186430d81be9a130d3c1a8826b063e161c2c689d71a1225a2685c8df1a0d2ec65d88d0b11bd344635e81e48c9f275c3d7869d1991065e35b82510c9e065c0e04bb19762342e5528d0a9a1f25d425f84e89a171cb44c24bb18a1a341c3e088d311da20e45b285550a762ff41a783510e5a25d425f8d0b0ed61aa43e589b10be62ec2686c8a10e49342e1a7835104d60c7c2c3858d13ae34263d7820705fa02fc58d4d0791da20e45b2855517fa0d3c1a8826b063e2edc64584bd02e21ebc3e882fd13ae20642c681e50f961daa680c34f06a23402682cbb71916340e0b889e49a031cb44648aaf19161ebc4eb858d19e933fe1e884e699fb1acc3524cfb832e06fa25ec26b19160a4c3da80430ff2032a002c001000a12f267ac8ed11321ff467a89d699f329d46564cf791da))) (q (q (ReplayFast.packedGroup 6 0x1434024876f08d6163c396874d0fda0c7c46488db16ca15543ed45b1802a22143a685b11112326c32748858aa22212444c74d111233ac5d845b1802a1d34535858b022a29d42d8411589961d345d887ed09961d345d8811494d7132c3a6876f1762221c53a488f8c26220434948839102183200ac015130a23b45528c71122d1fee26387f584fe1c92353c7d111621a9a3d9c491169603c42dd4015802a25f22a1c27d0c021c9200ac985130e005448b453f825614da247cc51197d10f6326801308d108960d58636802b00540468225011a10f416087ab11922abc59388d1113632cc3a6876b0ede1acc1a7835118a223cc53585b4873f03e40278084844b0b0421e86490e5623244688aaf113632b43a6876b0d661dbc1a7835104490a563a6876f069e0d44135831d05ee317c1494225873e1f3c17b87ff192500564c28987122e0894161872d119200542478c5b106e161c3a6826b0ad22c6c05f8294891f32cc161872d11922abc62d82c3164e15a42c688f30f5e10e40de4225802a261c1128c5b122e0b0463888c9155e0bdc41b8cb30b0e14ec58d80bf0b1a1d341358c55052910f63cd898285ef09ac5fb4225811a316c4c384bf0b0e15a458d8531017e245c1608c7111922abc468889b106e32cc3a6826b044a0a5659d82fa844b16342c7834f0f9e1ffc135879b1306327c18e829300ba13b40efc44d037b29c43b04015802a25f2011c7cf111e165200ac74d04d6023401180150ede1dac1a8834f03be249448c8923122a12cc29e879b12422cf435988f310c606f41618b4683bf1d343b7834f06a21dac11282bf03be25dc4ba896b0f561e6c65988c911a225cc557889b0d662c9c47987af18a214fc2da41df8e9a1dbc17b81df1326154c2a78294844b1d343b7876b044a25dc4ba896b05821e6c4b986490d661cac47988c911a22abc44d8cad073e150c655439f8e9a1dbc1a783510ed61acc3e787ff04d6324c62f831d052508963a6876f044a14f42a9854f13260b046388aa51a0108963a6876f069e0d443b5826b044a26f44c9879b136e2cf435988f310c606f625988831132225c43c871d10d2133c28b839f087a107a00ac58b0b1e163448c899512d6264c2478cb318e2323400a88d1069e23cc44d87cf195e1ffc3cd813d132231442de4023811a008c3d989170e9a1dbc1a783510ed606f415f87f512ee25d43d58cb30f3623244b98aaf0d662c9c53589d68feb0afc3a6876f069e0d443b5850d04d6154c2a78295137a1e6c4db8b3d0d661abc4d889d70fb226a43fa8caf100e17e418d8173049a322c41388210f7a20d426982fd01961bd40008cfa89a71aa4667429580d20afc3a6876f069e0d443b5826b0f5632cc4648a65155e0a540b887fb0fa22b3435e8b2d09a506f63a6876f069e0d443b5826b037a25dc4ba82c10f3625cc32486b30e561f3c46488d10ffe2abc44d8cad19262fde18e8bf6992704f462885ba837b154c4c2874d0ede0d3c1a88cb303791ece48b8c930f6531564798a6b88921eba3d9c969130a16342868cb3195e23cc00a448f8b1a163c3fd834f0f65008e286874d04d602340118ca50ede0d441a7848f124a248c48a82c30f5601a43cd88c911a22484557889b19a60a4c2da831b18a1123e3a6876f069e0d4415f81df12ee25d43d58cb30f3623244688973155e226c5938ce883bf0afc3a6876f069e0d443b5826b19c226f43cd89b70d6623cc3fa848f063605cc6458a6b104212dc17f883503be0bf400f80ca891f0afc034809718aa226443c8825091e33de0b8829499c31d343d587fb11a2226c66c4ca58e9a09ac64989251246245416187ab00d223245328aaf09ae334c149829507760c6c0b7879b124232943b68aab0d5a247448f85f90c2532962c68ca511e5324e6498968964f09ac18e8b269927324c28689850f6701a415f874d04d61eac4648aaf0f660a52649c58f0b1a0d3c4c287fb80d20afc13587ab196623245328aaf052a05c46704023922e1d3404680230ede1dac1a8834f0d5233e44bb897505821e6c4b98c930c921acc357872b0faa25bc55287fb0bf233da67cc225130933de1358839113216dc09e831d01ca33d617e8ccf83ba1a3a112c74d0ede0d3c1a88cb3191a06f663888d1113606f2011c969011a008c2868985002b0b043a682250029008e67a8ccf004533d65528cdb98e22612667c985191b0b043968a1d19a5008e44c874d191a008c4c282c11a0132ce1608cf8991b0d3c2c6858f130e1e6c3ea8c8d1305327e6288c9e991b31443fd8c9e98eb0c8410382f895cb1ad463a48f386a20d3c4eb4469956611a42004849858a1cb2046c08d125d117e3b7834f06a21d5c2da8cd90642110c4f64099889612a2046c989122e023404c82f1109230bc16082bf08be23cc4c5899f1206319c62d896d0ede151c57248f385e230bc64d899311e6316c5f98c8c95cb2b945b2445f811a0afc160809905e22124617845f1316267c4818c6718b625b42a38b6511b2296c65948f398ce240222fc08d057a0b0415f8849013223cc1a78351069a0bc4617875517e62d9446c88e314b6226c62d845e97e715445f9408d922e02344be4c6d93160bc4617899f18da236452d8c5b0edd31b618f826b16ca1cb4341c8c9118e20dc52d82fb0a1e1dba308c98b133e31b430887c111a6) (ReplayFast.packedGroup 6 0x212e3a6834f10531ad43b6481591fa20260a682d50721200642f88288fff2c1c4bd47ed930e21fc0dc47eb8be231ea3edcab308ce100237bc55512dd1866277855f0c3117ae35a824b0bd51a16351861b0d421f2230dc55706461d5a29fc491169606cc2dd85570a7d186625f8aca8c2317cc4e445eb97161db22dcc5e9031e187a2aac5f90caa220c34744f58a660e7c27641b9837224ba26ac655147d11a61e888a0887712fc27383d1078b180c68642958bd61a92115c5f3078a17cc309860d0dfa199c4e983da837300544c4415b8be219e208ac4eb0e3e184a073c15b0c3102363e88819063e09ac27a40318e9a20843e08a5b11ca1dac5b286b3003f15642ad8610802b25f448b80e7002a0234018801f0f421d3464d831f022a06e42c7858d12d215445b288d914b61db413588d9106a0be411582fb11be209401a87cf13ae20643fc8685096e0bfc0658171157506e618f874d04d61dbc47688eb104a236c41b8b6517fa0bec17c8c750aaa15445f981dd0f9a25cc3f2869712e217cc4f48693085606dc0b789d4836f1834309866b07b504563a68c9b022a1dbc15f874d04d622b464d8808822b0afc13588ad063e23b4475882511b620dc0728a3719162d9417d82f912e605c42aa86970fa212f440c8a4a81cb0afc45b401f8f42007c072802112d2260c135831f16ca237c41288790b1a23cc50786a316ca0d44035858d069e1f3c3ff88e31136327a072c74d04d60afc456858b063e04545b288df11b2209441a8a370526322c07241158e9a09ac15f88ad0b1a15542a8861112e5007e21d82950fb6238c44d874d11b2296c46f8825069e0d4400f811518be00862a88968803f1f6c471889b0e9a236452d876b04d60c7c46f8825106a216c43c87eb003e16e4010806b052e06e40db817108d2135466c88f289ab21e442582ff0e3a32a426a44698e9a11a426882ff11e516e63a6834f06a2186c247cb770b6d007e3a6876b069e0d444b98b3d0d6623cc3e788150ffe123c00f86f70b711fae2ab87ea852b1f6c471889b11b2296c46f882519160c7c135882505260a543a6876b069e0d4462f87eb8aaa154463986b312e51f6e1a783510e9a2d945fe85550aa225cc3518c730f6a1acc3ff876b11e2226c649443b869e0d4418f874d04d60afc45687db11be23644718825106a211c52d889b146e0a4c645876b02e201a402f8973167a1acc4798c731992152c21d47db8e9a09ac15f88ad069e0c7c5b285550aa215044b986970d4631cc3e886b310321dac47688eb104a20dc27aca370fd622220ddc4bf18b506d636083e1174e2b320d8c3d709d500c600a80e7011a00c462d87a113061a5c25f89810be61c9413f827d001e235c45e89e8827b1a8463940e582e206ea018c0e7006206d40d8874d0ed61acc3b7834f06a22cf400a80e70062023407282d7063e1f6c46f88d911c6209441a889b027a23cc40a85b7003e2dda09ec7db11c6226c1a783510a8213d43e789590ffe04f23edc74d16ca2ff42aa86118d4631ca0d8c08d002a1e844c140e58f4203940d881b591d6236c4748b6483631d343b7876b167a1acc1a783510e9a09ac15f88ad0fda20946458c510c221504076cb6516ae16d2072c74d04d60afc456831f1322150464d8b6506a20d3c46f88d911c620944238a5b11360a4c51b8c8b00be05c421d4031802a02343d080e7063e1d3425f880101ca23b447588ef104a22a446d883711762d945fe853b0aaa03b416b874d063e1a8c34b8b650aaa14ec5fe84bf0a1a132c13587db00620be460084e900ba0a5c0dc81b1036a221c35786250c3e1bec2f3848b09221f3442a83e2910f12fc29d84e900ba0a5c0b8873d0fd2319437d47e98d6a07943e888188fb71d3418f86a3097e2d9429d8bfd04d60d441a78c0109d2314402e8293052e06e40da86fb0d661fa2076c26b121213e417784e900ba045414982970fa206e40d888b10d4a2cc43ed873c81cb1d343b7834f06a21dac25f87a113062cf43598c010fd2237c46c88e3104a20d444d834f06a20c7c3a688f3102a221c2ab85b7003f007c13580ed01ca0a5c444c2fd02e20792443cb770b6e14ec2aa84e900ba04543d747e996ca2ff43f448018a1a005404687a10996039c18f874d04d60afc456880111da23ac41288db106e28dc6458b65006205c42aa8351069e12f43e482fd1026079441dc6971305200600a80e7011a1e84286874d0ed6260c3598b3d0ede1fb44128611857e28dc0b88c8b063e09ac149834f06a21d3445688f318a218446648555192a20ea3f6c34f06a21d3413582bf115a237c5b287e98faa155435187c88fb7194c4d347b385ba1404560413d892216ec3d9813c8c9f05bc5b44611857e2c9c64587ae8a7f04e44f6448d8ca61cf208ac26b06361232073c08d002a1e5c4c340498a7e14c200ac049002a248c676899f12460c7c3a6826b01ce22244ba8b030aa22d9446c883514b60bec17c876d0c9e1dba073c99f12460c7c3a6826b022a264c62b858b19362d941a8834f11be23644718825108e296c44d8a370526322c0b88cbb18bd012600a874d0092246c16086110a1a039c4b68c2b156a0d441a78cf28c231d343088c6c81cf132c160874d0a1a039c1a887e88c9f08ac4004049809216c6160891680931f0c00a85b10092221c48c40498e9a)) (q (ReplayFast.packedGroup 6 0x296c65982c10b5e081421e84a70cce1c2c354813d0ed502361cc81b905e21fb43aa81c30f4a0d341df808d0dea242a046c3bf073206e417887ed0eaa070c3d2834d0cfa1f6c00e808d0f8223ea3edc2c1102919f616083bf073206e43f681c3069a1f6c00e867c8f830b540a68395017a085c436467d85820bc43aa867d0f82234c59f88fb106a0b540a68cc1017a0864436c105069519f618f82c104d60a4c02e867d11fd1f6e1cc81b905e21d543d284a70fb6237c4128a3702de202447e82d5029a0e542f0821702120d2a404c66714c10efe3f6831f04d60afc40483bf130912f62c88acc877f0e640dc87ed0b5e10f404b801907320efc0dc41c38fda0e640dc81c310da0d3425e834f06a21d3463888b19192236c5b2854719e521b618f826b057e20261028984897b1e94404408d85820c7c1a783510e9a09ac59f88c91966323446d8aaf106e2d9414985470ab2133443984bd011a1a0417e481596461f6e0dc83990f4a129c5b2853b0bc2053400c83be8e13166c01e41c38fda0e640dc81c3069a1e94384881509e623fa384c9690b5e13bc21e898489131b1c319443d857e0d3c1a8874d18e232cc46488cf118e236c557885d14b62d945938a37089205bc66084890026193421e876b0fb631c446488db16ca11246598c72887b10f44f644898e9a2574639848915990efe3d2874d094e199c20c83d50e161c543548263005a052c2f085df0a76161c5af8b6483870e640dc87a50fda0d340e18815077e21b44588809167e232446d8aaf16ca14ec38448099012242a458c2bd05820e440a6890a8e1309ac18f834d0f4a28dc149816f00ba13a438f860d11fe05341c987090bc121b640488fa877f199c25387a5077e00640a687150bc2098c426c5750ae200b20e1c1c30f82234c66d483592c62574321872a904f051c28ac25f0079070e0dc8399012e006415f87ed063e0d343a6826b0b5e28dc645829302de05c402e805f104e070c28a8cc1109a13a429d8b6511be236438e85e30c1a18e441a484d857e1c7c3068639106a231c3958984906b0afc3a6826b14b6219c3a6898512fe1cac2f3813d0f5a2b3447941c3857e1d344ba89550c9a004c39688c9119e231c09e88db10ba296c3b58b65038610f451f451589621e9418f874d04d62564274853b0aea15c45b2802d11be23641318aa5106a296c1c9821b0ba2077438a871105fa18e4354872b0ed614544c948278f4a129c333841719821c54385860d04be11fc5d4482189e22922406c2150c1920063cf8c868fdb0e640dc89870f322c323f4c3d916fd1be62c8876a8deb053416a8395042e0d2c08481050bc202f4253801c8cfb053416a80bc8bd712cc28c4573809a0212287c4a50bad124e1318710877f129c52342518f3215ca0dfc251037d0e6600f8916840b01a43d58a1d0525055e0a9820503c9031e0aa81748063191c394401f8fda06e406380311306007c45b84ff09e2055c135831f12d20efc46f882507310efe18f826b077e20841cc43bf96ca151c249401f930600c418f826b0b5e22dc27f84f1077e0afc47e85eb14d623cc46f8879104a007c3518a0f0d42143a1dfc26b063e25a42f583bf0f82239453543bf869e0d4418f826b19a628dc1498c8b02e2018c5258a6b15860efa2f5c46708ba2c2447f864b002603944008400891315742c88c72844f1d3441c88ed044d00c618f874d04d622dc27f84f109f6260c018876f11da23ac41288db106e2d9435182f905f61a8434b8157063e03ac3e88819146e05c40f2802f097a151c4b440318062055e15f88fe806309ac18f874d0062237c46c882514b61dac35781570733039447f4157915a25ba018c31f0d2e1a843518b6502ae0e645b2854700610e663a688fd12aa1f34639864b0026213435984890ed6298c1cc4031863e2d943a686a30d2e055c350834f149600c4359808d196a1daa0abc34f06a21d3413582f701d6209c41087bd106a296c17e876b0d661be437a8157198e07920abc17102ae06fa124c21704cd031e3f681b90492031a287c06b18e5124e18f874d04d620d452d82fb109611ac08c8cee85231a5c4d842498492261418f874d04d60b0445a88c9118e236c557883714b62d94351829110960bdc350869702e2124c17c87e90ed9124e17b826b063e1d343e4808d1026143c6784249863e1d3413585af136e0b046388cb31192231c46d8aaf106e296c5b282f708921f4445886a5027a089e17c867d0ed904f646488db16ca1d342248aaf05820bdc41b8351069e31cc2c88cf30491031e3f6831f0e9a09ac0dc85af130604f43b788ed11d620344128aa511b620dc5b286a305f20bec350869719da03ac135831f0e9a28dc14988b502de05c44d887af0f921ed42f9886d10261f9c30681e50c7200bc019824b0bd6089c25e84930382151c00980c6827b33b409e88ed154a22d44c2413d93aa1d343b589850d66322c45a88c911b62d9417b813c94d7007c5b24a4b8ab615646394a3f8a96153463949d5863e1d3413588210f8220d452d88e511a61dbc3b58b3d16ca1a8c45a86a90d6626c435085f318e603ac67a40c7818e030c0374959897e157c27448ef875e11dc1f748d78bb6178423984aa917b21fc4c348b78f462922456c7a3190522263b58b3d0d5e2692443c7a309f62922441c0691609) (ReplayFast.packedGroup 6 0x66c6e04dbf857a130c260800f0e4636fc6e0c355056536fe15e815d0fbd36f6070802d02520ce46ddc1eb061d295e36586cd0079231628688c514ad0ca610683289b731e145484db78ad6159c0164db5960627426d9c5f50bee003a6d8c5a3007936be3bb8d150575177e2ed85df08a612aa6d6c4c5005a280c21385309ae70adc31a8d730c6536ae07e8d8298070db4187823f0ef9121e0988c0288030f8424384009b5336a44e08745132d36a63a0874b132907e6349868d047e07e26d3c68d0d22180411e81f89b4b1e5c583442f801a10bc0fd4da3885600b42b280cf0a6536860bd8c469b3f002c04a4d9d8dca1df26c1c1271b05366e32886329b3307bc3474d978d6e24d26b7c6751add36360988d8c9b2b05342ef41198d2e24d2064c51b0a2e04640644d938daa1dd204cc46f01311a2e34585389b2306ac3194d8f84320c3a6c6c5970079119652d88470ede1dac28b823108ca1b126c5c2d70565362622784369b0f14e429880fd01bd361601385849b07014c06f4bf397e625b42a3898a9b0311bc22584ac9aff067c1594d7d85b60c5c0b281ac9af708f43474d79825e34526bbc3710dc21dda6bac2450dd535ce0968a289ae3005c0ed4d6f802e076268ac24300790f9638c83e4811b0a14046401f835e007a102c2c304090e663b28398802b0a1400a46e98bfe3452373c0f90059160e373803b0dd115fe2bf80290b0518863a08620811b06bc046401f8eca007a341c74d0d050e66142839898eb1d1c63a40158eca005268ac4211a291bd613586f48c371d1c30d4ca38e9e328a620c48118812cce2f28b32897b1d2c25e4c458bfa31125d9c6011765332636c8cc894d70b4c53547ed84f61fb2073c20701cd31e62fa8c78845f08ec117430382d60c0a670c15f19c135b620a84710831208e411803c995f014c6574d6b9246068c4d44d678aa21cc44648a6511b6359a6b4c18b0c25359e3ab8717099d1d7e198875e9acb0f5c2764d6384e60b2c1b082b29ac300240c08bc69abf0b441524d5d85021c926adc58b0a8216d269fc2231a7d0a6e14d87249ab309ec1b582b29aaf1c642684d5584e62f1c692800918552a762c68a9c9aa7002c06f4d518cca29126a7c58d1599353616f82a298cf1e2c6334d4b810213b26a4c19b0565351e1b08b0e9a8b0cc43b04299955e0a626a1c449088616f26a0c2730fb534fe35a86fa97af0b6c5eb4b6389e62d8a69ec5870f861daa69dc54d0a961eba69cc00901bd34de2ad87569a6b15641e084ce98c70ad463182b8839f182c30981cf0cf134ce26287249a630b4c5e54773898e1dca697c181055134b64768879193332642674d2b886614c24e7c657139d34a61d587249a4f2ce43774d25854e01345e34acf858608140348ace991f12cc6474139827216da691c0530a650ece1d983f49a430aec0e582b49a3f037418a4d1d8e420b4c15a4d1b80ee142a68cc0dd0a6d345e29d87b899ef09b467b4d15879e1a3423f83b89a270d5468880f913bd344616582a48ce719cc5464c2b856e30ac15a4d0b820e2c2c684c00b010d20a613a82a306670ccc19a802c8447088c4144d078eae1a8419187c8897717dc30944b9897212ea2bbc75b0aee341619c875c9a0705040164d018f0a33f63728a1c99f7129c3d285e093ab12fc4ea8b1a99f301545e14cf58e460acc15b812d012933ce2058b0a99e3042407e831299df13dc0424ced889a10d2181c213060533ae07d80de99d3080410d4ce1842207e266fc0ff0725336e081814e999f0d0459d4cc98bf218da663c19119be187a65fc2d306aa308265dc361196b0b4c15c43f989f60fe2410c7a3104132ce2fc86dd14d132be0938094995b0aec655c12701c132a632e8abe994b1e5427d8736993f08d41ca4c9b87220e3438387a6992b1adc5d04c93893e1c2a646c63915e5322e3c5873898f7179c2f487b098db14c4632c4810d19317e36f85a10ef9044e08881130edd31563be86fd0ef1314616a8094985709040d64c01848606b25a1c2d5029a0e3224bc78f168512560a385d888b7116c24b445d8b7a117424a49e5877a27925fcc74311812fde2a387450ead2ec6259854709a12ea624886fa974f15445b2461d88ce18725c5c1f506da0c5a5bfc1731a052da63568ba096bf198439e46bd8d7a1f52064c04301912cee3cd875c964f15a4586c4bf09d92c262c5874b0ede14641a6883f817e0c4237ac4b30de90ca63da883f06512c162cf87788d0b1d1c34246f580d21bd2581c867118d2ba61ad8ac386620c3a560c32b061d2aee11c8266956b1d341a88bf8956712cc58f4303860607e253ac5990ef129ae0cf835d057129a60fa868e94c71e8c558487b90f6135a525c5dd0e661762523c65f07dd28d61ad878b0ef128b636b8a1d86e21dda507c86711b127ae3cb875a93ab11e429b495981020a92469c347069200b2458c75d0eb60d1c1a48a3490db1d743ad860d02122ba241ac4b3192120561888213062d1fb61b5830e86170c2c4a347db85a20aca3e0c7af04dd1bd618f8547052629a4268467d85c21f7a137c467023e275a02fc05f04de0a4a2d9c7a10b6510f627484eb02122a521dfcc4f1459070e2f289ea827b182422b408d8fda0e640dc808d0f4a26141a783510e9a31c409e88b111fe13cc4b4413d8e9a0c7c638826b118e)))) (q (q (q (ReplayFast.packedGroup 6 0x250c3a9872709861c8c37c834d06ba0d7c53e876f007a25f42c3849f0f4a1bfc49782cb19ea13cc6ca46ff9192236c18f826b0d062d9237cc8c911b626241598b0f0596245c497831f04d62d940468682855f0abc6e3872a855f1c8c38f82bd055e1ca431c8dc31b8a35cc4bf42af857a130c260800f0e460aba2a5caed131213744c381bb128612fc4bd8aa908d6152c395446b8ea6232446388db14b6212c23586ff0d661be237fc3510d461d4c51f87d51a0d11ae4638a5b1096232446d86a30ea61dbc23585930faa275c69d8d068a971bcc576898909ba261c25f897b0376250c3a984c30982003c391871f057a1bfc159834d06be0d7401e8459189a24bc18f826b0732152c17c81dd02f605b22a5c753106e20f447588e510961dbc35187570b26152c2a689ec989b1c8c2618cf50982003c0408b0583020a9a37fc2bd15da26240dd894309861304007872302ba066c48b8399058a1bfc4974aed898613040078723160a237c5528aed13062aa439582bd06c20abe15982b50336245c16082c5125e23fc04082ae95db2c1446f8aa515da1cac3c784c30982003c39182bd06c22c0415982b50eee069409786d500792c1626e8987097e25ec0dd894309861304007871f189a260c574897d0a8223145b28319125e0d843c787790eee120436b803d024a06041c987010c192ba63c78ae90dae1b5401e8365160931361b084dd130e12fc4bd81bb0986130400789430e461a5c4c08c4d12fa15044628b65063224bc1658181054531363c88be995d21de46bb848104dd2cd600c84109553130c260800f0c92245c0bd8aa895db1c7c31c8dc31b8a2bb44bf41f383e600f2574c7750eee04c42ce8363007923763c28a8a916b1d841bc875a8dff0a9c04088fe89bb06ec4a184c30982003c26e817b02fe06042bc875b116a1bfc4c148b58376250c26184c1001e13740c0892f02f6245c160816f02fe15e43b08319176e2abc46488b48aef17946da44dd8aee137243bc16510ee07f226ec71f0ec2137430948778076311c31b86330caa0fba3ccc6e50eed15de1a283010376250c26184c1001e1c8c38f8dc90c26183410983d709ba05b43ad85770cd21bfe59a8799037115de39384d98352066c33c430186020d1c1a48dc886031c8c15484df0ec109be2cf803c837712fc4bd871f1b7e232446388db10d2296c43b86ff13121d2c0dd831904de0d34180876d08d61dbc2bb86a90b26261c3ab84490a9a1a3c4c0869f0d7e27b2137cdbf119221a44638a5b10ee1bfc4c481bb063212fc4bd874b119e22ac46d84c30982003c391871f09b2038c19d80fb130e0c5c3ab81f702be11244c0860d19821a7c31c866912fe1ebc48b86b716622ccc64a876b032209ba26ccdbf119221a44638a5b10ee1bfc4c481bb063212fc4bd874b11b6130c260800f0e46237418b857701c231344c3812702421d5c29d854112fa349c38f860d0c262ba426c87050bb5237638f8be88377262426184c1001e12fc391871f037623741878be982be07ac56348dd92f61d2c1a6876d0d522fa418a812901c106ee25f897b13121d2c26184c1001e1c8c38f802711ba0d343b6876f0d52161c0dd884d17d20c5409480f71956366e1b3803c9957127c3d285dc97d307dc0b28981192a2fa246ec4bf12f61d2c26184c1001e1c8c38f830f0622059c0f881f702be03f406680f7130200f46e5898711ba25f46cd84811955366e24f8ae89957161c23e876b0c6e2e6e35b897e95d31c7c2ec84d90c25237639184b10a822c2237fc8771b7e232443484c30982003c25f897b0e4612c45cd86ff15d200b41b5830f062207c40fb80bf01fa03344c08b35007a1d3c4c386d50efa161c2ce88dd0a312fa66cd897e8dff0dac18c8877173636fc46788ab1192236c26184c1001e12fc4bd87230e3e2fa419d810901f604044c383170e8a1d5c0af85410c2618344be84d90f1a1ddc37f85e097d3003c0168dcf02fe084c4c0860d198205b418b863912fe063462685e517d2187a5cdc4c30982003c25f87230e3e00a40158ac702ba057c1b582bb19560c5a574c02703d60c3c18a836f01c121de39184bf098613040078983173621dc4c38ae90e3e184c1ec8dcf1ba31a5c4c04dcf83ee1a3c5d986df086932b6197832d00592ba60ae815f06b60c3c18b832f195921de5cd872310ee2ba26e6c6551045372e38f861307b213746dec9ff0ec121de26184c1001e057c0f5857910ed2aa638f8aa89737260c6df88c714b6130c260800f13122e6c4c08b3d0d5a06ec5d08dbd02be07ac34b8dcb130d2aa631c86471551372e426887790ee372638f8ac69b7b0d3425f84c30982003c391871f061e0c5c07d80e1024e1a5c4c38dbd07b2184c693c15d05752e6e4c484bf12f61d2c6df88c714b6130c260800f0e461c7c0fb8d27069a2e6c3b64d27801e07dc18783170d1e03ec0708039006e049c6934577931212fc4bd874b0986130400787230e3e15dc4be8c5b14fa1dac1a686a9061e0c5c621833b1302038435b8127167225fa2bbc7990aed371e31c8dc312fe1c7c6e28635098218cc23f84d507dd37166e1897f0c72130c260800f0e3e05740ce89170c9a2aa655489569b7f36fc3964dc38c72130c260800f0e3e19043218957122e05ec5544dbf857a130c260800f0e4636fc49782c1122e) (ReplayFast.packedGroup 6 0xc7c1134bd98eae15445ec4ad791da2a943948290947b39a44e0437586ba0d84725860904820dd4329866d0cd606b47408ad7147a36347224a3d85ae28f413982a31aaa2bc41bc80a515cd2b5e329866d035a0b5c30486030a6a30fc5788e450f46292427f8e5d056e1c8c73343759b2a18e430484df06c23a1c12083750c06199c33489fb1d02161c1ae84df1c960d3439282690a6e02fc01e85970372261456b895086eb161c1a682731baa0b2c151848108e60dd41bc87110522261c73987289d0f09044fd8e858c0609047334ce599ca24f2741ce7513113a0622683a907b539fe71d82cb089a2bc461f85349cfb1ca473dc94f137e0e6449c4e79918e296c3b68e688feb1fd406f4e778fea003a49dc95113820e6449d4e7592860e644974e73918e296c3b78e689c9700e45dc8e4a9ce32bcc7294e6f9c8239ac736c119073237e2735c1b912a539a64da86971375399e39285330a62015c732c3a9001d365e6cb89329cc7101472f4e61987e384a72fc3a707dd397602980949cb7102422884a895fb09cc57e4e518b4227ec2984e4999d61d82721ce430e9a1d244a54e4392a61d444da4c3f809e390a26fcc3f12a21d444d94291852226f20bec17d0435090626f82411c9200f411e8ab90bee18247284ad78e522324463883714b61dbc4a98ad71279392609881291635090626f800d1c9217dc3048e57048200f406d81310a6a2ee421581f707b61a3c32a86670ddd090614082411cb307c40b64e5786da38de1b7803c8e871d0c71b4e498c06137c3048e49177235ec1af803c9cab30bc3a689509ca71db44c18e4f8d5e25fa6bdc2451af539267248e4f026200f455c823d1ca309f40b64e4f8a6a033c01e8ab9047a05b439185309c6f38dc4e04e4d8f4a1c42724ce491c9704c409485349c93002401e8ab901be08f429b872302d9391e13e8e3b010605f40164e4381f2037a26fce4309bd39163368e3c9c8712fc50f4dd784fa19e426c82d302da375c0e84e418372254271fc26b15ad137e00684df084610c41ed86671c7d38d62f2861e9c6725c42f2896e9c5f1a5c4cd44df8c1217dc1aa803b00720034004836104fa38d426f81b7005200ac06f85350b0e120434681fd02da06344f586650c72261c6178dd11c65137e1aa803b06c218242fb834d09be38bc240868d1c3e0f5471fc1bd1b2938f60dc89429c7728bc718c2cb0545387e13e800d07b6136470f4e2f9c6a00ec01c800d00120eec31c85350a62037c2588029004e03ec07b83db0816102433785d904ce1d843d38e2f072e25fc15e8e31137a25444dc874d155538c66178e311556261271ac27d0c1217dc01d800d182e19540d483db1c3f05b401581fc89bf00e41aa803b06c209f430485f7001a00241a683bb0c72199c3288c2907b600a401580df0a6a14dc2c38597090212c470f8e2f03fa38dc3b7816d11da06345528e3509be260271cc5a10a6938de3a087491365256617089589c5f26fc4e089791c5e268a71ac729135138ce4dd89a709be26ba61ecc3d120d1d0e3a0874313690a4614889b69c6325cc4db899d1c5f15445754e2d9766160c2414e2b95e61dba714c5fd0e49389e0cd816c8233046449b4e258c5e05b2711c33b00593886203845107b5387e016842b0d1938760968127062d386e014802b069534ae2628d2a8d77061c16f82aa837f064435d861e831f063c0df4e1984b6385e1ae83949c2b099432e81d89c2712fc4ea8bb90a6d38465a482a88fbb13b402e87dc9c1f12cc4bd4a3f805a28bc51f4e0d83da1a4a452c8a50e5d2bfe2538afe9c171b643be4e098e420a9a703c1870cae1832702c1830555380e2f886369c0317c432b863298d3030c6344dff8ff6003a6fec12b04f60c5c243821303f537ee48d8649133937e64a58df78d2e25326fac23b057537ce1e885f50c1537c634b89aa9bdf006c0e84ded86e237ae1b9803c9bd3067c15c4de789da029427349dd8cc60fa44ee4de585b2378e1b98de181220ae26efc697130d273e2f889ce9bbb0d541884ddb9ae634c26ecc5bf0eb51a262fe81a904e618dc2408689167204bc01e8181188d1a2624081310d11375e13081fc9bab0d7c1ae803c9ba7200c3e64dcf8d2e247a6e5c6cf0f1e1dea6e4c43303f1371e13982cd1795371619f814e9b87192448e445b87fe116c2014dbf805a0f642734db58c6606ac4114da3842a099a6cacd27130d34ee23883ee9a4f20ec4c04cbb83560dc41594cab8dc61b9401e4c858312184a626c59b1b452ffe12e870e969309e413b800e95db08d413346bd8d7e1af2554c2d5153128fe03e82a48a37151c28d47078e0e086a513c4b30a7a1ee24a2c9450a6527d625f8b1b128b14c406a89f491cb131c007483d86722ffa37fc7510e9e251237cccf50336003a2a5c1a306c232ec58780910e4227745138abe8a1f0dc46ce4133828a0dcc048813289bf1adc5a48b3089bb1e5c54544db8c66321431a42af8302184a0ddcaed131206ec4a187270986130400787230e3e1be40ae82af0336245c046892f05960a8c627833d158d0abe26184c1001e12fc4bd81bb128613744c38aed13120abc4638a5b0df205742a589830ea61c8c53e876f0dfe25f42c3892f0f4a0b2c15182a7077e136c26f850e8df30abc4638a5b0a96260c576898909ba261c25f897b0376)) (q (ReplayFast.packedGroup 6 0x3bcc33c8d6705a612fc1ec8ec30f4e326c1c7825b04c200b43eb814113aa00f2761c6791dd23b0c6f7800f04fa13640f9816c9de73bb4778c6030482307460b8e811c963b54349827d16723ad4777c12f0a6931962188c649a9b09cc6a64eed83fa19bc1ea86091dd738ec7414ec9842e0d2a74dc2f70ab9359e74083db1c961a343498ec70052002476480390ddd113630182411ace19547758a2f04e60b2c22682b30c5a1a326b3c1fd0c06090474d8d670cf23bb4775ce1b183a0f6a6b3c319077618e41eb866f07aa28bc74b81b91cf624ec488894712520b046b34e9b83fa182430182411dd619e47768e1b07b612fc7748ec31bde228474d4def85a600f40cf8a6b04b6023c6f74ec39dd2166c76185329ddb28bc19e8273089a1a4c0fc8165161d3bae0fe866f07aa28bc7414ee98862165c2984e9b9d3607cc0074e9b8d1e345474d4c518e463aac6288876892b166c24a4ee39a2a0ae276ec5330a6e16845dc4ecb85fa21ee17c8117019507f674981fc90ef00f476e800e878b1df475d85348413082437d41fd848207f42d18ee310ee0f1439184bf0ef21e4443d41e585fa0bec11481e490f718241dd86391d9619bc1ea8e3b178a3ba443d89bc9dd338ec4c387291192236c773cee5125d3b2e30182411d023b2c3494eb98e8e3ae2772c94300422d9243bc5a3006e00e43048603177214c439184bf098e1df400786eb0caa18b41ed816d005621da771c5a304823152770c03d01a607a40164edf8dc200f274ec6e114251f5e07d87d69ca31dc41c941fd9d3a09041e281fd18be00f43708eb713f507f60fe8e511b293b7639181a5057539462d0803d0dae1e3c3bb41fd898e1c8c30486030c721df462a86a91d760a4429a872901be233c014802711560f6c32a8ed90dd607f4728816d031a349c4d58e3513653b6e4cd81c313313b663918c4713f5337e0828cde9daf034c0074021804225f276ace811da73b1c01e4ed197723aec2d0877a96072c0c3944ecf807a31140074ecd809a003a765ceb50a693b2606f81f3090214d2763c68d047e1a4a62cc6e118b13b1675b800e9d8700dc3778eb09d8300dc3774ebf929a2d9449b41e98dc207a4347418383060a8a75ec2771c513aee23d8bb89d730c7c17e4eb78c0207cc3474e0d8c023832758c0cf01b23ac40164eb5824e036415d8165001d3ace2988ea50a6d3ac666a800e90f7267c4ba855110f53abe39182bb05660b3c67c4eab8566003c0d2803c9d4b04ac61f4b978ed60acc47682bd172d3a8648e8949011a24ca747cd831a413a3612f87109d173a2c35786ad13493a2e4d386b7135d3a1e2cb84829cf30eb45ce4e7783de1a4a682c3ad116933ce13d8c418c061c9260ac5a10dbe3052558c2751cf109061aa824094bb35ec0f7868f0d2610c4377437b9a0a280a120c2410c060dec6bd8a5d1561307625f8d0c94bb310452e4ab186c20dec30186090482115455884bf0a462c2c349866f13f607b401685651d452ac61208c1d0abe2ac260ec24106c2180c585866f0cce2dd47414bbb89c233ca558c36106f6180c1208ab109ca36dc6bd8e8f183a39da558c60908aa2c2c3378ea2950f2a1c3944a5d898a002c2198e8686f7180c1208e8d0a3a3a2c1bd86650cda29742e185630b7e2ac44a74a5d96ea39121bdce8b1d560f441e5800d1d1a04c4120860908aa3abc52e8a030ac616ac01d8201160e29c41bd821a94bb390c005853b069a18e452e8ea11d492976721800b02620d3431c86691d4229742cb85c30b822eec01e4ea18a7609cc74f8ea09d5f3a2c1208e8d0ca2195c757894f0ac638f2757c51d11953ab62b2802c9d173a2c7464eab84823a34754c51d07893a9e08c8df89d4738ec71e4e998522250c39488c911b609cc7514e8d84823a6400584c51d193a964c28b8312863a8e4c3811996ca04624a7ce75147921ee4a78939063e25d44a78923121624e403482bf04d621ea750c9851d42021c16782a317062d044c34ea195e20aa415e872b1192231c46d8a5b168226cc4d58c9513813a7e0838109055137de4a58df712a12cfe1668af094bb137c0dc894b1292253c4888953125224fc35b82c10eda297459f4e999d323a7625f83c48d7728bc35d4e998c06090458584050812195433383611d3138ee1398e3a9d3705b40074e998b060d741af8d0d0a463a5274bc94112f20e644964e95890600f2749c785160d3a461678af0983b07b401e860118393a3e2a1812d0252003c13f805a977709145dd4e8d87523a1a745c5a11bd93a1e29c80fd0252037a73cc333055139c64758c24848309043018d7b1d0e31060988c410079399e098803c9c973a041ed802b03f109061aa82409b2f1dcc73285309a3300f423c8374916b09ec6994375898e3462120c8b50c120d841ba83d904820efc4108e4484830dd412083611b2e0f6426f8e4b0c120d3431c83bf1cce39e44c28e71131139e61ae834d0c72195c01e85971cf1399e25f86031ccd39e673d8a3d09be06e4394894b12a225343568e789ce728bc5a9c27916a5365e1b0866906ea0f6426f8e4b0c120d3431c835d1b2e161c1df8e730ede3a264768aa51d0b1ca44c24e7392a600f42cb81b8877f09cc16583bf0545365e1ba84bf1d09363626f89850e52231c5528a5b13121db46cb8981192a26ac64a894904d6) (ReplayFast.packedGroup 6 0x102c25f8e211d02140c6d887230e3e02c42e383c58f4a2902058c4bf1d0202241f882410cf214ac2cb80b11c590696263800f034a0f1425f86551d0219440448bb31b2907f60fe897282db05b4391871f0a6a120c1838e2482db1c8c38f862d090205b41838534834b182426381a50d12003c04484bf1d0236c41ed84510e461c7c57587a51482165c6234aeb897e3a040448db107b611441f886790a56165c2eb87911c591a2625f83c509620eec31c898512d229d4575452b8e461c7c70143c59a8a02220d2c08907aa36f430486030112090431c840508120f5433384c7001e1c8c1e289890a562ecc3a18291034a1ca42c38688834b14d471680db034914ae391852f06220c5c109832f00590f163918e590a5214ac5d98311078a0c5a72cc723142e396429a80d51b7700b41968dba9cc307ac0164e598e463aec2978e3983ee0c5a70fc275065625622e3c5970b8e311a701c03d0332380a70dc55112e1311e01e8e03188e08d43884e118a560c5a6d8c0db0b3614d21e2c30703e20f1471c8db09acf18243018e631acd380e72c803c9acf3b3c76c803c834b00f40f881a502d930c65d9800e93d71a3476386ee83e707cc04a48c3807630c2399c1ab056505067668c2a81130224301814113d612fc2b48b2b0e4a1ccc2748051118527ae0a080890cd62c2c4f54c1d897e3acc7098bb917e300e461f41418c063074044866b0ca6199430181411616359c5ddc6651b292e7e27f8a628283022432981408e770b5c39d414181122e7c25f82410c061c943c58a490f162eec39a8bf102821f5c29b4bf18e661de43bb8e9d1da12e7e04482410c061824332866b036e2c2c740802902821c943c587790eee168c2d08ed91daa1baa53ac021130d07f64dc855113390506391853700922e7a05ac78914e902263048089016a15a4585866f0282158c71e84551c75050674980b5816a050404486551616157c272865708aa182471e8a2f1c2102d60a086510112180c1208e03052209040448bbb0282180c32a8b0b1c0618e432884bf0abe139432b84550a7618240fe87291192233c46888db10ba226c753801d077624944dc89a112ca2d2c2488587198616f43be8d9d121a04d43718ebb007a2fc405a4e039c161b6445141fd897e39cc75e800e8283050404484550c1207f433386691616157c7514c3d985e1d5a0fec9850282022429d82410c7207f458586791b6e157c61e4d8d985e2a1a61ec7a70e52232413088db130e30f435dc2d3071d07f622a86090cde3baa0a0c985048202240a081fd1b6e15ac29d86390d761ca446488db1b1a375e61e89869b1b098c3c78393071e0b546248b008d7702240a081fd07ae139422a86390cf214ec35d87291192236c4c3894316ca24ba61ec31917371d5c3a3894283fb115430486390b0a261429d89430e52261c46488db16ca24bc5a48e9e828309042cc80b18f221de2044c1fd01121d84058865717360d0471e40b1930a07f40a080890ec2090456b80b11d020f6c0148c291c86262474586790c721ca44638a5b0ed6161c29885350e463a3a5cdc0890f3a1d6a0a0c14101121d840588ef0828307f404487610162180c0a086691ace2b5e1ec8a7082831d840588c290cf102c61ea8a70811307f405886690282182404483d91d46261431c86510cd2143430483d91c7626242d784df0e52233c46388ab14b626046c68a099d420efe35b8b3316621dac1168467023e008a044c1fd0162194433380890282137c12086391d020f6c01489891276161c4c2897f0a6a1ca46c18b9f119e22ac1df898092773a14344c8c714b61dac5cd8980877f1adc2f28a08839339b449d40b183fa02240a086090c06090431c8eed0162195c4c481c9097e0f6416983bf187a398427486890f4e142c054808f015638646eb800e8d1314344508b0f031a0a4439488cf1156261c4978689063e2b5c351869f135d30f612081fd028202c432b89890c7232d40c682910e52233c455897f1662260256bc4cb0b5e13cc26f87291192233c46d8aaf1156261c497875708921a2474d82c318791a264a58b31129107264c48e8b07e2160c26f86391d020f6c01481c91b0614d42c38ad70ed5072616984511d0229ac65a8e1f039200f44fd8e871d661e9c59f8e1b071d02c677681fd011205043048603048202c41ec83bf129d12564a68399126d0e2e4a58399126905ae029800e816319e4058894f04e60b2c53d8e7f15e216ac23e86891d9902c61ed845100523a0433c8495005605ac0588a7b007a099c70d88a10b2e2d0c15a85090716176224acd830a6a165c731803d0356380c76c8536816305ac01e85971142175c2ee82b5016214220b5cb390356003c13f82ba811305040fe82410112199c334816b00722ee424a416b80722ee41ed845103e605ac53d8e3c9c9725444a38551128105ae3d2816a8113050401c8bb903fa09040448495897e01220f9c12f024e14d20b5c59b1d8614d2044c039177200dc3048603011219bc70f800f098e0122044c8a1006e1824301816b07b6387c014800f178a131c06c809300b629ec044416b8c12102c20483d5092a38ec73741418c0630740a086670c0609047408e4b0d1a1a4c0b286cb03e605ac75a8eef05753b0e09085dc98db10c4636444d84ae086a0a0c44d03fa182430182411dda))) (q (q (ReplayFast.packedGroup 6 0xf44044851d04260f4404484bf01ee14e406e816d1881084e09086510cae195430180b108aa0f6c26288b511963a0a090c1211b4a084a115c5c503590486058845501ee12ac1df8089098a0ea41e582130cca002c120853901fa037c0168585007204843d185df0e6a0e4410b83948427084c74983bf0112002c05882130ade0ea426280f70a72037c01b803914060f2c00686090c0611546148a710cf227ac1308ce884270efc04483a9098a002c25580f701621154120853901fa037c0168585007200dc0908405045616fc4f48213041e1e441c945bf8dd61df2202c3bf01120ea426280f70a72002c05880fd01be00dc01c8455005a0f2c00686090c0614ec31c822b0cf227ac1008291130e098410d83191b1908ae1df80890752131407b8539001602c407e80df024212ac22a802d001a18241208639080a08ac4e989e90e02084c1c944058a7203f406f8121006e11542c2802d0a7608043d28263072a086c15e89850e5e232446d8dd6877f101474983be8ac71c8c2928814881325b42488954877f10141df8603095603dc0588455048210241e58d950ac6161406a810919e20c443be87230d15158e2b285bf005911363c88b0088130efc30184ab01ee02c422a8e8107b6131429c80fd005a39dc6ca44058c12180c25580b108aa101445a81b6880b0efc3048603095603dc058845504821704501856f0ac61134344840508120f2c2df85830dfa0f2c5b885ce8d133a041ed84af1cee13141d385830a72120c06d803c8b8303dc05884550482170401680d502120c4439182810506399429c45c1877e180c07b80b1048217042028409079616fc2c186890dfb120c291851d8a4e1472344c2410162180c2e083cb0b7e009c30480f708aa2dc422685cf807a036c0e5800e8b8312ac0588455004e16141df860301ee090474083db0cf239dc26285830a3a036c1d3802708aa32b46758261007a120c2e785d107250efe07b82410cca315430484ab01ee02c422a86671d020f6c26283a70a7203f406d802d077e0ce43ae87050dfa170438343bf8956180c3338e810162115407b83db098a14e407e802d1cee036c120850d08aa16142d78743005a199c1ed83a71d0218e43d28263195a33ac1c9838f007a174415e848313121aa44c28731119e231c4558a5b13021db41df897e8b871b244e945bf9cee149c2df45c183ce3a5228ec539039620541418e64895712fc28e43ad84261a4a0ffccad062503de07b8da50162115412080f7075a02d425585850212040c01381ff0cda201a28ec3d119e602221d6c0f70162147422a82410cd60eb446184ab07b639e471c45bf839627dc40a43ad81ee02c42df85c3149107fe33280f7875a02c40ff856301ee161c29d83cb0b81171611d8e208b8326144c1897d169e255a1d6cc2903ff0eb40ff8d9484ab18e424a41ff83fe0eb42c382550b42168c72d8e2484ab1d0c31c86510d1107fe058859903fe11542b2802d0b8a170c07b8709075a161c12083cb0522282412a8657129e095c517839284ab18e44c486791d1630d412a82bd072907fe38480b10b86170422a8565005a096438886d3075a16643a185c5048218e433481ff141302c422a8565005a14841208a08975b14846db8a0984f620521d6c0f7075a0034058851f08aa18e44e989e918ca3b1c3548709007a168c2558a0903f2338401382130b0a2eb44f586571d4530d64a1874d17312eb65d6875c9413168c2c381ef140626244c387411d121daa255c3d101ed072e14081eb062d03de75480b1816213141d4853101620ea41d68c6d0396090468284ab01ed201e3c5839315761dda255c4c51dba002c3c582d7141103de68288070162072c1208e49007600dc2d58e490752131400583cb079e00ec25585370f4630d450480f70e6a1782724c7091c7300343368653035a350472247098b2e1c2270dce1b133533ae30483cf089b32b4226802c981f097c1c94a098fae30d2403c665039702c41d484c50a6202c41d484c5001634140e585370092392224ac29115e6311a0ffc59b0b5e161c2868c0f145e26144c48729119e231c4558a5b0ede28244c041cb9a0a02c41d683a9048231b424a8e39098a0ea402485a1007a00340058537186a009c0ff80f719d6072c1d683a70796201c33c41cb8396096c7284e39892a16642d08e5b016213141d480491c4b2eec01e449581620ea468283ad18da1252607c7a50b2e14541c94aeb84ca0b4c1c64495898a161c31c8e2515d6195c51e88cb1cfa1254607838a95d718e457541cb84b60e340e582469c4b18e43288aea900f1b941124195900e0652182c3050e49388611a821a889b079c2264d059a0a02c26dec47309021c42636c4c5009231b47694d678f0e2f025f1c28117c534666de852d1b6227dc18b81ef03ea00b4082800f1ace3462701c9eb0a5a27dc1884dbd8a6e0c1c3494db1850238e26b3c12f00b506660cc8246988f3a2c3b54bbb8dae1e3c7464aeb8b0e1d0c344c93b1311171e06d83168a570a0c392440b88fa120431b41a58bfa3572058c089016233ca0b6c281001d02c625f80b1098e02243358e81186202c40448c23177602c6263800f0162195c3288089097e06942058e810a0636c41ed802b0a12388430484c70482359c01d859704ce05b45a140b1898e003c0448609034a) (ReplayFast.packedGroup 6 0x84e2ad85590f9107264c281c905e6084a12ac08f001d05061398613054e17d42fb8140842736542f981210426184c0c08838839303dc17981c90cde39d20e4c6390e5203dc17981c90cf2250c2f98e55024212ac4c3889304a912ae4638a5b0eda12ac1358ce684ab048407b82f3039219e44a188c714b623242f98e55069a09543b58ce705a61b9c16182130c2605ec0e3800f0572023c47f42559192236c2f9858704aa24bc5b2853b0c2614c4299817b030a10ac269800e8dcf2abc39a44d381a600b2255c8c714b61db46738cbd154a0c7c26941c981ee0bcc72a8583039218e46fb87291d16048446488c70dce236c41b8a5b069a24bc4c38c4704d60c7c5b285870a7612ac38f8893898a184c0bd88e4895704842988533017e0bf40ee84ab0c2636cc0298d1c895705ec0e381cd196a091c0938053095600f220ecd231a390bce4c48121083a0bcc2f98613031203dc0c08892916b17cc5ba489383f210cc41cc9fb1712003a20ec41d13091cd64e68a3689a720e447682f909a61db220ec0f705e619a409086391286245c39485f3083a1cd2403c31f04d60be239ac6e7011a24ba383c2c1058a23da20ec6a9117d0bce4c4898701ee261431c87290cd2245c31c897f09be250c4638a5b119e22ac464898111b6143435b85e5166632540df876b08ce0bcc61e84490d3e0d443db8c731126155c2ca42f388ce179435b88af05e60bd45fc868719960e8c20e886311e51bbe65684048a3b3a2c3b641f385760acc16a81f2880b09ec6ee43df9b6e2c6a1bdc9550aa2256a1b4c5a11b250ce61bd875a81ef0da407b8d4514060ce41aa8721080a36ca1b4c0f70112184c1b4818507bd0da607b80890c26147433c836902fe0f7e5018d4486d3184c1ef88810316086424a800f1102062c10c8495098a1c1c1b4852986b2366a28ecc2901ed12561418d1e87bf0cdc0c48a0286d3062c10c888113f9084e262825481ef03dc2f9821306d231941ef8d7b1ccd0f7e63289eb086614b4294851f085636c468c8e0286d303dc2f9821306d213142638c31086214bc4fd81f71b621a3c6bd86ee86d3022410980f7198a17cc12a836918620f7c215843103ee05fc3478945005a1bbc6bd8cf086d30a0c06e87010ee614e452e8d7b085610c4016836900790f7e044800f04ab10cc1dc868d08fe27aa07bc0f7042628f207bc743042603dc12a83df05221d0c2c38c8d188d0f7e148860504ea0f7c15e87de87bf3a2c31c871f0e56231c52d876d069a1c046d9425584261d0c1ef858704a90f7e07b80890c26084c1488e8b0e8618e439a818113f6060413a870103121254299853101aa0f7c01644959b6e1a2428e40f7842618e407b849505221c8438f8e8b0e8636cc3808735869a297a24ac7430b0e125207bc27b01ed1c1626285330a620354213802c81ef03dc382817b13f61c92398c9b316aa26e207bc2131d161d0c31c835501ee1c7c39085f71b6603743808317102a161c0fd823b172e0a42380c0dd0ee6205418885391b6e1a24084844f0b091bf62fa800e81ef084c1aa867901121bf430988810e02036c07b47018c2622041aa873103160a0418b830f0a4214b4656845708e61284461803c8dfb0d5404486fd01b6184c44080f781ee0a0418b46fd8e0a022410986790e62062c140800911020c3c18b80fb005a201c14883190316057444086790b061c0401e824707060e0437e8734900f12fc6db84ed19de139a39ac743130e18e439488c911b61d5c5ec8e2f03f91bf634486fc8e0318e4380473191020864384c35513f91c1e4ed800e8e0b022430945d78bae0e142ec47018932108c71683dd12fe1ca446788ab1666260237ec5dd081a176a345c61301ef220407b818a862b0b8451f4213842617cc33480890e020c521b4c12d0df90c562f985c50d1600f430980db110227a418a818b06d236c218ac21902fe27dc18a47018c26060413a89fb15c11bf6083805a8dcf231c52d8c25130d1b2e67885848d171b3453446898ac23ab22e7cd8f0315171621886cb0d19084e10989888b7f0d5c6074213842618e43a1858712750c9635b898084570c943ab4213931216fc10984bf0cce02242e2822b0b9e177e27384ed0102142a2e7cdb7031236cc30945c5930a18e44c3874312fe260434f8729118e296c46788ab1192236c35b8b331662325434e897d0ed608b44978bfd0f8108ae13a84bf001203743b9807b0456159c0c48ab08b8320546db45bf842612fc044855f10561dcc29884e709da13cc1cf8db30c2606240c086e707bf109c00742138cce19a431c821307be1476195827506aa0b2c68989df061e1f7c1528c9b01ba06240c08087014607ec11d82b887bf26243a1897f130a260439488c714b6233c45588c914ca1adc5998b3112fa1dac2338a75122e25a44ab892f0b1e23841ef8c9c895710b40074493885a00f2202c0dd062108f60158d84845714e4227833315460c5411e81fa842708ac3338669078a129424f83b501aa084c01643bf892600b2120c613098a0604007422b8ac21594016866904270d5413187a5195a0e4c13d8b43028e20541878e5d03d6084411582ba81ef08641894089811203dc12087790f0a090409080f70112382c62a8d9482db131401e80db0a7102c64b389a3175226ea044c0f70162090410984bf1b6e)) (q (ReplayFast.packedGroup 6 0x17a40c94c1d8be630a253ec4e5183906fe2f281be94931d2c53e451b8e8a146a2cfc6e1149107f62cf81fc9a2709ac75c4d0b8e8e38fa099c59f026534161698e189a0717dc6d04cf7858233da67ac2731a252e263c78b88967f17dc59f4cf18e3e3b6257ec2cb15f92c1613b8b04885f00ec2174ced89ca342a3f4c5f10fd133ae3b28e5499a70ea46764a0f84d615443a38a0f16c91ac61758d7083271ac40c9861e9643010c0f2415196421e5c0a84b21839a293246cc715183212a2416c82d0c8a18f4490482d92c218fc48945bd8f462a020a8c987039a05442de86271a4e17cc45a87fb13e120960c38d4c8c4f060457c45bd839a29140a842ff88aa182a0a8c987039a29343c582d70e7a1e8c2d98727185e25fc4b48a751286260c4be892f1dca2624135831f0d5e237c46c88e3003e21e441288a914b6226c7298ab50ed6212c66c88f30faa1f64416885502a2025c3d982c912ae334c2488b770b7905464b4850511fe0fdc0348b21052e1c640e482ff02a2189a674cbb90c1532f62f9860d0c163a04644cec7178f338434949e78e4a0584306471b8f46293207cc7a309fe3222043c273098e131467a8c0f178d013e02780f9010d09a6134871b13ce0a9264dc4530e29090600584c7166e14e20e6c2411b4a0732646c1b9129131063368398848307346218c4104820734636c66d1d0531964dc86af1381181601c8ec0828318140a047db84e600dc1af81ad0fb512ee0c084ba95472a8c6424241930e09046208d2698a309dc6b042418be604845ba84c70481310e3c58b00988319940e64ae789fe2b9a607c15d001d2e6e25f855f09e202242734325864a262235bc9710d6e25e25c1c21504320e4a5acc5311b5614e20e6c1cd1309148e50185231c192cfe0bf8612966f11ec21b47f5805210da26fc187167d10461b8877c81bf00e4005842d01be14e20e6c1cd1d2602c21b9c039006e1baa0fec79117790736058844d039907ce3448c4d0a6107360e68b59160e18e41b98d750dd6090c0f98987006e10440fe84c5098e31420fec7291192236c0fe8b751d4d104638f87211b660aec0298b370a72113c29941f396b22c1c0e683730dd600dc09086391412159c0f984370bea261c5c18c0e86e72c1c0e68b590c7200e423d81f30e5223244c388db08f600e426f812106e610444fd81fd0c26060475344118a7214c407e87f486e71c7c39086050a7214c461f853b0eae0c641548ea683e7048431c84bf141214e42b580df0e52232446d89870ace14ec60786051ce63a9a0e6cb9b039a19bc5ac80b10dc21b7c0908b07007a17cc1b98c410e4613142638bc507ea003c28380190822360425684530c2605740f94c418be61c944508d2b047a1cd25cdc121173612fc2f98d0c97371cd466281cf842227a20e6cb59130e048405886df0dc22c1c33c83f305e618e439488c911b617cc01e861302f6003c26380d90a6614ec058836502422c1c33c8c350be62e6c18c81cf0c2605ec0e681f9071a10ac6814c35830a33125accba301612a8e3908b5883fb07f434b8aa298633adc770800e981f14ec6078db6985336dc66282110d1d303e30981891d4d2f9636f8c1a979309841c64b9788563ac25c4c6d706c61dea5aac8d5161a01fc2854b4386de003c34cc4c70d3117162f985c4960f02c458385a30b42125c36b803c960f02c45838c54966b06246db85de960f02c458388e49637113c29c4b078f1e02c2403c747100d2bfe58d8b0d025230fa2e0c2830b8123961b9837106d200f23a8c75111c92ac63c78b008b8314842e04aa39c3626ca534c26b0fb9297e0a585dc94bb0bac1ca4a498c02003a504c4bf0a6630fc27649fd86d62dba4fbc5ff086631b24fac6c9092d0bce26282f293b73acc58649cd81ba003a4a7c4f709cd1be626284c70df124ee07f8101054923de023806e91cb09ac43348bf8b92053459a4299853223221abccad06ae0e4a449c74917c922464a1826b125d20e64a3826b1261206e13e8d488e6b00342ff8dc882ef05dc0f6821a8e030bac0a683968c03180462146e797662f8c2158cac8d330a0c38045599b6e27d20bec1ed02f913660d682b88443088441e8e2289a7234c3b043a3995a07d4569422186220c3c06a822086171d3418542f38bfe2242110c1ef005908061938d368393119c1d183e2838f1e940a68afe826f375415a40f7858a241a060c9490d6e252a058c1c703920484583879d016217cc07b86130402136473540b183920bcc0e381c9185226ec4d689b50d562c1c3ce89a3137e18e449e80f712a6390c735826b035e19bc4b384910e52232446788d1106e22ec455889b0d3202c41048b5503860f84110824f103620743ea87af063a030409b82fb023e16ea255c07b161908062558200838f04840e481c70be6184c07b84d309b305ec0c281f9140610ac0de44d3824207240e385f30c2603dc43f8e3d06820802255c2190be60604469841d885607e20e3c9850392071c179c27305960d0415182018312280c3b041c789560bcc0e480f71c86323428e8c47069a161c583866f024208043b08345068636b426981c709b2184c007871f0839134e65a8d830a661c8c5e44201960e15b45018759030a0984309821b0bee34746d9820100762cda255c0f703922c1c3ce8e3c85e730a40e4c1c91311) (ReplayFast.packedGroup 6 0x131c06e8773007a14e4371843108462ed41da430986da3672177c0a705de17f4098803d0dc61b9c443877d02ba2bd418442ef8262029c2f8800f034a25146ce803c834b1b8c1f6863082a304c405387890b3202d455e836d007904c605385f102a2029c09886590f4206942cd8b9d0e462adc39c848705de0df46568be70a090c16588803c826305440d280db02620c146d88d508afb1d045b0876a860b05440d2813101b600dc053857d0dba1c8c182457d806e00e4376800d050218dc52381a6860b029c3298151034a029c01b813101b61b744fc82830072292c1d789f100910696053865302a2029c3e2803d128a12540d287231c21069605381a5014e05443e28945007a1254297857d116e003c2d583af0f460c141c985c90e6d0c166568561060a14da3e2c47d090218c236ecd37062d15f611c82350c65125611d823f0c65054605385f1014e194c6a880a7092a05420b6c7c512e505460a880a702da19643cf8d51001a1cdc27d83ef0af905b60a880a702da1b7400687a30ca62a3a31bc281001a002401b83590dda18da547ca4b0e6e13ec1f746dd814e194c0b680a713f6292c2c28d7c86732584356895e82db029c0a8816d067214a46c786dc82db029c32981510672029c54789fb02da14ae295800e951f2514564458581ba2a3c3b9449583521b9a1dac23d0b0a07ec084849482a30ed40a880a71aa22ae432980a70dce057457a4ab99aa20a0471480a682a30ed40a84a8f96362dc20a8c151014e0d644a28653014d251645b8ab9145218ca0a8c151014e1b2e32c8d1e82a3029c6118699076a05444a2803b047a194c3738a8f0c1a182c0ae845503f61b2a547c6db0c0232041f6800e928b25140538c230d3205444f8c6530c1a182c52583a708aa27e40078cad17e925160538c23159121de3cb8a8e82a30ed40a880a70ca61b9c4438876876b17c40534151814e2514262877313e2003c3918653076a05440d380d50dda33c40bf8bce93e325143af8773014e363c36e89f0928b1dcc0538531128a2e2c4fc8e29001d2e2e1d78653149525163b98d2b128a0cb45f1800e8ebf1e5c3af4ac99b1e32cc01e4a4b8c6a18c412186ec8dbb180436e803c8f8b1ab44b845c78f8a268a0d3c633034e05942e3803c8c6f18dc76781650b8d288616d8c20916f18d468a8630876b17c41f783b50c19221e23d84770c6121de3b98531098a303c57a46e78c6611fc31a43b5981e18d20a8c535180a0ed2053cd71014e16643738150861314e406e830914411b9e1b580b48b070b6c1b340a79ae2221c053452f85062b22053c5b3014d03e63b981f103ce1c1400740a79ae21c9c05380f902a2165c2cd8c9f125d10762f98a2f067a1072053cd71014e165c2cd852e8ac7095c1ab452f8f4622dc1aa82d70b920e545c58235007911be2f98e76814f0d546b8846f06aa1b9c2c1877304f60b5c37e80a717162a64262800f02ca3872237c68906721a642b186fc814f13141f887731ae2029c06a852f13e211bc743849b005a0f6c59f446f8e463aac43b82dd195d029e39187731ae214d418b89fb03e2057c0b2803d1a662bd45c5846f012a029c52546fd9aba1bf45ce4d8f82da036c34c8db1001d05b601b803902d91e560c482a886731e5419c4d8d86b61de26c4c25f0e192f760348296829f097c1ae814e8d6f1adc4b742ed85da1e845ee4d8584ba35fe0cf81d89abb17dc6ae4d7d9aea003a256c417082a11442564bd385b62f4a416c82d134e2474325895c9af714e46c4853286cf09ec1b38d7e9aeb0e9c305414f872a0e3c080814e9ae31c9c3e585b31b4a261c4c186e71ba1347e3d08a4c8dcf17cc1aa827b1a3e1fec373800e90530624306433384ea0ccc41482a5031201f40164ba98c260224306463d8c7a2ea26a8c9fb173934de40a81fa971709ec1594b438cca1e1c428469586de1a522cfc59f050603745c5469581b636c401b85a3168605b6219816c8b3f1b840fa859f0bfe10cc34a4d3384f60ad46be82ba9a471dac35486009a3f17fc6994c9f85c61e8c45b82731baa0acc2e48c9f007931b63cf86651501230e3a3874d13811f2e461898486d31e3c3e58369142637b468f47cb8f1e1f2a461cc6d11852d060c48314918725fc49789431b4a2d046a8898704e605446198da511860b8c2c387471312260c53a86af0ed623ac46d8c3d0d2e0c644c082a30be634da5a0c1510b42168c3c583611a82348c01e426994ca236c4398b4104d109fe13f80949ac3061c6924d2384861dda636c0f913091b363d2825f0d9a1c322a9c2d91bd103e64a185531a460a142cd85970b3216cc63687a301f23584176873f0b9213ec00d803d04b60e5455c81d89ac30e644c44d498f4616cc6138e969a6f33843474d2392fe154c2c382850b66348c4a1898913061d34357876b11d6236c7738da5130d348e2d985a10b461e2c01e83630eee1b846d28d949a331e8468c4d1f8dae1dda546cd77120d19de33b8a8c8ce71e1c3394d198ce606e2683c261030a1ac2472c2190c291f2e47287788aa705444c2406b80d6154c26846bf8d7e1f2a301c6a31a0d0506301814099eb16bc00a4c29826230a228dc4b30a350cd619a8cf488cb1d2c2324d078e8e341a59ac4bf166902363b2808c917f172c45f41418be20502614c0371bf9007e142801e8327))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c40d3856707e212bc60a41b3836600fc02b855905e60d6c1968d8f17c60edc01e436f8d2a00f2179c56913c50a063ea8684836700fc02b810f8dc21042069cb0701a500fe05a898500ae27d42d185a1007a00fc02b810f1b6e147c62c410f80ae167c37080b50b32168c2d084bf0bbe274c75b800f04f201ec274850b083a256201fc37101be168c2d0803d00ae1b842cc836f08d2168c2d0850d0e52232446d8837130e043c4b0895b125624fc342861b063e09ac5b287470fe614ec4fb8eb7001e17cc01f868f03ba3b2a087c5870b320dc402b836f08d20874370810f183a0a02087c729119e21744c3894311a2226c464883711b60eec4be8983125e06cc30d84910d4616ec1fd87af07c2275c088810f1a150a0602b80850b420fcc1798599016a1b842d18eb705010dc6042897e86df168c2d083698b3e00f2140c00f097e251458640ad859e0ad202bc057089a02b206fc63b0c822582057c1890c2902b605a80ad08d20da414840ad81be02b42b380af010a015c0e68db7031239cc6d9860c81f3121459440df815a02bc0428057039a159c6db80df0f1e098c46c40df815a15a40428057015e07346db856b0a7612fc4a189870232237c5528ba30e521cb41b9882d057a06141b0826103a6345406f88a108f62d6415a40af816a021402b80ad1b6e159c057856906b61a641968ba304f61fb43778c030dd607ac293847f18f2003a057c35b160e1e3c131877b0daa31da056c0ad00ae2ac2056c4bf00ae14c4057808500ae12fc2988533015a03e40ccca0906e618da07cc35b0ee6035406d8493001e0a0401e84231b7502be75d8ba2815b015c25f853100762ee401b8a09097e015c298803b177202d42ef8363171214cc042858501f236cc58684e70c160e7c33c80af015a096c4ea838d0e0a27cc0078d030331015e02b8085016a2c1c2d185a101a600f2090cdb30c15034e36b878f1b11015e05a8599010a16841f985a30b0e015c29d8db70ace15a428f8c790522034c090852a844b28bc3ca4121852212fc0908ad1145e062410dcb53001d048675388df154a1ca44168185143e04820e5ce73001d04866f7800e81a7015c2908db70b42034c72b81ca81a702142d083f300ae147c63c85a306de00f202bc0b50b3212fc112837114fa13a42858e1307b20f44042812107763a4c2d185a10aa6015c0698053007a1c9401685e30c0e0d8c12b8df5043636bc1b182910ee2091c1c2837f031a02cc00889830d1626944af899b18fe18ec4e38a5308051a2e6f8863b138e1aac54b4553801e17dc4f3452d87223b241ca4371897e2e4458680b50b3212fc273850b00ee379c042800f142617d4305867906e2154a112c085044a048465c83d107b2384c1ba80d5005a143e007817f82fe2be2112ca13097e357405a8599010a16841f9836d161a12fc273850b00ee003c6d9822488d31e145954225897e0ee4296842703fe079c5aa802c82c303646bd4085810a054404284bf14221b642fc85a10b46228c1128a0107de3b3c04480511619054636c8e0b0bf2306c2878dea810b17c425f8725010a11a430540cf8be2221c674408582a202d425f86390be2194439280850a7615a474c4085811212fc2f8872502c2054405a85310a66015c57f8a09161a139c3be80cf0c5a2e3c0078427005a1a2c2798c8501091a2e28580af1bc518de57f877c82c3058432882248b831e3c67e416182c208962f88aef07a218da0b0c5a10b4600f405a85870b3218e40b0853b0ad205442f885a10dca17041f782248b830f44148852b0e52232446d8ea7166a184a295c9b913422d3c4b241618b42168c01e85f10dca16842d18151097e1c9429583ef02c23b3a295c4bf07a22c3411283af1d650586028805702c10dbe1b685c1001d054629584bf02a20c242f88d5d0cae1c941418a170dc6003c25f872504ea35741e8803d06de036c34541518b42168c01e85f1097e1c9413a8283016a14ac32b85990b4616840a8836d001e22dc1e88b0d09ce142c05780ad1ad2275619682570719251668d84e6916f36dc2b3852103ce07fa295c4bf15de17c41e88d5d0a5506962fd81a48feb32b418746378b42168c1da44878be232da1dbc4bf0b421b7c2188c1b0a7217fc4e64241897e13b47598085076e1fd20b0c4bf1dba2c3205ac78b016a168458040b5816a1c84243878b007a0d8c3bb8d151b1502d6243878b097e1c941208009050202d401e85a10eea11ec6c340b58f16121c12084bf0e4a058413b800918ce0d8c05a8777047218dc4a2860c8c6f337c0424241897e1c94243878b0c6e015c45b89f10b4227543ba8567048127c625f878b090e18dc3928057116e01440058c67007a35ec1b185990eee08e44a287370c1613847094945897e022427684eb19b62df245bcd77007a16845494637890e12fc31b85a1001e10b451a8d868c6f319c243878b18860d8416b877717863b8a2e4c36105ae318a297c78b1499121e3c585a317790ed61f788b685df068c16d8dda834f14e429880fd01bd037609880dd0b4628d206ec0a70ca603720a8c00d007a0fbc3728c4481bb04c406e85a1014e069c0a8803d06da14bc2f88494834f17f4140803d1cae1b940d34151826203742d080a70be2003c6ba88b681bb054409880a70612037432982ee81bb029c09883090012) (ReplayFast.packedGroup 6 0x10460d484da881311e41c2419d8e3e1314263800f033a136a201c989007e0fee707896887e3196452243ef833e351a1f4c7490e96263a0c1c18300590f760c4802c878f2fcc4ca89a10a7a25da1d7c26d0d4a17b443942ef8bf219841774385825e0cda1bbc5f1157e273c1af8a2886df0f1c01e83e7070908861af83908147088405182eb17da29ec139837705490da61ea8418844301d43378220866f169c01f85aa82f3052460840a38cde028a058c03f01610296707836f09a1028e04880a505d6005c051833706d200f41f3808f02f10da6175801707b9028e05282eb002e01d403e80a3075e3b341b4841507ce00f41eec25b1afd0ebe006817886d33b341e38a2f005a09841b441a18342096c0ec43858932104a1bac6630a95029605284de86e3154461e436f97e614f44ca436983b20ac41c6433785d6005c6088417082a05242288a2f1c0a00b20bcc00f02f2066c0eb42e7868229da0e7c1cf0e6900fe01f8599089908f634e869f0f9908866d98a7881bf050c52e40d38cc20b9a056c3af07dd021e2f886510c6100fe01f83370442021c3e58c17066e088406f803f010e1f2c0698368810f088419b8e93010e317c056871f17c902b621886df007e278411e8da6810f00fc7498221066e034c06f836906c22dbc4c3803d12fe260c4e388c911b63b9c45a82cb015a021a1b6c0cb02a60bf2109c6a30426180a1b4cdeb1c15088619b80d301be08841b58c5f1b1e00f2110c33701a6037c1b5827b18be20f4110803d140610ac06d8534866f3a4c06f8b010f1e3652179c9b3137218ec71a42e581960bf2141c1870c29097610881fa84b3061c17282a2815b09cc056425783463802056c091015907a62f88e06839b191c324891283670f044f640d381be043c069419994f224820b0c9990c762672090c60d030a00b206fc5a30b4200f406985f301a6167c37085a30b423adc0f487351bfd034e01f80d3014e1e2c67e40d381be034c4c089831d26377a06fc5c11a023652067c9990c82256a05ac40912e502be72f860a810b037c4ae8647134d01462fc8822807f00fc4fa8050807f00fc1eb80cf1b6e021405a803f00a206cc05740cf807e0f5c042803f016a01440d984ab0241021601f83d70332021405a803f00a206cc25f80cf1b6e05fc30586150bea085400781610daa12720b0c1610079066602880851711033e0678085810a06620d9c65b160d06660cc8051007e199c0e681b30955073601f819900a2199c2d085a3007a1b5c0e68db704b21e3c38641cd80a200fc33386d70016002425f81cd161a3acc21b86150056128c5ff818a839b002c028803f06ea10dc2518bba8333014401f86671b6627220a8c2d9002e3612028c051010b0f5c01f4051810a01440a88199039a2eaa0ccc08500a2066412b8569070a0dba12bc10f010906660288085097e34ac0cc84ab0b52003a0ccc051019f07cc01f4051810a033c028851f0be6307466286e1178d01460288a1281b319bc3074051810a1b8406784bf161a3acc21985a30b4217cc39280511d89033e2d185a106d202160428619007d021601f83d704ae021406c803f097e033c0e68199036702bc6db40cf819e17c456881b3119a003a12bc03f07ae036401f81f30ace02143f581cd0c1617dc25f85f50e422e8c59b8b5906c20aec68e8c0082530dcc094424185d6307a0f9c4bf129e0dc2042c0d9010a07cc2b48336810b036401f83d7010a15a40f9c4bf04f60dac39286991b65021625f85330ee6035404240d981b202d4234829081b300fc1eb80d91b6e159c0f98189190a39cc6d941f381b236dc10185690a7600fc1eb85a30b42161c0f9824119b600f410e836304ae0974394872d0c720af4472838c84bb232446888db11363a9c4dc89a118a62432120c1f301b215a428f853b007e0f5c25f84f709aa13ac03b8db3139218e439488c9119e236c4558ea713561cc41ee8c79143e003a0f9c0d906d62eb206cc03f07ae12fc06c84ab1b662dd206cc03f07ae2c3425f8acb09ee16841cf85371b023a4c067825d14260a0c06c8051009a07cc49a89b31296241c135831f05861f720f9c36314d60aec0f98019031a1cb420988cf0c7222ac1798937129a090453442f3838637c2120c9b9126e0c7c4a640d9897e0f5c5868acb09ee0e7c29b808501b2090401384371392184c006866f03150a0e25f803f07ae2c3456584f7073e284c2d185a106da0bcc141804d153e36ba179c3d7161a12fc56584f7073e036437740cf8caa033a12ec3af1875086e22284410b6907ce15e8363056906ce1f483b8834f006420940d980520f4c042c4bf09ce33bc58640578466338201fc057007e069c2af8d2b1056021425f81b3039a086c0f980d90a1d086e02b84bf034e157c4f08edf034e12fc01f855f0a6220ac02b89e1085634ac2f98c30834f00fc02b8085016a069c3648b0704ba086c2f985c5175620a460385c318620f7a10dc4bf00720bcc6db856719aa12a4387820f042e08544f4821a84bb069c1f88085016a2c1c02b86c904b90bce69582f284bb17cc2e28c970c1a1a3c3878ce104ba2202094c1290ef90fc602b803f13f90ede0c48cc4870b1b7c2188a25076d0dc625f84f4834f021402b81b3034e0fcc25f85f3143e227c6ff42f38a622e5c29941a7807e015c04284bf13c2)) (q (ReplayFast.packedGroup 6 0x1e942be8c930afa362401e49e189fa33ea4eec7a118d504de139813693b71e945178391071e052c4eac2630059274e137877a8fbf1b3c24b4335865609d419a82cb06aa2a6415989d1062608ec0b2825d0fbd27464e88127001127460b58127001526563c88b1c8c3b2b34360861c827f044c09f498d8cae02c24b2c729150a08024a8c14d0f4a143a4a7c945039e18324a2c5f90a8524de2788a82825b04b404a48e58ca617c42d440498a8634ac21987c500920cda177c0e105dd23363d183f8918729e426f8627118317d400748b785b613d2459c6651485228e3358ca4913f053416a83949047199c385437d90460df2436cc5d19d615a425f87651c8621b45938eb30856223e2b481bc90db15a456b8760824709943c78361158a1aec56d81231b891aee1b086ba86030c040c0807a80cf019c3dc484f8b1e044c2db41398b1e04e2415c65706ee34c2001ca6500062ec2411c03f1c850d761ae835f183200f23fdc26f0ef11f762fd85fd1d991dfe3bf87768c5318a40d487cb80f61c9222fc74108bd0a063a08280814b132c05246198eca1862393c727011904a609581288bd71d342f540518db20142261c9fb1b2d07b626181ec8da709cc36947c796d627e23ddc6d91689148e2608cfe8987148c4fd40e193ba228203dc4c101c1003e03d800e81a3034400740d781ae003a039c073001d01de03b800e80eb01d4007405980b2003a070c4c3001d015602a800e8017002c07040098012038204ac00901291e7e47e890117ee2432247c48f0c862e1a3cac9d10e56190c490410f807600dc19b810e8f0f1e443afcd7709b51d3e02e8bb08e871e2c6bb87750ef21b7c6f543978f122fa211bc397046e0e4237ec3a91345150e3fd8543001d0a064e38b5d1192231c2c688db14b6212c140468b8f562412344c6890d151bae3138079054919fe4618c2f12a114ae25f843307a214aa2ecc14d09fa17622bdc03d0db6208a11ac2b3046a136a0b4c721056e05a46154237846e368a022ca39008907b6260857b0af238340f6867f086912ae0408e9087d303144f6433d86b60e4219dc2dd16f5022619f838c809b029c25f873d011213ac01f8b9b0676391425f8a99009a1bf219dc0a7097e1cf404484e71b6e0cf4551424b93321f1c4d1413185b62d7a029c053007e1d0c72181310ebd014e125833b00a61dfc32985f109550cee61c87871365014e125837d04321dfc13d836b1b1a1ddc24083730dd636bc11f87ed062e0cec02980e084970fa44da874f132d06ce12581b319851e4e5ab8bf68f0f1d3c4ca4773933625c4483898f106a24d239fc905131a266464889328e6b0ad41598bc3001206b237fc83511fd173601c80370de1016e02d800e8953254c135893c8127024c007437d8dfe252c3a9898e84331e4c33282190e720df43ae440789521d6a10cc6650f261c5439b875b0eba173464d810911b200b42038219177d1cc63c588e68e0b37ac3bc46ed829a1e941cb414f806e053a372c6671799172e13983610566172c137877b1b961b5468a81ad028e05741ca8e3b1aaa1c0c2b885dc8b972e242ce85cb17751b8638783830e151b5e01887bb15a9188e34a8776841f09ec1c68623041e0c3a311c27b15da0aca2cec25f1c2d136e1378b0084730d8444e81fd0eee167411c803c82b317a443981590c45127630686150bea2c2c3b0427984ee09e2022c4db0089023e0478db3093a003a369c07d059e0a92364c58b167901e603c800e84df167413746c3809e0a92352c7790eee1a661b9869589020cda348c797184d18d61ee82a284f309d413c8e6503f103fe07f81b787220e5c11b8266808b17cc3ae875b021200b410c8045036d136e3ad80a194561154234409f85b23782038c00d0bfa136a020c09f0142010403840578e161c3424f8cd300ae1a42057c6e7015e18d2345cc4d00911a163358a4c8cff1c7c31bc68f08f61a4a319c2d315310a062c782808c331d0c623460f90f225f405289688c0725e44b6896b016a356a030c4b31762133c69a806700c227922f5c6c3069e1db22edc7a514bd170e2f38ca08b83130c260800f0e3e03661eb80d88b5721346df45a98c1a182c0c48a948b4f243c35689068b4718cc37386ec8b431e5c540418385be313c51781828897112c346459f992600f22ccccad06b20e4a244c1a30cba12222c2c9750a8e264a2bec6d30da200f22b5c5dd0bb6129c28444898bf212222acc391072a1f5c7644553841e099a2a5c4ef159514ae6db89da8a3f1dac118876e8a37196433083988a1f0bac54d44f58cda322a263c66f1391131617187a30e7d12be2f984ab8eb6182c254c45510d91276694860a826315a4098449394b6211c58443b189b60ec431a421b8436133a247c74f118111a62f9888e88c73364247445184ca1e94556444586c20ae21e1c79f09e2321a1d7c78719ad0eb62508a14875325e42a889c0852b0c645fb406d80321062022c1090bfe184c22a83a9075a00b2001c8db14ca1d142598bf7099e083407984470f921ed401287e7109e22cc022800300da0a2c1d7829510e5000e00183c2808b299425984cf088e1d1443483bd0d4a0ebc0368045008621cc33f851a875f2994267844711c20ebc3d444418e8a000c021851b0bd6118c20f4437863215f220ecc4b1381105e4be8c13130d) (ReplayFast.packedGroup 6 0x1a5c41b826b0f6a1f4417787f9100a206443981750266012c12d42e58452236c3a3831f0eae11243518697106e2abc135820104261f443f98813100a04cc10e8293058205d4000825b82a621ea10ec8db0e8e080418f8757106e09ac266806310e6032c08b821c8453236c3a3831f02121d5437987570a7611243518697106e2abc1358bb7052e0af416082c301ea245c3da87d10f9a1fe43f38819118213340318873043a0d340738a3d132e27dc4508bcb18f626b2073c34f06a2039c172421d900e342c24380e682af236c3a3831f01ca0424379875708921a8c34b8837155e09ac2868bf70a9a16144bc87b50fa21f343f38819003e04545db82970586230208ac8db0e8e0c7c3ab854d089220dc13584b9022904ce3a3831f04d60bec689822902ad045617788728213039420e8109136e1a5c08484f50f2203943af89b0821313d43c884db155e0c7c135874711b613d420e810902660a4c02e8a3702de00fc41b821d04b626bc4c787570d462fdc22482f714861ed43e887cd022a1f9c40c84b912be055c460887305fa0554177872d18d2004c46783a50ee60ffa12dc4f50f2235da099c791057a0b041618917089a09bc1b1825b072a0534546410989ea1e4420e8755050a0bc434b85ed057a0b04161892112120d840a6889f0ab20e44682826102660d2c137803d13a6042423a85dc8bdb107434b803f13222abc51b83e991b61d1c18f87570a9a08f422488370e8e0c7c13583e9097221ca20ecae909e90fa63a385ed0d3e10720f0c66917b5030e41b88071a16078406183e88f832fe44d446df8cd2099416981da8c9f025c285441d906e328c340841c8973144425c81531a2513d618f88db0e8e1d5c01f88e8883b31a417e42ef8416374c06340e585de00fc072898885df0bbc07288db063e1d5427a8997083a2fdc278897889eb1d1c18f864f11b60b5c3c584f516f60d843c583970eae1a5c61b87431aee17263bb85c90dbe0e12327c39711b60c7c17885b3133a23144c843c383ba05945ca82f885df039439d898881cb0f0c07282ef09e22f5c1cc43c381ca0f0c177c5b305dd121e01780ca85df25f44c1831f05e2236c46287470eae14ec0728aaf0d2e0c7c13582f1002a19b44bd84bf0f3a13b41e889810be6150a072caaf11b60c7c135828505e20394053864f05de2e9c2d985f1133a1a5c4cd8487175205bc64482971d021ecc50d42ef8c9e03943b2896d11b61d1c18f80a7155e0a1417884870ca617c4306816f176e0af45bd87a117b2322474b82ef1d01193e3d180e5014e2abc5bd82bd0c9e28da072caaf11b60c7c13587c112d61f6c3d1883b12020394613891890771e8c57347db8eaa0f1c5b247c191b61d1c18f828505e21f042d987650eaa1d5c74b8a13078d1f0646d831f17ed1b1e2fc86c68f3b017414b816f175218542f98a7c86bb19a413287a506ba227a1ffc85d07fd04561eb84ef02290ffe32683fe8ee70e7467147178026330c221845a8d0b1e7454544c393f6130c65c85368cff194405845a1807e2622145c28b175d162632e80b08917122c2c485b4898b09cc718406b94ca236c100871700d50c062fa807485530c041548d4a83a7068c0e9441d9b5210743ab89c088db1ccc23682b487f301dc27543df8d3a1f0219ac5f31752073c686427982f606140168ed707bd04666d480dd0cfd014e4c4866b0b4209e402987b307f20b8c31386850ee613141e38c5b188e23ac46d82730fb60cd46158d9f1d9a04644c344c589f613123b9ca1d07f11a161fc8a1d014d0fe61fc85a104f21ecc4c48685130e2334501805318b61dcc3b546858b42261c34287a304f21ecc4c4805318b6311c3b9c8ed10f220ec3b9427984f2228c1fcc0a701ba0fe44a148a3914609e62f9866b0c4e1834305818907aa0f2c13c8a2f145200b250ec66b16ce06243f5866b0c4e0f541e58a2f147200b21fcc1b9143a0fe2451c66b0be61834451860a9487263c2a38970914722041ea83cb1429168661185a11286228c0dc45a18cd6168251cc07909a528d6040843c945301e46af4a25828e166250ec7a303712856347869308f610d2509c7a3184d0c2601d8037066e0c22501ca031305282654c8caf0809280e3568980940313c453146ab935626e435589b293fb31944d541199286014c3ab83191abe04624e5c05d0632134a363c6c70d1d085e1b082d5029a227c1c8821704ce2aec50e47998f22196221ec2a7031210f427582a507a22d22153c799054d23060378001164113963a586b30b222e62269c2731abd0d1e2fa89ca85370a6c154c579068e0aa214dc30109ca134c3fd829b0c251fee2fb88c089cb0c0427684d387b2134a154c5790312139415487998e42272c5a444e58af206242728613167e2302115c54104551e260158d688e7309bc4fe44ff8a9a1f321cbc73b06c20e5a030c54700c10e5e27884ff0f1200fc4bd896911fe1e641cb89830cca1ce415e87fb12861bd4540892e8ff71e246b387fa872f0e5c6e887998f12261c6ec87788cb31e643fd44978cb21e8416b814f0b92310c24b8481070927f671b8778817301d412a80b893e711fc37849f180ee02e23e0c69f112632543e08b3293d315345fd47758f1a2f0413787748e07051c3d28703094a16624f3c01b1c2927963868c190de1000e2a3800293c7))) (q (q (ReplayFast.packedGroup 6 0x1d1c18f826b008e26dc484801f0eae03d4161820500ca017c10584490f6a1f342ae87f910061eac0ba88c702a6296c17e8ab50195011e023806f002a06bc06180f511b61d1c18f8757002a06bc2248043041620dc557826b1202262c161806500be1eac3da81330f99030e02380e500de005446d8747063e1d5c021816f14ca14342c48615077604540618015035e236c3a3831f0eae1124021820b106e2abc135896d11fa03145fe82c300be1eac11e87b50267231c40187f914b605d455a836c822b15445678902818b23f446d8747063e1d5c22480430416012c557826b058601942f7406f91b603940238747063e1d5c021816f0212315c4cf867f174e25d403789230187099416981db14c2006a05fc2d303a501be14281af0371011e0728985018602fc2d78aaf11b61d1c18f875700ae011c17b806e808f1e9415e8047122d01be3a3826b0086236c18f875708920bbc439820b0b5e2abc14984cd01ea157202bc04311b6082c3a3831f0eae11240258837155e09ac39382c11a160a4c17b85ef00de133402b40c38b5e010c0258aaf11b61d1c18f826b0c72030c3ab84490416031439382c105ee1cac2f78aa5044d031607280c511ea03d42c4890081eb010c46d820b0e8e0c7c3ab8449022a13fa062c04311b6082c3a3831f0eae1124557826b05860814032855d022a1f32061c0e51216030c334892281870394021867f132618e45578747063e09ac15f806500be199c32880c312c626a42238013088610fc06283e10b221b043e9885907f9031607280430cfe2abc135831f0e8e264c15f806500be030c34e817302e219444d485c30f62205c41b81e5018a1ea443587ad0cce258c00984470c7216bc02588f3193a2764403821f0382204442f871681872dfc32885c3135102fe05f85af01ea039422c80430096236c3a3831f0eae1124105867f1326153463980c30bdd03d631c84590086012c07288db0e8e0c7c3ab8449041619fc09984cb01ea24041f4854d0bdd03d602188db04161d1c18f8757089218e4557826b0586019439580f50ab904ce02188db04161d1c18f875708922abc3aa826b0f3e0b0c10280650e5625ac07acc730d0502fe24f87a5008605bc07288db0e8e0c7c3ab853b18321c2c13184810bb602fc30a802d07aa290205fc49f0f4a306430a826307b221342ed802c816f02cc05b84fd0039015e288855c808f09946ea8395028e114401e801b1b09010e557826b063e0a5c5db804b106e236c3a38757089203d402380570f6a17bc3fc87e7017e0b0c439868105f20bf408b80430266032a05fc26b01ca011c02588db0e8e0c7c3ab8449155e0a5c07a80570bde1f0430b80c7176e0af405f890b00d20afc4ba89231ad613544f340bf812e042407289bf11b61d1c18f875708922abc135829701ea015c3d7882f009617bc0238bb7059201be07288370e8e09ac439808d0d02201a02bcaaf04d60c7c14b88db0e8e1d5c07a8bb70212039441b820718ea0bf408b804300ae151c5ee80cb0fee20c40378229137d01be557826b063e236c3a38757106e31d402b8bdd0aa2132c34f8203018e2edc15e87550582245c334806f1206241c3cf85c50df21b34344803c80df0d344a884cb0041015e557826b063e0a5c3a3883711b6081c17e8043017e31d408b834d0d3e011c3ab80f5018e01745db82bd0eaa0bc40ab82c1058621cc48b806f0bc61f843f980cb0a1a231402b88fd12a20f1a031c7a5113d015e33482f100c61834305817b07a2228402d82550126240c4838a570f4a015a0abcaaf04d60c7c14b8747106e236c10382fd008631d43ab80f5176e042407289bf12ea055c03787e3105e08a604682c882af031c072869f136217cc533826b106e31d408489bf069e2abc18f82970e8e081c17e8043017e045c023805d176e0af404b82bf0036248c36f86690912018c0bd860b1b0a26a41e888730bd2179c45089d900b61164049803c808f2abc135831f052e236c3a3875701ea031c5db804b0212039441b82f109621334023815704061a7c1038c7505fa045c28880cb0fee1f9403782c3136225d44c985f30a56150a0abc047099a12c407a853b0892017415e87b50bde1f9c33d806f012e0b0c15f89751246099433484ed09d20f441eb88a1003620ac6c289e50f4a142a099cbf700dd031e025898280c71c7c391807b02f60f0c713404b81ca20dc55788db0e8e0c7c13587570d2e1a8c224804b0996018c2a680c7176e0a5c3da87d10fce206446082c31309031e031883711b60c7c08486f30d2e1d1c3518757089215343e8881902661444402826b10e6031c00f898880c7012c26588db0e8e0c7c084875708921a8c557828500c6055c0d782c103720bdc10ec5af0ab9055e031822911b61d1c18f87570d461a5c41b825a81cf17cc5d4406385e20a143aa88db01ca04243798747063e1d5c29d804b099611243518697106e2abc1358993052239ec2f984c7131a18343ce816f1a1e0a5c07a87b50fa215743f388190b5e193c460404b91b6039417281090de625d410988130fe61d1c10089bf02ae0c7c3ab8837155e09ac00f804b052e1334031821d10e6039c17d42e582ae236c08486f30e8e1a8c18f86970eae20dc11482e512f2007c12dc04b01d6344c099815319a2205a025c8db0e8e0c7c3ab84490d46) (ReplayFast.packedGroup 6 0xac454c8e3c8153194c2f884cb0156014c265897d131202942a880e701560b5c06981a90e7a14140dc894304f62aa4236825501520fb410782df0c61034e159872100a602ba055c2db16be068c33080d3161e0ae439080e10dce04c404880ab034200f2069c66106ed029622e80a501a6371c330837903a5029622e897d0eaa132c08c8551044e23b4475887911b61d5c18c84d3165e017426880a50962349c06e81cf1289089e265875500a61174168827301ce262408c82270ede1dac1a686a9101e350423681a904aa0fb4640445d81ce26243aa84cb0232117426d898288bb132c053897d0eaa04642a888ed11d6183c46d845c89b7393c3b544cd80d2000a220c9df065609d40278d5e844f0b8c11343bd8e621e2c16b8d8d01962a642408d788263141409840f38966299446d88691a6a133c3ab8697077a03cc3e687c90f62218422044c3864631ca25cc8ed10f222a4030c5b90d46018207fcd09004e03fa24ccc411311123606b831089132e6c49b448789be30aa1f8c3f1082b10543a143f186c21e2c1cb86a486cb05740d6424984920e4213bc2771a5d09e661381b881cf16cc69385870e86316c1f884bf01ce17cc1b281cf19121c944a1842b169209e40dc43f18b0e1d0c62d8d7101ba250c24383f11a31121e2c3874318b603746b885f90ca618343058c891d02038c029447581f627421b2c0dd097e1f1c57040df86ca037a229c2090d4d02c646e8b19130626244bf80b109ba114c4c240b191ba1a1426e8c5b01620842229cb5d10da1d2c1e9c33102f32b7c4bd407f80fe05e21e4c2d305b303840d18dda842317cc56e860b07b20f44538888f142a1d84108857885330a6439542b787ae080c533417985d605e20ebc2d904aa0ada0cfc01705b2085401e819f03ae00b41e9841908a6139a120c0910481085600b82d908ea00b46b683c903ae066c12a89f083af075c10a81d888eb0f4c24c841888c7393424f84a5144a00f2230c6b313ad11764e5875688b7212c0ca444995ca22e4425443f997e250a1f0c5f70be20f8221bc3a71a19107644085ce882b35dc1cb83610b9108661cb821906c21a92208c27515810ffe01d8037066d0d260838349054906560ca87d887fb38d44c0417b8be2299c0bd43f98be21042128c5d30baa08da0bdc79b0fd21944538817b04a109f662785a8825b09f409643e9862e08ec36e43b387ae105420c847107662722174c4f905d20f0a1d8c3b1083d081e337820687c317d412a816887bb09cc4ac43c7801e13a21e1c081146a2c1403d43bb807600dc1da43b190c6275a1d3c07b035205d21d2c80d0e1d0e861ee8e3a82b7184c0ad861486db020c3fd8c8500590abe38f82af00f50d8e2f98c890c250cf65a48a32863f273426143018bea17dc03a42fd8d52095c74542fb80760b4c6ea8ad885f317046b242f78d3e1a743e442ef830219f2160c899058103a643488db078e1a5c3ab85190a2e1a8c35080e90742118463742e588521a3216fc6a9086d069e27e81a6825b0adc09682b2859b2d24166416382c60c02164c78f007e0b84195827514fe0d6c16487d70286002c00482cd80ea0a92119c2330aa50b26195833c8583147c0778462852f245c3248982852708cc1c642918bea10a46444283829a278212dcb490dd5094646c876304c615e2127caa50f5508f62f8865d034632a41bb809f0af908a65e2857d1b69085e1b08798818b1e440628216844f1414246421f894e208a0edc1871a9a0b7c334818704ca076c3138a2f0c1a18542fa8e0907aa01d400d421d830e12aa105c66f0c21081e53081850af1080e38f85f70bea0fe20f2c9690a7a25f20e9c2730346371c1668a6f1ae61f7415241c183ee07bc06b80cd085200b20bdca7104a105d638f83b082e71e343ba8bc10daa1ce20b8c5c11595054e132815282af0004539415385d635ba099c0d10059045633788c2821319a446140f5830e031a075c669162d038e070882a819f19bc14140cb84f63702063c273068238c2062c2cb0b962c04137814d0b39030e2c58c46817f0f24273408d8e5214f42598a6c80df2e0c0c540658446093a031c00105822e1a02fc2731a21015e22e85b6808f051c2e88a571c99010e17086ec803f17944da40158cda230a008c3a70c55000608489890096000400f8043106e236c3a3831f0eae082c2248011002a201c0a9805f035e17bc340804311b61d1c18f87570892082c3e4810904d60a141f488730372329c10e40158086236c3a3831f0eae1124105801f000200443da88330fce039404b8aaf04d6023417782c9052621cc26688f68023039402589b7106e2abc3a3831f0eaa09ac14282f101c6155c07582f7133e0bec15e87a5029a0d342964001803e010c0b7804b01ca20dc55788db0e8e0c7c13587570416112406380010aae153407582f700ae0bec68982bd122e0d340a9826500c6262c2c481db0d6202fc008895b019e1ca40ba88cf0c2a201442e83bb10de116a000c8db0e8e0c7c3ab84490086082c41b826b0f6a1fe40238015035e03d402f800102a60be417e83510195017e02188db04161d1c18f875708923182023c04311b61d1c18f87570892082c3e480c7003e20dc13585af0f4a053402b82ef10e6245c287834d100e342c0a98511194e157200fc0430096039441b8aaf11b6)) (q (ReplayFast.packedGroup 6 0x11407483f7009a250c4c38053125a25cc05a896d0002225c47580e70c063a5c28d8b3d01da06744b8853b0bf20122053c78b014d08663658044832f09241ca40e5808a22b44be80450ca617c407483f7115a029c3cb8987074e039c3d0804d128624bc4c1849101da105c4a78dd0814f320c022c0e50f42011410c8736808b011401f80e5014e0bb402689430432065c2af81b88433011405380e505da00fc026894309e206e20cbc0450876029a072c04501ca029c25f804d0669039602280e50912029a072c045007e065c6d28987131201344a1893101ce03944758618832f01146d28987007e26240da804d1286065c623892f01ca23aa0cbc0451b4a261c2d780e6808b01144b48237131223744bd8197130e15042d780e701d208dc4c48c67009a250c10c852f0ce6125a11bc4dd0eca065c2d7804d1286261c68c819712f615042c580e9009a250c10cc983092203b4497419792fa01144108968808b014c4c381970f2e132c45b80450431065e02989870f2e22f40268279128503a60268943032e0b6c4aa8053130e22f407482370d2206e215bc877037108de0cb82db12aa014c11b40e9832e0b6c4aa8053130e1e5c45e82d706c2293c44e877f09020c7c0748119070a0ffc15b814317aa318a18fc19705b625540298987171a22f428242db832e19ac52783f0832f065c4ab425d84e60b5c62788e4846f0b9c4c341b5809a250c3a9874d0b4225ea0b5c03f12f502be2f880ae82d316340da408b82be0972026c27b07f605ac25f8ae105ae0fec0b5827b097e1c9404585f70be217d40b4804d1d9a08dc270831e846f05ac13d83fb097e1c942fb85f5139a13b42b386ee81170d542c182db02d609ec510881b056a1b740458cae82d70ef40b58c23130d05ae16b840b1166032c11b82d71532032c1aa83fb04f600243e585f502d60fa2004c16502ce0c5c70e832f001108de1fd827b0be61f2c0fb8236881709ec1fd84d50ca60e9c57082d713ba349a1fdcc2307e3261c0298968859f0b3c13988d30da618d2180c5f70be20c0412a82cf090d0f3618c868d0d1e07dc0998404878f232446388db14b61afc3b543af8f0a340455e870486ef187c31285e707c50d8e3c2875d14e228ac1ea8362867708b442140998d1a026438743298bfe1a32171c1330d190b7e165827305650b7662a860c8097012c5b640fb81f60022168c40b07090b0603d8ae2857f01ec46542b983460ade1b08785088a04bc08c42b180f62b82113c4f3059e0f0a05fc07b017e089a156c475062d0aae16a827b08d903ae13280ea804708b401141c18c8606fc2f2861d192a224c08f8842826707d40f781c1007a1094217813284831a844f6421586be276a109c4670045067e03d83cd044d03ce42587d50425015e438805680ff13dc03f824101e6005c0cf82150e3e130425683c907e903ce27b867501e509060a18240816708b40ca407385d601cc05942a985520c4a0f9c58718b636dc0f942a9892a07ea11bc6930d1e181423d8d1481b317dc06c422780f60f1a0e9c8d11136037466c8842839f2a9406e82c082e31a8c29f40ef8e82226446f88ed01de16d43ab845f08860ca20acc2731421051627b82b682630f6415441198c462c0208bc2c51999041e0a682cf06560d541c887a5041d03fe1318598806b00d440f406d8cce0f5c27784a700da10640c2801880db199c1eb84ef094e21340b8806c81e708540a8803c81bb234444d88c714b6213a056c2cb094a127c6ea89da814b0994380408b814e13e416e804c80c3221c056405381ba022c02980a5072e262426582e3173e1e8c2de8639184e2dec053891712f603cc46f88791152260c4bf895711fe1abc03040f38996022c17180a50f462dec053897b072e26243aa8c27173e037402989170b7a18e408c8bf7063208340798189046e052c0168439130625fc4ab88ff0d5e12e425e876d069a130c220894281e70aac15180ff169103760458c6d014902ae08385e0813b051404880ba811724bc052839701ba19b433280ab0932250c045883b11fd022e4bd85470966014c0348917057e0b5c54c808b09a221f43f8809d0026255a06ec71b014902ae26580a5115a029a029c4cb014a0e5c27d880117a6014a052c0a50f1602ac19d80dc81d30b743b8869510a218b46f140dd8156029426582d70e76141432f8c8a8157029406e84cb0156045c28240dd815614044ab80e7014a00fc4bd897d01d203742a88793169503a6052878b0156140407380a5007e25ec3a284b312fa154426587551686260c5a58899112e22a430780e9184e083441680f302b225fa08bc2d70f16322c33b867107e1037616e83af130502ae39d80a58b660292054c58b14b6211c3b7851f1a9e146408b8842814b25f43aa84cb0232154407380a9014e25ec1fd80dd014a23ac05588db10d209ec3ab8519063220fa052c97d01ce029405480dd0996029c1fd89890eaa04642a88c470ed617cc3548ce702621d5c5d3831912862b4c13d8ae117c60b5c54c81ef00aa0eac50641318996029c46f88e310f2226c4c18b4b0d5e25743d9873e81bb26243aa84cb023202a41a68e5306aa02aa069c8f111362d2c4ab40ab91d6236c26580a9014e0fec052897d0aa2250c75381b90be619b469640a9814a132c05580a900a6194c2f880af055a) (ReplayFast.packedGroup 6 0x13dc1e1419d8c7e18ec0ce448d850a135410380e90b6212340dc872d119e231c4558a5b1302262474587491742311c4bf8983023e179431d81c30c3a0cea246c87f1b290be61d383170a95081e2638d95040e0be406c85f51d9a1d6c3b083791a390186394829d091a0182025c9af0096252a24bc0e9058623fa246c2c3138e2422022c66f09aa005c02244898a520c42222c5f1088a1e2221bcdf3086d121e1d683b3005911ee0d18cb4877f1e9424f847b0bb60efa075c7a501d511fe12f82430e2111f632889e2847f097c11f871088eb1e941e28147046d11ce24f83bd0bb911c62df803c83c3129c5bc41d58cd21e941328147162e1662052c7a5014a19a413281e10036279412181d488bf1b944148a3e88bb1e3c39085f50bee046451681ad01260aea226ccc10302111221dc3cb179e01ce0a480728777068c2d143b58be2195c07183a5861a068c373430d8cae17c43058e5f139d0916334871513ca1c34122823f06260c3c06a872116260482182c3050e4210ec18843058e4a1834309830d0cde3a0411d42f38bea30220bfc3d5079628bc12d83a082bf3304328817f02be0c1401680cd0625035e26a87e90ca237cc6568cc10ca217c41aa83bb05e6022c18980d701a215f41da802d010e11c41d244498be2195c6054445863e232a217c40b085d04c609882ce887b162c0774109855e042400c82cb0bea1fec0a0805f087a1b84095841308fe0fd21b4c4a306d1110618b839f09da0f446ae8418887710641fc8a04885f0f2401644098f361ffa1f1c2791d4a108a137ccb917722fc420e41cd8dba0ffc20e41ab839a24843268960834b0d8449781a50f0a17c446588b10ef21ddc305862d1d5d069649781a506c219643bc87770dc60e1456241a586c217c449782df035206ac139816b119601ec204826f0ee20f8c2178ac500aa0e1467c81a5140e11cc09e8b4088130b7c0d488cb0efa1b8c3168d150c160eac0498ac487c72e8c2048ac483270f8c42988570f5a064c3db44358bca1ae452a406d828a01b440443639b720d8a129c2c312860004486424d88861bea0d9c24d036501960328252846b0b2c11a420f86aa083a026c60100990b8e2fa82e2886714342d644318a1a1602005c50d001510be286857e885b1434264442b8a1a10d2213c50d0b49108e29b897a883b14cc4bd4419939a25ea20bced712f51056216897a881f159c4bd440b8ade25ea200c52712f50fee290897a81ab03544bd40db81b625ea1fcc52512f50fc62b4897a87d3109c4bd43c98ada25ea1e2c59b12f50ef62cb897a876715944bd43ad8ac225ea1d3c55f12f50e5e218897a86ff108c4bd436b886625ea19ac42b12f50c7e4fd897a862f12fc4bd43078eaa01245fe43018eaa01243ab41b38c9606ca11ac27304690bce00683f8841f0b5410742ed8642130a08cc361023108a632d822884571d1411542e985e60592090c6690241045e326811683af22840eb41a7834e103a030c68b00c10b9e2fc857a82472ba409142e396920c02155cdd505550b7633183c8826f0b2c09b42398f0608e216dc66f1a0d0b5e27783ac82a319d40a841f78056158a099c1f702650a5e14b80e883db07b403d416182c205ca15bcdfb02e50ab64e18126853b271407d42798a6225ea12ec53512f509262be8256847714e44bd415b8c76187a00ac01502b508de00a856a843300542ef41f1802a0f120dac0150a05067600a892282e700544cf4171802a141a0b3c0150f4d059600a89bc825700542854129802a1422093c01512e903ee00a893881db005448540e5802a19e2030c015135101660308630807f1284209400986d609ec00482bb007e059c3f68a190476022c07281ad0be21c9430983ab00b103960048632807f09ec1b58009057600fc0b2823b060e1b7201fc00901f600fc13d836b056a0aec316837f11cd00fe00480ed04f60dac07d8d21062e0ad415d803f025203940d6803b024d03ee004863301da09ec1b5831700120ad415d812b01f604a409340fb84f60dac00482b5167217c407d860c82570dac13d803f007200ec07281ad0dc617c43e28a16824f0dfc6d740ed801218cc07640fb853a1072076c17304f60dac15d80fb01da090c1ff8a1681f709ec1b58317057600fc2fb815d01ca04ac16e40ed835a1b3c0438a1708fa30a401e400986d609ec01f8009055a0c3a004c03f04f60dac00480ed047e285c1ff8009007e09ec1b580ed047e1e4447340ed8dba07ec01389d080130dac13d803f01da07c400440ed9c3a0392004c00901cf09bc2264009930e039c50b827b007e0dac0048d59057a0124074872d1192236c4c084170eae1a5c18c898314321b54093803c81d300544c240e784f600fc1b580091ab204bc05340e5861e03ec18b40a785aa0252024c04912f61d144c3405393f21232026c2e30d1d012601f89870e822622022c4f707650056022805304ba25fc0228053140201244c380e70b6603a400a8049008a014c50080e5130e029c0098645009903962d98015035e185c024898713121e2c4c184151ba101360da804d1286260c4be86af09221dac22488ed11e2216c44d840102e1029e47f805305d2011200ac053008a005448b405387e201261738045809a011445e80e500a60e5c6a44045808a01344a180a7056e029c4c4821901ca)))) (q (q (q (ReplayFast.packedGroup 6 0xd441a7858d11561f3c71a80050329040e1be899b120624c40b08999128e0b0c2f28b5d15560d441a7821314b1008e059800705fa06bc43f80610036068404287290046233c46388bb14b614cc1be851d111200d42488c7f016a03f6495893f12ba09ac061c5e5032502ce00382fd035e21fc030874b01fa038c04a80b3038612cc081858b01862d6c5ae88ed053a093c48241039336240c498899910720b0c2bb40958cde0b4c1988355108a09ec2138bdf05f62f245f581fb179e066c0668095196903f617e801b034202143948b5b119e231c4cd893112da26644558a5b167a2da425985e5097a38d42c987510675001e43f80610be603f4256810303c606e474b872d1252251c47c891100d2232446788d10c92299455788bb0fde33dc0f283f7099205bc3b0853b09ae238458f839d000d05be18c8a7107aa05ba0f2c9110c9224a403485f30cf61d54293893f0d52220c24884c90276114a081c4ad0be60b4c0ef81030cde2b740c2842f0909040e3ff85f30036040c3b0842f08160f2461a81851d020f6c50381d18d1a27ac30284811aa608ea081ca7106860e0c2708335045e32240e840fd8be621fc030874b01fa078c0dc872d0a6e231c2c58a5b0ed6147c3b78b5d0d52074c293853d0ded03f62f981e50cde2b74305818507aa0f2c2338bcf0ec203f4081884505f6322467084fc83cb077c43f8061010a07943a581ed0b162d745a7895c83db240c4988ab312d9077e12b80e30db60c32030c29b00c106f626a812a80c307b4030830b10da09bc0f181bd1d1634f41f88317083a0e7c0ef84ec837b09bc03083f1062e17c46868a1f07a211140de426f80c209bc185c3f108822112137c06110fe07b410383f1025609ba011c99b0616240c498895b13320b0c3978aab1732233c08f88ab1db610d4011406183da123403081e308de162c3a581ed10fe1cb44638a5b02f22cf454e851b0a3e257c1cc884302261b5a030c46f0b161d2c0f6820705fa006c3b588ed154a1cb403081a185a617c432b81a1077511be3a581ed10fe240c2e38931058613ea0f6c5f309060a6c058888103da13841f881bc83db17cc241829b0162220434786a9042218e40f1844908dd02c6662834707b2228453880b1142207b43b0446f8e960a6c24181e310fe24c41cc84fb128e1aa428241ff8be607fc1cb846e8a6f21fc481893112da251c03484b31a2e3512246c48d125d129e3a584f8890b119c3b04483853202c20efc1df04f111b66ea846c884f0d545614133812e1ca44638a5b05761ca44638a5b119e22ec0d7874d069a34c40708957092200d436b8b4f01e2129a086c2f106aa211413d84ad15861d2c5ad858b084e07d409987290d521ad435986af1c56231c468884314b6226c0868113007a1b5c2dd8957090a25fc1f584828a6b21fc4be44ad86620d54422827b17c620f456181f5026612b2299c2d306620d54422827b17be2b0c17d8bc9103607ea256c0db01aa106418f803d005a17fc3468481095914c647e82c3125914be2c788428a27124401a4493896614f4249446586d608ea136c2b3083a036c01e41e38e0e245a0e1ce8b055a25c44b78e33125a1ca45ae826b1192233c46385910b262c0c45788ab14b6144c0e1884b0d0e078c0ca40b3929a24a44a58949128218ec2f28b5d0966271c58185910b26233c463826d1156296c0e180b30a39045e1168116876312cc4b4439b92de15dc4b8421b8a7a162c259874b1192231c46880dd14ca21a452d84651136086c26785170a3e12f41cd83b08437153c10d452d87921d82295c99b11262662256c3c90959149e347868d11023a0466245258a7a2d2a290c99d138e2662061c74b0185146e49a86c91261101e32885f1080e2e0228cc3e908ad144606d83c50839143e4a48399126514367458a508a17047c19d42d98bf2198c16c450981aa00b2283c3c50079019e259859118e6152403344f58be61b6434787bb09ea23bc32b8cc911020d1c45086288a0b17cc3008d9900f615e42f98761063227fc1ec84ed00ba05ba281c1bb16a10b962ff82e48a030cd421184dd89ba036c52b44ff8be22e7227ec63708551396272898884df0c5c13784e889f71f0c27cc76b0b1625f2137c31707c609bc27344158b162622104c415041113d63dd86d900b113c61f4800e898f1c8c0cd8b0e825b06a409644498e96162c5cc4299898e11241ec8579037905be30586130c7205bc14c417382e61ca4018863900fe256a0bcca49062e0fc40bc8a71066221b43b7858704f20cd415d4179949205e215dc98316d22602159c39704f1029e00689f906aa06a415980a705750596006803b0dd207ea094c165011a2682055c02d062a0a9409480aa89c30cd434944dd8652180420c432986d60ca226dc20b040d134e19a89ea83ff07bc73b8529080207fa264c54f088e135a263c5f1170912e61cb846f176612e2261c0330b29118635a8460893317e436d8498897f12fc34644c18d1a366425fc335005903e63b580f90b6912e6243831f072e08261de827880cb0cb419785aa806b163c2c687670ed21bec1048223006a019225bc8c714b6162c2a081ce895b0cd413c44a7953a2ad44258b7688cf0d145e741938d5e18ec4e38a5916062d7446784b5096e119c2c788ab032512661cb868c8787135415e82c5120a) (ReplayFast.packedGroup 6 0x30e1d380f104da0dac19a81f5018503c618b83a704f103063d280c08167162c05940e7807a17fc5e840d38b0e08ea063c4dd0dde103c28040c393f21fd2060ce4d08c612941d140bd8f4a295c385870d093e145205ac0471a7d02ce02388d11136231c52d854101f102c6029803c8083004c46887ef118e296c3d787cd0ffa1f9404a8040814318f41bb4033808e309408f8033044608b437d815b0c4a0f942a38594812b011c09f408d800a0af42d882c3197e0b7407081a305b217f42fd8d3103ae0d34486890f04a624242d38e708093012411e801a80fb011c2a88289050e1efc5d740678e52000c46440618f4a099416980230491013e06d8475102a121a024c2650cba2c52023c049000b21fc0024035808e0e4a002c005199e03a4497800512fa019c3cd8a91081200d403088dd02f6013c4c44061800a1e6c203897d00ce1e6c5488409006a01841b08a230f02117453884550f1210b450f40678f3600d43ae875b014229c2030c5b1009e26d449384a912f226b4259848e809f33d448880c11292190c5ad4035800a19a4132879b167629c464d875a800b00140744023828e0d7c1ca4005800a28ec0028023006a21fc3c2836102321ddc1b984af06c60392011c005144614ec43f88dd125e1e140b58d01075e0d840118119024a065c16a804f0b621cb44648a650dfe25a2027c2b703d900d6002878506c2008c073823903fa0fbc535889f04fd008e44e878506c21ddc01186990f0a0b4c1b0889d0eee12046bb89ef0eb60e1409282b51a3a0e441818693089e29c2011c2d30572227200ac2e1029201f405e4005800a2622003c3d1082d001643f8005000e0d0409882e315fa031c167805d0302062403a83cf0c1618e439488c714b600542968729118e296c3a5896909f202342e340158ec20b9421786a9094d001e4c1801510fe001c4768aa50062255c0598023037224a463889108047001c4768aa50062255c07189c712fd001e00a887f000e02cc71e887f002a001c05983f70a6a008c00282db01c610bc033837d12d225fc4c088910185001e29a8023002a21fc01a81b9000e06ac49f89110e52124446788bb15ca013c4a5837d167a2da454e852e806b008c43f8535002a00140d7809505fa02c41be876b0eda02d404280610e52233c45d8035092203f463f40b592ae250c323813281630cc41aa884504f6109c6a2842f07f60fe40c281eb060902562f984ad03be1ffc033842f08161d6461a826102ee3a04585831f03a1019e3ff81df095a17cc3b08a7106860d141bc8335097e07e44f586050d2a131c1594061810a1ca446788bb128202d44b78aa10e9a2d7401a876c809f12b44a140239306005443f83d31c7a0054027887f035e081c1e9886d00460bf439488cf118e22ec52d897d02f21dac2898956809f0fc4241876114e20f6419a8468802b260c0278005012e21fc03081b900ce03c400a809505aa0f84198827b041e109c0a488811a8a184c1ea8430802b06ac00a8b5b0b623392033c04f00c21d2c29a858b00ce02c45ae853510fe24742878649021902c62f986550aaa1fac56e86db07aa0f2c440842b0d25019e2f981ab0a4e1aa45ad4061809e21fc03080670162038c2c5874b16ba25fa058c2fd0e96162c3b588ed154a00c44aa853d01a5019e17e80b112b6038c0b0806681631d2c01888c714b613e2030c04f0e9600142f981df00c2021439488d1113614d42c58b5b16ba2a84292895c80c30b6c337801715f6182c21d83cb04a9013e4c1887f009e02c407880610b62245c63e893481e3171c49882b7094e16c45c940b1800a0b5402783e110fe0844058863911021a3c354806795e6129a030c005012e005426a83d709ee3a2c1018a0b089100562c5874b03560054224404f800a21fc24182fd094e23b4552817316b6008e24182070532021200ac6b50d660ce432386d716e638ac08880f116ed001e0598014800b260c43f8061000a03d457e80c70596013c0c08189000e0c7c21788cb0846107423c838507fe375426c400780c2001457e804f108a031c0c4818100ba0b2c07a827310fe1d2c00380230b16019c5ad876b0c9223b448a8879191d019e356816d123e192404640238e96266c48185c712da246c15b894709660b1442487b91732231c2a28a5b0d36019c5b44007868217cc3b081f90692113c218400590fe00140dc8023000e250c059c84504f6109c06d8d45085e10041fc81e703d600f420c83e705e5001e011887f00c200140f1872d11a21fbc4638a5b119e217445d81b9000e06ac00a837d07163a5c494894711f2244449f86ad167a2a7444184910b1e04ec0d986fa802b0cc4422827b084e22046a2849d002a0fe4679402390fe018400281e30e5a231c0dc8007012a0cc413d8023056e19242498914812b0e2c4a38c7d1221008e030800503c61cb44638007066209ec0118b5b092605b2011c87f00c200140f181b90a6d0016003887f00c206bc17e80b300460fdc071809506fa040c002829d125a24d449989290e5217945ae88cf118e064c2c7858d1156296c138845b1c6900161be894304d600140b782c30f56081428688c9118e0c6c18e82f506a20d3c55788af14b62d3454e8cdd18e605540c98ccb134905be48380c31209001613588fd0a6225c44b782ad0f5614341cd8b5d119e)) (q (ReplayFast.packedGroup 6 0x1cb44648035018225a201ac1d50e5a231c52d88cf11560bc405e835903aa051c3d285f3011600d40268b2480a7013c029806d0205014e02980d7003601ac178872d119e231c4558a5b014a02f6063897e814b17cc52b808b017a36643468587109a10941df406b8f4a03ac0e68265195a02942ba814b06ae01aa052c0eb005a0614052406b84ca19a407587a5007a01ac24f87130bb5030653284cd176101362528703009a1bba05eca57007a14a412f80c080db1bcc4b4854709661cb43dc84cd1191014e081801b01ae013c05e801b06b207540a386670f4a01b439688c911b62fdc18c8393043e098c2e68be300a6062c1e5861480db01b44b440bd92fe199c05e82f108a20442077c20506420c8c2f7406b8cd204842f989e480b31cac10288cf118e0c8c4558a5b0bd60f7a027c0e900d6006c0a480d500b203bc1ac827b009d03be3d286510afa044c0a5812a80b31e9432885f1029a03bc0898059075a03fc243405981b60f140f8825d0e060162089c7a50ca215f4089812b8e161c3425289d482271e941d9832f08e611c206ac31709fd01ae03580e881630f541e58cad0dde1c2406a8e61083101ae4c4897f0036035c058806b05e204460e0872c81df1e940e3814d05060ef41e2848703ee00f2058c5f309ba12e429480b11b62295c18f8511075a07fc24340d7829203a2069c6430c82244a035c26501d61e946568244803703a44be81030036185c37980d301ae1cb446480dd14ca25e4035893c81af006c08880d30e5a232446d86510be209ec1aa81a106020c64202830f01b612542be80a7007a021c1f6841881a7034c00d80d901ae044206ec54111a2226c4638a5b154a162c0b0820301ba05cc362826101dd04460698e3c81b31b1c4408cc081a7006c65f872d125e034646480a98002250a00dc01b01d1015e11e80d30966162c054813f0406225442181130b6d006e02b801b0de603444d68979021a268c0fe893d124e39ac39686430492232446788d1040a29943de88ab1136083418c828b026a26d434e8bf9037e0bdc3d78ca7165a20740c740d180ae06e400d86f302ba03444cc89310222251c48d86430e56232446788c71156296c06c80d30a8e12cc58f800281a3006c02b81b902ba1cb446788c71156296c09581b3023203c411e864301a20764396412b8036015c0dc815d0e5a1bcc0b4892f1192236c2a883010632083453288d111360c1c09a812a8383231c52d88cf1156031a0b4c72d1192236c2a88301041a231c52d88d1113605cc06e8a65119e22ac3de81b912223234494864303820c1c2f784471a86133c26b871900d20a3c6638b7682bb04c44b6896f12822454321872b119e231c4558a5b038225c44638a5b00ee034a02bc05701d101ae41a800280af006c02b89ad12f204344d181fd127a221439689531192234453288db00d6226c180820d06320a2c09a89b508062fe209ac6f30cf617bc22184470b6a133c2c384b10966057202bc05712f9034e2f9835501a5015e00d814912d21cb446488d11136231c52d88cf1156236c17886f306aa07640818551060205cc106892f12fe260418c832702d21a7457580250c8204d402b41d986aa231c52d86f30cf617cc10d80d38162137435486ef1b62058419a831f01a502c626e8db10d1e1a34260832903ea0e5c19780b082bb137411d836b072e27e42444149928624bc0ab81028037006c074408b8be60584045813e81670c1c17b401b9312006c0dc897d0e5a250c4638a5b01661cb4095c8c7119e22ac4bf8a5b018f245c0e08980816702cc06340d99332266c0e0891a81a305a40a44077918e296c03b40b38b1617cc52481610117077c1a686a91b3201340c58347158e27e4197831080ef29242c585410406074a00dc92f02060994334815704e20d540e6805b00360f5c2e080d90e5a18540c281f30166262200dc05b039a0d5416982650cd2006c09581d91b0a1b7c0ae808b00f601dc30383d907a232b409080d1062501de33484eb11aa15cc68e860a80b709ec1aa866915f637cc03d825500ee347402d860b01a20f6409041cd8cd217cc5d58afb1be60f6409080d10ddd02ce4638a5b04f604fc101852b03a602cc29d8441039909c60ab894282d33254449850b166100d63d2884d04c60cb401a40e181c234c2063c317018d011e02381688327011c0c940f9808e03e2094c047096d0016002812884df011c27d426d808e27a2129c00504a509ae0028d9484d3011c7154009800a0022130c047078d037602380dc839f011c0e741d3808e074a054c0470151070602381c0849f011c3b94249808e259211ec0471a9d08e600289fc844700143554213808e2a1a108c0050df9081e0238b02840b011c5444203808e147a100c04716b907f600283a883d7001417441e7808e14720f2c04704d1077e0238d2283a3011c10041c3808e311a0d9c0051c8106860028a74832f00147254195808e2e620bdc0471ca5032602380c882f3011c54e4177808e088a089c047022505ce0238cd882df011c38e416d808e219a0b3c04715550586023876a82b7011c3b64155808e145a0a4c005136504fe023876e827700140b34133800a2432098c00512ed049600289b8823300144d54111800a2682086c0051381040e002898681fb00141a540f5808e1a1a078c0051249) (ReplayFast.packedGroup 6 0x23402587290c7201c40ba8257139e075c47780108097006c01785b1197e0342017c92f12fa01fc00d801713121cb44648001087e234444d88c714b6233c45d88db00ee022c0d589830d4605e403788ff01aa00bc02580b50922255a017c02f0b1e04e429f837a811717c432a80d10162182a03fc97d0e5a2324000894313121cb404b812905aa006c06581a9063e13fa03ec72d1192000421f801a80df05e435188f9122224fc2488ae50096163c29f404b8d460c1c019c1790481006e081897f125e006c037804b00de01f402d863b00362bdc13d88db04da1a8c53286970c76260439485f30d5e0bc431d85af119e231c45d88ab14b6058461284bd0b26210c0bb824d0f92222c019896903761c9203ec16b131201bc02d863b00361ca435788c700fa296c0ad406f80b618ec037404b8096262203ec8c714b61abc0b086971192236c17885af00fa25a4035805680fb231c52d86af02c2161c1a683170186260201ac4b3006901ae35186a103a21eba02bc11f10822234261835280971e1c004401b8206006c02b892f009601aa039c96d0a8e07b2035c1e302d6005c39688c90002260c34b89431302140c026404f83762b82025c92f0036125c4be806b00ae24bc0b5801b0a821cb446488db00021a5c1808319009e012c4a4404f8c6632bc50c404b802e013c025820b00e501ae02b836105a6206c497816b002e26742a0872d1192236c0608ebf12d2002413d82b080af24bc4c4806b0372016c4be801b12fe078c00b819d0f2a1abc0b388c9119e231c0ca88db117622ac52d858f0b1a1a8c18386a100ae210a035c01b092e06bc4c4805b12fa005c39688c714b605ec46488db0d46055c183897f0e5a231c52d8179119e22ac45d863b0d5e0804350858f0a261ebc4218853045a0dda00dc01b0205015e0128177045a215c050401b8036015c03582d5001209ec6ac810f178a06b44f7860080d7006c49785b104e1015e00d805712fa2624497872d1192236c18380970036016c351897f0e5a231c52d817911a2226c46788ab1176067435782010d42163c48b8621004a2b940c8885709220dda02dc0171305011639688c910d229942598a270516133c064824f083d006e175801b125e0d8440d8045001209ec1b38aa9178a09544f780e6808b040c00b80d10e52260c31d897e803724bc4be810300d60bc400d8017131206bc04b8045010a1ca4463812900da296c3548e8b02f6016c11889690aa2074a022c3f7008a25a403e897f002e271c4c1407d80fa154400b88c914ca236c4c1897f0602064c1468d5680d7005c4c480d100d61482039c017010a01be068872880d7250c4bf82811305014e03b89468037005c1358017131206bc2f9810304e20bc43968053010a01ac03686a91962016c00d896880db231c52d817b119e22ec0b0898312ae144c4be406b84de01dc658405b8be61a3c0f7805b081e0f6419a844b08ad016e28486ee80a7005c138872d118e296c0bd88d11136233c45588c911b60bc42f983f70cde01fc4b481d112fa154400d898303a61aa435186a1045a1ebc429897f02e618ec1bb401b8aa20f34029401781d2005c00d804900af16c4497404981c6012200bc05715d2005a02bc01b002e24bc02b85b101d1015e00d82bd0f1e0d8413286bb072a04040238c490ef1011e132878f1562037c6de8336802f03a4497801700360b0c2d8835d11fd005e074892f00360b0c47f801b0b621bcc02d801700ae011c08689ad1346259c4bc8403136a01f432085e5040d011e036827b06aa25a44be810312fe011c464806b0e51011e2a88a6511b622bc060808b0602077414684d109ae26044ab83250e3212d41e080b301ea19040238c0c80af006c15e85b1002e016c0da80570be619a413283550132295c0488143013e02ec0e2860c80af005c00d85b100b619a465e4017803616c402d8057002e04344d689a312f2084420189b500fa17940b7816d11be21d4180828d09a1005e081801b0b6205440a9819b05b6015c0fd818d002e0fdc02d866904ca1bcc037827b06aa25a405280c1112e23ac039824b094d029618786dd195a036c1b784188117236c5f7830080df25fc05488a711d625f411e89430bd62ad43ec8855130225a42f28aa71126072450740579312040c2d8805b12fe16c433486f300de0bc44b4808b0a8e0304475805712f9022e0588baa80df17cc2d88153033619a413286b1002e0b6c11789430002225c475806f12fa01ce20a854101f101be2708c89005a0dac12a807280b7016c0a2806d82060344394897f00d719044ab40618a8225b2027c197128223e42598b46803703a4081801b125e27d40048270809b0ec40748103125e23fc4b480358a8e2d1a00dc04d003600d43d2808706be051c0308651015e06a40378cc0809b006c01a87a5010e051c030804d01b20d7c01c86510be21b942cc8cad04c600b4066815f0551013600d803500da01ac02786f3020601340458942809b0134497408b81f603b437a8126810f19442f8857d1b6a3644043803d07da34ec385406d80c21e940a682d50b3a01b401c835f0122008c1c880b704c6041415580fc80db19442be859e80d700d432884d50be210da029cb23060101360ab872d009a250201ac03501d1013606088c8806b262449780d7009e006c379810300a6))) (q (q (ReplayFast.packedGroup 6 0x40c000803702d6013c39688c914ca236c053804d12d9029e46d8a65006300c40b5404f80b20004139804f04d5029600083d7010213dc15781b0811f039404740a18966326204fc06712e5023e000862704e6023c562409d80020b8413982e304f900c600088c5063200c44b4405980b2040a037c06f00d1016602c809d0c8625fa04ec00103b6245a02cc97f006e2ba402c803700021e3c0ed89f504e60b2c1b08d63029e063439a872f174a233c35488ab07f9016601b8ae9006e000417081db02d6358c55883ff0e5e06b41b288c9160a12ac5328058812b000431c86430c76066201bc037020500d65fb8319006900de4c48095006e250c396846b1305026e1ea809c80730eb40148038812b000404a80370596026c04f814b067e0ecc369805f104a314403c872d063e231c52d808981120dac1f140898002009c16581e7069a022457682de813f000401b809507420eb413580398be6011419a89eb00720ef469c825c813b033c000409b80020be418b83a7000e0e841ec84ed0ff6026600085a90c26061c0724095806e1cb44638aa514b6025425380171961025600080370276250c165804b074201fc2f98045066a1a3425d8b050c0a30cc22a8c3f04b901fe4bf89830d2e0a044cd403f80020f6418b840f09da1fec27389c90976103428c800e806f250c01f807f0116000403f87a503b609cc16580ad011a0244028803681230004014802702960cfc055403780021cac4638a5b1192299403f808d015a0b2c3d283a1006e11540f8858702c21aa4385860915e2016602e8bb112d100de00083a10e5601fc04680ad03b612ec01b8981012214ec02c4091918e296c4648869076207c422b8587083605840aa85470d6d00de21c86f30cf600dc29d80ee806f000405682cb03e2115c21484791baa10cc01b809309b1023600080ad0596076c333805b00320234014833f04b6276c1e58dd507ce104a046c00103b6016c00c8667015a1e941d0821f03c20f5412f8413175627ca045c0010f4a09cc16580ad189e0e841ec8571055e12ec27684570ff6003c21086131baa0a841c88827071d01fe396807d954a005c4be406f800209cc1658c4f07420f6402d8a670946042201fc00103b601bc028807d00ca00fa03ec00103b6014402b806880e300041ec83d10c12072a003c001074e0c5c0a5833f0106042c2768277000d01be000872b118e296c03787a5015a01c403283a1007e0eb40f88587077a0f140b08dd5007a1aa412f847f047e091a032c0010f4a0b2c014814b0766276c2398dd4807f00040ed805b0032019433380ad0f4a0e840f0821f075a0f5412f803f08ae11dc3784071800202b41658273062e313c1d383a107b212ec22b84f109d901be00082cb03b6250c02b8069003a06d4038814100de01cc6288077004e0cfc0fc805f06d601e203bc001008a0e82039c001002a00041d08273066a1a345e28a5680e3000402b81db00d2250c65e806f92d225f42a8898100b301644bf406b80020b2c31382e3002a0e8430583cf017101a6333805b02e200641b480010cce0b2c51783a117c2096a032c0010cce189c031c31f1169016e00082cb0cce09cc171845e80af00041658273062e313c1d083d9081e13b410c87fb14cd014e19087c90bde0bb435e8c2480a3034c4ae864d123901365fb83190061012e00082cb04e6009c19f893b104a06da022c02b0be60cd40fc40178022005a01ac00100631d3c02f402f800213bc05f40258ab60c8c180401b8646081200bc5410879004e029895280230a14000400986c234c2000c0e90036002410b80008013040c4978009002e006c04680250b6100264c4892f0062006c004801109aa0132008c009005e00c400b81ab0e5a232446888db0fde09b44c184e50d421a8c3d788ff122e255c0098011008900260178031006a016c00085af002e1cb446887ef118e296c46488db073223fc14b896900d601a412487fd0012025402b809b02b604742304035805e006c06a8034808b231c52d88cf0f7a11844eb8c2502ee045a018c989002e00bc0188001029a011439688c911b600d4107831917ee25a2022c2d50002053400d801709aa13cc00e809d006a083c053807b00c900d600b8e74806324bc000802f0036005c01a89bb124e1924031803112a500d600b802f0036000473a803185aa053454c82ab041e032c65681a9075a095418f8208805f01f449740258cae17c41d240118b26202c13440098ffa1cac46887ef118e296c04a819504d2026c08d84608003040c0228011125e006c01280010b6232fc018400182d61cb4464800100b6012c4a38903001209ec01a86d912da1804160402580220d84497801b004a03842d84025808a0044497816b002e006c39680e309aa2324468802f11b6000444d8025056e01ca022c01b002224bc1b080450b62068c698847b1bca1c8465582d11745011600d8011008a24bc00b898312fa012e0b5872d1192236c468889b0002009434b84f513010116008892f02d6005c00d83750b62135432a872d1192234446d8001113600bc012894706120024155803900a10096136854104560c0434b848b0d4200943e488650fe601144b4402f818225ca008c92f005e005c00d808d0b6232fc00880318586005c129890911f623240184011805e006c2d881a3002e) (ReplayFast.packedGroup 6 0x262421c80190e52232446380131286236c52d86a3012625a40128c730575007e4c48001004e007c00c804505c6005c007802f005a1ca44638a5b007211ac4a14039894200e41d681c30b0e1762017c001004e007c00c804509420b8c04b800f134e25cc04a80670e5200e41d688c71d16176452d804c804f000413983a1004e0c5200fc00105c6005c00789890276012c1d0802b0872260c0168729003e250c03f846b09a5007e00b800f00761164133801e805b02546e1401f801e04ec4c48019000e0af439488c9118e236c52d817b069a0e3c18c8c3d0d46065c1a88c7301e6186c4b6401d92120b1449040198002005c00382bd003a00641398c4f0742007c016802f025a0afa017c001001e15c41ec80e50c4e01ec27687fb0c1500b6000857109de135425082d7005e148c61d81810bae131200fc001000e0af400b801d04e6313c1d083d900820084007801b005a06ac394801f062e103c10c402d8002001c007801709aa00b43948c2d07862472016c001000e005c00e802100360af41398c4f0742010400f803e803b040c0008007057a005c00780a5003a00b404082a703122c140d58729002601240008273016a0f6418a40498002003c00b8007057a029400e802d0276039417180a0805b00040a68b62802f00040f48103000200b44128a2f002e026c022c00f010a1ca40068043807209aa016c001104a28bc19f800f09b600da00bc00103d2000400b800f027626240d78007057a00b40428825009628bc01b872918a201b411c8e8b0026011201bc00109be1fec1ec8098805b0004412809b145d005e000800f014602144c481af104a087418c87290206232403688db19620dc4550400f800209cc0078007057a005c3d280ad008617c4328808700b2024401682ff0e1607c436880b90af9005e00780070092005c010803700d600041ee87e9145d005e000800f0092001c02185f10ca201a4035801b008202ec03083b11196005c1a68a491a5a25a200bc0010ca2189c53d805507562e02001c003002e25b2021c00104e6003c00382bd189e1fa41d0404181e20b14099402381ee247a00ac3190425003e0818023001e1bcc003804300a2005401a8040802b022c00a404180ce25a2011c001001e005400382bd015a019402080210086014439488c714b6022c01183a11c9a0eb435481f1009b161c0b04043811a0052011c0010082019413987a504be098c0118487005a08dc23a8381007a0dfc361825c8083000405687a5029a167401185dd075a121c51782630085008e1de85068043249c162890e802b0054007806f1312014403e8728803f2a9400b40158002001c15e800f002a26b449382c50c86243c39488c900ae016c1f08403042225e400e81b500e6007c0f240158002003c3798007057a015c03480510e52005400d8c511286008c4c0869d004200d616289168047018c00040158002003c02b806900a21ca40da801d0de6001c15e809707c2005403983a10872250c4be80219192231c52d88db0c362ad401a858d0042008a01ac8c714b6073c0b085510d6d008e0298c3c8037246c1628902801f076c00040078206008c05780010156013401181e903561cac003800d01260134135400d9192236c53280350151001e0088023034a0004008800d009e008c055804d03d206ac39780070b5e132c2f8800f016639a46fc846b12c226bc49089090d3e01042a6801a801f0004027807107a20f645a4800f109a33b4112400f80020f64517805f00020f6451783d11692020c271800f005a06040be82a307120e1c46b4071800212ec3058613055e0edc42684ed09ce003c1b6829f054210a405e400780020c5c00683a70046001c2f885a900e202fe00084ed09d218241e8833c80e3000401185f1001a001c2d4804d03d201c425d83d91c8d01c600083a7001e01c41a3852306da0a7c15083e9017b094409e400d802200340d2802281671a8434e89ae801b000400680ab009a008c0f481ab0e560134009400d809a008c00080b3017a00340c084bb16920f647238a30817b01c405ac00102d604ec18b804b0742103c0cf84ed010206f2059c00102d604ec2f880a1809616a2026c00100461944313804d0046194405a87df0de617c430b872d1192299405e8061014202ca05ec0bb004501363d2847d028e0004165804d044102ee2268000817304bc09b404d800219442f8860b145e2c4c1e786e10da201342be406b876a007432881b500d502d600080230fd228bc3288087005a020c02f40b392f203744b640618a8e0182049c001059609cc049849908d902c60ac8000815f00440d240a992f202a44a040ab8002008c165865502fe1faa049c001059609cc24c8dd5026e0b7c3998caf035200f418f8093025e1192009caa51312004c2358017133902a62358972810f00042f8882880b300043d282cb0be2021c3728214809b024c09b4037800209cc2f882288047008c01b8059009a000409281190c76358c3c3818d044622940f5404f844e0002011c04f009a016401b8023010a1cbc46488db00021e440b582cb06c208d44b48295071d008e054804f009a016401b80010f2209cc16583611ac62b1402582351a4a0e844ca8023030e0d941ea8d9f0076090c1fa88bf0ef502a60268037014f00040a682e10f220d8411a8994809b)) (q (ReplayFast.packedGroup 5 0xa403a800302d60b2453f835b001610440a182330719000e00082e1000e09d419582a500ba096470f800301e204c4004800f024a192400240098002000c0038e1f02620b84199827506560a941778075079e017412c805b170201440068005820e0012001c001000e09d41958259020e00040018008801f0004170800704ea0cac15282ef00ea0ccc18f800f029a0eb428882090a5200f41498410801f0004004c00704ea0cac12c8008800700041708007066609d419582a505de01d41e782591c3e025c379805b1702014400681070e5223245528002801b0004003832b04ea016c1708333054a0bbc03a83cf17020004177831f05c209d419582a5066600ac151816300ea0f3c1f483b90e1205941f9400982760004170832b06aa0e3c11987088007019c0018978800f001c004800d006a23fa006c103002200240068013001e0694047400f8002009c171800d04e62f1400382bd07aa003c65d8cab1b99003e000801305c600240078095005a269a007c001001200340628013004e05ac00780611ac606341718097000e0af404f87290426232446783190c2612ec53288db11560b3414880311db5004e0008009001a03140b5800f00c2358c1398007057a016c0358ab100a20ffc1b280150545003e0008009001a001c15e8081160a000403d80a501022b146b182e3004e027412a83d9017e113c1dc862f035a00ec1f940098002003400382bd04e62b140078d61000200340078123000e0af41398009189e060c08a8036801f0004008800d000e09cc00481af02d6025c05182c7105e004c0538085001e1ca446488db1286040c04f80610d460c0435083230f5d004e5748046801f0874000400d8002003c00382bd002e00640068021003a314400d8013003e0a5c394401f808211ac18f80b10d2e008a009c007001e005c006801d002618ec6e140138002003400c8007002e006c00982bd18a2003c00e804100421ca44638a5b08d6010c000831f074228bc0a583b300be022403c401b800e23e4162891080270004003800f002e003400e8041004204ec00d804b0742004c2f8801f0e5218e45e681aa803f2324463894311b6296c30d86a3156a212c0194013801a001c0078017003a004c39489c71b85004e0008007057a003c00b8019001a314409d804b00820084009894300ee01fa006c1030002009c01482730032005c0078007057a007c2368bc5004a05340178039007e06ac0068728807f126c32a83eb07aa069a01cc3ad077a0dfc12e402f987e360c05b4025800209cc00382bd003e11b422c803b178a009c00b800f1306009431c81ab0c920b9c6e74025801e) (ReplayFast.packedGroup 1 0x3a40038005000628241658000800b0cac00040038002001c13a832b05c20ccc1778259054a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438848 : (runProg 6 (evenMask 217) (s2438848,get4 s2438848 0) p2438848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h54 h58 h59 h64 h91 h96 h107 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438848 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1056 u69 69),(R Z1824 u44 44),(R u121 Z2532 121)⟩,⟨⟨Z463,Z3735,Z463,Z463⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R u54 Z2707 54)⟩,⟨⟨(R u70 Z673 70),Z4023,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,Z2269,Z2892⟩,⟨⟨(R u114 Z880 114),(R (R Z4127 u43 43) u107 107),(R u114 Z880 114),(R u114 Z880 114)⟩,(R u96 Z1627 96),Z2377,Z3292⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3563,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),Z1879,Z2617⟩,⟨⟨(R Z553 u44 44),Z3771,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1312,Z2048,(R u54 Z2767 54)⟩,⟨⟨(R u71 Z714 71),Z4044,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2306,(R u121 Z2943 121)⟩,⟨⟨Z931,Z4145,Z931,Z931⟩,(R u1 Z1653 1),Z2422,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3608,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2655⟩,⟨⟨Z583,Z3835,Z583,Z583⟩,Z1390,(R u121 Z2098 121),Z2823⟩,⟨⟨(R u96 Z768 96),Z4079,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1520 96),Z2332,(R u57 Z3106 57)⟩,⟨⟨Z976,Z4167,Z976,Z976⟩,Z1704,Z2463,Z3339⟩⟩,⟨⟨⟨Z425,Z3661,Z425,Z425⟩,(R u96 Z1200 96),(R u7 Z1971 7),Z2682⟩,⟨⟨(R Z628 u69 69),Z3877,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1413 96),Z2154,Z2847⟩,⟨⟨(R u65 Z826 65),Z4109,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 (R u91 Z1567 91) 96),Z2357,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z1019,Z1752,Z2487,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u54 (R u6 Z1073 6) 54),Z1837,(R u114 Z2583 114)⟩,⟨⟨(R Z473 u66 66),Z3749,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1272,Z2017,Z2739⟩,⟨⟨(R u70 Z679 70),Z4028,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,(R Z2273 u107 107),Z2904⟩,⟨⟨(R u114 Z889 114),(R (R Z4131 u43 43) u107 107),(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 Z1631 96),Z2384,Z3296⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3569,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),Z1884,Z2624⟩,⟨⟨Z560,Z3787,Z560,Z560⟩,(R Z1320 u122 122),(R Z2059 u72 72),Z2806⟩,⟨⟨(R u71 Z726 71),Z4049,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1502 u32 32),Z2313,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z939 91),Z4155,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1673 65),(R Z2431 u107 107),Z3317⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3632,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u54 (R u6 Z1925 6) 54),Z2665⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1400 u27 27) u32 32),(R Z2112 u107 107),Z2834⟩,⟨⟨(R u96 Z777 96),Z4084,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1526,Z2336,(R u57 Z3116 57)⟩,⟨Z984,Z1721,Z2468,Z3372⟩⟩,⟨⟨⟨Z437,Z3684,Z437,Z437⟩,Z1216,(R u7 Z1977 7),(R u114 Z2686 114)⟩,⟨⟨(R u6 Z641 6),Z3881,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R Z2166 u122 122),Z2854⟩,⟨⟨(R u65 Z834 65),(R (R Z4113 u43 43) u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1572 91),Z2361,Z3231⟩,⟨Z1034,Z1775,(R u57 Z2503 57),Z3427⟩⟩⟩,⟨⟨⟨⟨Z141,Z3514,Z141,Z141⟩,(R u70 Z1089 70),Z1847,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u91 Z506 91),Z3756,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1291 u58 58),Z2028,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),Z2283,(R Z2909 u118 118)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,(R u96 Z1636 96),Z2396,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3583,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),Z1892,(R Z2641 u123 123)⟩,⟨⟨Z572,Z3816,Z572,Z572⟩,(R u91 Z1365 91),Z2064,Z2813⟩,⟨⟨(R u71 Z732 71),Z4055,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1511 96),(R Z2323 u125 125),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z953,Z4159,Z953,Z953⟩,(R u65 Z1681 65),Z2439,Z3321⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3642,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1187 u8 8) u32 32),(R u70 Z1944 70),(R u114 Z2674 114)⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,(R u91 Z1405 91),(R (R Z2140 u44 44) u58 58),Z2838⟩,⟨⟨(R u1 Z795 1),Z4088,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2341,(R u57 Z3123 57)⟩,⟨Z998,(R u114 Z1727 114),Z2476,Z3378⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3696,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2690⟩,⟨⟨(R u6 Z648 6),Z3885,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2261,Z2858⟩,⟨⟨Z847,Z4118,Z847,Z847⟩,(R u91 Z1578 91),Z2366,Z3245⟩,⟨Z1041,(R (R Z1796 u67 67) u107 107),(R u121 (R u114 Z2516 114) 121),Z3439⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3524,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1851,Z2595⟩,⟨⟨Z538,Z3760,Z538,Z538⟩,(R Z1295 u58 58),Z2038,(R u54 Z2756 54)⟩,⟨⟨(R u7 Z701 7),Z4039,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2299,(R u57 Z2926 57)⟩,⟨⟨Z925,Z4141,Z925,Z925⟩,(R u1 Z1644 1),Z2411,Z3304⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),Z1905,Z2647⟩,⟨⟨Z577,Z3826,Z577,Z577⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),Z2818⟩,⟨⟨Z746,Z4060,Z746,Z746⟩,Z1516,(R Z2328 u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z966,Z4163,Z966,Z966⟩,Z1687,(R Z2459 u64 64),Z3331⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3652,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1193,Z1958,Z2678⟩,⟨⟨Z619,Z3873,Z619,Z619⟩,(R u91 Z1409 91),Z2145,Z2843⟩,⟨⟨(R u1 Z806 1),Z4104,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1563 96),Z2346,Z3200⟩,⟨Z1002,(R u114 Z1736 114),Z2483,Z3385⟩⟩,⟨⟨⟨Z453,Z3710,Z453,Z453⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2698⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1450,Z2265,(R u54 Z2863 54)⟩,⟨⟨Z873,Z4122,Z873,Z873⟩,(R u96 Z1617 96),Z2371,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z1051 u69 69),Z1800,(R u121 Z2525 121),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,(R Z1825 u44 44),(R u114 Z2570 114)⟩,⟨⟨Z466,Z3737,Z466,Z466⟩,(R u121 Z1261 121),Z2005,(R u54 Z2710 54)⟩,⟨⟨(R u70 Z674 70),Z4024,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,(R Z2270 u107 107),Z2895⟩,⟨⟨Z882,(R (R Z4128 u43 43) u107 107),Z882,Z882⟩,(R u96 Z1628 96),Z2378,Z3293⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3564,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),Z1880,(R Z2618 u59 59)⟩,⟨⟨Z554,Z3773,Z554,Z554⟩,(R Z1317 u122 122),Z2049,(R u54 Z2768 54)⟩,⟨⟨(R u71 Z717 71),Z4045,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2307,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z933 91),Z4146,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u1 Z1655 1),Z2424,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3610,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),(R u54 (R u6 Z1921 6) 54),Z2656⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,Z1391,(R u121 Z2100 121),Z2824⟩,⟨⟨(R u96 Z771 96),(R (R Z4080 u43 43) u107 107),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1522 96),Z2333,(R u57 Z3110 57)⟩,⟨Z977,(R (R Z1716 u2 2) u50 50),Z2464,Z3341⟩⟩,⟨⟨⟨Z431,Z3663,Z431,Z431⟩,(R u96 Z1204 96),(R u7 Z1973 7),Z2683⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,(R u96 Z1414 96),Z2158,Z2849⟩,⟨⟨(R u65 Z828 65),Z4110,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1569 96),Z2358,(R (R Z3210 u118 118) u122 122)⟩,⟨Z1022,(R (R Z1768 u3 3) u43 43),Z2488,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u54 (R u6 Z1076 6) 54),Z1839,(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨Z474,Z3750,Z474,Z474⟩,Z1275,Z2019,Z2742⟩,⟨⟨Z682,Z4029,Z682,Z682⟩,Z1468,(R Z2274 u107 107),(R Z2906 u118 118)⟩,⟨⟨(R Z892 u66 66),Z4132,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u96 Z1632 96),Z2385,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3570,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),Z1886,Z2626⟩,⟨⟨Z562,Z3789,Z562,Z562⟩,(R Z1321 u122 122),(R Z2060 u72 72),Z2807⟩,⟨⟨(R u71 Z727 71),Z4051,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1508 96),Z2315,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z942 91),Z4156,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1675 65),(R Z2433 u107 107),Z3318⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3633,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1170,(R u70 Z1935 70),Z2666⟩,⟨⟨(R Z602 u5 5),Z3860,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 (R u91 Z1402 91) 96),Z2117,Z2835⟩,⟨⟨(R u96 Z781 96),Z4085,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1532,Z2337,(R u57 Z3117 57)⟩,⟨Z986,(R u114 Z1722 114),Z2470,Z3373⟩⟩,⟨⟨⟨Z440,Z3689,Z440,Z440⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R u114 Z2687 114)⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1418 96),(R Z2167 u122 122),Z2855⟩,⟨⟨(R u65 Z835 65),Z4114,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1573 91),Z2362,(R (R Z3232 u59 59) u64 64)⟩,⟨Z1035,Z1778,(R u57 Z2505 57),Z3433⟩⟩⟩,⟨⟨⟨⟨Z161,Z3517,Z161,Z161⟩,(R u70 Z1091 70),Z1848,(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u91 Z512 91),Z3757,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1292 u58 58),(R Z2033 u8 8),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4036,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),Z2287,Z2910⟩,⟨⟨Z911,Z4137,Z911,Z911⟩,(R u96 Z1637 96),Z2398,Z3301⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3585,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),Z1895,(R Z2642 u123 123)⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2070 57),Z2814⟩,⟨⟨Z735,Z4057,Z735,Z735⟩,Z1512,(R Z2325 u125 125),Z3095⟩,⟨⟨Z954,Z4160,Z954,Z954⟩,(R u65 Z1682 65),Z2450,Z3323⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3644,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1189 u8 8) u32 32),(R u70 Z1946 70),(R u114 Z2675 114)⟩,⟨⟨Z613,Z3864,Z613,Z613⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2141 u44 44) u58 58),Z2839⟩,⟨⟨(R u1 Z798 1),Z4089,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1555 u27 27) u32 32),Z2342,(R u57 Z3124 57)⟩,⟨Z999,Z1730,Z2478,Z3380⟩⟩,⟨⟨⟨Z448,Z3703,Z448,Z448⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1993 71),Z2691⟩,⟨⟨(R u6 Z650 6),Z3886,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1429,Z2262,Z2859⟩,⟨⟨Z856,Z4119,Z856,Z856⟩,(R u91 Z1579 91),Z2367,Z3247⟩,⟨Z1043,(R (R Z1797 u67 67) u107 107),(R u121 (R u114 Z2519 114) 121),Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3545,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1105 u118 118),Z1852,Z2607⟩,⟨⟨(R Z550 u44 44),Z3762,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1303,Z2039,(R u54 Z2757 54)⟩,⟨⟨(R u7 Z703 7),Z4040,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2301,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z926 91),Z4142,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1647 1),Z2412,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3595,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u6 Z1909 6),Z2652⟩,⟨⟨Z578,Z3829,Z578,Z578⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2083 57),Z2819⟩,⟨⟨Z752,Z4061,Z752,Z752⟩,Z1517,Z2329,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z967,Z4164,Z967,Z967⟩,Z1693,(R (R Z2460 u44 44) u64 64),Z3333⟩⟩,⟨⟨⟨Z417,Z3654,Z417,Z417⟩,(R u96 Z1194 96),(R u7 Z1965 7),Z2679⟩,⟨⟨Z622,Z3874,Z622,Z622⟩,(R u91 Z1410 91),Z2147,Z2844⟩,⟨⟨(R u1 Z811 1),Z4105,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1564 96),Z2348,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z1003,(R Z1741 u66 66),Z2484,Z3386⟩⟩,⟨⟨⟨Z457,Z3713,Z457,Z457⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2000 71),Z2700⟩,⟨⟨(R u70 Z667 70),Z4020,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1451,Z2266,(R Z2884 u64 64)⟩,⟨⟨(R u114 Z875 114),(R (R Z4123 u43 43) u107 107),(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 Z1622 96),Z2372,(R Z3262 u123 123)⟩,⟨(R Z1053 u69 69),(R Z1820 u44 44),(R u121 Z2528 121),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1063 6),Z1828,(R u114 Z2571 114)⟩,⟨⟨(R Z468 u66 66),Z3742,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1269,Z2011,Z2713⟩,⟨⟨(R u70 Z676 70),Z4026,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R Z2271 u107 107),Z2902⟩,⟨⟨(R u114 Z884 114),(R (R Z4129 u43 43) u107 107),(R u114 Z884 114),(R u114 Z884 114)⟩,(R u96 Z1629 96),Z2381,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3566,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1120 7),Z1881,(R Z2619 u59 59)⟩,⟨⟨Z557,Z3784,Z557,Z557⟩,(R Z1318 u122 122),Z2051,(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R u71 Z721 71),Z4046,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2309,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u91 Z935 91),Z4153,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u1 Z1656 1),(R Z2429 u107 107),(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3613,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2657⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,Z1395,(R u121 Z2107 121),Z2829⟩,⟨⟨Z772,Z4081,Z772,Z772⟩,(R u96 Z1523 96),Z2334,(R u57 Z3111 57)⟩,⟨Z980,(R (R Z1718 u2 2) u50 50),Z2465,Z3351⟩⟩,⟨⟨⟨Z433,Z3670,Z433,Z433⟩,(R u96 Z1207 96),(R u7 Z1974 7),(R u114 Z2684 114)⟩,⟨⟨(R u6 Z635 6),Z3879,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2161,Z2850⟩,⟨⟨(R u65 Z830 65),Z4111,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1570 96),Z2359,Z3211⟩,⟨(R Z1027 u5 5),(R Z1769 u3 3),(R u57 Z2499 57),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u54 (R u6 Z1077 6) 54),Z1842,(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z3752,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,Z1281,Z2022,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z686,Z4030,Z686,Z686⟩,Z1471,Z2276,(R Z2907 u118 118)⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,(R u96 Z1634 96),Z2390,Z3298⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3581,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1127 7),Z1889,Z2627⟩,⟨⟨Z566,Z3799,Z566,Z566⟩,(R u91 Z1353 91),(R Z2061 u72 72),Z2808⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1509 96),Z2317,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z947 u67 67),Z4157,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u65 Z1676 65),(R Z2434 u107 107),Z3319⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,(R u70 Z1938 70),Z2667⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,(R u91 Z1403 91),Z2124,Z2836⟩,⟨⟨(R u96 Z784 96),Z4086,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1534,Z2339,(R u57 Z3118 57)⟩,⟨Z990,Z1724,Z2472,Z3375⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3690,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1225 57),Z1979,(R u114 Z2688 114)⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1419 96),(R Z2168 u122 122),Z2856⟩,⟨⟨Z840,Z4115,Z840,Z840⟩,Z1575,Z2363,(R (R Z3233 u59 59) u64 64)⟩,⟨Z1037,Z1784,(R u57 Z2506 57),Z3434⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3519,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),Z1849,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3758,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1293 u58 58),(R Z2034 u8 8),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4037,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),Z2289,(R Z2911 u118 118)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4138,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u96 Z1638 96),(R Z2404 u43 43),Z3302⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3589,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R Z2644 u123 123)⟩,⟨⟨Z575,Z3823,Z575,Z575⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2072 57),Z2815⟩,⟨⟨Z739,Z4058,Z739,Z739⟩,Z1513,(R Z2326 u125 125),Z3098⟩,⟨⟨Z962,Z4161,Z962,Z962⟩,(R u65 Z1684 65),(R (R Z2456 u44 44) u64 64),Z3327⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3645,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1190,(R u70 Z1949 70),(R u114 Z2676 114)⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,(R u96 (R u91 Z1407 91) 96),(R Z2142 u58 58),Z2840⟩,⟨⟨(R u1 Z802 1),Z4102,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 (R u91 Z1561 91) 96),Z2343,Z3158⟩,⟨Z1000,(R u114 Z1731 114),Z2479,Z3382⟩⟩,⟨⟨⟨Z450,Z3707,Z450,Z450⟩,(R u121 Z1249 121),(R u71 Z1994 71),Z2692⟩,⟨⟨(R u6 Z651 6),Z4015,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,Z2263,(R u54 Z2860 54)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4120,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R u96 Z1615 96),Z2368,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1045,(R (R Z1798 u67 67) u107 107),(R u121 (R u114 Z2522 114) 121),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3546,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1110,(R Z1874 u5 5),(R Z2615 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3763,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1306,Z2043,(R u54 Z2761 54)⟩,⟨⟨(R u7 Z704 7),Z4042,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2303,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z928,Z4143,Z928,Z928⟩,(R u1 Z1649 1),Z2416,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3596,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2653⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,Z1375,(R Z2086 u43 43),Z2820⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4062,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u96 Z1518 96),Z2330,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z972,Z4165,Z972,Z972⟩,Z1695,(R (R Z2461 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨Z421,Z3656,Z421,Z421⟩,Z1196,(R u7 Z1967 7),Z2680⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,(R u91 Z1411 91),Z2148,Z2845⟩,⟨⟨(R u65 Z821 65),Z4107,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 (R u91 Z1565 91) 96),Z2351,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z1004,Z1746,Z2485,Z3388⟩⟩,⟨⟨⟨Z459,Z3715,Z459,Z459⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2002 71),(R u54 Z2704 54)⟩,⟨⟨(R u70 Z668 70),Z4021,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1453,Z2267,Z2890⟩,⟨⟨Z876,(R (R Z4124 u43 43) u107 107),Z876,Z876⟩,(R u96 Z1624 96),Z2374,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z1054 u69 69),Z1822,(R u121 Z2529 121),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3501,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u54 (R u6 Z1067 6) 54),Z1836,(R u114 Z2577 114)⟩,⟨⟨(R Z469 u66 66),Z3746,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1270,Z2016,Z2726⟩,⟨⟨(R u70 Z677 70),Z4027,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R Z2272 u107 107),Z2903⟩,⟨⟨(R u114 Z886 114),(R (R Z4130 u43 43) u107 107),(R u114 Z886 114),(R u114 Z886 114)⟩,(R u96 Z1630 96),Z2382,Z3295⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3568,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),Z1883,(R Z2620 u59 59)⟩,⟨⟨Z559,Z3786,Z559,Z559⟩,(R Z1319 u122 122),Z2054,(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u71 Z723 71),Z4047,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2311,Z3052⟩,⟨⟨Z937,Z4154,Z937,Z937⟩,(R u65 Z1670 65),(R Z2430 u107 107),Z3311⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3620,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,(R u54 (R u6 Z1924 6) 54),Z2664⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,(R (R Z1396 u27 27) u32 32),(R u121 Z2109 121),Z2833⟩,⟨⟨(R u96 Z775 96),Z4082,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1525,Z2335,(R u57 Z3112 57)⟩,⟨Z981,Z1720,Z2467,Z3353⟩⟩,⟨⟨⟨Z434,Z3680,Z434,Z434⟩,(R Z1212 u72 72),(R u7 Z1976 7),(R u114 Z2685 114)⟩,⟨⟨(R u6 Z638 6),Z3880,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R Z2164 u122 122),Z2853⟩,⟨⟨(R u65 Z832 65),Z4112,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1571 91),Z2360,Z3227⟩,⟨Z1032,Z1773,(R u57 Z2502 57),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3512,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1086 70),Z1846,(R (R u114 Z2590 114) u118 118)⟩,⟨⟨(R u91 Z503 91),Z3754,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1286,Z2025,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4031,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),Z2280,(R Z2908 u118 118)⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,(R u96 Z1635 96),Z2392,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3582,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),Z1890,Z2630⟩,⟨⟨Z569,Z3803,Z569,Z569⟩,(R u91 Z1356 91),(R Z2063 u72 72),Z2811⟩,⟨⟨(R u71 Z730 71),(R (R Z4053 u43 43) u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1510 96),Z2320,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,(R u65 Z1679 65),Z2435,Z3320⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1940 70),(R Z2668 u50 50)⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,(R u91 Z1404 91),(R (R Z2138 u44 44) u58 58),Z2837⟩,⟨⟨(R Z787 u72 72),Z4087,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1549,Z2340,(R u57 Z3122 57)⟩,⟨Z992,(R u114 Z1725 114),Z2475,Z3376⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3694,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1226 57),(R u71 Z1988 71),(R u114 Z2689 114)⟩,⟨⟨(R u6 Z647 6),Z3884,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1420 96),Z2260,Z2857⟩,⟨⟨Z845,Z4117,Z845,Z845⟩,Z1576,Z2365,(R (R Z3234 u59 59) u64 64)⟩,⟨Z1039,(R (R Z1794 u67 67) u107 107),(R Z2511 u50 50),Z3437⟩⟩⟩,⟨⟨⟨⟨Z187,Z3521,Z187,Z187⟩,(R u70 Z1097 70),Z1850,Z2594⟩,⟨⟨Z527,Z3759,Z527,Z527⟩,(R Z1294 u58 58),(R Z2035 u8 8),(R u54 Z2755 54)⟩,⟨⟨(R u7 Z700 7),(R (R Z4038 u43 43) u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),Z2297,(R u57 Z2924 57)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4139,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u96 Z1639 96),Z2410,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R Z1901 u69 69),(R Z2646 u123 123)⟩,⟨⟨Z576,Z3824,Z576,Z576⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2074 57),Z2817⟩,⟨⟨Z743,Z4059,Z743,Z743⟩,Z1514,(R Z2327 u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z965,Z4162,Z965,Z965⟩,(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64),Z3328⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3651,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1191 96),(R Z1952 u118 118),(R u114 Z2677 114)⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2143 u44 44) u58 58),Z2841⟩,⟨⟨(R u1 Z804 1),(R (R Z4103 u43 43) u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1562 96),Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨Z1001,(R u114 Z1733 114),Z2482,Z3384⟩⟩,⟨⟨⟨Z451,Z3708,Z451,Z451⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2693⟩,⟨⟨(R u70 Z661 70),Z4016,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,Z2264,(R u54 Z2862 54)⟩,⟨⟨Z872,Z4121,Z872,Z872⟩,(R u96 Z1616 96),Z2369,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1048,Z1799,(R u121 (R u114 Z2523 114) 121),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3550,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1113 7),(R Z1875 u5 5),(R Z2616 u59 59)⟩,⟨⟨(R Z552 u44 44),Z3767,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1309,Z2045,(R u54 Z2762 54)⟩,⟨⟨(R u7 Z706 7),Z4043,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2304,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z929 91),Z4144,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1650 1),Z2418,Z3307⟩⟩,⟨⟨⟨Z368,Z3602,Z368,Z368⟩,(R u71 Z1152 71),(R u54 (R u6 Z1915 6) 54),Z2654⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,Z1389,(R u121 Z2096 121),Z2821⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4078,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R u96 Z1519 96),Z2331,(R Z3104 u122 122)⟩,⟨⟨Z973,Z4166,Z973,Z973⟩,Z1698,Z2462,Z3337⟩⟩,⟨⟨⟨Z424,Z3658,Z424,Z424⟩,(R u96 Z1198 96),(R u7 Z1968 7),Z2681⟩,⟨⟨(R Z627 u69 69),Z3876,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1412 96),Z2150,Z2846⟩,⟨⟨(R u65 Z824 65),Z4108,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 (R u91 Z1566 91) 96),Z2356,(R (R Z3208 u118 118) u125 125)⟩,⟨Z1009,Z1749,Z2486,Z3390⟩⟩,⟨⟨⟨Z460,Z3733,Z460,Z460⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z2003 71),(R u54 Z2706 54)⟩,⟨⟨(R u70 Z670 70),(R (R Z4022 u43 43) u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1454,Z2268,Z2891⟩,⟨⟨(R u114 Z878 114),(R (R Z4126 u43 43) u107 107),(R u114 Z878 114),(R u114 Z878 114)⟩,(R u96 Z1626 96),Z2376,Z3291⟩,⟨(R Z1055 u69 69),(R Z1823 u44 44),(R u121 Z2531 121),Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438848 ok2438848)
