import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2473893 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 508967238281003088) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 16107044881) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 53332555816989)) (node (node (lf 1695879) (lf 8389361724) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 126458199326806) (lf 15906218149) (lf 15906218149)) (lf 13893165251) (lf 8302034753247350751392)) (node (node (lf 48932092846103) (lf 3162411) (lf 48932092846103) (lf 48932092846103)) (lf 252230719546621972) (lf 14832738507) (lf 135805189808295)) (node (node (lf 14966579351) (lf 15301640197) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 14832672917) (lf 68726792478797))) (node (node (node (lf 73733) (lf 141303419347121) (lf 73733) (lf 73733)) (node (lf 12416589961) (lf 16107044888) (lf 12416589961) (lf 12416589961)) (lf 106115691421881) (lf 15101305037)) (node (node (lf 5570207763) (lf 141304224686273) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 136354475212896) (lf 16040452267) (lf 16040452267)) (lf 15638143175) (lf 15772459235)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (lf 30239992635415) (lf 14027448519) (lf 15638257893)) (node (node (lf 1008911880453062800) (lf 1105944) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723839311931) (lf 122609976631447) (lf 130307900350669))) (node (node (node (lf 1630343) (lf 1859763) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 105565330604086) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 6376087583)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 138555109113976) (lf 16174686381) (lf 16174686381)) (lf 58829979623499) (lf 486445941139456036)) (node (node (lf 2214830101) (lf 3318163) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 132505178595533) (lf 2040041)) (node (node (lf 15235080355) (lf 15435874311) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 16711885015) (lf 9298240007367613317292))) (node (node (node (lf 1417373) (lf 66527433523256) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 1459208065340948484) (lf 53332555800657)) (node (node (lf 47832447049751) (lf 3178773) (lf 47832447049751) (lf 47832447049751)) (lf 12148170915) (lf 1053955576194228418) (lf 1062977070777794724)) (node (node (lf 8117414157133615939732) (lf 196613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622839) (lf 1761491) (lf 131407411962059)) (node (node (lf 15369347237) (lf 12482723857) (lf 15369347237) (lf 15369347237)) (lf 9298010295745849426076) (lf 414381199000682522) (lf 132507192090855)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 16912449553) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 68725987057693)) (node (node (lf 927837191354318982) (lf 141304224653501) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 138552827412566) (lf 3288719403) (lf 3288719403)) (lf 15503843527) (lf 9445746396616225063072)) (node (node (lf 3246879176145877778440) (lf 3326251) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103915996995733) (lf 15906513101) (lf 9076843046387410583718)) (node (node (lf 35736342749209) (lf 15704342533) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276699) (lf 120960373522580) (lf 62129722662957))) (node (node (node (lf 1122437) (lf 8892402629997261095088) (lf 1122437) (lf 1122437)) (node (lf 1044931881714614408) (lf 102266661453876) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 106115691389089) (lf 139103322218653)) (node (node (lf 3422773267) (lf 141303956119745) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027366537) (lf 15504007363)) (node (node (lf 102815008776339) (lf 3293515) (lf 102815008776339) (lf 102815008776339)) (lf 279253966913847318) (lf 14966972619) (lf 16712016103)) (node (node (lf 6644080675) (lf 12214919222) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 9076798002144061571222) (lf 139104396091621))) (node (node (node (lf 630801) (lf 16712130775) (lf 630801) (lf 630801)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 66524816023607) (lf 15101206733) (lf 59930565173291)) (node (node (lf 1351717) (lf 16107044871) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 1843417) (lf 7584211047))) (node (node (node (lf 253969) (lf 141303956185305) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 117660629778496) (lf 7315267629) (lf 7315267629)) (lf 13758931139) (lf 436900847076114464)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 5436448843) (lf 495453140528414790)) (node (node (lf 2080595991) (lf 12214255621) (lf 2080595991) (lf 2080595991)) (lf 16711688377) (lf 14698602707) (lf 1071986469458690250)) (node (node (lf 1368103) (lf 14362001425) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 121510733439131) (lf 132507192058031)))) (node (node (node (node (lf 1204359) (lf 141303419363561) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 12482723864) (lf 15637733541) (lf 15637733541)) (lf 864796144030826654) (lf 123709890977997)) (node (node (lf 1187977) (lf 140754468831420) (lf 1187977) (lf 1187977)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 50029859676187) (lf 3309873) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 62129454243941)) (node (node (lf 53330676293661) (lf 16643981317) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 47834326425623) (lf 68726792429613))) (node (node (node (lf 1105927) (lf 811091) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 1826911)) (node (node (lf 12013707411) (lf 1157563659344150720) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 131956831289446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1044953874766020804) (lf 8634112179769926238370)) (node (node (lf 837756402579759250) (lf 3244369) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 16040845519) (lf 16175145189)) (node (node (lf 3422904355) (lf 14362001415) (lf 3422904355) (lf 3422904355)) (lf 68723839311917) (lf 1777753) (lf 139104396091565))) (node (node (node (lf 630829) (lf 16577650871) (lf 630829) (lf 630829)) (node (lf 129205167022243) (lf 136351656640566) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 810733704834072708) (lf 3260685) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187603) (lf 120410282221763) (lf 125909316706469)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 8855446076609906966672) (lf 486447590205374506)) (node (node (lf 10773348923200854310916) (lf 16912449543) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139101174472877) (lf 1794139) (lf 7584210991))) (node (node (node (lf 647199) (lf 1153058410315186360) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 1876165) (lf 141302345490653)) (node (node (lf 963857191810515078) (lf 3277083) (lf 963857191810515078) (lf 963857191810515078)) (lf 1482805) (lf 5436448837) (lf 495453140528185382)) (node (node (lf 10805829787) (lf 12885426181) (lf 10805829787) (lf 10805829787)) (lf 33539064422427) (lf 14698569875) (lf 1071985919098699946)) (node (node (lf 10846928735012479320070) (lf 15033171985) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 4362592303) (lf 999920078253867210) (lf 1080995317913796782)))) (node (node (node (node (lf 1597587) (lf 132507191877809) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 15033171992) (lf 11879620745) (lf 11879620745)) (lf 292768064666533920) (lf 16980353243)) (node (node (lf 1204243) (lf 141304224751857) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 125359358771296) (lf 12819243183) (lf 12819243183)) (lf 15637995717) (lf 6913024035)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 6376005711) (lf 1621361844068098148)) (node (node (lf 123708011454621) (lf 139271) (lf 123708011454621) (lf 123708011454621)) (lf 855786745484361882) (lf 423386199232135190) (lf 139104396091627))) (node (node (node (lf 581639) (lf 2023651) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 53332690001999)) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 136355146301546) (lf 12953460911) (lf 12953460911)) (lf 1044953874766020744) (lf 59930162520101)) (node (node (lf 2214830107) (lf 3277139) (lf 2214830107) (lf 2214830107)) (lf 9076626847213796245654) (lf 12396644407632502292496) (lf 1908965)) (node (node (lf 12013838499) (lf 15033171975) (lf 12013838499) (lf 12013838499)) (lf 106115557187765) (lf 66526963769369) (lf 9298240007368016167084))) (node (node (node (lf 1679505) (lf 8121024600) (lf 1679505) (lf 1679505)) (node (lf 1053944578930204834) (lf 119859250413626) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235342531) (lf 1008928926708908190)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (lf 3959840803) (lf 129206509461699) (lf 1062977070778040516)) (node (node (lf 14832378013) (lf 139269) (lf 14832378013) (lf 14832378013)) (lf 12416639157) (lf 5839151123) (lf 131407546245291)) (node (node (lf 99517413499043) (lf 12080021521) (lf 99517413499043) (lf 99517413499043)) (lf 7084401006900703232156) (lf 50033349713947) (lf 7449960527))) (node (node (node (lf 1433745) (lf 2072701) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 141302345490593)) (node (node (lf 31337759301653) (lf 3162407) (lf 31337759301653) (lf 31337759301653)) (lf 33538661834773) (lf 7315497029) (lf 127008828350631)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 279255615845777434) (lf 14161584277) (lf 62129722712109)) (node (node (lf 15503515811) (lf 15435874321) (lf 15503515811) (lf 15503515811)) (lf 4228341791) (lf 999919527894007962) (lf 1974385))))) (node (node (node (node (node (lf 286727) (lf 508967238281003056) (lf 286727) (lf 286727)) (node (lf 127005338427555) (lf 16107315312) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 68725718605901)) (node (node (lf 1433759) (lf 68726725247036) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 128657222615126) (lf 15906349229) (lf 15906349229)) (lf 14430036163) (lf 9445746397716005191840)) (node (node (lf 48930482233365) (lf 3244331) (lf 48930482233365) (lf 48930482233365)) (lf 270245118056103956) (lf 15906480331) (lf 9076870068535266394310)) (node (node (lf 14966841503) (lf 15301910628) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 120960776290500) (lf 68726792478765))) (node (node (node (lf 172037) (lf 141303419314353) (lf 172037) (lf 172037)) (node (lf 15637881009) (lf 16643981336) (lf 15637881009) (lf 15637881009)) (lf 106115691421873) (lf 16980386013)) (node (node (lf 1812127763) (lf 141304224555201) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (lf 14564253833) (lf 15369789635)) (node (node (lf 102814874558611) (lf 3342663) (lf 102814874558611) (lf 102814874558611)) (lf 279253966913945638) (lf 14966989007) (lf 136905372803303)) (node (node (lf 1335331) (lf 12080021511) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 122609976533143) (lf 130307900350637))) (node (node (node (lf 1122313) (lf 1728691) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 117659958689846) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 6376054863)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 58829979639883) (lf 468429893160960036)) (node (node (lf 4093911069) (lf 3211625) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 15101206735) (lf 1925227)) (node (node (lf 12013887651) (lf 15436144742) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 15101272279) (lf 1957999))) (node (node (node (lf 1679517) (lf 141303956299993) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 53332555800609)) (node (node (lf 84022336846697872777953286) (lf 3227925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170899) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 1302559) (lf 1089560) (lf 1302559) (lf 1302559)) (lf 12953526453) (lf 1794259) (lf 131407411962027)) (node (node (lf 15369412773) (lf 12483436602) (lf 15369412773) (lf 15369412773)) (lf 9298023808193998979228) (lf 423388398255423514) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 141303419363565) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 16912621692) (lf 11879637157) (lf 11879637157)) (lf 864796144299327662) (lf 12839366271999406604316)) (node (node (lf 270353) (lf 141304224522429) (lf 270353) (lf 270353)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 15503909063) (lf 1859683)) (node (node (lf 3246879176145877762056) (lf 3178801) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 99517816152213) (lf 14832738501) (lf 9076870068535266164902)) (node (node (lf 53328528793625) (lf 15704563818) (lf 53328528793625) (lf 53328528793625)) (lf 105015911211163) (lf 120960776175764) (lf 68727060930637))) (node (node (node (lf 1220741) (lf 9445818464107209818288) (lf 1220741) (lf 1220741)) (node (lf 1044936279761125512) (lf 105565196386356) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 141300197744825) (lf 16980353229)) (node (node (lf 5570256915) (lf 141303419248833) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (lf 15638143173) (lf 15504007331)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (lf 279253416822489110) (lf 16040714443) (lf 16712016103)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 9076770979996205891734) (lf 132507057823949))) (node (node (node (lf 368645) (lf 16712130743) (lf 368645) (lf 368645)) (node (lf 102816082649251) (lf 126456051843126) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 123710025195679)) (node (node (lf 10537312403) (lf 3178765) (lf 10537312403) (lf 10537312403)) (lf 3691421747) (lf 113813212455107) (lf 128108474425509)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 66524279136281) (lf 16174948557) (lf 59930564976683)) (node (node (lf 55528894275619) (lf 16107233392) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 16711950553) (lf 62129856897103))) (node (node (node (lf 385041) (lf 141303956185273) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 15369543875) (lf 436900846807679008)) (node (node (lf 118209782145171) (lf 3162395) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 5167996997) (lf 495453140528414758)) (node (node (lf 4228112411) (lf 12214902838) (lf 4228112411) (lf 4228112411)) (lf 1116998273120780468) (lf 14430134467) (lf 1071986469458690218)) (node (node (lf 56628003266595) (lf 14362484822) (lf 56628003266595) (lf 56628003266595)) (lf 35738356211759) (lf 121510733373595) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 132507192074417) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 12885426200) (lf 12416589991) (lf 12416589991)) (lf 860289795624386718) (lf 139103322218715)) (node (node (lf 1319057) (lf 140754468700348) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 1695823) (lf 66527500755045)) (node (node (lf 53330676293657) (lf 16644087928) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 423386749323591750) (lf 110016382146554406048989228))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 14161191059) (lf 1157563658807279808) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 136354877866086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 972891882010476680) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3293521) (lf 981871590655615122) (lf 981871590655615122)) (lf 7010591510958326464662) (lf 1712209) (lf 16175145189)) (node (node (lf 3615787041520735256611) (lf 14362402902) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311901) (lf 66526963769431) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 1117028512710705334) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 138550679928886) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235326147) (lf 122610245099679)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 66524816023577) (lf 1728595) (lf 495454789460115498)) (node (node (lf 11611185315) (lf 16912539772) (lf 11611185315) (lf 11611185315)) (lf 139101174472861) (lf 51133398278219) (lf 7449960551))) (node (node (node (lf 647215) (lf 1153058410315055288) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 128655746220096) (lf 11611234469) (lf 11611234469)) (lf 15369609413) (lf 141302345490649)) (node (node (lf 963870385950048390) (lf 3178789) (lf 963870385950048390) (lf 963870385950048390)) (lf 33538930286643) (lf 6241787981) (lf 495452590436827174)) (node (node (lf 10805829783) (lf 12885991488) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 14564352149) (lf 1941613)) (node (node (lf 10847144907794593103878) (lf 15033573472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4362592287) (lf 999920078253867162) (lf 1080995317913600174)))) (node (node (node (node (lf 1597603) (lf 141303419347177) (lf 1597603) (lf 1597603)) (node (lf 15637815461) (lf 15301640216) (lf 15637815461) (lf 15637815461)) (lf 292768064666468384) (lf 14832853149)) (node (node (lf 1543675923) (lf 141304224751841) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (lf 13356277897) (lf 7181459523)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 5302214727) (lf 132506789404901)) (node (node (lf 864779649745649808) (lf 1105937) (lf 864779649745649808) (lf 864779649745649808)) (lf 1548349) (lf 122610110881991) (lf 132507057873101))) (node (node (node (lf 1122439) (lf 2023635) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 136351522422836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 6510338135)) (node (node (lf 12013756563) (lf 3195139) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 138554169589866) (lf 16174686383) (lf 16174686383)) (lf 1044953874766004360) (lf 59930430971941)) (node (node (lf 1946378261) (lf 3227993) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651826838) (lf 12396716465226540220432) (lf 16712081641)) (node (node (lf 15235063971) (lf 15033491552) (lf 15235063971) (lf 15235063971)) (lf 106115557187757) (lf 1549304248486510616) (lf 8855504637150434525356))) (node (node (node (lf 1286277) (lf 8121024568) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235375299) (lf 1008928926440472734)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 129207314800843) (lf 1062977070778040484)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 6107586627) (lf 130307900334283)) (node (node (lf 125905692565667) (lf 12080783412) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697964) (lf 423388948615282762) (lf 7449960495))) (node (node (node (lf 1695889) (lf 68726792364093) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 141302345474265)) (node (node (lf 48929945346069) (lf 3211559) (lf 48929945346069) (lf 48929945346069)) (lf 33538930286629) (lf 7315628109) (lf 135805726941383)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 14832836805) (lf 68726792478821)) (node (node (lf 12282355879) (lf 15436226662) (lf 12282355879) (lf 12282355879)) (lf 4228309023) (lf 1810525) (lf 62129722695729))))) (node (node (node (node (node (lf 286739) (lf 508967238280806448) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 16643981329) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 68725718605853)) (node (node (lf 1695903) (lf 68726725247036) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 131955757547606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503777987) (lf 9445746397716005126304)) (node (node (lf 48932092846101) (lf 3260715) (lf 48932092846101) (lf 48932092846101)) (lf 270246767524872212) (lf 14027432133) (lf 9076870068535266394278)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 120960776290452) (lf 68727060930661))) (node (node (node (lf 303109) (lf 9445818464107210014928) (lf 303109) (lf 303109)) (node (lf 828759099600830600) (lf 16912449560) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691421857) (lf 15101304989)) (node (node (lf 3422740499) (lf 141303956250849) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (lf 14564335813) (lf 15369789603)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945622) (lf 16040730831) (lf 16175145191)) (node (node (lf 2617548835) (lf 12080701492) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 9076798002144061571270) (lf 139104127639757))) (node (node (node (lf 237585) (lf 135255098540210) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 119858981978166) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 6376054815)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 16174817457) (lf 58829979607107) (lf 486444291670442020)) (node (node (lf 6241394717) (lf 3228009) (lf 6241394717) (lf 6241394717)) (lf 66524279136309) (lf 16174948559) (lf 61030211084363)) (node (node (lf 15235113123) (lf 15704342535) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 136904298930391) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 136905775456441) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 1614019) (lf 436900847076180048)) (node (node (lf 84023517438318590189256710) (lf 3277077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550856883) (lf 1053962173398212802) (lf 57731273252903)) (node (node (lf 2214846491) (lf 12080021509) (lf 2214846491) (lf 2214846491)) (lf 136902151184565) (lf 1728707) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 12885426193) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 122610379350219) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 132507192107217) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 12080021528) (lf 12416508069) (lf 12416508069)) (lf 864796144299327646) (lf 12839492372788972978204)) (node (node (lf 401425) (lf 139104127525053) (lf 401425) (lf 401425)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 15906480325) (lf 9076870067985174806694)) (node (node (lf 53330676293663) (lf 16107044869) (lf 53330676293663) (lf 53330676293663)) (lf 102816351084699) (lf 1761367) (lf 68727060930605))) (node (node (node (lf 1351813) (lf 9445818464106941382832) (lf 1351813) (lf 1351813)) (node (lf 1044936280432230536) (lf 117659824472116) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 141300197744801) (lf 16980353181)) (node (node (lf 10134659219) (lf 1157563659344281824) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 138553766936676) (lf 62126769446959) (lf 62126769446959)) (lf 14564237449) (lf 15772442819)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091735) (lf 14966972615) (lf 1908967)) (node (node (lf 3422871587) (lf 12885426183) (lf 3422871587) (lf 3422871587)) (lf 35738221977629) (lf 9076798002144061472918) (lf 132507057823917))) (node (node (node (lf 630789) (lf 16577781975) (lf 630789) (lf 630789)) (node (lf 129204361715875) (lf 128655075131446) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 123710025162959)) (node (node (lf 12147925139) (lf 3195149) (lf 12147925139) (lf 12147925139)) (lf 3959857203) (lf 120410416455883) (lf 130307497681093)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 132506252353741) (lf 495455339820105802)) (node (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 2040025) (lf 62129856897071))) (node (node (node (lf 647185) (lf 141303956054201) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 1679557) (lf 436899747296051232)) (node (node (lf 118209782210711) (lf 3195163) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 6241755211) (lf 4058752127208773959718)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 14430134419) (lf 1071986469458493610)) (node (node (lf 56628540137507) (lf 14630469649) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 122610245066955) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 141303419363537) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 14362001432) (lf 12416508041) (lf 12416508041)) (lf 1581121) (lf 123709890977949)) (node (node (lf 1450129) (lf 139104060407996) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 50031738740763) (lf 3309881) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 5436465227) (lf 66528037642343)) (node (node (lf 123705863954589) (lf 16912449541) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 423386749323591702) (lf 110016824881924623227781164))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 58827026554915) (lf 126455917625396) (lf 58827026554915) (lf 58827026554915)) (lf 7121298999747529801888) (lf 6510338139)) (node (node (lf 10403111059) (lf 1157561459784024256) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 138553901154406) (lf 11879702701) (lf 11879702701)) (lf 1044949476048404616) (lf 59930430972003)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653869361651925158) (lf 62128917192783) (lf 16712016101)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 53332287348761) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 2039929) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 105565599039546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 1008928926708973774)) (node (node (lf 30238247673875) (lf 3326221) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 129207314784459) (lf 128108474179749)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 11511308769138242387992) (lf 6107619411) (lf 131407546245347)) (node (node (lf 12148056227) (lf 196625) (lf 12148056227) (lf 12148056227)) (lf 139100905971885) (lf 51133398278171) (lf 61030076833871))) (node (node (node (lf 9961593105864873607174) (lf 1121531562716496056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 131954281152576) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 141302345490641)) (node (node (lf 963870386419851398) (lf 3227941) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339638579237) (lf 7315529805) (lf 131407143526599)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 14832787653) (lf 62129722712165)) (node (node (lf 11745419427) (lf 15301640209) (lf 11745419427) (lf 11745419427)) (lf 4228341815) (lf 999920078253801626) (lf 1080995317645164718)))) (node (node (node (node (lf 873787397950718084) (lf 132507057856689) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416491657) (lf 15435874328) (lf 12416491657) (lf 12416491657)) (lf 292768064398032928) (lf 139103053766861)) (node (node (lf 1812111379) (lf 141304224751809) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 128657893703776) (lf 11745452199) (lf 11745452199)) (lf 14564335815) (lf 7181459491)) (node (node (lf 87421711769747) (lf 3342661) (lf 87421711769747) (lf 87421711769747)) (lf 31339772698647) (lf 4058707078566841499718) (lf 136904835916005)) (node (node (lf 1008894837821505680) (lf 1187975) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026805) (lf 135804653084887) (lf 132507057873069))) (node (node (node (lf 1237127) (lf 2023603) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 6376087639)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 57731139018789)) (node (node (lf 4093878299) (lf 3277149) (lf 4093878299) (lf 4093878299)) (lf 9076653868811560468630) (lf 12396716473473078755344) (lf 16712081641)) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 15101272279) (lf 9298240007368015970476))) (node (node (node (lf 1417349) (lf 8120893496) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 8338874188302428700867) (lf 1004422578034032798)) (node (node (lf 47832447000599) (lf 3293455) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 129207314768067) (lf 1044961022799544484)) (node (node (lf 14832345237) (lf 1089553) (lf 14832345237) (lf 14832345237)) (lf 12953526455) (lf 6107586579) (lf 130307900334251)) (node (node (lf 125906229436579) (lf 12214255633) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697948) (lf 423388948615282714) (lf 7449927759))) (node (node (node (lf 1302663) (lf 8389492828) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 123159664394326) (lf 15906250925) (lf 15906250925)) (lf 12027664488512300269574) (lf 141302345441441)) (node (node (lf 31338296188951) (lf 3227943) (lf 31338296188951) (lf 31338296188951)) (lf 270246767524986916) (lf 14027432139) (lf 135805726941351)) (node (node (lf 14966579355) (lf 15033171973) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 14832836757) (lf 59930565189709)) (node (node (lf 15503581351) (lf 15704342545) (lf 15503581351) (lf 15503581351)) (lf 106115691405495) (lf 53332555817037) (lf 62129722499121))))) (node (node (node (node (node (lf 548899) (lf 508967238012370992) (lf 548899) (lf 548899)) (node (lf 127005875364007) (lf 16644186232) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 68725987057741)) (node (node (lf 1695919) (lf 141304224653533) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (lf 14430101703) (lf 9445746397715736690848)) (node (node (lf 3246879172297385738248) (lf 3309867) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 101716973740181) (lf 14832771277) (lf 8781695141208057757862)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 118761350267028) (lf 62129722662989))) (node (node (node (lf 565253) (lf 9445818464107210014896) (lf 565253) (lf 565253)) (node (lf 1044936280432230564) (lf 100067638165556) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 141300197744829) (lf 139103322218701)) (node (node (lf 5570224147) (lf 141303956250817) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (lf 15638077637) (lf 15772475619)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (lf 252231819058266134) (lf 13893198023) (lf 16175145191)) (node (node (lf 2885984291) (lf 12214255623) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 8191327264458147414166) (lf 139104127639725))) (node (node (node (lf 368657) (lf 16712130791) (lf 368657) (lf 368657)) (node (lf 129204227498147) (lf 123157516910646) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 10182728842672787832836) (lf 3326211) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8855301943827497320592) (lf 12175256455500821782594) (lf 486445941139210276)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 132506252353743) (lf 61030211084331)) (node (node (lf 8338730055520019054755) (lf 15704580202) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 16711885015) (lf 7584211051))) (node (node (node (lf 918828892453732484) (lf 136905775325369) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 15369543875) (lf 436900847076180000)) (node (node (lf 100615985488019) (lf 3211543) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 1679437) (lf 56631493189671)) (node (node (lf 2214846487) (lf 12080685108) (lf 2214846487) (lf 2214846487)) (lf 16711622837) (lf 1728659) (lf 129207851638955)) (node (node (lf 8412526040113556504708) (lf 12886089792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244535) (lf 122610379350171) (lf 132507192058063)))) (node (node (node (node (lf 1597573) (lf 132507192107185) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 12214255640) (lf 11208532105) (lf 11208532105)) (lf 864796144299262110) (lf 15101305051)) (node (node (lf 663569) (lf 140754468831452) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 32437673631771) (lf 3244337) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 15906611405) (lf 1908841)) (node (node (lf 35736342732825) (lf 16107217008) (lf 35736342732825) (lf 35736342732825)) (lf 7010609527555859234970) (lf 48934106587159) (lf 68726792429645))) (node (node (node (lf 1613957) (lf 9445818463007429755056) (lf 1613957) (lf 1613957)) (node (lf 1044936280432214152) (lf 119858847760436) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 106115557171361) (lf 9298167940976811278492)) (node (node (lf 10403094675) (lf 1157563659344281792) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 128658296356966) (lf 62126769446957) (lf 62126769446957)) (lf 15637979273) (lf 15772442787)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841239) (lf 16040714439) (lf 136905372803301)) (node (node (lf 6644097059) (lf 12886007872) (lf 6644097059) (lf 6644097059)) (lf 68723839311925) (lf 9076798001593970114710) (lf 139104396091597))) (node (node (node (lf 368669) (lf 16577781943) (lf 368669) (lf 368669)) (node (lf 129205167055019) (lf 131953610063926) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 123710025162911)) (node (node (lf 12147990677) (lf 3244301) (lf 12147990677) (lf 12147990677)) (lf 3557187619) (lf 129206509478091) (lf 130307497681061)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 16175079633) (lf 495455339820105770)) (node (node (lf 10773132750418740527108) (lf 16644104312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139101174472885) (lf 16711950553) (lf 7584211023))) (node (node (node (lf 385055) (lf 1153058410315186392) (lf 385055) (lf 385055)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 15369609413) (lf 123710025212121)) (node (node (lf 819742003734659206) (lf 3244315) (lf 819742003734659206) (lf 819742003734659206)) (lf 6863008549520194945170) (lf 7315497035) (lf 468430992672604198)) (node (node (lf 3468267126628559306774) (lf 12483338298) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 33539064487979) (lf 14698569923) (lf 1062978719843958954)) (node (node (lf 56628540203047) (lf 14630920282) (lf 56628540203047) (lf 56628540203047)) (lf 4362592311) (lf 122610245001371) (lf 1080995317913796814)))) (node (node (node (node (lf 1335443) (lf 141303419363505) (lf 1335443) (lf 1335443)) (node (lf 15637880999) (lf 14630469656) (lf 15637880999) (lf 15637880999)) (lf 292768064666533936) (lf 14832853197)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 14027382981) (lf 6913024067)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 5436465223) (lf 66528037642341)) (node (node (lf 123708011454623) (lf 16912523388) (lf 123708011454623) (lf 123708011454623)) (lf 846779546229620890) (lf 423386749323493398) (lf 132507057873125))) (node (node (node (lf 319495) (lf 6577340466) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 12013723795) (lf 3162371) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 131957099724906) (lf 132503030849709) (lf 132503030849709)) (lf 1044953874094915720) (lf 57731139264549)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 62128917192781) (lf 16712016101)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 66526426882073) (lf 9298240007368016167116))) (node (node (node (lf 1417361) (lf 66527500640313) (lf 1417361) (lf 1417361)) (node (lf 1053944579064430763) (lf 117660227125306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161600707) (lf 1008928926708973726)) (node (node (lf 47830433718291) (lf 3162383) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 5839151171) (lf 131407546245323)) (node (node (lf 15369281699) (lf 1187864) (lf 15369281699) (lf 15369281699)) (lf 139100905971869) (lf 51133398212635) (lf 61030076833839))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 47834057990211) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3309861) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 6241755205) (lf 131407143526567)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 270248416591036442) (lf 14832787605) (lf 68727060930667)) (node (node (lf 12282290339) (lf 15302008932) (lf 12282290339) (lf 12282290339)) (lf 4228341807) (lf 990912328639266970) (lf 1076488969238724782)))) (node (node (node (node (lf 1089541) (lf 141303419347153) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 15704342552) (lf 15637880997) (lf 15637880997)) (lf 292766964886405152) (lf 139103053766813)) (node (node (lf 3422724115) (lf 141304224686305) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 131956428636256) (lf 12819226795) (lf 12819226795)) (lf 14027382921) (lf 15504023779)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (lf 34638307680279) (lf 14027448523) (lf 15638257893)) (node (node (lf 1008911880453079184) (lf 196615) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 35738222026781) (lf 122610110881943) (lf 139104127639781))) (node (node (node (lf 1368199) (lf 1859795) (lf 1368199) (lf 1368199)) (node (lf 10994736881380318609451) (lf 102266795671606) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602263833815416992) (lf 52232909938719)) (node (node (lf 7748434236364146507923) (lf 3227907) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 138554572243056) (lf 12953460909) (lf 12953460909)) (lf 50033081294923) (lf 486445941139456068)) (node (node (lf 6241361947) (lf 3342685) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14027448525) (lf 1974505)) (node (node (lf 12013854883) (lf 15301927012) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 1777879) (lf 9298226494919463764140))) (node (node (node (lf 1679493) (lf 66527433523256) (lf 1679493) (lf 1679493)) (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 1613893) (lf 1843297)) (node (node (lf 47832446984211) (lf 3326223) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 981897982156300482) (lf 1062975421309026468)) (node (node (lf 14832607389) (lf 1187973) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 12470404365078690807826) (lf 130307900137643)) (node (node (lf 12148121765) (lf 12215001142) (lf 12148121765) (lf 12148121765)) (lf 9298023808194401632412) (lf 423388948615217178) (lf 7449927727))) (node (node (node (lf 1433735) (lf 8389492796) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 12027736546106338197510) (lf 9445746397716005191888)) (node (node (lf 48930482233367) (lf 3309863) (lf 48930482233367) (lf 48930482233367)) (lf 270246767524986900) (lf 13758980293) (lf 131407143297191)) (node (node (lf 12819095703) (lf 15033475168) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 14564237461) (lf 59930565189677)) (node (node (lf 15503646887) (lf 15704662122) (lf 15503646887) (lf 15503646887)) (lf 106115691405487) (lf 68725987057755) (lf 62129454063665))))))
set_option maxRecDepth 524288 in
private def p2473893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261400f8b8f131a153c15e885b0e1e1c4c41789810f561eb45c2819900cd14f606985b912fa0404455898d17e62e3a026cb6d1322034c4ba85b912fa158408080ff0b62256c4aa8bef17c22f544ca804d12d221445a785a90a5a193c04481fb08322e0c1d78964809b034c2dc810101fe16c406c8ba312fa15844ad8955009a25644a98b4f0b522fc423a852d091618c4323864f121624444c28979011222e4462828711ae24cc03a87dd0832216c57083af0e2614f44b289810a3a2fb426186a113112fbe4ba856101a6256c4aa83e507de0fa44b4896d10a20b945a785a9067a14b432781fb01112f864c885b912fa16c45f7896910a22f825d1c839109a261442d8bed17452db65b6896912ea21242d88c2986c22efa5b6c97502022db45d1cba312c92db642485b1004e00945bd870f0e6e1cac4c08b6d1309309641c884f130a0cfc6124c278ee621fa612c95b003e30241e688590e1e1c4c38a8981131a078c59a4c2388e21b625b9c85912b6007c38787150e262dcc4c6898107960f34211854500ce30863d5882e983f1ebc6014c1d983a20e4427898517da216260ecb991706109c0ff8c091309306e3e48c198d1a1ba260bc68d0ddd30564258b9298271a343e487110dd52f1e1fe8bc6981f07fc3824bbb81ba25a40698025004616c42db85b5020226444be884b182222a444d8c0f12e226541f28bb917753046425836110e5303e454889b12e2265420c83af173a2592606c487169d302e2458702981321645b9c70f0e262dca603c2a3011130162ff866697fb1c8c4374bdb86b621ca5c7cbdb169d2dd62d881e917fa26442dc897d180a21344c28b7515c22e3a602c56103d2256c4aa8b4f0b5214b4245864f130a022415c8b75804a008c42d83010e1e1c4c4b28b7513012ff62d88bfc98071ec40334c0186460b2c5ffc85b17da25925fec84917f70da44394bf98e822fde1b4887497eb212459e4bf3909a21244c289910b7225f44558ae113192fc62b0895b12aa012c4ac8b4f0b5214b4245864f130a0224143841d15c20aca5f7cba312ca2f8441c884d130a216c5f6c70f0e262b544c04beb88e21b725f4c7d30de52f9e3108be588da160a5f1c2d306452f862b08027004a2d3c2d4848b0ce226142c1847113021c4c5b64bdf90922f763a0886e97b7122c570898497b3242c475c94f11d52f5e1cd841897ab16c44ad801f0b7225f42b086230b0616142368893111e056c141806697a7008c010810a97a3060c20848ed92a223b25e7c2e5077e0e4a5e6c35f07fa25b44538427131a00945a3896505ba2d2c188802503fe078c4c289810f0a1c445a04bcb858a10f25e4c3c507252f1e1728336978b0c3c36f4bbb977625925e1c02500462eea5e0c84b0b962efe3a08874977b11cc0334bbb875e0c125dcc84b05ba0d6c19b4bb7874222025dac4690b052ece3da80669763120c2d54baf8e562eb61b48870975718ac4474ba9915221ba5d3c5c110e52e962e3886e9747009401182cb06012e861b48b9f8e822dfa5cec74116f52e6e31885a897330b741ab8336972f0b1421f4b95890a2bd25c9c74110e12e46012802306092e3e162898c971b0da45c5c2c504592e262e28b48970f0f440334b8592b6255400f85c30a9e22ac41686870d1220bc326864f0f561eb40448067054e057c21d4b8385ba0d6419c4b8188ea16aa5bfc84916fb171c43a4b7b86ce21d25bcc69516ef1f4c3744b7586c6078c1134b7396e626025b8c68d16e12dce4aa801f03c60c4442082e305c21b74233801c96e3009c01286c296df17fc4404b6d8d1a1b0a5b5c5cb10dd2da64aa801f16cf0ba4173801c91fb253447e4b6586be21c25b1c2cd16c30094011830096bf122c5a74b5d88ea2d3a5adc47109752d663cf889096af17344374b5589161c225a9c695106d2d361ab8b4c96a311d43744b4f8ac216fc2d54b4d879e10fa5a5c2dd10960d6c19c4b49914a21ba482c8f1129624125a3c2cd074a0bf25a2c6970aae20da5a1c50b00cd2d0634686c0967f03342c24b1f8a022c7a59ec5610b8216a259dc2cb05fe106407b832496730a2411d4b37924a253c48c4b358dba1b6c28687ad00cd2c8e2978b22966709443b84b318d1e1dd43a74b2f83f22cb6395870896571f843b84b29908e2112593c68f0ef61d32592c77b15e12c8e153808896431aac00e4b1f8a06223a58ec843070617ca58dc0e101be2c660f681ef15d72bac0044b1781820c0258ac15f07252c4e1c981830be52c4609785f2961f03741924afb8012073457d4b0d8c3a019a585c3c915f12c2617582ed00392c1e3b587710506140c03348d991b2233602988bd917a2332582c7c50dd52c0e45b800896031ab426e876e95ff1ab4357801c95fb002457dc053116e253c4654af98f4e1e940334af785be0ee41c94af5908220f456e4af38f0a2bc61d7887e95df122c2d24aed8902135e26b845c95d701d445d895111b12ba646c807495cf114c228876895cb216442e8715069229d2571c1f90e112b8638a885a95bf122c56ec1ff0e112b6e38b885a95b30d2442e4ad78e2a216256ac47115a7078c36e4ad1946a1c5451c4acf869e2902566c4710b052b2e5648a41069e289a564c345069228aa563cac515562acc3888abc958b2b14552871515512b16389871715612b0e53f85b31531) (q (ReplayFast.packedGroup 6 0x338e03d80770c32188c32c4ce18b7e158404b8091133a257c2458b5f096603ac232801d16420b9c4224cdf8f8a1a543744cdd99aa275a5c0c0d31701336e16582fc99b30b941c84cd38182334a66bc0cd062d33562dc8c9299a7117c2c34cd199662112667c7630731333604b8095105a221c4144ccb8e762e964248ba499931c5c42c4b5196a212ca663c36110e933163b986be9987122c4fd4cc18696275a65fc9fb197b025c048848b0e52171c25c4cbb8326199a65cc2cb106d32de394886e996b1e643fb4b4d812a024c5a64cb3802e00643584b21933a257c3548b2099630d4c4eb4caf87362202656c47509652f6e4258bda995703742ca4ca9812a02441b08c3e994f1a3c3ba86c0994b0d8419c4c5198a2275a64fc39b1129314635e85b118a2327c6324ca386ce21c2650c63b0cc9327e4ff868f0d821c3c64ec71313f62174629c09501220cfc1a58c52993708143864c99840a1c2264bc613112532563dd889498a316c44ff877b0eea282c5018c511132228450389e719270d4c42e4c9189c217e2628c77313fe1dd45018097012a01ec03c8c50991f0b2c3764c8d81ba275a645c2d30649322604a809106c208ba643c71310b13216387885899070cfc42e4c818aae22e263fc0dd07ce0c9263ec89f111d3146628882b0e4a1fda63dc89f112d31e63b9889498ef064c63ac3e9083131ce17082e3003931c62e389ea98a3025c04a87730eea3142637c77b10fd317616988368d7b1af463246ed87de0c8a35ec6ed13f607244ff809501221af462e822f067e31b62d8885c98cf1a3c3ba87170d7d3176347870f0e4e1afc3ba8a0292a3002447d88bb92a222ea626c19111b3236403a46bd8b621af442c46ed93fe1a3c3768a030eea1c440e485b10d7e313422f86e3012e0254048807b00f226742e38741045208bc25a836118b921a616583248ddb07242d88c670dda21a44368c4c98d71d4c3a784ef098d21a62d88095012208bc4348c4d90b2281a376c6e3012e025403d807918ce1bb43b98c4c98d3031417f4c678e2631962e68a068ddb07244ff868f0d7e117c3764c638fa61baa630c1930cd5317e1ce84188ddb025c04a80910e7e20b411484b50f8607a423a86ec98bb082400d849498b70d3c166839d05f9316639687029197232c0294c57812e0254387871718a131564148a0298a708b40ff89de960716c442c48b991722c0a628c82f1405313e1d78880989b1fdc4154c4b846608e42ee85db0226045c26284c115f9312634789258ef61afa1eec94f12490f6e1ee806107b5311e2b185f2975722846228b870f5e2eaa622c893112218b460f4c43873610fa610c54d1841310605b80ee987f07fc1164b8787a62e1a101c2030e1130f63f482030e0930ee1ae833498731fe42458ac6986730cc61bc6270f66223a619cbb3186530d60cc86290d0530ce44788910c522e1a618cb1f09bd2f7e2498bde985f1fa44164c2d94fe1c445404c2b80ae016404b87bf105d30964c38983183b1a7c36e4c1187a6224a604c88f11220f44586c61f1619300e1e78312980312243814bff907e161a5fcc64d0cfd2fce0ac850f18052fc6162843697df119c36e4bed869e21725f0c4870b552f7e3f38702970b26243bd898096e709fc03348df809a258218fc74110ed0136069804d063e264446f80dd12d22e141a8835312ca25c44adc33f184a256c4aa8b83173207ec0ff84050112261460e8b7297ab033c0f280670f6618ac44a4bd383c62f3639986da979717242c24bc38d42211246fc04d063e264446f8bc186a2217246fc31f1322237c4b48bc112e2034c4b2897510a22e644ad8955080a100c04482dd06ae0ce402681ff130a2dcc2138c08970b0c7c5c2899097830c7c4c8835317092eee1b18bca972f0d8c5cb4ba38e2a21825c7c2df07720c425c2c04d10b92d8e1b182c50869237e18f8991009a23261a5885c864301d446488de863f0c7c06e896916c60c825bac84b10e52db61d2837496c7173419f884b10ea1c3c395873712db26145b88980918b2d8c4b64321863e03744b480d3009a0c844628b6d12e20d7c60a4b6d97a6064c2e5897c92b3155431985dc918b30444b4432192d20c844be88a9113625c44ca8bc312ca0d6c5e0432192d2212c190886d17a6064c4b8889d178e26544b688c512ca2f345cc432192d2212c5e9819312e222741af8995178e25b44628965064221d2462c025168d14f6420876a86430d7c4258b9916960b74213821106210c7e4ba831f0b8e0cfc4248bbe863f25d42e3897517be25d42e38975063e25c44248bf8863f25d42e3831e8217064c085431f92ea212402680d30ac22cf42d58561004e0094011802109162614085819312fa226c4528671132a26342c1847113021a343c286c4809b03fc5dd8975020216c45b689910b7225f402689710a7a0c84462883910a221344b48985063e25625b4c7ab00cd2566012802306022ffa462c95b12aa034c4ba85610b522d3c296864f0112120c1f28971171e26342a788c512d22da44a9c1fb067923161f28955003e0c7c1fa896d16120af401280230602216c4b2870f077220b41508390864314f406985b912fa04042d888c5107221444268969130a0c846004933879e224a190c10101a60c845ba48c592b625542b085a9169e14b432780890916) (ReplayFast.packedGroup 6 0x1dec43e4c1b97ee2c244fd8a0b0b9a16346568cf113ee1a343c28c1b18e6117c35f4c1b961227ec5fb85cd0b1a306c656c70f1a6931ce04b809119592d9e38886be961319ec30c8b0896b7257c4ce8c72961333c43948ce70d4e19ec4238bf70cde257c4ce8563108a0b2467c8b0916ce278c4ef85cd10ea0fd45ad4cf98d4e015c02c84dd0bf234dc1c68cdd16561f02678c5cd1a19339e39485cd108e2fdc2fd886f19ce229445389f313ce18ec4eb8ced8b6a32ea673c9ff1a7e282c501877718e317ec43e4bf78cf618645fb8d3d18e2281a5fbcbf7141617ec67389db19e233b433d8d3d140e19bc4f588490ad216a42d2895f133a2c242278bb90b0d33c633d8d3d140e2fdc33789eb19ce277c4ed82cb109215a42d480d300ee26744eb80ef068602d4192807b00b233e2673c67b1a7a281c33789eb109215a42d48bf700ee26742fd8cf11882339c2c34cf987ca0fd44f18c91073221143b385f899cf282c424836710ea0c5467c86d513ed2fde33d860f13d634f450388490cf615a433785fb0b8216945fb8a0b0b82279c4248ce71a9721cc43a873b1165339e1ad8ce697ef21242e0835f10e6229c5fb8cbd140611d44fd8c1b1a1a27da69ec9eb0cde351c42c8d3d13f634662df8d189a93183c33d4d478cf6275c2dc8d458c1e27ca6a1c0cd0625350635086d89a7f186433d4d3d8e2627dc2df8d109a771d9c1cc4d398f921f1c4fd86a713fd34de03b80551a2b02ec0984cf78f8a1ba25b3c95f133a2d9a660c5b910b132fe1728844996b02d41c9467b9a2a27dc33d866f19ee188c4f98cbf140e32d450187171a6e27ec34687c910b216cc4f586e915c211d46608d0510a2277a69bcd191a5627aa65ac67b0cde32d469b8d1913d534de65a8725197e281c67b862313e616cc4f786330aaa19ec04b80910b2611d425c4d35812e02444ce807b097212ec2328494996b1cfc65f8a0713f634544fb871319ee32d44508d33999a279a695c5b310b13336658885a997f33dc65f8d150cf634ac5018bfd0e7a32d604b809500f201ec6668cb5105d2ff64238bfc9a630b2c697c5551a5b1a3441b4d2b93ee025c0488cb71a5327ec69384751a5132de4238cb6997f33dc68a89f70cf619bc44c8a031a5627ac2b088490b4a11d46938cbe9a5733dc31189f313de18d433d85551a5611d42c985b513ad34ae04b80911a531d0425c4d278e22306a692c8471a3b1ca443a4cf79a2a27dc33d866f012e024c02a80590bf6282c31786871a3a33dc68fc8ab114a279c6588a069a3b19bc04b867b0126015402c862f0d0e34542fd8d1d140e347c3878a0b1a2a27dc2fd8adb0e26280c4fd8d2390fa348604b80950ee61dec41487e113fd34765058d1d13ed347e33780970cf6024c02a80590c5e1a1c5058d1513ee17ec42d8a071a3b229467b4d1b83f21c1268cc561109a2bba68bc3e50669345633d87391a1d344e3e48a029a231c3c6874cc3812e02443878715198612e2687c471012e024425d4d0d812e024423887370975342e26f876e9a131a84683c731184534162b085a498cb1a7c0f187210db919ee632867b0b9e281a681c39d1a030b3417f4cff8d1e1b0246dc8db00e919ee2d8867b10b933d638d86d88cf7319433d8cf5169b275c1a9834b06a2279c4ef8b4d13b533d619f8c650cf617ec5058cf513ae0d4c4f34c6593de31942bd85bf13e618d42d889eb0aaa025c048859308ea33ee64284b499170fd46454cf180ee267406680ee992300640978c9099c71ddc43e4cdd90861374580838d0bf132360e486c0974f15546554b5b867e220e64683248cdf19bc03d80770cb6183c32e466f910633c43378a070d9721245d3466f99e2220c36589df19c6282c2fd8cc116b633d433789e719ba27ca678c88319c6282c2fd833f19f6281c2df8b5b99e2280c56d8b5b13ed33c66788cfd8e1e216a678c097012a33c25adc0970122216c3878b5a99f71704424886f0e6e27dc67cc73b19ef280c679c78510f92ee603b899d015a03ba441c6cb19c617ec03d80770ce219642f285e71106281c42485c114162ee44538369141621d443e8a0300f601e43b987850eee27dc4ff871d0d4233a63fa876897ef21243878bf6977301e403b89e7082222041cd83af0742276c4f18aff85be0e4a441c67113e61b2c4ef8cc111062172365cce3141615842fd8097012a024c03d8079133a257c42886cb140e2ee45018cf3067e32c44f38cf519d22164387888110fa0e6c3b9843510520ff44f183a513b60b741898845019a2c8457f87f699eb02540498caf087d33ce5dc8a0319c6282c3658a070bf6025c04a885d10b61c3c6748cf1905e33be3b9887c99d31b2c503867119c3220c4f94bb999c6282c2fd8bb90ce233a46704ced93c633ae1d2888099d333a41ae89e699d3313c1ac89da99c321442b080950126220443e839b0f0a1ddc21f89f713fe279c3508c4f108a0b744ed4bb98d96281c42889f319c227ec38a8859110716e44eb46cb90a2338c50585610bf626744af85c119d221d443986710e76280c4598ceb05ba2114365839b084e2ee40758aff13fe1ddc44146cb8e1e26744af8313062203340e486cb15fe27dc65389fe99d7282c04a809313b622041cd83a5086a0ff44f14ce999c6282c2fd835f06b6279c673cc4f13b5339643a835f1165))) (q (ReplayFast.packedGroup 6 0x159435688449c2306040784e0f88da12ca4e1c9cf1385383635487029c171ddc3c28aa69b632a646b9c5b91435274e50b80dd1489273e4e78a7d0b6e28624d0c9a113a621f268ecc330c5e160a619c58702ba160a5e7c2e30ace21124d7c66f0c2e26ba597c0eb066d274e43f83a5146217fc51749cf8b6616e450a49cb92f616cc4cd49b388a211a44d949c799d621f43c28a3293872a8454385b5144526fe5188a2d0b6628ea4ddc2ef007a00fc19949b7808200fc38649b38ed226943e049af8bca186c4d280669343268443e49ab8b9a34724d4c5cd1c0526963b482770ee1268652d85ff14b126764518c32803b263c00e499b92ee26aa4cbc9731351262e4b589a4930f265c4d0497b92fe26724afc993133525564c58954929f259c4a7494d92c625324a5c987129525164c18944928325bc4a0493b92f624ea4aec84f1ae5255e1fe8bce9273211c597493792be24e248bc95d126d00ee014803a8063255c018401f803e245a044c02d1b61005600a80888027004c04440118022022200ec9cb003926ae4d9801c935326bc00e49a5935200724d0c9d3003926764dd801c9337273c00e4955938e00724a7c9a5003925364d0801c9297270c00e4945937e00724a0c9ab003924ee4db801c9273267400e49379336007203fc07f003901f603e801c8083010400e403f807e007201dc03b003900c6018801c922f255400e40818102007201ec03d0039014e48b80528013245c0044909922e242203ac94100e9230e4a088c29253250449448c79296231a460c94b118122fe4a688be920325344a248f9929a24ea47ac94d11e9238e4a688e291a3253c46848dd929e240246ac94f11f1157e49c855e91a324dc2af407591ba01d2029c8d500a5233e4678052918f23440294009918e0022461c8c3001123064608008917f22fc0044e098e2a280c4c7870f03c611c436e883f0d46272c352801d019a1624420831702be1b84141850f00cd2cce3578b3297e70d2c6ef4b3b86862cea58dc03516352c6601b8b18817b024c5f940bb817602f2648c571192122de01288b699cf17346734c2b812a30aa5f4c69517d135b60208d6c975b1cdc5d64d7385ce35ca6ffc84f1bfd35de4278d7697930b7c5e44c3d8d5630f2101c6ab040530d64518c34965716cc5f640e5806a039223fc6a716550ace04682b2818f008c06342b1811a0ac20e7c025039d074601281d081c700d407141f3806e07ca0f8c03703e111f601c847c88c300e423f4027804e118229cc08f0a712cbe3558b2e8a77023c29d4e078e6a2dfa6d8c2731b61102e424840a9c0b0d945c74d9386c6364a654c72b1951310601e8c4096bf21345af4495808212522a8c0970aa1034601580d08337024c0cd419f8126067a0d0c09303412ce612f8b38833b024c0ce4b2380822c8a077c03d01dd03c601e80f081eb00f407a40f3807a03ca163c095058d082601f820883cf00b40f34d8b8126362a6a2c4ff1a89380e39b8874916f1a3434b86990012074445b894f11e538062db8caa9bff0b946bb4dfd83260d3420c4dfb80ca0f8a6fcc5b310b937de1a2885c9beb124c3864df383be019a6f8c5310a4620b26f7c8270a4a20ba6f6c4db0d4e1fac3b44deb86862c3a6f4c20f0969379e2e185a497bf21345ef4c0b909a302a6f2c75f0bed378e2dc8bc09bc321344224baf908e2eba6efc5b710b937762dc885c9bb7119c22e4dd98f42375e23786e09bab05f41c94bf391222fcc4494dd38f361e740334dd195f222426e7c2490721235e46b80749b9b133c3b44dcb84ee09526e4c6091b8f0edc4404dc5818a0edc17f4dc382920bfa469c0531282234a6e0c63d1b7f15542c94dad859603746d648bb917600226dec33f10b522f61588053117a243229ec53d072136ee0298461119e246e4a6891a9b730a3414583229b6f093c1c84db5906a32aa6d9c5b710bd36c60db81e69b5f06fc0de83909b5b0d0c1934dab8bfe21f26d4c5fb0ccd369e0f482269b4b1ddc43f4da3873621fa6d0c2730721367e0f686990dd536762a486809b3709441c84d999076169a6cbc34510b5365642488749b27078c5c74d9183d208b26c7c54f105d32d61768cb49b1b120c2d24d8b82e205340ce4d898b6e2f026c3c5b710b1361629984b29b0708c41cc4d818e7a21c26bfc73710e135f63c2887e9af71e144014d799156153c4164cd188de1b625b4c3990722054458347b98f5a2da23dbc7b700ca1ee205ec0bd19a1247e4a7891e9aef07fc19a4d7585a60fd41ba4d73840a0cf26b8c06300c21eea6b7c5630c32224c59ecc470be20a0c0a88b1f00cd10362448708881705fc0c18b3c86771034041840a86670cec41e8332981f213c6074c998d56213c64c4d6d88122c8a6b5c2a104a935a6316862b00cd359e313862900cd359610f821d0975358e218842706693586389885a9abf29841d08a729abb0b4c1f383229ab7075c36d4c07807e301a6acc02b005e161a6abc72f0dc1355613d83d89aa70b341658a3e9aa315842e085849a9f05fc2d74d4d8d1a1a3c55748d7929e235a6a2c45109c134f62e68a949a4700ac0ad8c1e9a1b00ac017858899f319ec6a28d3f1612281c4fd89f717ee17ec2d988591416281c38787171a46280a60dc2cd05f92c2669f85cd1836280c5fb8b090b1a339e39d8d3498e7) (q (ReplayFast.packedGroup 6 0x16d431c8e469f47054c1cb4fa184ee0e5a7cfc39304ea0e627cec1710d013e6e14781ab04753e6657f8397053e372a7cbc1e30db53e56345883f1ede1afa7c9c6c11ebb20cc17e442f8c46223c44982831eba019c284867f0d1210bc7c8c17703353d760ab815b1eb93e3e27580269f1b078c3d187a106220c540ad80669f1727cc009801112f52bee0e58afa9d3b1a9c74e4f89876a3e1e3c8887e9f0b1a4c16788369ea70d6c19a4b718f921c44346878516821afc5b88c1310fa21fc7a9880304d6069427b828b02962334469890d11ee0ac457881ce9f070e9417f4f8182f203ba7bfc32505260c9a7bec1ff06c208aa7bdc0c305a20bfa770c8a71dc12ef62c2858702be2ef2582c695160938c64208e309ef311b47964f778026005401e4f758fc21c127b9c02b005e162a5fcc54717f13dc62e58b749edf117c2c14cf588e633d27b6c54f0d113dae2a686889ed302b40684f67913e224a7b2c1a704c208f27b0c5cf1ec106a60d481d09ec71f247a94f6191522dd27afc1170226031a7aec89b0c46162c2c286891076129c4374f5b85060f627acc5630c1e16127abc62911253d2e38a8b789cbf397c3148f4a9eab193c3268eac9ea7023c046880697671ecc5d94f4982aa1a22337c66f1e913d46015802f0c46162a337c093012e19bc3444f4f8c463d362b085849e97397c6e883d11acd3d2604980970d0d3d1e02989349e8b1a3c7a1c7750d7d3d062e186231e7f15845664f3d8b923ce6307856315992bbe2e18aee8f173ce479d88cb0c0e1e2c43e4f3b8c120ea4440420185ce080279cc3a70f1b1e3443f4f378f0621fa64fc5fb193d3cd60c9841c9cf71c7c73d4bff8b9a1cd42388bff0db93cce0c980c689f314dc27c88009e6304341bb4f2f88e23cb62b085bf0b052c5e0e48b169e57158c30c85849e53158c30c8acc9e4f13fc2fb4f258e6a1b6a791c5610ac63962725c08f1c953c86423884b14953c7e2e38aee9357211c4d54f1d9df2354278dc0c11d3d3c662e68acc9e2f354477c8c469e2b3bf42f84f138f2e1b62788c8e3018d3c3e2b882e910893c163008f049e1b2ae43478aaa96bb2d743744f0b81a62d7a784c2e71e0f1abc4224f0582261772781c5dd09da178a780c17d017d3bfe77c85f69dfb05f42fb44f38cd613cc3334efb897a1da2100c20106693be60a780af01a13bde0a785889b870b346e14ef58f3e22526e1c3a31b853bce047808b0cd93bc61d3887f04c60dca1fbc3f907ee2ba2777c3e91d930e847644eed93b6004400a8013129d3bae2388c1c93331324495805313320022774c5ff19d53b9e0b480a302353b9630588c712793b8e009895e9cd739ac0634ee18e5e2d9276fc7d315652dd61af8b749dbb161476dc5fb19d5041e31d8e68809b170450a40218046008402681069db311c43704ed788e2161a76ac0c11d513b4e2ac80a30b293b4623585828c87190c2c94ea38c32223c44985631d462cf2767c68f146d3b3651b87c714713b2e06983249d93064c20c4ec7912622443da8b0c9d8b1c946054ec38d261a4445d4ec1953e1f1c54e4ebf87d23aea75ec6a10db530460de82529813304457c8c089d770e746fe4eb98b8e32da482c11b120a08f275bcaa90f8e2a9a75aca730f8e29d2608c61f18213ace39a86e08d371a6c41b4eb18d5e091c3b54eaf82ee10ea756c015002200fa755c74f09de1d4a754c4710b111e1e3c3853710013a8e1e98b87163e14342fb8ea30b113a9e55f87c915692cf64498b3d111d3a962948d449adf1864449888f0506158c6868d6f1d42056c0338b1f0bee3a8e0578e209d43158c30c8e9f8b9a1612736c0c11cd93a763f087029d3721242e38e849d33034c5fa4e978aba22fa74ac9f913822362669c6c319a60c02749c69b1d23156c41b4e8f873a0bfa746c6a10f2e341a745c34f10b53a2618081c90dc13a1e68c8b5f181614c40c0865898631e7c6188d69111d3a1639a886e98631ed4350889104fe09d436f876b0ede11ac2958c309d07216454a4c4b98960dca740c55516a539fe39786da96cb212c5b24ddb8aca376a73ec69f0db139ee34f8c229cf30fe41fb88d89cef0b3473ac555106d39ce4c98a071cca2ae2738c0c711822392737c11715f939b619f82fe9cd7238c4674e69811e022c3354e678d1e20da732ce5f0c5a18ac57c8e63970e22424f7c9ef002a0044009893a9cc30b3441b48ed91da04620b3c167014604e408c4e5f911e224c1e98af89cbb34b454044618072146c2308009124523b64768ae89cb715542ca4e599cb22a2c31e8a7c9cb318d431d8a7a9caf090c3b64e55954217fc54a4e538a4614b425c4e519c5611642d54e4f87ce0e8420b4e4d84a22da2725c5370a6a2362252c4a5095620a2724c0cf079a0c4a723c0dd0b2d3916526877b1491390e03d80770cb139060bb819c9c7f1ee40338e3d88e61b7a71dc2a1054a071a71ccaab18de2ae271bc2511ba61daa71acdd30ed138ce23285889c631dc44d282529c5f1c943814e2d8a5a14a422e4e2b808200f42d54e29832619a2713c52d0929318e34a8c629c4b0fa41fa8a409c471f143a64e2182fa04c2492cd4d1249387e34786be9c17382c55b877b1551387629887f51c37020c32d4e19805a00ac18a4e178d5e195e17088448cab195c04286549c2b020403e865a9c27) (ReplayFast.packedGroup 6 0xa6015898312ce003c006800b0052212c427895f190e252a014c86112e600a4007800d00163f7c0158983001e00340058ee11a1a3f0a430c9730052003c006800b130e21847be8fde90c321843a0899290c31c3c01488609bbb228c64b4c158aaa3f1a4b9cfbf182a37744b9897e9bbb0034005800f1c32253c01589831bba3f3c4c34973801e003400589731f7e25347ff8977032618ec33385fb0b9a3dca60acc1512cd3f1e31e85949f7f003c005800d005b00b44af4f718c6a199a642c5550c661652016c85d0053003c006800b00523efc4a54029867e003c006800b1ee2257c4b38029005a32127dfc00f001a002c7b8895f0056321c4c14f71867e259c007800d001638644a7894d069a265c7708d0d129600747e38f710b9a3efa7e3c02b1306003c006800b113a3f1a7dfc96716ea227402d4f7d913a21c270ccfbf1c313b864b38029005a1cac7be4c8583fe3214115405d8be214c43b4402f85320b1a015c02f005a00ac4c9805d1dc2263c3d48d569dc300ac4c9805d12ce212c3fc8ee11faa21c444e8fd09fab00ac4c9836112cd3b8601587351325017601589931dc21cdc02e4ee18016003400789870056264c807894f12ce00bc0168ee11aae25cc02fc77315e1017602e802f00be00b48014c2583d20cf2015c00f001a002c015899720223f5400e8c2510b11bc63e486f09fab259c1ae87331fa94046007800d00164042015c00d0016003c015894f069e2174808c5b1202500ae4b38fbf005600b41ac831492df1ce43704293852625ba0d6c1ad034a0bf24b7c28b082d146633685190a7525ae04d8afc92cf003c006800b2022257c4b7897312d6259c2d88ad89cb707a419447fd8ffa107a4b3ce5b12ce3efc015802d062a40541b38992a02b405c80a501981ba0ca280bce5b12ce3efc19f8e18a02b003c006800b10ba404e4a685b71ab2266a808ce5b12ce403e7df802b005a0d9c18a4e5b9cb6258a806c3ab05fa402e1328416a013093c1cc500191ea07427fec2a708213fe61d7841687db0b2c1a083ed01c20c9262fc34107ce317a7eec02f00521cfc7ee4f518d6e216a72dc96f12e625ac1f78ff912fe003c006800b1cb6257c4b5896f12e60d0459d83af10ba261c2d88f509ff3003c006800b1cb6378c4af4e5b92d625bc4b983ef12de25cc005800d001e396c4c383af1ff225fc0c9896b0682106272dc00b001e00348008ff912fe396c4b54ff99bba173c4b789730016003400789871ee63f162fd8c4e92df003c006800b12de264c7e289871bba002c006800f1f8a261c4b7899312d600bc015897f1ff225342c3856112ee396e2da8e5a9ff325fc006800b001e3fe42d889631cb718ec007800d001603747fe8e5b12753f164b7899310f23f142e6805b80b600bc015805f0b0e3dcc2b1862e9f8b00bc01585cb1152161c41d8fc510dd401e453873b10ed343639e8fd492df25bc7df802b005a34344b383b9062d40163ec88d68f1b0ed43c64df787f603641924d0d9a1a25ac0178029001a00b480282c51bee25fc39f854f045235e425a82a50dfe08226fbcdf70b72258a802c345001e0034005801d15b6260c43c805d005e017c016873920071b843de86a10db934364b5896f001e00340058987077e2534686898f1142224c3118de312fd34361a28d0c9ffb00bc0158ff78c323fce2b185889a1b309442d4bf191422fc24b7c96b12de34347fe8963001e0034005895f130e0fd4169834b1fe625fc7a885bd1fed3fce007800d00163fcc6f1894e9ffb002c006800f1a1a261c4b58ff3129e258c1a18ffd2003266c7ffc5c11ab315846ac4ffd92de3fee1fa82d3161d3fe62e3899a9bbb172c7a84d0d92de34344b58ddd12ce3efc015802d1fe30d8c18a4ddd801e00340058ddd1fe2257c42e8ceb0b6217ec7b94ff19bba0fd4169800f001a002c7f885c512ee2c3c4a64ff191520da47f84ff7961e25da7f8c8771f8b1cec007800d00163f126eec34312c534364b7800f001a002c4bf8ddd129e3ba449d8ceb0ac634326eecfbf0056003c006800b005a3fc418a895f067e37744a64ff58886131a612c70f005e00b438b871518493fc67df802b005a3fc27f9cfbf005600b41e783169fe30d9418a4fef85563fb619f82249fd71ce436e4fe18e5a303a7edc2b905513efe7f0800d001e002c7df895f1fd6262c16e8fdb129d3fae006800f00163efc4af834b12c53fa645188929fcf07ec20183329fcb093c3b54fe1908600bc0158fe10b62161a7f1c7e11d893f86007800d00163efc7efc85d12bd3f56014802d1fa93f762a784ba9fb70d444b14fd983063f5e0be83949fab0b141174d0d8bf634326bec3a11af93f4e348869311713f4602e8029005a08ac1178297058d3f3e007800d001622a4452897315e600727e1cfc300393f361d782fc9f970ebc17f4fc9914a1cec5b54fc796e2261a7e2c01d0e6e1cac4c18fc396e2252a7dfc8431f7d3f0639487049f7f17346ac4fbd96e200727ddc5290bed3d362de8f4c9f73073467f4fb78f461e840334fb580c601843df445788ae148424a4fb388f211ec5754fb187aa0f5c0334b439122223c1ea83d716852dce448888f0db6057c5b94faf878e0f246b480670a1a223a7d6cd6f0c32224c44783c7079214340334fab824e17da7d4c54f09713e9e22784949f4b)))) (q (q (ReplayFast.packedGroup 6 0x393203fc00b00fd33b60058e14988b002c71a49af801626ba03ec00b00f900f6005803c8103002c040403f801600fa60fc00b1c5501060058040936f002c4db4bed801639425d5c00b1ad11ee600587b8970f002c6b34b6980162da259ac00b1ba52c360058c449617002c60f4b0780162eaa4cec00b13392be60058b869377002c586498380162cd2033c00b00cd25fe0058b06911b002c57c481f80162c2a222c15f02a60e52218c83710fa372422286071b7500c600589bb128a00fc020883d108200c4384894b103e17344af85b1190d00c640f85cd0016207c4dd888d0062210c49b8431112612ac2c48d2302b62be44c14431801620f401e80410862002c40f895f13762514018881b003a25fc339858d1c29207e00589bb128a22340188843008200ec49b85830a1a2fb460f8af91306224c40f84b90e8236144af4bed801600c4421888d0b0614344dd845f0b0a25143b980410076056c449881f09721c3c35f868d0e5a252a40fc00b137625140188081103e00742a8889b0cea25fc4af49bb911a210c4dd8f1912bd26ee44680310f520074625884316062b324bfc7f900623614005803d107a210c02085af133600c44bf894f1b1225324c1c28310861eec6b8846d17da1622446c00b006224dc443888d0c46311400e89bb12be312c4c149bb8062221c41e897b8b9a2f72218cb4f133500c64bd895f0062007462584310c46260e4c1885892f726ec4bd899a9377002c41e8843137525ee2188623126e18ac6f9899712f6186449d85fb0c6633b44a64df3801622747314431912a10c442185cd0b0a056c5f6c30901a110c644a888f0862265c018801d12be2fb42d88c4b10b131f627f84de9897002c41e8841007e010438787151fbd2fb6421858507360b240608309129e0d3c17f49bb8b8238aa218c00b079e109c21883bf137500c6005893717562e8c4cb8031111e22644af8983192625325eac151026100c65ea800b010218ac30c84df127624dc6b485fb174625ec5d58997107a0b24421884100fa00f40208031122e007c1cd83c704ea25043b789550cb218d41f485af133615546254bd580162f544a78ba3126e2eac4cb8c451132257c4c18bec97ab002c30c89371ad22e8c4bd8bab132e20f4421807d007a010404082dd07aa262c32c8c450b5e22644cd895f0b662b625d1c62318f9260e0058982863b1c5c7ea40bd801600fc01e8937079e3efc44e88a312be0d8c05e82dd06720c44189884f10a2252c4e58c8717aa251205ec00b06c63efc44e895f114625ec05e801d079e01f401e804100fe02044c58fc7174622547078fe51be625543f986191276196431a831d107220fc2d7899b0aaa38044a6431d8016262c4af803f00820c741898fed1fde1cb43834fef801620ec01e804110a615f42d34fed8aee211218ec00b12f600fc01e8041108620f418e4df3801622540408df30ede140430c84de9be7002c03f8081126e210435383130fea05743b685011be53f9613982529c1f0f3c5d1889506c6383a7efc70912953f761a58ada9c1f002c01f803b126e35a415f822497470d8c7df889d12be0f3c7078fdd06210c762d7870d1336272c4a587151746321418e8c629fbb3efc44e895f017a25fc6c28fd583c625127e3c00b06c63efc44e895f017a0f3c49b82df171e0c4c7ea889512fe3e640a78fc69fab002c16f807d126e057430c8133072e09cc6b44fbf86c63efa7e8c5b917453efe0058fbf017a0f3c49b8933112225fc13e850f00ce1eec0ae81e306313efe1e7889300160f3c7df89371fa2374405e803f007622445d9850f0f760a041124fbf879e0d947df895e9fa30f3c7e8843f06ca257c4998fbf9f7e22427e8c3cf02b2224a7e7c363086d3f1e5d98d85128902f61b180bc9f87055421d4f7d82b2067205ec2c5001622841e780bd087d361600e89550f8e1dcc347800b0e2e010401d86bf10b2200422f85b11b09383e005897f008201fc01d8081126e210441e8fc31766307c7be89450fe614244db894b190e16c47074fc380163efc1eb889305ba262c41e884112fe25543b9803f00fe00ec0408fc3003a1fcc6b887c7136e252c38a8ae11006078c7f74fc3801600fc3d4881b1142202c4a28705132e252c1a48d609f7f143c3168f7d801600fc01d89371766307c0338945003a0a0413e8f738e2e35667f6885a92ff002c49b8af91ab2257c3cf8799003a25fc4cb8f7315b625127b9c35312993b861a48ada9cbf0d9c1894dff8aa212ca6acc00b0f3200743cf893715f225fc4cb836700161e643d3807f082a0b1c005803f00761d04116497f80160f5c03e803f007a01fc4bf895f16960d9444e889302b2057421c8313131f0b7c209497f926e25dc4a28717001621644bf89838b62272c421883d1c5525fe42d833f1c9125de00589768c8b036c322859492ef228c72f496386ba0ff46ff402b83960b3c180402986ba0cca007c5cf196d00360768336801700a42d8800f001a002c7b985fb12c6261c015887c80b71cf45a4402b8016003c00680290b62258c4c3802b13061e144c78fdd12c616c402d49638b623dcc3118d5912ee25fc2da89629c331a9c3f68fe49a1b1e441d8887e932705e4078497382f204ca4b3c80d0d0921863f086a70e4e303a016c89b16d500a6007800d0016259c01483610059) (q (ReplayFast.packedGroup 6 0x21fa5a6c1c916811ff65a6889b0ffa281a615c3ef161d2dde26e85f0969b2ddc5038b4d16ee281c636866e95bb1c8456e4b778b9e19ba3fec89f0ff924de6648a028cc3025c04986610d011ff63fe893713ed19863238660926f24dc7a089ea926f172433d47fd9406228c4f3871719991be63fe866a8def2284499445988b21252366c269082d198633d89ea842f0cf410b8336896712cc4fb807b00f201dc41f8661141634fc37b85850d9a114c5bb86af126e033477686f9140e1a9c4fd871313ae2fde1a8885a96ef27fc61589eb17ee1bdc04b80910972122c4fd8475096627dc37c8a070e261a2c5bb4bf7985627ac41f8661141634fc37b85850d9a114c41c8499169e02b449b81bb03821cfc5fb4c2b8dee1be433d8a0697ef12cc4fb86f9140e02540488f7314051bde25986cd0df2281c4fb85b10956275c64e88588d9b198450584b31a7e20fc4fb858318a21be450385b1185512ce37c8a070d3e27ec35089ff0d16025c04886cd0e1e1b2442c85b10e6212cc501847519ed1b3637c8a070d3e27ec35089ff0d16025c04a80910dee21642d884bb09721b3423a86e90f861f1462a46f78d3e27ec350866114161be45038097012a01e403d871514061ea481e46618cc21bdc371869f19f11bde3308bf70b1a01ec4fd86f713ee1a8c24a86f9140e351c04b809108e233ea37bc6f9140e19846a38c868deb04bc1cb46618dee1be450388791a7227dc33087130e2e27ec501902f0de9198641f86f70b06198469c89f708a6117c68f88390d161afc3c2877b140627fc35386af126e02b42d4873f1a6934e641f8acc9a3f1bdc661c83f0b091bde4eb86f70df2281c04a809119861be46368a0699870cfc1a889db03c61ce411746f78b621be450389f718561bda62bc78f10f930ae3538cc28def21e437b89f70d1627fc35e875b8ef61b0237bc9f70df2281c04b80950122015c38787170e26280c4fd86a70d5640bc61588290dee08b411481e706c6172445846618df2281c43c868b00ee01ec33085b10eb627dc68f86a7205e27fc35e877b0d82315c33985bf0cb534ce420883906ba0cda68fc6f9140e19842d8875b13ee330e64389fa8eb71be45038097012a01e403d869f0d4227ec3fb88590e1e1c545018e271051198637c8a070cf627ac3ad89ff1a3e27cc6998a031a72330c3bb885910fa19844004d338eb6025c04a807900f634cc4fb869f0e62389c81e4d338eb627fc43c805700b21acc3bd87bf0dea3e5268fc75b13fe1be45038879107e015c02c866f0b062b3422f89f70f7e319c5018d1f10b61bd637c8a07012e0254048870f0e2620a425c86f513f51d6e37c8a0701261a9c35089fb13ee2dc43898a030eb63d74699475b8d4e27ec35089f716e2280c35686af126e1be4503867b13d620fc41c8097012a390c2c18585015e02b42fb8b4f0eb61d8424c88289c4f025c04886a30e621b3425a84bb0b36389a817c05700b21a9c34f87be9e8f3d1c29d4d29925e14ea590c7850d7d1be62e68b09107e025c04a809100ae161481c8d290d562c8439480cd0972079c37c82289a5340e44fb902f1406025c0488d28a07320fc5848f18a05f20fc5848583012e025403c807b205e27dc34f86a10d921b3481e502fa05e226450588a7107e2c242c2873b20722c84690903aa073016441f8b090b06114c359873b205e229444c8a0b114e161404b809500f2015c03d8ce7207240ec49b86af0f7e40f63fb8828a077282c4f3807900ee01ec0668af11dd940e641f8839012e025403b807b0ee61dec41489ff0ec21abc49b80af015a17dc32c85a8a06304bc2fb502f90722f72816c0b9016e211233dd02d0cf53ce61658fca9da31594768470b90721c2a656c84f108919ee33d870f205d19ee33d89fb10ba314c4eb467b8b1a025c049807700f632b42d989f3206227dc79c865d0cf61a02656c58d10b21b8c65650378d8620cc180503589723e9c25d5033914622ac5058b71140540c6389902f90b240b62db89d6a0570e8451f5029858a209a7bbc7211eed409e1e9888ca04b212c39e902386c221c2810c3c5203f0b7c1c8501d8eea1d3280dc2510edd403e18a831102b6403a80bc2df062240561e083c300cd404e17086a520230c5418886db0dba056c286900f8506019a801c3970bde1dba7ffc72b16f53fbe1538413010a1fca7f6c5610b82160a7efc50f02be019a74bc55b1d2d3f5605685849f7f3efc3148b8716163f1e1e3889091db178c2ed816b027e23b27dfc893111e0f245854fbb911a0f5c4494fb78a9e172433f4fb18e4e3ebe0fe87049f5b277c0098011002a262a7c6cd1916be06040774e3185c61a9c41e82e1136e0b7c718850308a211543818c651eef1c9c3e04f5d8a9e22ac3444f5592c227544694ec780a625243c94ead8d723d72751c5631f76311a708c0b91c2139964eb8013002a00444a64e6385960d041914e51908620ec19a833902fe03c222bc4bb08ae12da5a1c15b01a1002e0058b429c9b002c7d64e3f80163eba71bc00b1f6138d60058f549c57002c7bb4bb380162eca70ac00b1f6d37460058dd09c1f002c7324e0180163e325b9c00b16e52ef60058bbc885f002c2174b3d80162cf26f9c00b1d8d30260058c089ba7002c7564dbb80163a8a6c2c00b1c7d30c60058c309ad3002c71b4d678016) (ReplayFast.packedGroup 6 0xd2c5134e99915640a274ac8d511e5390e0f681ce9c571cfc4174deb81d201f26edc3f505a60caa6e9c7ed0fca28d46a4cb71147119de02a867703322cd44154d3f83f630ea69ac0a9023134862e285a49a271f4c51b4d1186d2401a687ca2905a6289a67ac50109c133c605a813099cf28ac5138a0d145233861a383e71d91333602a80111c552d9e3468b66997b126c24f8510996307ec19a4ca982b60f8a653c055002600540088986993b05fc5914c89854a12ca641c0ed0b5112ce02a84b298570d1c61549258e8624925f6c77f1f712cbe41c8bec8fe30ba4597470b80aa053c03347078e161c1a3f7c7ef010e1fc262ac5b51955313601c8fb29367114c4d94c11930a3a52603c68f203930063d58cf488c3111c2304bed907e2fb25dcc7e91f612cbe4288b2e975f1abc80d4b5b86ba3f9a584c5bd1e9d110e2218f8e95bf1a8c6ed4a0b853a3042503c1b71fc9280e05a8f80929701540098011002a252a4cbc0550026004400a899693ef30044db4993816a264a4dbc0550022005400989b693af060419e470180aa301a259c0131ba5015e1df889280ab015c4fb870100ae27dc39c8d0f096616c44eb8055193a280a259c05713ee12cc61149ff87ea2f8a4fdc3af13e70d0466d466185d62112048c18d189901ee31a85ff0cc901e600b80d080ab015c4fb87730f52282c02b89f700aa1c0203bc3ef16750156330807b00f201dc02a80911dd9015602b89f70cc227cc4eb85b900aa344442c40558cc227cc4eb85b900aa2d6c02b89f703c627ec2bf8c83062927ee02b89f703c612cc7f5405580ae27dc23584b300aa078c7f5405580ae27dc235856518e2162400c805501a127ae1d2887e93cf0d8c18849db9aa202b45fa498f9bc63bb249bc3ef1cc51c066788a068def0f1444a46bd84a21daa33dc1f706690e9e2dc8c86851b106420f828d056508be1658326812f1a4c0d286c0812b1c5c6534093923a009a02bc07b00f201dc02b8eed13b6281c330809193e6378c4eb4059874e3e1a02bc07700f201ec37b8a0b0cc227cc56f85ff13de158c4ed8a07045e279c35984b3012e0254049809100ae016433d89ff0f7e31bc1cd86bd0e1e1c4c38b89fb14060d8c1168b6310521bf44c788448d7b1bdc50589ff0ef61a3c03b807900f619844f98adf0bfe27bc2b185fb0d821afc35e8f6e8cf7276c5038b09126e01dc03c807b0dee282c33089f315be17fc4f7856313b6281c11789e70966025c04a809100ae2ebc387871313f60d8c1168d210fc221fc4148c0b073638c44f58845062619ec380857f09692ebe4ed8a071612216256fc9db140e2c2437b8a0b15be21f2584c66119c12b7e3c28a0313b6281c42c8c870e1e34844fd498f80f201dc16e898e8def19844f989db140e275c2dc822f13ce34fc37b893693c70b2c6f549df803203424edcb09045e279c2e689db13f6277c5018b71141622745ba89e310922e946a88fed177212645a749df914e332c67349db8b9a08bc4f3866113e6025c0488cbd13561ca44f5835f097218ec4ef89d708ea16d472347fd913a2eba117c097012a1ff44ed87c315be31544f5822f195227ec3e4868d14061cf44148c8919271dcc6464c558b1a2b7c4ed87fd195227ec6738d1295bf281c56f8c5513f509a6134826f083d19b627d84f50cd931563898ccc95bf281c4ed87c30ffa2b7c6664b7d84ce0aca56fc4b30e1e303a4edc7fd0cc227cc4ed822f13d62b7c50385b31926275a56fc7fd19521ff44ed822f13f61c446738a02845f1c3c359805716fa2b7c5038361191208bc0f34adf90a21c3c259871315be27ea5bec70f012a02445be8a070e2627ec1ac8c3e96fb2144387835b16f9314e34686ea93b7314c6668a0713b6278e2e687411a69276e6668a0718a627ec34687fd13ae1bac0f4856113b612cc65f49db909619844f9841500f201dc4f1840f1d7e276c16e8f5298a71ff46548ccd140d220e3bd868f18de1b041cd81c9062108be04a8091045e06d411647fd93be19844f9809701221ff4503834910b6217438787130b6216cc4fd84b9091627aa433c799111d1ff63fe8a030e7a277c1f78095012201e44338c551106276c1b3822f045a07541048cbd18a627aa441cb09012a02441a082cb1cc6220c0f489eb04522c5c6a84c5587de19844f9807900ee01ec318863b0c6a27ac4f78c551dda0d041658e99064931562b48b0918a9220e1a082cb1105314e5bd89d70b620d1c6da8b0e90cf21244238ce68ffb277c04b809501221ff47708a07108e27ec6938c1308ea07a43a084b910ce08b23fec9df0ffa3b8450347fd9612277c1f784b300f201dc02a807b0b9a2e7477683410596275c58789eb0ac23544068866f81622112330c7fd141619bc2e48661140e22a44528cf113ce280c4fb8b7113f6211c5798b9d13b519860498d49012e1724340866f00ee01ec330865d0ac22b344fb8e431962279c81989fb13ae1cb46294e438b92352404980970d0201ec03b86610cba158456689f71c86122c6b089fa9c87172404b809119fa12e2713c2cb05fd32fe4288cbe936711ac4d94d4784a634e63fa876a8cdf17243374d3786920ca268fc56f108933ee1a382cb185533e61b085cf1c0533de1ae8d76962315c45884c9d90ba2164629871513f5315625985f3108a0b7c69b4c518742))) (q (ReplayFast.packedGroup 6 0x15944cd8575150a1c3c8338a81187a20fc83787050fce004c3f08a8312e6295c4218bcd14fe1dec6288a69080a30ea1b7c83706de1d3a5e6c56120ce2a0441f870f0aca095c544897314ae159c5e6899a97d715842ba8a8520ce2a0441f906f10761c3c38287e11506159412b8a8912e6295c2b3899b0aa60b4c41b868f14fe2f3673d84710ee61b744f581dd145915d683185610ace15944cd871714fe075c5f5424d849a004a12bc8550ac2210c12b8a7f0aea2a1438b8cff1c7a29a45e683cf062e15dc44988a320f7270c42c4bcd8ac228b45e68351142938f62b0825714fe15d4542871710b6158471e4cff8ac225cc52b81c920f628b467f8c5b14d133fe2b085670aca266c67f81d3175533fe2b0825714fe15d4542871710b6158483d8a2d0ace15944cd81b50392095c53f8575150a1c5c421883b107e0cfc1a28a43187641f4213888f1c1e1dcc67f8a82a0fb22543b98b4115021cb464e507b8ac2159c2b281d513352f362b0825714fe15d456d8a848aeb15842b3856513362f343d78b0b0aea28b471b907583aa41d22bac56104ae29fc5838a6912e6295c2a98574979b15845838a6904ae29fc4b98a570ace15944cd8553179a2eac2bb8f510aea28b27a8c84303b20f5418b4bcd8ac22c1c534897314ae2254447839b113e2f3471ec35314292f3653e8c77142915d6166834f18b63d4441b42578ac2159c2b2899b03ae15844b98a570aa641e451682cd179a15d43cf8a8304ae2d4c54042578ac22f342ba87b512e6159c2b2899b108620ec41f825703f2071a12bc1bd1c7a095a2bac83f112a15d436f4e3d9c763dca5e6c56112e6295c83c8a2d059a159c2b2899b108620fc1cd8e3d07a629a45e68a8520ae2a040fc81c704620fa41b94bcd8f522f3271ec56120f228b441f8bb31c7a1b6c1e88a690e1e3a2a83cd07907aa0f5c71e507990860c5c83a85771766225283bc39702f604ca83ac843019e0c5a839c3bd0776019a835c3c9078e019a834c893111e0f245d94beb907e1c3c5f54fbf8982236271ec83f00ce336e5d98e3c997b227c7df4973a0be21542b085670aca266c2b18843107620fc831870f20ce2a044b98a4310ba16c483787050e1241ac297907314fe2b6c5428bb90fc2004c54184e519b6071c1228cbd0726375408f817100ce152c83489c2997b15841cd8c6f15120f245858bab111e019c65e881508da12ea66dc1c9036e07541c88a2d0736336a839d0630e1e41962b0883f0aca159c832899aa0e3075c36e506f8ac2419c54085670aca07e44cd506b8ac225cc521906320ce2a0438785670aca266c421883b107e1c1438487c3164610040bd8a6920d6071c1188251048a2a0c8378beb14fd41be2b085530d1e20dc3a782cb0ee61dec5168a8920db2eac37b506b839206dc1cb839b13e6075451649738ac2418c8338a810e1e159c2b2899b107620fc1028c990e0a35b4831870f0ac2159c2b2899b20ce2a0464c883f040a20ec382852f20be21542b1884312ba217483581b707220e640a88972a0d716c42b08843107e071c71d8251048a33343f9818102e6270c2a79069a0761a02833c70f0ac2159c2b2899b107e1c4c53f906583ae2faa831c85b20bf1584831905f1485418e19f85610ace15944cd906183ee394282fc34b14291b3613786cca01709ac80550278266019c0bd83c7048a0e4202ac055204d3f7e02a8fdea01f0154807501780aa405a7dfc0551f7d404e02a901292ef01544bb400b80aa002a726c0551c9938fe02a8e3e9c6f015471b4e3580aa38d25d9c0551765385602a8e149ba301546e84e0f80aa383a700c0551c012dce02a8b72977b01545de442f80aa10ba59ec055167937ce02a8df29adf01546b74dbb80aa36ea6c2c0551b0930c602a8c309ad301546b44d6780aa359a622c0551889004e02a801280230154008401580aa00525d5c05517551ee602a87b89adb01546b64b8780aa2e1a5b4c05516d12cd602a8b349a4701546914b0d80aa2c32585c05516152c1e02a8b06933b01544ce4af980aa2be24ddc0551375260e02a898296470154591406780aa019a4bfc05512fd223602a888c903f015440f505d8e4a1f9c2448706a0b71a3438986bea0b3015430d861700cd415e1a78ae08eb71a3c3ad505584fe079a829c281062d3b8e02a80151dc5414602a8bab0f79413e41f904d8a1a143c2c4501180aa078c808504b87de29d2824c83910763faa823c34910b5332e4528ccaa02b015480a504584fe057c1ef504385060a0418c504180aa22343b549679016259a64ec055109e0ce43848c9d0e0940fe81e85610b5140f605680ee9bab060c6ea503b80aa18843128066a073185c2fb50338ede1da41508252a05f1da43b686af203b0a7c129501b80aa187430f8e371ba13eee02a8fbb111d302602a889d18113b861b48d111472349451a8ee1107220ec3a08877113a28f45b88a331fd701542388acd0db21b74619850f0502019a770c3691a4a28d46888a3910e6380c44e8ee09e03210441f81811e013f9e293845509bd3f9600d84d904a93f064238fc096ab1cb45aa4fb981d60cf27d9c1d71c753ec617682eb129d3e3e00c80f099e305e46784f8782aa066a7c0c777146d3dce38f87049edf049c1cb4f538e2628d27a7c4870b493d066338a369dc328cc5b88a3c9d93) (q (ReplayFast.packedGroup 6 0x44b65598b71157944ae031806507bd088e1119131002644ac896513394de0ebc519512da25a432c1bf8223024e44c40098299053e11b403381d3050944b61119131225a004a898c18302f6311a896d12b225944be45988729ae724947a18d72a1fb16dc50d4d738d862a646b990fca25b020c2b180170956161409890caa24b382c8928aac8d8f382c363887f14ba0e94519512b8d5e4482894c2eb0546449e12581c6a24b2aec3ba8abea2473e4442d5121854e0a7c3b5511f915620aa111c223095602142b180171d4604c42c2511d85ce445406781d900cd04c60a7813096db0b345b6511b8cfe10b434051198ad221442d250b19536297c53890b11469445e57c8894a22b0f34889c3570621444625584990b49443e55c8aab18922b02492cab91556249456050fd9e8643f276fcedf1571443655387d31549088e39f8222a1fb1b0c87e510b86ce30f2884c367062144163e3874ca2032a2431d8aa2a1e343c453f50eb953618ec54050e5950a18ec54f4b298d562ca2111c74104453d0e6a68aa70d2a2a926bdcabf15763d0c55642238e723a8c11185ef0a3e12ac6bd867f0d0210b48724d7b8ac63a8c1c5837f0446149c2f784cd024e019c255910509b6225422f870f0e5a43ac0e9828505560afc6bd910121d228f2880ce0b220243ea883ca870c762a82882c087010a1694428841103a6440e15f828484473a8c1bf8895024e0e2c2b1845f175e17c4328864908da019c876870f1c1643ec39681d3050a0aac11182bf202e35ec880c85910b626fc561834f16e229c287fcac3155543f642c8aaaa1f72adc70f8aa8a1f3225444783bf116943de5b88a9aa1eb07dc0e350f39576025455650f18c762a62877c853108943b655f8ac11576319c55650e7a1ce28ea875c1d51d4611b41c58127202e019c1118284a1d32afc53c8aad069e2b6a873ca27147228cc5648ada9af72acc55c8aab157a2b043e28d7aa1cb158c2f9837f112a1d0445750e384ae2b32870c84d0b55437e093815b072d437658c8322931f049c42485690be6191c329859d00223e2c7718585019e263c7324fbd9f7a251286dc06709aa311286cc2df0ed61e6c59a8f6fa02a3dba86bc17f02f20e6286ac2a30821434e031806507c143463898c5296ef15bc5bb4f5783c60d8c18c499d91463d5c4ce4f6b91563daa867c2c50e4e08b2866c3d50f622242865c5631d4643266a285f6a18f18642b18df3111e1e7c5d9815102b63a8c2fb8d450b11118e23184b509fa1172862c5c92181430e42083149ee71a7c7b94e6f822639ba841c48b2105430634f871f1fd542fe0be82e50732375413a8254a17b232c4758118a177224c1e98bb2a1730e946d250b78b7e3d3a85ac58718660342859c67321652e563968b94a16719c42c150b19d76287256ec69f15b942be0768405067942b6248870ca1570d746cc50a987fa0e4a842cb5f01d64212853cc9d19ed42960aa819ca14712f422e50a18a62060c1538012a13f101438082dd06ae100c6668338a13b1fb43f58ccca1371f9c3f48ccca13323d4467509789ba40ca84ac2dd06b235da849c1570335424600a80110026266a847c2dd06b23662264c441099131e62fd8c78a11b08b41158279058d422e16e835919614226033908788e6160a842c6ab0d5200f2841c72d0e0d420624385ac837f1f9415d8828837306fc0dc8228a0ff17dc2f8817d0cb540163ed90049b3307fc42783388b5b36642d6482390b60d4450d481b9046206c14243cd879a0f2c033507d9aa23fb40ad906f8a1a019a833c56320c7311c2f8812709aa019a74ac3af05260bf480681f31d2a07424b5c3ef0d2e25aa830c8490b8234126e7c3c71b9d417e3a085cd198d3e467c88a130692283a7c8c3530696290272eca1f06a629ca728c6891f2219fa71ece5103ee00fa67fc891111e18ac71b496b875e0d041658323064a313c578900d05fe06b40a484fb12d524ce1e7883d0622224449982810a1e1eea2b9c56104ae2a1c2b385651336210c41d857307ca0fa41fa8a6914860d7c33d4bdb913a383a4b9c625166915ce2b08973151215cc5348c510ee620fc2a985610ac615cc534897315122edc1d08e3d19fe095c54385670aca266c0d1884318a2397416982cd148628b41ad8bdb114a2a143c28a7f03ba1b7c2bc83149cbb29ec302860313d226c44ba837306ea20dc7788231022e1d244678a83117e1dbc3b586910d2e14ac53f8a8118fa1c7436c4e3d94f62dbc53e4cff8ac2095c543856314f616c42e5804d14fa3964602c193180925ce2b08257150e17344b985610ae629a412b8a871076154c43a8cff145a0b3439b872b1cba29fa67fc56104ae2a1c2b385651336285441d8873113629f44218cff20c2290a67fc34718ee0e6c61ec1d5062125ce2b08257150e25cc1b38a2c979b224c44787af1c6d2e4e1cd8c7692e7158412b8a8712e60d8452149738ac215cc534839d167628522b9c56104ae2a1c2b98a7d06d22f322b9c5610ac629ec12b8a870ace15944cd884310762e4c54485ff1dd228b41b2897306260c442b981dd10e629fc4538cf315092e4e2b08257150e0da42b08257150e227441d8b9297d717345df4973873625ca5e6c83b0b9622a443949738ac2158c5b78a7a8aeb32bc18842578ac2095c544905f10b62fac521883b0ace) (ReplayFast.packedGroup 6 0x142c39f88ad20b21604255841308be1c3c24c872d124a10041dd82bf1e4e45a41248285043e3df421f4f27a0b20eec30c85630bf610b4124916d0d5e20e442086f5183d249630c90590ac617ec8b19175124a45b43578839108243a48bf841102fe04b4793517f8bf6249404182a71cae01fc2f580f5017d45be42d912ca1d341642b1916f054e395c2f28d04924b449449290e710fa43a28b1c6190c1e158c203916322fb270c42c912ca2f72a0c31d8a9ca2f334645af86511999206e0c1881aa2ef213442282ed05d6307a8bac2df202a10ac13981d9072e04b4097917380fe10428b8c8410d5e3c9a8b7d163082205fc0c185aca2c7102488c86510026458a215c2df085545b689082490ed61dbc26d87f4a2cb18540334d73a2ca35cc43e5167907a0b841718c1ea2cb33ac8adca3919c628da8abc15d02be0c5a4cdc085133545561ac9160a22b295c06e8a109eaf0f347ab44138e72104a87dc2dd222920460e3807e8827104c111845f0e7e1d0430786190e1e270c396885915562acc34688109a572a8c6958a88a05f25144c38cf30039400e1d283a114553c9e05f807c964329745db8a6e88272c8411184991e4e060c2f28651205e104c6668f9590a22d3a793c5691642126425585a5223216b441c817f2242104a590c741164135ee1e683129643088c30c85fb08be1cfc892887d21d9266e0438412931f16b467885f890472a8c2d98a88903702140bd8d450bf120465558ac116422af2363c823146510b67a1842d1af510a6343842910e510b6892887c844711c4111442ba02a0c5a111c42b0ac6088c44a83c707920dfc7938066844744c4215842d1022450c2b186c704461c3c255846d08ca251404089871036266c4a6873b0e5200745b8894a929b02044a6481ba28600f40409163183e2cbc208883d131e019c12483bb2005204621691310ac610ac3638223010e0a9c1ff829f080e44848ab915b1072210409784d5072e12ac24c84a70b0a40f40658b4f00ce196c1e38e510e821cfc457442da26210ac363822308be2ddc5889067188e01fc4a28081007a0104124837f112a12ac2538ca70b5a10b43b5868b0d4e252c5b8801d0e763b8c40d8fb722a910b6020803d0b5a01fc040870f22be3b8c87d86810cfe10b440888ae90371c3c7ca86c30f0a072440d801ca2bf1cec39487f4a2b71da43b6883f071617da8abc2a715ce01fa215c471085545362b49162885710ac89885631e82455c008914d1d45455e21582232262104c20785630e1e12ac2329163010233b48488f61129b3b8c42c85b71299455600a80110e1e43ea7a0c563229a17ca215c2230d8e44c42b1845f010e0a9c890902f15ce1a2c41c88410d4e135403f84ab095e12642538585026202b46238b4f0cb61d042b18585015a033406082a30e1e10ac44a911707360cec19c8d01867e216c5328d01147510ae14c82a3054e1c3c7a0833b223e10ac11281c922aa44b6555912d15814556361885b22a729241a58a1a9e8302b414c829f0546100c19c821f1e8140be1538e57205d45462378066a29f2c4459f85f0a287004429490318ae240c274ac1ad1d2942e65328ab915822af485c8a3aa2370f3466bc2e319ad26de3f989b6a21f0f3418b4fd594ca28ec16683749e83033406583db050a019a363c7390d8d008601089609ae729843bb8a6292ab0b341ce83748d8f088c22f870f0ac644c436390cb025e0dfc44a8b3f0be235cc1ff895508be3f547a049558ca225526b9c5630d8e088c865812f167e17c41bf8895071244c43878d7322a2104287dc9cb10b135ce22f84071ae63f563248955802a25526b9c5631ae6212c422845319da170460f4d7388be35cc7a0c46519d935ce32888510e0233348aa4b3f9a8a114404046c7a2621b1c865813109563caa363d1310ac6088c8ad873f2236104c8a78d7322be449422f870f21f612ac232807f167e43b488786c7226a0bec51d8f41146535ce898911b0826021c32d8d731aa221248b34d73a262446c20980870cb612ac898911b08260a64151856308be1c3c257846500fe3f548a98225039235ca7eacfd516bd446e898845f0806446c8ab8f612285458616e8314a2af446c898915708be1d04387872d22d1455e201856322ca458a88dd161095644c48ab8d450a3e446a8b5c5bd22b9458620191310ac6117c387872d22c21d048b4cf43124a35ec42c8e0b0d7e2b0a8abc56322ae17d2689cd13146931265298a3d1512278c5124955994e25146248954a2cf12642328b4f015a01fa8b2c5b10806194442885c10022427c7768e6517823b8a5bac8a716e9458e3288851002a004460f51618956457642885a91a0a3334075848d0081456e8988223081e0cec8a7915d22b5457e2e585850262432a8aed0cb026212ac7ac515b810e196c8acc851093211945a780eb00fd3e0e5318f831471455e0988584a2ab0ce48a9c33f221d4546232807ea29f158c04380831a8a17d48a6c131229712ac2c2514995761f4c55a514794ba299456d8a62a28719248a15145802200728a0d14112bd450e00a80111dc645064aa894518ce0072567cacf14a20d0453b4acf95922b3a887c85b221d44fe16e8c02a26f15bc2b88080885710ac89b4131815e04c289ec14d033544ee2b7857100fd44e6439913788521a2289ace0b10fd))))) (q (q (q (ReplayFast.packedGroup 6 0x225410b8563043e12ac396873923b2070475285f7024e39041e38d589c830bac22f90ed226a0e6c1c882451ab311b403341c185d61c3c8ee824507220f1c13d83bb225a070441c91b303ee390442d41c1a25a074c257870f108a07046ac51dd8be217cc27f812700cd476e52683ef14e547662b182170956087c387914f1d4a40c44a7c95f129e475e42d803d007e0cfc1a28333131547560968398a3a7158c10b906323a30f1c44a51cf85da21128e6c7c71005470e17586ab2385472e12281c6936f20f417589b6a38b0b2c5a949b780fe020403e89b6a097412c527514194e20fbc5254da184a20e62255c217043e0b7c255850b0b02416480a8da1085512ae25591410e52158c2c2821722821bdc10f80cd019e472c16f846d0e7647128e5c2df0d921b54239884510ca405a8a0c4ab22814726537877b14e5471e239842aa283085c37b821f238e1c9410f9141042d470e0fc9126a283158c2c291c3019a033c16f845f08da40540338391049209148a051c78ac6161439f91c3019a033c16f846d238b40540338391048a46fa8e1c0cd019e0b7c38786d508e6405c80a8067067e0e44122885b12bd449e8938012a3831da469587f49c37021c70d51bf80fe020403e8fbc9c432dc452e42178e82085a05dc0bb1c4146f62b19193219635148ddc085026133a6695805d19d146e653883e71495345642185f71e2a34528dbc881200628a46278a549e83400c7a08a28a36b12cc6668332a32f27ac51a49e7879a279a8c8c569094e126425586470d0216b40cc8cf10be502d605a803c9f033e0451c518f94be0fa4538517d948e18ec521515987de295202ec4db00b9443e01e803f005143fe16e8359062136f66de843c842f1ce410b50ef89b619242f848118ed6322440887f49f870dcc0b5811a9f3b32ac50f4f7d86ee0dd4148823c9e830ebc52a4e1d96c225926afc15b1f85351e73489f0842f158c10b4d01a132073a15ac2d314a1085e15a86190e7e085c0428f151a8a135444a8af90956129c44788b50c963e742f9494d83de089606f8c4c842f0ad430c821f0e1e25346a38895111e3d044bb839b0ce619247ac80c12326056c26a80671c6e12bc13d827f04ea08948ce904119d620e442082171a1e448c51d8acf05fd08966448d010449351e15a86190e7e11b44479117116933ae056803c8df3064c37c494d856a18646af84ab23150ae65248a4d14a2319c52742b58ac60ae430782b50c9617cc25584a71f390ad639f8f7d0572183c10f870f19d61924323894d225a3ef425584af094e351c357807f08da16148c980cd01961d843b38067056a0aa40fd885910b6263c51685b71419351e3078fbd1a56135489685851a8e0a9414d885b067e089470e806703a601fc05680b1066643ba70ec15502b61a2421a88ae9a8f34ac26a919d0ed6090c8cb4d2b8ed20a843b7494d9efa0ae467586470c92183c38784ab08da34ac0088013129a4242695c6a70fda46743b58243232e1612675c2b90c1e3d024c7c34506a2283a15cc73f0e1e1cb44c782b90ca645f215cc73f1efa1cb4255898f08be1c3c15c8e1d0cb6021c26d87690eda21043578a0704a609d46758581232533ae8968d2b0b0a0c5c2fd8cea85731cfc7be872d131e44b4456872d0ca23ef4255849908da087c3878d470b0a186c82c85e52336456415c4d478ca23ef487f8d4700c2443c8c780b101a1463e8ca918e9f7b00447de518f80c20ae615c885aa21f03340ef8fbd00fe0b848874fbd994e252c0098fbca21f090c817807e9a8f43fc033815b019605546a350ff90721abc8cf4d479a8e01fc87f883d05ce40f42d550ffa32a43fa6a3c0131a8d43fe03f919d053610ec891502f83ea071a7e8ca4914660d1417f4dd38022329c4a58013128a00743c2905a931f1cfc7be872d225a11b424c84ab08be1c3c8c885fb0c36160482c898f1fa2374c17082e3205d3f468968d2b19d7216487f8ceb137d374e0ef9155221d263e682898f0b5a446441c883d09b6443c8c78dd3157e2ad45518a53147a28941a28fd09ba7374c42c51b383a6071a6e9cdd31b61463e04180e90fea463a6e9cccd04861dac6758dd2a32317c426d85851e8246448d8c0830fe933ae8d88ceb0f0a416c52f510f83be443c89151b194c633ac51c51a98f0a27aa7bec5630e7e117c38791a90bf63df28d4c4ab235146be0ef8310a35b29245b88a4ea3572dc453a4e41959e439a15cc33f1c823e4415c843ca1ef2a6487b8a9ea353357c86591890b09469e2958d44a34b29541f78a3ea347065c7ae51a1874a0dda8cfc5ab015a307a8cec6af049a1daa8cdc6af048e1dba8ccc1210256463c033519780ce094c065807ea32b21448c2884501d61abc01e51938be246242fb51918be63d0438580af231f3ac403e518d82620c5a687cd531a1d462e8658f2b231305f409851879b7a0cd2100c6510ca621448c287f1199a080460f518590a216aa4a9c85112a5460e52e83e914dd460653383e914f1357e2f88f41010a3512590cb21110231cc6af4ce799ce28c28bfd17f0f921f1c557517f95621f4c55b517586ca0c4a10fc741043d45b61729169909621128b1c29f05320a12874c77714e9087e232821e9efb1cb42164f27909a1692492ca49068a28ca209c2e51959088e124876e843f11c4111860f0c32) (q (ReplayFast.packedGroup 6 0xf3c44a87a5111a1e9c6f280c92326137405e4de5824e37947b740bb8e1e02ec8c6907aa48b273c42c518d894e1ce42e48f59198a033c59e8f4303812cf6309888d1a7222543098fbb1c6e22242d3c549231902ee25385a7094e1cfc45a87390e1e406c2b49245167a223c4498d71078a38dc42d8b1f1f2217dc42880baa48b18744dd8e3703be43fc891511986a6216a80dd01b1f75169e2b486130c8e17cc2e18647198a12642d391191405477e0ef8066a37f29d48238a4ea2870bb409786f507260a7c124840120b2450a218c87f05ee10c2253c4a70e7246fc39f912d0e1e484a8dfc73f094e1ce48ef912ca1fb491455149e7a48e2a6a363ca9f1472378c51044a7894e1cfc39c912d0e1e46fc3638a7f21fa2162363c70f13ce1b1a8dfd1bf0e721cfc89684a7249e2a0438788590b6e2872927c70f13ce464651a919110b5279e32389e6a3230d4450e49e7a322279a71ec56f0ae238f28dfc68d249d46462368cc493cf172430785631b1a279c66291bf2321493e0e08cc4a49b0d14434524b84a2071a253c73f0e7244b438784a723be4926537885b06a6286a8efc70f23be2a6c42c92478b7228728efd1df15461c3c42c92458b7228928efcb71153e2dc41d38a209d171abc0e344a78e7e22bc39c912d094e477c387924514de3a2c51952458e1e491453c8e8b147949165b88a751d1628e2253c5c90c1e158c7ac8583019e129c72851df95622a9455a8a3515e629c28b3c15502ae0c4a6c6c83d1b1a459a8dfc1df03aa45948ef8b11237d490e5428b711511490605080c6a4471e6c91151cb85d6472a91fc2eb072d486e09385f70a52486a757c1831d5d486e90d8392a47b0a7c1c94677857a1f9433b424184820e428e7c619161a219c4478b0b1a4605448658ff29f1700547c54cb39966473a91dc9bb0bca179c91cc3c70492088c4208396a21f21441ae867b0fe2443a91bc39d069e105a91aca57059a28b2919ca5b059a28c233dc2e70cf548c68399200a45f0b141b188ab079a10da910c79d244148b62b18582a4570f040ef82df062148a67c488caa33b1abc8e9919d0025425e00d86ad212d46763f2919ca44f22ac5cb52258d5a13744d2522389aa2eba7b7c2df1ede019a910c3c1058209240ef8284a42f24bc90b521f8bf631ca6b3c6af05d6359a8ecc2ed23b148763ee847b0dd1486e1ff84011dc5486620484071dc5485e574853b031a19a290ad05920cd484e6d88858a29741642b191e3019e452a908c5b913a9483e3cd84d50a9611b430b8510a41b022c046841ca417145c37452098a961442903ce3711294816496853aa4030e4c1c881272401480e27d86bea403092403351ff8ee61b028c6c4d50a21315e3038c56998b158c2e4918c83831c3c22f8cc5038144f60b8913ca3fb153c2e1867ea3f73be47f951f99f361d4a8ebc2e507fa475a8eecc7323ba2c9a1b7c36f1b4947de84f833696072c0c79451f58c7629a22d3c5690c8e170c2d34e0183c61a8470086dea3e71a5c37451e38ac6033c8f151f1874a0b341b951efa0e642a28f6c3bb04ee0e428f5c4bd0e9942a617290a8a3d341646235143a2862c428f3c409080e004a37ac2ed0de9479680a8392a3c741642c451e1890611728efc5f30be2049c2688066a3bb17ec25e85f0a3b304bc8768b10a3af08c41c84aed95da0202771c0111dc536de8908db6a2cb18448b251d389b61f8c3b4518d8c1e160a79bc3b51e6d456e1da8880a1db3e7c82c50e995fe0e5c14f8254a0c72acc5bc8ab89b5f15bc00a812d0bf134e639681c09a4329dc1d78a3a902729945db8a76885b2124690421f910221f48ad821f075e43a210fca37189e29ca10bc42b05be09cc40941c1838218642fd821f08be1c3c39f847108ca085c216861920b234e442086af1f3e04bc8df4d39844609242f584db1b5e3e7c69c83949f631dec5374e41a0e60e526e9c43b10d610d26d7c2eb048a0e626d0c5310fe5366e16f88449a770b141ae843497ab2f548c6494f94560fbc513481195722aac55e87751021204e80a839090232ae470f8aaa838311940e046c994a20fbc53b45ef83f60aa2255c5230a6220aa02ec56f1e2a0174695801483831d040e04385871a1dba0e0c1c10e5a158c10b84ab043e1c3c40885ef0e7e1b24409894f206217dc03f8081070a1fd43b646c98e5a1b2439f821f042e070440885ef1a76253c44a9031237d34ee0e0856300ba1cb439f821f042e20442f784ab0e1e374a2f7cbaf0bde33b24a7c8410bde34ea36ac2eb1b351b2640881c10e5a158c2558217043e1c3c36486d500ba1ccc6d788139b4213fc6d085ef19da017469c83990492093c033815b129e204c8a14d3985da0e0403f8d389b5f36bc6e9d1c10bde0e4c1768fb123ae257a6d7c2eb04a236bc0e34da18bee0e143b74ced85d6368258ecced0cb6204e0c080be902307043968563042e087c22f8b110be217cc83191d309b604b412488130e7e20441c882eb12be01fc6e94811849204b45888b1d04fe204435791be9027085c0e0856320c60924364876b0daa17c426d872d1c820a14409829b0fe939060e082170ac617c426d85f3025a418c12486c90daa2c443968b1d0e6220420e0c73f0381356651d8ab9158229dc5928aaa83831cb439c821723b2158c255821f03823a942fb81271c82) (ReplayFast.packedGroup 6 0x46ac5374f138d423c4a946c2dd202149ee50d8cab14910c7e1b4831e92d725ac3764f6d8b9e3db2938c74124e108960f781ed044948e61a0834d141d486e1a089f305fe072c738518b8a1215428b8c789039a2d02218c0250861409e00b9026885f226c21749bb9376486a4dbc2ed136d457630c915ca29b194c8a64c8d83063232866c7a7247141f63569170a0cb1ce48324fb99fbe41f264dc84f193530de1748fb89863431c6184bcd913e43345c38bcc933b228c4ce8c3715f1437619280e101be43724b5c03712d537fe01d8dfea04f409c09a442f8b9610ba321c47b0c8545ae30c91fa85171c4414549b7908226da874c2df21d145768c5905ea17f15848ae4fbd8ac245aa7ccc0151f79323604190be8cf30b7c7cc46778cf219da4ddc9bb19192bb689b8aec842f019410b51bd8b0246f28b8c83f22e1449e17591269b1b210c6c651a1859a4682885c2e1221541f6141907c95df21345774c9b8d56326a85bc561216d491e389885ea15f214485750518a1e41427d9c6a51f6540e62b190389f7321447dc4b55909a2d526b4c6af1ad148b620a927aa27f1a94923505f8c3248b2567c2f1159d3fd61ab913e95bb213c56e4fe59096417a708c0871fc913ae2758ff498031a7c60045a18b42384263ec45118f93f7e1418fdea517022c046841e9d7b1e7c75e52898566106a943c09d1ef94a161f48954a507140c3dd5263a4c628b2940caf114510dbe3bb836ea4ff078c87f4c818ab23202809c1dd20251b9e373832aa4fb2a2451e8a53144a0d0c7fd5271915249c293dd26b068e283293ccd2b140e1dba93bc161033f05d40cf527598fe2862939c367109621d2938c5cf06d221da937c84b06b621c263fc2d3068e31fa936cd0f106d49ae1a08343142543de87b8aa2a4d319ac20d92678a7601cc15952658a1e141c417526394ae29f45348ebb142937ce5198775146d32366f98c8d1c6d49861ce8b3aa4bf1a3462e525d87ca278a92dc10d1ae949663a080baa4af0a8c10451b1810a46c28c0ca671546289453c8a3d23023aea32bc6a50cad37fe02080811bfd49562b1860f24a7172c2c1514580264512928c27904f60c5a649c011192538867108a62a49f00640774c8d8f663232923c7b503b61b7a4ddc9bb110e079436f521b9fe620445d98bc51129480e0f19154a3c729fc5428c0715021f145424905882e106414481651209464627b9202a31b28cc3468a34a287077c87f511794ea0e7451c50ed8eca071a833c273160138061b18e009c471a5471149a589b62692801c97f04ea0f7a2d3c5a7056137761b181d5063135ee1b18d7a9b770afc21a4d158a0217e2662cb3523a5324e00980151289179e2f390ec97b3156458c4b3d83321a1257dd00310fd24a608d8bd90565017635684dd00b9204603091e28f9b20f4189428b8f9a314c14588028c3f015c6dd44af8b4e131a253c6190ac6224c44783c51c6e14342818201a3263fca05dc4a70e721c3c05d8aab24261c3c50d820117ee28ca100c201079e3772100d11914dd02ee25387390e7e1c3c05d820115662af43e484af157218642b1881108be3fcc77c8c07097a17da2d3c929122112be1008ab30e7e2af43e4868d017628ec50289cd1322129c38785a715422cf43b9888d0f4e04dc30f8c9300aa331453284af150e39842ac855716821e1c57d44af8f9216fc2578f2c998b158c30f9067024e450c90d85f705d613740184c938e8628ec55e88b514ee324c8c68a649927223430f8b51903e224a59ec5a7094e1cfc69c8b3d0ac618647f990f9222e13548c94b3d8b4e1d0c39f8201157a2acc05d84a7116a29dc5a8839b192634522d3c20115661cfc55e87c90b4e1dcc2e48cc5095f12bc59e518d873a34522d3c4a70c260804559873f157a02ec69c85a70e8622544bb839b20d6345453b420181761c3c8c884a7017618641008563190e16c48b0c585222348b424ccef92195080638784a7017618648b0918d190e216c2d889cf067e263c2b488511e5a119424c9111040246141979194a31b1cfc25380bb22c21c3c8c6885b20ae0d444bb8a12a31b1c3c8c651618e1e28348b0870f12ee4464515518d97ee28828b0d06310b1452e1a88adaa0c728c42dc8a0ca03728a41a88a10a01728846f18a9e9edf0a740de82089c7b060432d4de58ac618640e08582967b1c3c59e4d158d1a28ec4e6899114ca0fa416688371826349c2248fd506e602ac0d5828f118623fc48381f11eca27ca649d06b191b18744474b519122129a5a6c4d520d52cf640085330e1e1a343e481c116a113c644688948177129c39c873f0e1e02ec5598abd0d1a1f2427883cf06c6186444a8b3d157235c45a68b8f19192cf61b183cf1bca0f3c64944f18176288c39f8abd094e0bc438785d1167a18642788359231a22d4449888f078a38dc2818b4d22c2464c28bc5691c7913c655c877514ee2acc3e4868d14a21b241a386bf0d82418c6cf874d100213c48058517039e3fd449488f6967b1cfc253901b116a2cf4030914a991b0c4468a84bd180d2d363b98b4d156502ee25387390e7e1c3c05d83cf1bba3dbc30c88951ae249141b18c8d171e0c441718d1505c22cfc7964c8d8ee63d0c3878c8c9edf129c05d83cf0c32225444687a7229537961888843079e0c4418c82e11bc9324e64988949bcb))) (q (ReplayFast.packedGroup 6 0x2ac455f8a4f15ca24262d88f28898f043c4db84a714a629e455a834915c1129e79e88b5218d043e4db85d1158e129c4c889cd140a2ae45288abd14ee2aac55987c50eea2de462991cd220a07bc157851b088e2cc440084e9098e24ac484832100a63e6c087839f1ae9129e4db8ac7237e4dc48b5864710a62b1c2b190311966129c22f9374894f158c7fb90b3094e2d0c64b49b7936e45cc5608a5314f20d2434f85632663216c42e870f0b623faa8b9c9b70d3e45ca8e1c8ff03e545ce2b190c70c3222d433990b322ba11cc86586d3024e4cca6cbcd97146d26de4db9371206345748188673116940c630c9330936f4dcc9b8860f0ac626dc2538e3f11263fdc8358b1f1dfd26de32586490c1e158c85986731d4a432c7ac903108ca11b44db906b0e16225413b82810722470c8b9537585724dd47a28aab208e29ba9bacab9208e29ca9b9d16b26e32b045298a792656411a8b5c8b522d54dbe1a38a22a28b00548a25359999a12cc9ac536d83c2260a9b5c7810f06233a9b4c1dd0db54d9e11c837299eb04b467a53658d3e1c6c38151b9a37242c29b1c11b034e0dda9b0ca9b190e2a629afc27304a91de6157877910054c760ff8f7295db4c74576535d83be0c5a79ac2b31e694d6e4c181e100cd4d665c18eeca6af1a9c3958fae87c310dc21e9073079a0a0c0ab83e0a6ab317452853238e5a4c8a7adc8931eb6223a9a9c1f706794d1e9a385f8a5d7321c5e08a1a856f1c9405d41f5856e1cfc0fa81d3044d37fe9758dfe8bdf0aec2f750539fbe414a9a8c36b044d4d3e24a84b0a69b2b3c5658a3aa0e31ce48384ec9931e3b24506516ba18e45aa9a5cabb157e388c55a53498e3e1a7c96553478a4e115467a53459386391c5114b3788862cdc275516b8c32129c447889322d60a0c3dd534395761a3c5565341890a117299fca390e2e28ca99eca371472369451e533b8e5a089a085ca47141e042c520516b8ac611b4281916b0bed0a5614a8a06a6731e7490a519996ee17c42f984d502422cd48cc4fa588f63e9299bc6a1259547ee2b191fb0be54cd66408836a3a318643d391d083b71a940ed86daa6672ecc033889504fe1b6a998c88f1126129c7adcd711eb538fe71f8892a65f04ac67a532d9f222172995cabf0e2e2ab2994c6a90d5601f2369c6d31a7143ce8798abe891f1aa42478014a64f0bac01853258d3e11ac330884505da135a7e8cab915561dec5604dff955a44cc7e845518aa2119401d8041256d15462b185830c2e37fc2a8848509610bbe05882eea64707f438353218322106298fc2df08560f041398396a63b1aa40404fa79f4e4ada98dc0c10bf6161298cc6a11fd549d6523927514b54c5e2e68b9ca62b0d9c9154e4d9c9a417a989c73516ad3ebe3f68fae9e3f211c78f531183fe0d8464e8d76a61f226c43752f9908e1034244854325f14c36971845525c94c2e3b986d922494c263f68770807f010401f807f09ae1c1c35387f2a60f104494b5305810601f41769296a60729e41f78a52a60328f449b8a78a5ff14b42988702a52f4a5c1cc52fd853a0a8438252fb946629fc52489e314354be62e784b9042a21d297bc8a50e464bda3cec2490f3a1daa97bc84716d532460978c91162137ee0318dfaa5eb07fc38351058d1e4412979c52b0a4e326a68ac245072d324668a8c90a5e34b943808b230e094bbe15387f2a5db1f1c60344d7807e0104384448f891e135a594c2eb16514bae51982cb14914ba63848703054a1fca973c875094608b2972c70919121c0a971c52b0a4e1c0a8d5d1ab22654b8659a876ca5bf4b3451252d39ffa4b4c20852dd878a224a96dc6950e9d4b6691e86f505d601fa8d5d1ab14e1449e0eb91269853212c61451db907a20e41278b689f6339148ed83ef1f614b5e14081e6a5ab037450952d3853220b2968c9930be54b3e96586d90a06019a921d24315014b3650e8a2116e2286a947d28f14e14b2e36e82810db14b268d68a4aa3b336bc09691d919da01f26d7c083010a36ba963c89d063d4b1603180610f8126264c489c513fa2362961c981137a27d446c52c18a1e1ef26c0c369114e36028dac40f23694afe15d81fb045919863528660a47b48f41cb52bd8ef628da95dc0ed19992ec660f80ef17614ae65518a2514f2294c0c9834707de1062783c2eb1e0d4ad61d78b3aa55b15a42d285a9255a121c95a52b7897212dc2828550a2b30c94645915898eb0e7463a4d7f86c235fa95aca0319eb17e467a85f2a29b19443298013229932c61728407196137ce6f98a3890d30d0443452b3949229343ba8a4ea563078437052af85962832956c5690b4a16a422a8a030bf14aae14183e2a55300f401f8338a47715a417582ed183e137491d888d110e3eaa91dc05d24763372953c8a716c944de26d91370bed4a9622186c4a4470b5c45f50d985be1abc12892a521b21f8c009812d072e488c80a52a58fca093c86c508d86ce1d0484652a380c601843de52a1a02a019c09390e8a53f1eac668529d8e6e0d9c808529b8dbe34e436d529984763aaa94bcf9f04a947ce23c91f292d70b2c1a0896b1971329642582e519494a5616583ef068243726a4ca351466352451e4daf89ba36ba949c4dd0ee125361a083ed1cc60c944a68592a523313c5344d1f8d5a347a921d24314fd46b68d68a52a51f) (q (ReplayFast.packedGroup 6 0x41746665101a20228928c8d27514d9440653c910114a545e653e8a890bfe29ea880d1011b6945664239316a20b16d46da50f9902a12e26dacdb5185540ae520902b14a541ee1cb839102f63ff2818c3e50722389671291a49fcf29745338c6f14c139167228a529caf2f8c88a832899cf2a3454b877b1521274e4e98a7a996b29141f78a6a9953285453e8cbb14d10e3e1e1838e96871cf45bd49db9f3e32a41c940d18b82158406880c10b0a1ac62fd91b681a346046878ce7016f0bfc1d783a514a902b62e088492102226c3a0887506c202b405b847101a103ee91e930681a31d048408fed1756221c95840b78b8221243a0887506c22dec840889b113a41ec2b080b71fda161c82f90b50c562eac0608ef9002e0064058919f108a11d47f386b1219a0b1a05bc741109217045bd887506c2420419f889b113a41ec2b0846508da02dc5a78bf508ea121c31880d10cb2102c0be8b431e86395c8c890f9058e45fc06080f701f616144ed85fb2372199c3748a9f0e222a625a1c849169e121c5fa889b08ea034432c80830fea05f4205846d1fce119444e85c10ac22d0c0608cb51caf41ac8188392996b21245a78475058d2d0e2c2907d110e1da2068c46d113622742e0856110923cac77f865301823be475280d1058f276c8dc82c71466349c51c49db94c629746938a5e858f43e468791b9212e29bc6938a7481d345e452340d1a47641ac900923d082102de2e088490e8221d41b08b7b016e3cac30c8f17030240f205bc741109217045bd887506c2119419f9081113a41ec2b08cb520c2126c05b80610c5a35444ed8b4319d640f404182c7037218b444a88450d5e35c205bc46d196a41847f38475109242dc5018465113a019c06889db01d202dc0088e57111648f419d40d19406034c44e85c10ac2212460f80d10b0a222c443919b1a2a3d0c8bf91049caf418423a8849216e034c44e8561002e276c07480b70022221c7cf88450d161ac472b87c3220b343c8ae9159149629245208711220932d6069889b113a17042b08181207a03bc32c8585010e222c2088cb52323343c8b5915922f3289c507917394823afc51f516b946229b488d8a46a2bb412c53a8a3910d2293a88dc3ef10d134561758d14a20b1ba48a08a3510d2292a87cca1d1436349c51050c7a35e019a84bc34d1d1d3bfe79586191dfd4206424897aa0f71cf444c8ba49f1b03742da8c84815b3e345af8d19015a03a479586591ca614c410a90828f4f224c3d38b86a0cf07fc5aa50658f52341a818c2ed264d3fde0e483049a03416c42c845f0b6216cc12b858284cb2d04401809704ca3402794c64d210136ee44d8d979122223c1e38b8699af1a7441b4c979fbe33fa61cc6a70e564c425eac45525c61382591c69f181e2b742028b22962f121423384b4961b019c5d98cd096072104421845c95db1e146d54ae5a6aa29924ddcabd15662c1455c492b9b76019a484c20b0e1123fe244853f096923263ad81cb17da1a3c6398c6f23220bdc1db88370d9f233c74b8ee48caf1cd42e690488c4f226c448888f0c4e38da31cd0652631187e16f8313202e033c140806688ef2c34405889480eb07cc47d88ff117601d42ab863908ee164a2a8c41505e246da253ca3f13d6289a15cc6a11c2a1b7c0f281dd206614040334203913e3eda0d2d067212d043e59b934a817b043c10184a714a218c4560899d017a28ec16585510b6216fc5438a23068637dc65580dd1c8e15647bf822f08e23fdc0608a0513220c0415c81a5189a2aca2d3c1e90e0d154630c905f1e56457486590f9029e2eca253c4a7021e080c55f8a4f017a28e41a2890910b912be2a8885c894f080c2538a530ac6169c38a8ab50d3e11c49988c65095d169e42d855186962892253c2030aa2043a05ec6190ac60f3c253889510721a8c367865719ae02f22a8c55116061c545258f290b62232450e45518d3e129c48484eb89d6289c4c7885c89d72174257c34506962832253c6190ac60f3c4dd889508e611ac75290cb0dae2ecc88d80bd1e2a049c1708bd485731a7c38f84710dba2c5c7fb4203821e0ae456085a7157210542e88aa104062af43e38aab1662301c3ba8ac7156647343c388010516349c12f82b10a6a111c25742038ac62aac55c8abd0f8e301c25e86191e2a29442e884a70e1e13ac55e870f0ca2213461c85bf16be45e41018f2b015a1542275c6e30ac62ae455e87c7180e12f430c8f1516621dd434786310ba2386c32d8da10a2614b459b87070d8a07e40e481a709d60f3c66b8aed08ca0202275ca87132228ec16588370ab211849a244a795421f1c6038775100214d459b8f448573043c20a85d105722aec55f8aad265613aa15cc10f0c3e0ae45638ac3158e484c56384150ba213ac5268d9705e20d8c253461f821e169e45186130c3d13ae3e38f450d1e1dd48e686c1180e2cc440082650a2a13ac14485a68573158c30c82b915861c3c4958a4f136e2a7c6fc8a849587293c42d89b786962882263c23b0ea10ae630c856305721c3c38b9153098e24ae329884d091616fc8bc8f2d04063cac232919e898f2b0c42e42b98c3241ec26382b908be3cb2263c10f10b60cfc1a284a78c3221642d8905f1e56457422f90cb21f214343858281171e28cc7a28a36821f043c26384a71581131e08789b7098e) (ReplayFast.packedGroup 6 0x1f84718403186c6410c02a8bab1806377442182e31c6600c27bac7e10d4e1e6c41484fd0ed1048609085f69ddb02241144ee3a0e6100421d4e858fd21f9c00a4e6b891238ba732c6a71ee930165498a8514422a7c55f85b50c6630126f2c0cf00cd365e56d8a6e9b2b17245664ccd9ac229ba659c0192169329e2858ca582be18ba0a3c1cb000a00ac17e81471cd5324e1ac922b20d9080682c820098c300d401b822f134d312e3118892983f16cc3334bfd8e72308a5ebce61144d2e2e6cb8bb30c520f244494b7386ca22a443b4b4b86ce2b62597c6a10f3e223c36c850b16e52c6e5278a490e22292a4cbc5c5261d262e73a8a2c930f49ec53f4945928a20ec98b4577975615dc7a849459cbe033c4a28bab00ce22544a5c50d0b0525161b391ae9283021c208493b943e2a44526861f8b6a2e9a217d3150c3e1bdc16f83c50b9a10bc0338917819e397a217c50d20be10ba432c0cf11191e9e2e6905e8cf3160c2c2850d0e15187e98a8baa89670b7c1e29077204110be16f83c506ce442c8d783130c3e033406787a50cf204cc041817b04aa408218ec5cd0b05010616f83c51122224c5ac8bb30f6a054c8ab81dd21d100fe3c0887c80771c8434f87088027004c6cb401f84e208a200ec2c50e7e35e200ac0111dc610bc18e4013903e1e9a008c0150026004400f8eed003a261c01d84b32119007e00f8fad1cca00744cb83ef10ca278c848401f965e007600e92711f1500760098011002a261c00e803f12961f240088013002a261c01f894b003a007c3888b8b192500fe4238729007d007e32f86e3003e21948488987002600540088041007620c42aa893b0b9a4adc39a89451bca3e6200fc865212247cc31d8013002200542178917003e333425986430b2a2f5c3758b1b13162d2c7768e61194a25025c5c65f130e004c00a8011008200ec5c54bd78cbe261c00980150022010401d868d19262e2e39a85cd256d21960098011002a21924c3c013002a0044020803b130e3e2c39d8b8b132e10bc2e6886509724244299863b18c23992432c84910c92e3631d9104971712cc00a8013002200ec39e8b8c965f0d8459748658b8221924c3c5cf130d10be2178e6490cf188c433442f885e45140088013002a16c44af8b8b2122010401d85b5130e3e2a5c5c84910c92cbe00a80130022212c95482e5236921ae1a08f3890cb158460f442f8ff2257c2d88013002a0044020803b165e10bc432886b096e4adc9878471007e3e62432c95f0ff22cbc4bd842f92be16c400980150022010401d8657108e219495b842f1f312cbe3fc895f0e82257c56c89ab0b62004c00a8011008200ec43b92b711363e6256cc6571351272e1f7841c930f1cec7d4495f92be15844c38ee2932b188c2c2495f9dc626544af885a932b16c40098015002201046668987230a3eb41a58e64930f42442db8e6492bf16c400980150022010401d870f12be252c4ca8ee30e26261a4cac95f12961c3c2d88013002a0044020803b132a00743888986932b004c00a8011008233344ca8849169d26562d88013002a0044020803b0e1e12e42a78f8b212216d4732495f8e1e16c400980150022010401d84b30e0e26544af884710de43e4423870f002a0044009803e932b00442598013199a005402085b10e1e272c01d8995096e007438b84711925272e597884d0e11261e6498471096d0c7600a8013002200ec259885d10b20cfc387831d132e261c1a7894b1dda1c4c11581e319250c7642c870f067e00540098011007612cc18e894b15ae2e2c8a2431d8e1e0cfc00a8013002200ec66684b3219e08ac00e831d18963bb41a28d991315265600980150022010401d89cb0a9e1c9425c4987802a004c008885d15b20d3c4c5884f26b11a6e4548ef906ca21da25fc5c90c462b320e0c5570d3506ee55181bb014f2a8c8808849014e0d9c5a1912e814f029c5519101109229e4512819314a60d1c1f78a09132a28f48c08e8506da22cc3fc872f1b2a2ff455a930103da07bc0e08abb22924ae434a83ab075a1074159890b121a237494c88cc83831cbc2b093188377170488040a7814e2ad44238d250e5621bc5fe88b2814f2a8c05388492201029e556868d0dc6294c51e8a7906822a8c1f78a252202064c2b0918106da4dec0f481ed03de029c5eb92b919660e6c85a9379089e07044c3841d05d6126c1558845037608a2053c2cb07de28244e88995152e469441b911b1676029c74b80d907560eb447788db119e04642fe84bf0bbd2f5e5298a3d14f20d041f791d917ae329a8ecc40b0ca64762653c56126f2121c7838ca7049e1bd45d8537ba602294a9bcc5a50b56194c3288a03199a310491e53778b0e142c6a84bfd908e294c6c0836714f228f45fe8b5f01a6446a5fec8471b024ddc5fe9101114a2a8a9bbc5cb26eb2a8c880c65f151228942da91009b3b18846ce53739616033c5845371909a168c0c092e4a6ab4bfc972818121c14d2e1b38b9ea68b20d41a882fe986f2b7424881ff0e42213434f840d263a30dc26b82e712ba3ecc95d53318b020c5a8f2c83d23c9394e81a80851ca619fc343815903354c9e12b8584a623212c1b08e028fab130c3ea874ca5630d8c91552758c6a199291dc583111e224c2868af8a4271b4c92a51bf8b963d628dccf8d1435469631a8a96a337)))) (q (q (ReplayFast.packedGroup 6 0x3492750c6a90d5601f21ecc15b04fe0c3c1ec47a7a2221e9c8de8ea0a2231734795842f0c324442834c397247a09527e3d06917561ed47e3538591362e2a947d28f14f149ae08f8398976315ac00d801910922e7c2e3848306c216942d58181176148b6916926b14554e0e0fc8b549f7f130c7df48998e7622629bfca430aaa2912931ce2524c53e767ce8a4ca39f021404187f69a1729ac1f48a589133342c44c91cf1126348c9bf938190763a7a9bfc89912f54ca605f807c9e033c049944ecf9d9e28ca733ce67143d169e23a85a6a39f342c073c7b1175500f6073803c9a172264447889102be4e049c1884710964dfc285806704ea09fc13d882f104e37bc8e78d0b095208a29bfc899111e18ac9c18899111e22440af839b00ce38dc57c906b04f620bc2a793849a174dfc10487f70036342a9c2c8991096343c424883b0b9a21dc2c3833f018203a417f8a0d145630ac516538391322d5a9c0c89910722d5a9bfc2a5052e209a78fc5c70e52122c78f853122914a7e398929ea6fb11ac36f52b98a1e3f7c95c537b909e0cda9bcc5fb195d31ee3118c7a995b1a9c6565331879e228c44b53198a5631f2651c63b14592d6644d862726320f5c5d942e38e6e328a15cc2e105c601f2020d3311129002e020879f1f762d64005815f05714c6644888930f6a2e1a064c0c900f94b66298865a9cff1a843cb8e7ea5af1cd458652818e3a4b3a0e1d2d9247a070c176c2ed00f9482e2c18d450be9465e0c08014a13707fc3938d771b3205fc64e909b0d5607fc393870720ba005415d92bf2676127c96b88289a03173498c494198fa14ac3b54295904a209c2a38c7d052a1db23e5c7e30fca00520b9c17502e60cf2375c7110f96482c40046938d1a1a4c0f943db810a25021a2c73f26a106ee3cb879b166a1e643b987c30fca1d643f187e11012202c4078757002a05ec0ba81bb07b61bac5568ab5232e4a0419d923f072e082496b883d05da01f46808344a50305d421f928106d22b02940c3e5155a2ad4624905b08be15842df8c32a32f2d045cb833a96830b7c1cb46eb8fc21e6459a87970eae1f943f180150f3606ec1ed8175030605ec407880b10121d643b98b410dd60cec91f83970412210c41e82df05da17e496b807d232e21c443e85fb12ce21fc72a91330e26448a8cbc83d06d6340643784ad8452128c2568b028dd705d4407880b080210fc3758d010ee6465c4f58a32a32f0cfc3b98d6106d227ac51d4d01867e29746b0836914c92d060ba817b10161dcc5a08401172e297c3b9919696830cec538839705be2bc451a43db8ee61f0c404880b101e0f6c5a08409080a1dcc52a86eb25012d06202877315f61bae0ba817b0ee621f42fd80cf02c10f6e5568ab5204a0d163468ac10e262d04375885b039207a419f8226837705d40c1880b10121dcc1cd8fdf12ce06ec202840907b649bc43f8ac115462ab455a87131a0106ee1cd834503761084565c5cd10ed0d161cd8acb079a21fc5608aad156a294c51e83451ac12b2e1cd833b078621fc5608aad156a2b2c6b041bb90fe06ea9acc83f261b1dac295876e9beb1fac6fa53018ed61dc428184de8adb15b42b5807ca5ff060c00a52e59df20e4a5e3c35d178d40262c2850b0b0d2bd62039008881f0214043840e8f132bd46cc42658e2245c43c48264a5c70e5c1c8817b082135fe4258d7ea5730e4c8f6815300cd4aa6065807ca5330efc1c84b1196ee2c4403e51ab875e46aa8b3d167033948fe128923e967b22ac59e4e918d2e3a4293dc5670aca01f441f907188e241c200fc1d3003e46ca8ecc485236b1194258481390262b028d2ca210b6e2a128c0c6a90922455e793864d229343849b88f26a1f31c7c87c5089a07642228a2c1730d0143e62d890f9218144be36d86d903ca4542882c0cf220318942c250f98ace159403e81dd1dd5433e3e38a1ea18f4bfc972407f8e4201fa7d4cfa91519242641e83108437086c484509188020e42846c7eb0fda0052108c70304221c3280ed01d053e41de2008014a0db2a5c31e8a88a09b2a1c60a8a949fe31c1420687f29f5b15c42b7807c936f26dc52740819b6202027d4c7171525353e0c18d4e9af73324040d15310b901fe34f901080630d8c01880550a1a140c2878d7b00fe0f3c04083109f331f1c55e4095812a2a4a03fc03100aa14342878d7b18ca0d8c03f81f903aa1aac0e38f570f6e1d647cc883b0e5a1c127ccc5830e5a08ac7c5c4a30e0d3d5e39382c5044d35ee06685670b1101fe01880550a1a140c03f44d7909e427c84a408183aa01fe03e86a90aca4d0203ec07d00fd01561b18e49079a431a018c841107a0b84171872d09ae1194396883d05c60b8442084d710860154040872d006231943db82c5107a0b8c170884109ae210c1b183cd090a4d04381930d101635ea040c72d006220f417182e11082135c4218363160e11946328f570f760a040404f579086210402a40818f760afc11381fd090a4d0438192e30fe501fe040807f002935ee21f817507c1300e5118a9514a22a1c5d3c63d174d00c601882e1107a210c06686a709ae119424293410eae1c0a02ac503268100c6353872d180635ec41e8faf0062413402a4d7b86c60c4c6bd8fdf1c6314342c44c039076210c2b385651fe2075426b405586c6410c7ab8d7b0f82) (q (ReplayFast.packedGroup 6 0x2e34508435b863e22642e08cc714b22e245ba8ccb06b535be1b08d4a86b721246b7835b167d35be5338a5b0bfe46da5c4c31f1132299c068c5c1109222645a18d810e7a06e45c480d0998f0c7c66385c1109222645338b431b021cf40dc8b2901a1331e2e08849063e1cf4663431f94be3884533831f14b23f946b7889b14b60ba452a8a3f015a2844837cb8d14ad0c7e52f8e2114ce0c7c2d8906f14b638845338a110b6a02b452b506f8c46226c5ee883b132a160c449888f02b60a0c837431f94be3884533831f14b62f744258849147e295c88a8c1497bb226c2e58bdca477226c31185cb107648ea499c36512650c7e52f8e2114ce4cbc44e85cd063d4cbe31a8a5f1c42299c52a8a11015a295c6da93059fca28fa950c15b111948b60ff884f0ace0cf2905c2b9062d41e60f08b8683bb41e40ee813496471c845918cf6a357292438b8a4ea33f11942c151958d521aac675512f9c2a44ba8c0c5bf1fd53e5e0188f96a2e315549c451658cf603aa132c135108901460288264a12f0b3484b514f8c76165a89dc0cd23291f5634a87d49dff158c77f50a182524c12816c71122e133762b6919e98133eb48a7456f8ad64602101c62304050e3e16f838e891f15bc2474b9599ba0bb257ac2e515e9159e5ca80cc85d330243d341358aca0ba2066c2e7026901f6066807c8247048c03e411d823a01f2094c12900f903ae075807c825f04bc03e40b1816201f2059c0b300f90ba62b3807c815f02bc03e413585d201f205cc0b900f9026604c807c8033006409a4133803204ca079c01901e5005e00b813281df005c07740f1802e03c27bbc1d70e72089a787c1870d013bae6d58a309a030bb45e14c058e6e49ec6804bcf82ae053491f4811980a29d23d1d02d01e517b65e78e1300f9080656b8ab48197032c70a84711021032e3d185ed0f421e7c7bb80cb03ae3baa065c7a3017e080482c85631c2a01f40658ea896d3213c7878f0900f927de7d789f68bdb1e7c3cb8f3d017e1dcc2f68b6921422a8c55a8a250b722b5a850d0a1224f28a486fca5b1bc62842850c9eb146a418c56b4d539536378c50e4b69957e2da453147f190a21fc433d807c8bdb1e7c05f87a30ee641642f685631e312da64f58a38824b049403e42018ac6137423582008bdb2b0451d89eb14c916766a98e25037202dc62440bfa356167432586491c2a049c3d19165002a428426e82ed049e1a843ab8b690e02437c57a85ed0c8e03d405f912700f94286850913b0bed428667690a116652ef63b984dd0ebe0bb46d183968b3b46ac70a81270f46158c82c85f71d4613743af82ed07320e5c86f8bc303062ef42ce865aa357385409387a323d10bb617582ec9fef2254370839b1fed27de00a87eb13ed12ce2e18f2882bb05745d58619019a09cc25951618c6a1772864c3fd077e015c44890b58a1e10e421b815904fb09f40334fc1879e00c444841438286052c60f4f019eb203044358abf1c9b226c7264eed9fca293a46cc11511b13a86060886a9caf17fc6274dd19a860f1c40f8bab111d350e449862d1ba1324605687e88c6f246448e88dd11ae22e40298b390c6e1574782470b8ac641642c18585219611b43854b3f8b9a352a337c10f0e7a172c452887706ce19ba565c5cd1a211f365c68a1c821f1d0408783670cde1e9c095810f06c20d9c6a48369224a1fa49ba86eb95e24a3a087c12b0f4e1bac08791250b9a31c43e6410f8f4e043a3e6c56322c11bae56586eb0f4e2cfc45993172216158c41e88630f9a01540668617176a01f259fc6eb0b9646fc92a860f10ee21d441e91bd219602bc59f91af22164a84234807c967f49543d3812b1152117c8928d49167e46ac43f4b3f95762ab455f8ab50e223d12594c60f0b9621243238b7b1e2d1bae1cd87a7224a21fc37547e98b8221245d286ff90ea1bd61b488b28dd71e9c095810fa24a3d0c55687a70ba22afc55a871115763d14375810e8257173409546b19082350c75045719d0a1c1a0dcd22d141e289c1a68a4082571cac42387a71ffe34944378369025606e42b888b30cdf46fc92a860f093115c63f487e70d61084e2b185710bf22cfc85a41b982561cac423886f0f4e34941b48213116620540dc82150dfe12e20dcc72b0256211c43787a71a4a0da410988b3102a476440b8e851ffe1c243378563108a15c403e90b5093606e2337c72b0256211c43787a71a4a0da4459881523b23a141b080a71ffe158c0c1817d0cde17ec8db8b29260919be2b190cb0b05084e0958fff0ac646fc92a860f1df2469c2fb412b9a4a0d841b4833f0f4e3ffc395884710de158c6488eed002a1ac478f87050e0607a40fc8213090a01f4095866f0c1e192c905466f80fa21bc3d380a7116619bc24b88290ee63ed49558dcb0dea389472b84a68cdf01f42b1866f0b0d3bb62448707042a12e42a1854511651ac67ff801521921ac2648c72b108e21bc692836106d23ffc2b187a7010e07f499190831f82210475090c9014e22cc70d82bb19220cec78082a909363bb2864c563237e49543078ef921913c062c185870bf63be44ed91b68d633a8435588410f4e34941b48361014e3ffc2b1812b0ae2060c7809297237a1ac42c14f1f9e3e302a2b8c57100320214997538b8b9e3ffa9c4c68f18b94e1e1cd8e5e9fff211c7ff511186c2) (ReplayFast.packedGroup 6 0x16dc8a691b50572066c0a28411002a193425992d90d02367450185fb23ca2c820a2cb8517061c4c4fa938f154e1e0c0a191c910ae3ec40a288cd121a21e4722870f1c161fe43b9828705760acc41484171c9e0a841cd907b14c144ce2a785b110a2320c96c895f0576422c15388288d9f16c4705854f1fce16dc8a691b50cbe2a9c3c189f510aa050c8e48b85271e1dcc80991330d9e214464192d912be0aec0fd8829054e0a84982918305ca0cf4075839107323be40a88f59002d46d624191b4a60b10640a28103119e0bfc18288f5059e074296cc64d216d320e428864f19051b3e0a1913320262a9c3c1829713ea26f48e48b831e862e149c788791c8a3ec49828cb9110205140f686cea5a3050c8e4885b254f0d4c7f34f479a7249522fac8a52049050e43c81431fa22b2c70545178b9a401a0a1cb830a2e1c4c9cb8081028645345c1885106ba17d497590131e8e4454837908b25753d1e28b8e0b058a1c3c0a1914d0ee615144148531216d17d65c185170e264e5c6d84517a72e494c9cd885882874e5c92985b3028621621fbcf470cd5050e9cb92a724a616cc5c18b85271e382c3fc8713058a2a9c4fa87831bf20cfc04083f7073621ec0a18ca1183e23340c3892f086a14ec289911487ef21e414b939717061c4c92980811c160b14387858d0ee622042fd85ff19ce158c1fb8829239e4b6496887f70a5617d44c98516a5a34b445ad43f7970a2e0c3898aa70f064e3c4fa939724a621e495388810c12233446585ff19ce0a5c6fc8081067e26f438785b31c161dcc29985450a9619ac0c3938d102a4e4c88a8d3b01a641cc2ca859714c220d4640847b07ee4d9a9c6c2c520524e34153843ca72f1dcc705938991560b14715c54f1c55371e3028dc697074e2414bc879052e3f44095887919ce4e5c8e48fe710f20a5c7e88e0b114e1c8c5c18e4525ee2e949298f8d22994e5e43c8b831c8a0fbc9cb9013075e2cec7f3539790f20a5c8ac8fd09b1f04bc9944145876622040a28418852f363c5c1939724a6472443c8e450692382c3b990470e1e3f9c6ef914d052e4e663268d18852f153c2458d190c9e3a1400a8829052e1c1a6c7cd8f24a64e5e9cd93989b1f382c9cb877311560b146c74819832e22ac40c854d1dc54e6643c8b83273239129cdc5b91fcd4e6642e834b1fcd4e5e3928e0aa72b04b457b4a6194c21dec52e538f8f1e1e045534c9b8a5a149c2f8470d9936213c07583310d521c3297ac64d0c9e0052734c72725e9353e74287010e0d2e0e4278e0b0ee621e40ff8567170639a48a680ed20ce122c19e883f1a9d39a670588790ee60a641b08fd11fce0cfc6ef4b8385320d741b081ff20ba1c9400a8e85057620a4413854f11610a660ff905d0ace1c946bb8d9902fe00547428299257e4c8c24f882892b71cfc414451786ba145c7f3925310f2382c3fc8b5b27261fdc28985310a564e3c8a685b5254e39a45c1884b0be23f442fd8bc110ba2204650901312b609bc0a184f51e8d2e0e9c9887924a60d7428b8b5b271e45347f385b50fee14942978e0b058a1dcc92c938d114e3f445e0901305ba2e645c184270622083c02a846d09694e3e428938ea7272d6c70582c510f21dcc5658fd101764e3441488ab24a63f9c2dc8e0b0a962f0480982dd00a94e46329865100294e3e3fb852f0ca216ba9c6c8271bde1fda9c4caa50ef62aba997c5c110ea0d8406853138b963442982ca6f10f239147d88e6299af0b5466b52bd909a2b8c2d54f5783aa3d5a571c84d107e2b8c2b65253a4a62a62953c58d0c7643c4929c77b153947de2fd8880a29b2a0c3bd8a7ea22b100c2028014a0df0b748fb5013a57a28ca7f3ca1f0ef6286a77ec8ab079a10e421b81990586019a0bcc7250a8a2092099c13302f2005a099c0b502f204ca6a1c83b24a50246332866709ea0242433c89f10cd339664e8334996f1c8405d4b2583961b0a514c729108e339465b45518b8e0da4692431fa4f63faa007cefd164a0c7c5338a2914aa003c2a8431f863e1cac77e8a551422211c0568a57005a296c5c6930496d31a9c5b44ba98b962ea25ffc1c917fd2c961b389ab063d28fe0bf80f0801f0c7c59285cb22222c942fd8a3f001e226c4548a671c4a29546a18a2910d603047a6911510d1350e18f938b16492dde70b807c801f0c7c0078b258b9a2c9451f8a5b1a86298c44c8a670bfe29642b1831f22b228a439185fb108e21bc2c288a7018221ac52a4b2594b6350c531889914ce17fc52c831f22b21c8c2fd8847164a17046a88fed1e2e45341038e6523792c9618f8d4314c61c8c9538a55164a17ec8ac8a5b1132299c2ff8a59108e158c5bb8f1914ce3d047f34b259a86298c44c8a67063e4564514869f0d4e29745928a609f77173465b4d439a86295477ec31f1c430da44d54d438ff2296c18f872914223f94648906f147d2dde5b4848516ee13747068efd25b130e60668c3899971a8439a8c2296931cbc5a44cc78cae4c4a18fc31f06ce28a46638a57015a299c1b48f411fca284452a8a3f1c4a2cea663cfe5063e0d9c6878a1106d229546158a3e863f2b6418f4c97a51a480c8098b898d4601f21adcd43192e3eea18fcfe5147e0d6c52b831f1712296c2e588a50e7a344443b8a5514220d9c67d8a2897133f941ad831f0b9a28fc52b8d1114aa))) (q (ReplayFast.packedGroup 6 0x2112825c7290ac23c7a7adc6a722ed3b362a68ecc9e03065c7714ecd8c423942760c17b002d3ade16f85ed04a225fc91f4eb58ed61dbc29584de9c7738ec3fa4e7d872241ec97182a30e091bae3758d489c7f0e442048ba7880e0052564c087010619724d5c4610bb5265e311889b2476350c71f8f5a8c4f188c44d8d431896189c2868e3691fb0d9c7014811998e1bd456c45a7908e3dcc2e690c108e204d40da8c1c81ef29f45238a8b1d6628c2062c07d062500b60168a21018a2afc3d38f0101ee293c2d38811174e2a12408c02d018a2afc73e917f108e265c64845a7805a031455f8a2122fe211c73e85b1261e3b042da8c91150903de8bf85cd222103168bf80c51d6a03dc0d6c365135503de0168e7d22fe211c0628eb517523b0407b8a8521ca3b344d58a210b6a1f0c19f835f149e037411785a70b2d03de8bf80c50aa23ad2062c02d018a3b3407b934b150903de0168415018a3b3473e80f724e6412c527917f108e21d419f8a210f8603740d68f010aaa18f419485a70b3106b643c841522fe211c73e80f710de22cc43a80c51d9a46fc1839013121103de0628ecd082a21e40168a211cfa17042e58a851d8222cc5c6926f149d031620a8879005a45fc4238e7d018a17042e5881111662b2407b8870818b00b4510834d075e105455b87db140226348bf88470dc639f443a8361149e412c4358e63018a06b40f98af111fa4daa016ce7d22fe211c3e38eb7153a172c43a83670059404e35486ab00f900b673e917f108e1f1c75b8a9d17523ad476687c7005a2aec1d7917f15e244d47cec7731cf53ade8678eb71d6a38848bf4eb78cbe1f1c016917f1cfa10544598eb71d9a49bc5268b8d1d722a0a75bc7c7005a197c20a88b315762bcc6638eb6805b1f1c8bf88471cfa3e7475a802d1d82433c7f28a4d171a32445414fe788ea37027cec7c71cfa22745b2917f108e21bc2d887a71e0200b45d28e59150615547ce4f0195261f1c5484eed94422a4c54f8a851f1a293a759c55519713a2653585ff14f139f6394917e958b2b1442d4db39136004a216c5c50ad6212421685ab0c9e493a6d3c71d1cf92f7e395856910921a9c9ab87e117be4e448cc8014819303249944b13962648f42f985f70a520052589c12d1625317e4218582987f1cb461f4ac994ea2b242e58f011dd92b262b18a75075e2884564916d149e412c59d4ac9953e29d451088411b4e2b2462f4da79f8a0bc477c85631d3d317e2b18fc5188e3a8c2fb8d510b1238f432d907d1a892b261d782f110f23be44ed83e51bf91bbe77c89da81ef003c16682f114ea288419f8fcb06c2293c8ae80f718bd09f65208a2b059609f453b86a50d4620fc2c185871866030405781b90dde3acc4208fdf0a1e2ecc0338a7904ee0e5c05b46ef84fa29dc35186a5107e161c0dc80af0b0630cc51586a1108207240f08bab14f20f8c5a39069001d09f634f8a71107e29046d38a2b15920b2c13e870f0e2a29d42388587186603043dc8e8884fb290442a8da714560b2c564869f14e220fc41c868b08e2160c2c38c3301821bbc0f4827d03920c0213ec73926a21b84287827c9b4f2e247f346ef942606e43778db314d11bbe72784750ddd29560638005250d2426423856310890c762e6831d1852290218ec31d269629a218ed013063a416450980dd262e0d9c3a081df262a242452a827b1b4e376a809d0130bf6160430c8a7908ca0ae49c38880a02744fc2b18a1301ba11b42e6846500ce161415c807d2266076452a90131bb60c4480781e904f634e4113513f8ac6033c30d8e9ea26711b480a910a863b158c18e5013867e3fec5094fe7907e3b5a0f2cbab07aa07925c4c6a5171107963168bab176607947f3831710824df415c4fe7975607943168bb30b02404a020cfc705be3f9c5d5888703ca010418b90138dbe44fc5c44fe79f8e1bdc3d488b49f6317fc8ad4f0f8d562112729c6dd0dc21a9435187b90f5a0ef409190689c9f277c03c8cdc9c8b056c1ca4e0b8ba6388a282c067207619fc2828582970b065c00a4b218d5203aa530cacb14c22c845208a49149a050c39e85cd10ea20f44418af1144d2e0e45285cb10ed2c86530870f1482292452681430b9a21dc4528a4718a231cc00785ff148a2bc43859315144d29861b38a271482215e0a18af0828b246422141439fce298443c81451fa2382c42b88a524a616d48a6884902864c5c809414390f2050c8e48b211c8a3ec495a4b2190f205147f28fd094c3382c43c81451fa21cec0a191c90b9a215c45292530326298459086310c6a339c5c1927320263f1478b4b8390f205147e88e0b10ae229492981432392064c5308b210c6a339c31885cd10924ab2590c879028a3f442e68e0b0e76212443a833f24a6050c8e4866710f63f947d8841894c321e40a28fd11c16215c4529253028647248a68b8d1fca391242bc879028a3f4470585cd0e76050c8e482970ee62e94110886f229a494c4258b8d1c89088639d854f0b9e20bc43b82211ca518fe2aa863f01b61652367d1f917d105160a191c9028a4a9c42e4145a5a2215c0a282571bbe3f9a0a2cb830e2636c442b85b117061c4c14b870f0286472442a8e0b0ee6153c7f385b7229a1b3c88291331f6205148e7864f10520aac160841d20763c3a0a2c1430e1e16c4705854f1fce) (q (ReplayFast.packedGroup 6 0xd4401181491283231c46988e5120e2952482c3a5110218144f584fb1db60b344a0890496d73d948f84291874a0b341ba91a105223d92482c875106d1a764f58783074a31bc44084fb0cbe3b6c1668b61168e370c772936b11ea1a7400181d08d3b13ec76d83a5059a1a744a088368d3b1a743c1890496cb10dc86983e095d71a3453f49c7939a264457548d9847a26444e68edb23e22db411b811311b1260e3998ed8920b3a4c3a489049283175474b81a723412416737837690eb09b484c81a88f1708c40de8d1706e51cbe1b48e02847b0e94166823d0b9621d417f80c10e5e20ec76e472f847a1e2c4548bad047a1e2c45485cb17f608f42e583a5059a21d417f80c11eb21e2c7b0872f10f220e441d88470b0a161c96485fb07ea22148f88773028608c44a04875847a1e2c4548f610e5e172c1d2887905e20cfc43b88731072211c43a92c907ea0d0c8f88a210462271c4f591350bf61dcc3b7876b1a863d1c98c48759152331a3c5c72f047a172c43a83a505e229d44f58da50f0a1dcc5398a6f0d423c9498881b88e5f08f42e58875074a0b344528905130629bc3978877067e2d1c17f81c901821e2a4c1c23d25ee21d44828a71074a0b343468837114a172c178873d204a2e940dc8a6905fe15540608f5914d52416989823c8f17172c3978b49107220ec8808982847b21d43c5823d159629b211ec78b10ea3b6c1d28879059a37244f588810ee613ec2fd823d0d6624140e4802504da355c73f88d311ee2b2c0e88e89034e3cc48654905847a0e9460d833f15b108f61d288810bf627ac27d87731b922dbc3c587f910ea3b6c16681430e8608f45378a8d1302229c763826d1de20c0c1fa80c114923fcc69c8b64847b0e945b7878b10ea08f45658a6a847b27ac0a183a5110217ec3c582cd0ac608f478d8302847b27ac3b983a5110217ec02e85631f121d0c27d8dc916de21d476d82cd004a072c35c88d3118e241c4788f7d120a2da44258f090132046c03783f9047a47c2482c3f518ba47c4055890496d32b2c520498d8686322a3c5cedb074a27ac44084fb0f1646a47c48c6f153e28844c68b6f0c12234c4638fe5120e23c45278d7507ea0d0c8f88b471ef624167b2806f02351e2e43c878b10222a623c5c90510f220441d288810c122dbc76d8aa513022aa46d2878d0f1623ac46e8fe5074a29246ba83f51dce47c46ed81ed03de08f2482c3a510f222042fd89eb0ee60bc44828b6f16d62a3489a856300ba2da452483f50e561fa497d4b6b90f22042482c9eb0ee60e9454c8a9f0e3a1a7c36d8da71b4a07242358a9d1432306c1a18c39148d238e6bf8a4490eb24141668563189e17ec47183a50e7a2dac2e688751cda16125b5c563074a0b3442585cd16d61612482c2cd189e2bc43b983e923e208c44718f550d66050c2fd83a5120a20e441d884b0ed61dbc3f18c7d0b122dae060923905fd2416471836d0e7a36d448288a516d536d639e932e920b238c39e8c4f10f239648bc8fe51eaa313c1f48b6d027e2bc427d91f1059a3bc476d83a5120a0cfc5b08b471d5a318446581a72669241657883e923e23d541d28c6f189e2db409f84fb059a3bc420a8edb05e20db443a85b12472464407480211b6a3b4c0a38ee912093d5657882cd07d23bc462784fb1db62db409f8f5516c2234c5a391f111ee44ca7aacc4f15e2238c1a683410ff20fa45b6813f09f647c41668ef11db6283c7aa899f143625849888947119601343c982390e924cd2899c1a703a1238e5788c4f09f60fa45b6813f059a3bc476d83a523e244cc01188cf11c6234c47b88cb013a03042fd8d51018e0d345a381a703a206a43c289c9266a2a12899c2ff06060d3401281a71442234c579915c9db73b6c4f2808d01160e941f4841a9db73b6c5028acb1db62814500913313ba280476d8a05074a27ac6d287730f0a27f44fa86a1254e3c965a381c91e4944ce1d28f6113e22dbc4f588811b4a27b43b987850bf627f42b189f50d42017489952a78686275276dc3a5059a3b6c060927305fd49be045808f0c7616cc33552538baa20da76dd273074a49bc4f68b6f13e20124022806b00da011c034925325860b345a392a7106e155476d89e8a54f1ae44f552878e4e40a2937c3a50ac622042fd858524e631b2929c855074a0b341b6925313da158c4f588810ee617ec65b926f1d5149ce1a889d4a4df030418181c925361b8435091bca4a70e945b789f124a615544f483a524de030476dcedb1e9949be9a289d4a4a727ac16688370d161dcc5fe41a98d7206a2927d0590bce3e7c5018bf4a4771194918c9df0b0d47e60ef82dd062a4796709807ca39304bc1cb5199a0b2186c9b64c099f5a302475285f6a3071c6c05d516988ca03aa1d1c3a31ef934ae41a85dc81df34645af818101dd2f161ff8d2b09aa48c23dec6d925961ef244bc1dd08e207942c48b89019e2ecc5e28896a2bb23dc0e84b5183fe089a0afcb51111d04867d6815f02b6048426e9328a2b7183c096864b188d453600d86af1d6944fe13f815b00cd44ce06691689937075c0f08067024a47a22d7c85106ba2d6c19b9391222a326c2d74b4d9f5a04bc2fb8b4d16253c7e78f848b193215b2867ca2114ea293c63f8a84928325043b7507b8d423af43cf92790db231f42378467010e281c75a506985da) (ReplayFast.packedGroup 6 0x27522b5c56b13aa22142d8835113b21a7412b8be68ad722144f488510b6221542b58483190616944ea864d06a2257c88a908b13b122162db89d490eb03342328c5e90e30b741e791128c6717fc31986688fbb18d43344793875e4a2a3c6c5b90c4627c23c5c63b0cd5169e38f8fbb0b4e202c73d474987de483235cc5b113e2351c31d85c713d11a7615c80548d271a9c7f145198a32199a2eac363171d16be82c907e87f30fe4302860311a50fe6440887d07661e3c46943778b9220ec5f3429580ce40ec5f24263824e2c4a130c8fb0d2506a681d806708da350a0b5c89b10e104fe360887f03920e6c884411b89ba0bb202fc847264a017c6d34105a7123f7c055c5c91eb9008e08283a5000622040118dc3004b0d441a78a128047000c4f583a5110213ec011826d004a3b6c16688c710ea23c441b811b07f20fa44d68263015600149b1411b874a220401191f116da069c08d4105847a000c4f583a5110213ec011826d004a06a476d82cd14ee0fa48f88b6d034e04fc4698947020a20dc08dc5d50155041613686b90e921e4a055c02313d609b41d2888109f63b6c01288d3120e233c47a88c711e20b340e88c6f1efa02ac08d806f02d62daa001c1a9047a000c55e89c91442098c1304003874a000c082829505862dbc4dc82628587285c6f18a8a852b27ac3b980230392260c4f581430e86174408283a5110213ec011826d004a3b6c1668295131e0bfc6e188c711a62394483826114a90a562b1823d000627ac3b983a5110217ec0a1805d020a0adc2e882c509f6008c136802503923b6c166835d019a089c0fb809904c2267c50c8a1b1b92072c35c88cf117e20dc2ab8a1501d616ba130c9eb074a220427d802304da009476d82cd06a237146f18ee4820b08f443c800313d60e9444084fb0bf6008c1368773004a072476d82cd1446395455085d1056e3724469890710ea0b1441b810514a20d7411381f71db22aac7e881cb18de01747be809912810416011802513d60e9444084fb04da3b6c46388f11aea3b9c4c640f986ba2d42001c23d0006288c082887905e20db407c8a510686098207cc8ab06ba03e2130c003047a288c1d282cd1ef637144e6865f0046009476d8a511aea0fd48f881a704c20a444428295119e3b9447a88bf0baa07443488836852b0e94166823d00060bfc14888850bf603043018a950ac62f2a148c7732711000e08283a510f20db444082911b86000a148c8ab05e20cfc07c898e80070b3476d8023004a0e9444089eb09f621d441b826d11a6241c32f8ee504c61754001869d1ef9098e01189eb04da0e9444084fb004a3b6c14a41059156151c0828291047a273428980850046009476d83a513d622043b984fb04da098c54a86051cf2236455c87cb058a20aa148c023004a08f476d83a513d6220427d826d04c60a444cf8a17052b181448288ce85231c3c5fb42638ee6460c05d8ded028504162a388ab004607241d289eb11021dcc2fd8def104a0b0c3f1853102862cf48a886e081f30b1488a8b65271102862a38def105a37c47ef896680470b341d283030046306c0d48edb13d6220427d814901421acc07c8105118e3b1c472826306a220dc3a48377013a031a131cedb03520e9444089eb09f60b34181802301421acc0a481051d8e03e411e829114a220dc1fa8262852308f476d81a9074a22044f584fb059a0c0c01180a10d6605240828ec701f21dcc3c58c1b067e2d4c14c8ab284c71d248f84105859a0e9418189eb04c60ddc04e810d1de205ac3c180f9014222040a487730f16030460d833f020a316c1a88837018e1a2c47088eb023617445b7898f0e660db414886db0db2075c23580cd265200f450c8a1f14261f2c4558294820b1e2c4f58773014208f43c18d09157103e605082cd074a0c0c44085530bf63b52050c2cd074a0c0c44081490bf627ac27d87730f1603040118c1b047a3b6c0a187430f1a028449280c706a20d0c082834d01f227345558a5114ee3e2443088d31566241c4a0837523423df473c800703561f742e88e551e9a41323eec7dd119620c4468847b0de5250646388f10aa617ec08685d51dca046c54a865f02c601742f98ea3233a196c00a80eb16b524961d2888113d613ec76d82cd11c2239447588c704c63bc41bb83f90baa046a3c6c2cd074a0c0c440814913d613ec0118c1b047a3b6c41b878d06a2030c4e68aab1fa648a23c6c2cd106e27ac0a18743074a0c0c440814909f61e2c0118c1b035208f476d82f10f1a2aac4de8ec7124a098c4308377154a027434c86971ce11e361d28881029227ac27d80231db60b347c489408f1706a41d28c1b047a2af41a88a20852320fc41d8843026a075c3c590f4835308f476d83a510f20b34178836d0ff227ac4408da50f1a1dcc27d878517f618140d48c1b0606008c46388d311ca241c52a8351187106a65fd83a51b4a1e3444089eb09f63b6c302802511a6241c14885d511ee0b340d4883697f72fec68b4d398d424a6a68bc36d05e221e411e87f913d61dcc3c28c39a1722aac3508bfc97f727ac3c2878d074a36944408bfb187204fc8d08291034e40044814c39804a27ac3c283a5110213ec3c68da51db60b3446388d310ea23c447b8907106e074414880ab034e3f0a5fdc3a5110227ac27d878d1b4a3b6c1668c1b0606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26e493d90c4820f1c7c34f884d0916302c38484b1183a06d4292856d2291023e16a9222811b3eb4092932881170b740ff909506b2423c64e9195062501b63e98b79088e1d32035cca3146101a638786d9158d012612882490252047c2698066808f020c0428e3f25c5011698b8d488007011c022804900d201ac0368003140a0234608878b1412022c4f6808f0b961d0479e816b0d71023e4ea810713d227c431d85b51a8d022e3c58a09020e27a4045808f0ad618cc4f8456b800628142e787490f162824034806b008e01b40228049011a30442b585fb02d628045b88b6513e905ae001816b140915ae0018a050e9215ac500816b9a2222945c189e5204a0d9c0b5456b800628143c58a090f2615ac1b389e5189e27623a4c003140a1c3c39e874882d727740b589d88f271e2c504806900d6011c03680450092023460880030f2628123a4c74914011e4e5b88ad913e91e3698d888082d705ac3c5c9d50006281444c8a01020e27a4034806b008e01b40228049011a30443a4870f0e2217347f289f513ba412439788fd01ba279488d89d88e9301a4035804700da0114024808d1ec630422b5c00324e22812083c003140a041c0568a08820f000c502856b06ce276419f810711b11ae69618b711401041e0018ba1140902360018a050e56211c04689d916f61ae40018a05011a4e2c4ec408d8006281404689dd2222173c0018a05011a277435c9110811b000c502872b108e02344f283691752041a046c08d02d728241a08792820f34944f885b1020e2e7c4f4408d800628140468d250b621cac423816b13e2022c047878b0ad7000c5cf8a04811b000c502808d01160cfc1b4836113ca272c4ee40038f1a011c024806900d601b402280032586206438b8a010e2627e42b5854f0e922794455801d16da3a1240cc56b10b5000e0018a0100d201ac023806d008a01244f08e7b0ad621744ea87390b621dcc0018a0100da01ac0348049008a023c02385b704ae18e48608989103230424f0cb231821206638a87c51001000e5b58b8f0e66000c3d687b9207606640554805901a31b4344400391560b1440281e9000627742b590291bde20bc644881913fe27825c7c9f10e66022c047926f13d2095c2df84712302412456685870d4a1a8c2fd8ceb173619a25c3c5bf08e249ec6194a558a8e37c433f49678c423daa492c1e50b1211cc2358e3724152016036806b00d20124022804712ce27e440289f114aa4b0c93789e916aa420c35586a9124a28047428deb16bd295640289f112ce27e434f8b5524de27a2442d27b218120165c38a01110a1f0c49289f512ce27e4046808f1f3a2012442c96713f222142b5806d00d601a40248045008e3dcc52a4b8792ce27e400189dd170e3a1484189e917e627525c3cb8711562daa5c3c54f0ad61d244f28b6d832e275442e85b10b6e1a1c32789e892cf259c5b5c9e50e93000c4ee856b0e912d9693d8acc96b72e242c449678ad6259c4ea856b1bbe217442d85b124221c4c4f889f52712095c3d6903b15992d4639c81e30622210459ecbef057123663c989e4910b01b40358069009201140238885182223642d88b2314021cfc2b5885b0e2641244fa4b238ad62b8252acadb2585221642689e9110a23624c7c3bf107a015c95c889092cf2b8450049058e7241223e3c12300cd000e2b5885d120a16c43c6800313ca1f1c2b588510ac24b64641801512ce27841728407131d27f62fd8f4c931f2764945879307362824972899492cf000c4f287c713b215ac1ce928a800723640018905910a27a2001c0030f1b259c4f8400386ba1f1c4ec878d141224144c782e50005263e428867b0ada0cdc19a80eb01da07ec71a8015091a379a482c7c713b20ff4001c00313c11e364ce856b00da01ac0348049008a011c961878d120a217c389856713f1241606688430f8e16c42328cb28f1b011c024806900d601b402292c312ce27c44c7878d120a249450049058b620d744ea85b713d21cfc2a78851236a459419b478d931e011c024806900d601b402292c312ce27c43e389d90ad60ff488a89e1120a30443468ae11402151c0118e6114121e34326864913d215544f6478d915616c433f878d13a924163e3856b13fa2804482885a93fb0d7484d498f808e0124034806b00da0114961856b10be491c48289f9140207fc67b905d2229259e2b5921110b924962b58ada8f8f1f1c46cc56b10b923461ac8739192d1f1e2b585b113aa16e42db89f113d2095c641885125b2005484583e5222a48344f2456b8ad623623c5c78b13d115ae3e38a010ad62494468495f83c621c22b5c56b242227c23e3c7c724e627623e3c9d5069627743e389f9100f07fc82e84d68f8f0cfc2b589d5069627743e38a0913e2484442a806d00d601a40248045008e201c2ff89ed056e325c1d392c2900f15ac77989f08f8f0b147fa83cf11422fc421f8405214915ae468856b011a023c4ea835106a627644f287c712be2804482880692bf01b403580690092011402382c51156007442c870f12be304438989f503c6308487d495f8fce135a4a3c73318411f1e3e187c7003a28024a0cb8703322c2c9984925920a21623e3c7c30f8e1f244fe89f90d4e3f82482c7170e2a27d44fc88f58ace2c8a2b5c56b11b327941a989d48ad715ac468c9dd0696) (q (ReplayFast.packedGroup 6 0x2da2046c7891096195c38e8a4f14c2088443c8849107620e43c985cd011a41fc3b785fb20b222041248d11205502364258657011a1c745278a610f9620f43b281252262094c8ea800e84a7000c32b81252702212c38e8a4f14c202343b284dd1092290c52487c31e420884523920f0d1a45f44b4883d1072008c02c8f3b144e01f40678067141e07642da81c703d21bcc23d8b69032613cc1fb412590961c74527865714c202343b285cd10f220f42fd85eb11020e6c1cb800f2056008c8038365144d02363c9884b0cae1c745278a61107a20e43b5876909aa137404680671d6209cc13a8249024a4e0418b85fb159646da092c00f00fa08f4513408d800600cc425871d149e195c53088390f261da426e876b0f123c84524868d044221245218969026e186c046800f0f161e3c3c888cb024a068c6409381019e49b2092c61b00c2094c0928e1b188d023641e88392672094471e92a901191e4e3c4884b0cae1c745278a610442212441d8773166a186c83f878b001e049c5de478b90961c745278c5116d11e26425871d149e195c530883b10721f8c3c491d3198a269426d861b0bee173433c478990961c74527865714c21f8c1108a47107229142ff878919de1da23c4c84b0442291c52285ff10924dfc8be80368443195c110884b0e3a293c45285cb1076298459a86250b0a05547b6422190961c7452788a51092211c93882208e3b21e44258f210ff2195c8d646f1909620f441c92e32252407a36dc5310cb91ae60a1887c8d0f2ebc280914c8c730ce451f83348c6740ec6f28bca856b0ad453245cf8e7e12c22a8ca6515662aac92f8a5089671dc42949300836b1cb435389f6820f1aa43558dea820b0d8c5a84069826616aa01cc85500d2216a01bc4bd0bb500ce01989cd006e00e425989a68073041c0828037067e00cc4e68551135a00e44e0803111ea0a644de8cc91391041e01b8033139a1b6c4d141058066273408289b10b6e267a082c037006627344cf834b036a269a01bc033139a00e44e080370b9e26e408289c90e2e041c42e41058b9215444d6803913820b14455854f003a3a140cb81051d5e1a1a2e7c033139a21742dc899e823b4aa408e8160820f26f423881068aa300cc4e68551115e269a2a8c1b50aa2267a2b5c6ab193915464d88033139a0d4c6ef41b5807227040b5c72d03fe2d7c245816b16a906b6245872d06ba419c3c4816b99322c82084c64f1d0900de0198792806b122c3968ae315dd00ce01989ad24e200cc4d68039138200d40d689a2806b00cc4d6816b136200e44e08847006e3eec6c085cd113a28a44cf8dad134d00ce0b589b11fca269c0da89b9133e00cc01a8193068e16d408441b59fca269c01c89c1108e173c0da8b9d134506d601b893682d700e44e08eb902d622744d68039138200d42e3934b1346446c88889a682d705ac4e88039138215444e488a722b226b44d181b5136a04ac7e28bde836b06d472b89b88aa300e44e0856b0aa226b22b5c7f9036a105445941b582d626f4452889b115217144e489d1135a1e1401c89c11ffe2bc44d1416b8072270434f871d1e3e269c703833f0c66381c1b289ad067e00dc01a878a807300e40b5856b210226c201cc9cd0072269c0da89c915c212ce1a5899e836b00e44d3899f069600dc6b089bd0072269c01a8329045e0fbc35c89a28073267c2b58037007206d44d183511ac22f044de85b10e7218e440c41b5836a12cc56b8c8710ba27244de83530d7323644d644b38ad626c442885b91372234496c89bd213e35841a989ac836b0d6416e856b1362214419b908b0cf603b400a856d01d615ac4d8848d006e00e45f489c50d5a136422e81b5182e119c4de41b586b21c3c389928d137905ae0b589cd0d72262401b8039036a1bc44e484b3134623661b18b510e66078c46c49898de212cc4d1816b139a1c3c38a8713139226f40f1836316a223661e687ab8f56375a457c037006a22ba3c9c85b13991bc60b589cd0f26358437889bc915f0fbc69b4793935a27341a9899e8de312cc4d1816b139a15ac12b885b10ba1c3c2d88feb08e22e242c344b382d6273425986db86a2267a35cc03700721c5437844b3896626b436d89c9115626e40b589cd1bc6267a259c16b139a00dc01c834f0d7226e43c986db1392227c259881997d2271236dc16b15c22732259c16b139a0d3c20a88af02d627346b089bd0f2e1a842b589b110ba216c2d8870f1e261b6c0eb854f08ce15b40df80eb190612cc00a479382d627341a78c608d7305ac4e6834f18c210540b5865f116a27341a78d61137a15ac4d8885104ae1ccc35c89c517863c4c23580cc8d7300dc01c8be882d700dc0b589bd0d72304c4e446b98d7205ac4de88a7135a00dc01c8c170ad626c401a870f16fe0d8488d89a68d7315ac35c89b08f170fbc194416b8ad626c40b586b9a696268a0b5c56b13621cdc2e08b7f262205aa2d9ced903c22eaa2b5c56b136a155401a80390c7a16622b5c035007215ac4e686b9137216cc8a746b98ad6273401b80391e7a26f43898c168ad7158c2b585cb0c1e165c4e4874913a22dc435c47498b96393235ccacd137918ce63089a28b2f229430791bf0b96153c7b6815524e239422b5c9b90c7600d401c85970b6a267a0dacc17137905ae19f8c60820f16c408389b10b66) (ReplayFast.packedGroup 6 0xfe442388490cae00dc94783ef2486172c41d8839220a236c2c292df01ba31fc1a38329001e07a40d4846500fa07648e548dba4e20fe442388490cae4a3c921803711b640ea476d27107f2211c42480a90cae4a3c92180371a8617ec81d88d711b74b7c63f9315001d235e6a482cb189e189e55a8aad1a5e2a5a1fcc6570b9620ec4ca889b0c4e188c44788932542265a047d073086d00ce019808e8007000c1fc48d38006271a467c0031d8d02460198003012118de01980030c6d233600180331f7d01460018050828f000c0a340758066000c03a48c9800600cc46448cb80064daa463c00321b9230e0198c809183000c4a648bf8066486a45ec003117922ee00192949173000c4b54431800610c245bc0330006485a457c033000639ba43bc0331fa5219601980032009218e019800311d920660198e968f27000c626478d80663b0a3c5c0031dc91e260198e4a8e9300cc46140098066002234dc033118119e601988ba8cdf00cc45f459d806622e22cbc03300062ba2190c0330006236a18ec0030066235a18ac03300060c82174c003118d0b1e00188d280a7000c02942758006233a131c0031199089600188ca823f00cc45b40e980062c62054c84b107a20ec41c80a90c1e46fc92a85cb01d2432c8de812d023e19e4141828104ee0e4433792131da21a6c05790d5038d047e05492550c1e03a486585cb237e3d1c337814f10763b4484481db015d03a642380a9237e03043a480370b2e195c08f8d4905960894074800f24e24a3c1a08e8e844b02a42cb88470e92195c42492550a1a1f04141811f1a9246fc060860f109620f441d92711df22c4c2ce411f8b96495441e883b220a0d9c08f850d23be403a08fc367108e172c41d91050b2e183c87791bf0e9220f441c8f4700ba33a45b9807d09aa075488590171c76400a074c8470c1e20ec877915b002a093c2cb91bf0e9220f441c805d19d244846db8bc50ed613544ed913f1c7602ba054c849108e1734054826301d2047c174883d10721d041b388771166089430d9059198a2cd498a91af03be400c13a8315102a2c042c0934e844b212442385cd0e8203a41b3887705d202a4131811f1166212c41e8657006e20ec41c85830b0a1194067807d00ce2cd412390d91d6246cc0078e250f8607a4169832306560c741a38a151436287434686f30b22317208fc619240e219479540e980060ba442488470b9a098c0548657006e212c41d80e911321864795811f0182343c712919309b606e477c85f30cb60c9419190b124c60b1c0b18e1d044903a61748849108e195c01b80e90de343dc9479243171a4b7a074c003006e211c42588490cae0ba437882cb01524dd40dc878914de29b44b88a7114d2284c34680dd131a2d1400780e90f96058c41b83271f4a2f623c4c3af006e173441d878d10d51bc65168a31145617ae5c68a0c844322049ba411f8442047a174c5eb05d2212442385cd04c602a432b8037107a2b2c770924325be03744c6800f20e6497490045eb8b9a098c41e805484c720ec30b8be48153173413180a907ee02a432b85eb0de217ec35c46f18b9a1c2c032883b0b0616148658465237a02bc80a824503b21bc2054c2630b9a344432b85eb02861734054471da3ea29b2054c83d107621f443f85fb07363d0405485848bd7098c3d388490b9a212c688937487ef0d9480342638cae043a074c83d107620e499c879d135e436c0938b1302b64e02054cef9162500de425803714a602a41fb874904c60ba407443f790960fdc523884926fe02a401b8a531e4217ac5ac87351a1e41ec5a98a4c8bd7212c42480a9001e4dfc7908a490d1a2f5c425803714a60fdc3138a4687ef212c01b8a53113221245218a450c7a211c054800f26fe3c84782865702be289c131c84b006e294c092c83d107604942e683d51c6e2eac5f241258b9a2512054cf2110962124521803714a622640548221108e10bc513813700c601840928a4726fe195c0afca4f12d2292458d815e84430f2441e883b0c32098a0afc00300661a343e488371f0a40b48f982d10f0e2bf2092c8991b7636cc9c287ba8153212c01b8a53107602a42fd812509e2057c835886317c90496019884b006e294c05485fb085e289c7908899149e1f244248a4312d2211c3d38a4d26fe1a5441b82d1059e049458d85eb23e62542092c83925ae1cd40329332815300cc425803714a610bc5138899109225a47908125044229149bf80a907ee29345a984c505a20b3c45d88fb0cae17ae5278a492566304c14581f087ef212c424803714a60494110937f1486291431e88990bba04344238839111a43343b491c100ce1494315846d0a21088644c8847107620e43d38619111a33a2092c84b006e294c42484bd01521e9c26a811fa3a2019a054ca43148a4dfc046c63d0bb500de42588490442291c8be808d148a4dfc2ff80370006212c1108a47011a29142ff884926fe1e24790865714921a3438e8a4f14c245f44b48125001e094c124824f002a058c08f806709ce220441b8dab0bba1e44054813d2179047e3c4884b0e3a293c32b8a61024a003c129824f002a09441248221148e023452285ff107a047c440839b0726407452083af122e289a129c83d10721dbc3b88b35037649ac3e5412590960884523808d148a17fc38e8a4f176e))) (q (ReplayFast.packedGroup 6 0x48403340bf8a6a02fc580805d0492416229ac46b0d46006c1db81db025a020c94b82df0a6a14748f44535996e4b2a28ec01b0106158c82c82551e2a16247ec84d120d6056c83983e2876f04b40418563015219841db905923d23c540c184ef0b12145c26884dd00ce09540ad8fd88a2f198468090a089df158c2358d0121950ede054812d0ac60edc23582ed1a02206c7cf43b7825a0edc7cf88410e6e4b2a1dbc56303061cd41db41db825a060c8f4856309de076c1db80bb030604b48f484ef2692076e096818323d205fc2b186d3103611ac05f82ed03b64ca2277c12d0306311c8f485630b0232dc1dbc08525964cdc3518cf486cb094474543479f5a04bc2fb4267a1b24054124812f168106a63c187810449047e2f185df1032180413a40e58ac62c4a01bc84b0352047c42480e526ea099c054803706ca0edc1a38f8d146233ec5364365909606a408f884901ca4dd413380a91cb200dc4238839142e284c50e8a1912c215542ff86570bba176c9668a1b097a1a346868c731b5639d45db888112761dcc3c782d707661da411287cb11d6058c08c434784ce00dc05481a9023e0edc2aa80dd10923964423883b1072195c2e683f706ca17ec2ff85850b062a6c53680cf08ca11b434683ef068e01f40338c5d03b2003c72d91ca87ef29bc5c68a98876f2a2c5c68a6a86cb03742aa8f8d12fa2a6c5368a9910fa1a343bd878f0f2239d416a82d70b3222042ed847b08f20ecc4cc42678352039408f80a91092396401b897514fa29ec8bc8a6915120fbc6278a2d142a0edc1a381931c521fe420e841904ce0ecc32b8a7f10fa000c3c7891104c605164979266823f212408f8145145a0d941dbc84901ca211c41e8839253a490a1b2c5cd1092047c0a283f71459051608f884901ca06a40549179108e0bc432b85cd11b6490a08fc0e5028a047c51281a901ca2a8c7c68036823f02a41b281450aaa00dc08f82cb109206a472c85170a3a237c06f88371d221a6443e88810bb619bc1db83b509de09d228ec11f03520d940a2851701ca211c28e8acb0cae43da28ec555006e0b2c774800f106e155405488490352396401b883d110217741cd810d07260f9429b45178a2e05140d485ff1431145e08f803706ca05142aa82cb03523e3432b8d2d15310d960a28555015221240d48e59006e211c54d8c55108e28720a2c0e501522a5c4238a8f0b9a195c5468b711a222a4a08fc0a9023e28bc1b2851701ca02a454b8847151e20f441c88d6823f047c0d480e5006e051407281a90a3a00dc42385351f1a204487b4535908e195c966451d86ca145a0a2caa31f1a289208fc1a9006e047c51840e5909202a40d4803701ca0b2c169800f024b10bc5168a31145e047e7c68a0c81cb04944258899028a212405481a91cb2211c01b80e5106e047c32b88ec823f212c42480a903523964423803701ca20dc08f83ef22821a3432b8a6e823f212c42480a903523964423803701ca20dc28e897d153628c4536916b0b1e278c1a080df11c2403408f89f306020eb4063451d906e00dc29a851d11be446c4b8451d906e06a442480a91cb200dc423851d0b1e29c443480df10ee195c552458f8d321a5c2ce80df0a6f1b9c2cc4535908e195c8c6451d8a3a0d0429a451d93c60c8c19281af01c2037c28e853594e22d4c3468a73180a29ba28ec8e1201a1ed411280c705fe0c041ce811f151e17f478185db0232113434d88f081cb253407285550ab2155c5458979151e29ac65a8a93126e21a41a088bb0f9207b42c8858f201a1ed429a859d044a3284276851c81cb25d453e8a7b150229a45428e910aba0fbc49b8869068207b4806859d0d3623a43da82250a6e17f43348e29031a03923dac3ad2641051644c8849015206a401b884b108e22744a2891717b61ed4499802d1dda20c44ba8a7b150229fc6168a831d2215746cf8f4523c616740a248319dda00b441892fb0aaa2a3c54887110eea387c603921d166d25365168555145d24ce44e87b517b622644994945913a00dc1f283f5131e003a48bc837108e245c5ed8f42922f22743dac9170c562eac57c87b51121245e85d888e91db2bac54048d795262dc494e8a8c8e7b167411243f9863a08920d4c65703520fe4313c73d06ce2e0a1fcc1a90b9600dc424884707f22a0451a8a1d19f6344453843f98352172c68885cb03520fe42fd88db006e211c313868d231a29bc67d8a1a8c4f212c1fc903b0bf606a405480371092189c46b8eb31455189e44c88a50c4e28f4160887d0ee638aa313c2cb0c4e39d44e9462787de313c31348db913221245448a2d1a224a421fcc1a90152172c01b88491096211c41d85830b0a117c06083f911b6344453448db908e212c4248037015206a42e5883b0b06117c2c280c107f23be44768a2b0372236c50948ed8b9634440d448db81ba00dc165883d05fe0c94645839b07ca0e4c00748d78352172c0548d1114d50fe644c86e507f241b431e886b145d1b96544886b14590fe61f7841511320fe4313911b145e28d44b2918d146615546868599000623dc37281b906511b963728e430d85189e4348a3c87f3037444c83f910d628321fccab5155a2a5c6988a3c8353172c05480371092211c41d92710cae0fe4921928f0352352446b82cb068217ec2c280c11f96189a0d4c8ed24e2) (q (ReplayFast.packedGroup 6 0x2252361c35d0ace07fc853409381261b0c4e78c7b10951b0e4e786c3113e024c42546c38126273c31185b10d86212e05f8adb23491b0e2a78f491615024e4e786230b622d92004c833059e0b443618009012521263158bab0c3241ac8138d14908f18ac5d58619048e453225dc73f0a9612ea418c1350b09206e04481b484f31f1471192db0f0e200c31b8442845708ac13c822c9003447c2a3854d1e0200523e7c7cf0b2d1d8650b803712f600dc3b09317145d1d863b08a7b1002211c7f2836910351d86400865f0ec217ec01b80ad0b82354454b80c110622a3c4248a93114e29ac6b7886b148920c68888d25148a0da44358a6a90030b8c5468a8b0b9620c4452889b11522a4c54b8a6b0f0a2dc45478fff100120c601b897a8ec300dc3b0897a903720c453547618f6228bc3b08899114e206c54b47618ec22a5c44d80ad113a2a2c53d8a6b142e2e345228361108d21261718b711519211e01b88551a7a2efa418cb8d1489206e44083af14d51d861718a8d19e62a4a171c2e30ec229ac454889d114e2042400caf1145d1d863b08a97142e1ec4517834d1fca2914165886b1f9a03045ff47b1806e4c5a3b0c0ad10aa1d845228d3d26211d86171889b14f62a2c5c68a1685c700dc3b08a6b11c60c6c1f787b1015a0b8c4e98869145d1ec63b08a6b152e238c50b83ef006e0b8c95a8a2e8ec300dc5d6473796060bb2381ce0108e6015231ccaf9220514867628d1916be1c943f39370896f4dcc63d4233846e08cc46644598a5a40fa173c2e70c71115e23884b70976148422c84571fd51bf693d8f188de33f6432c42af8e7218b415745398e723cbc5c382af976616ca06dc63d1a4e111c28d87c910060a2c40082af09d214e4496892f123e0c74131847d022206241f980db02dd15de2bb81348dd3032c69c46e78d4244ba170c2e11e1d1b4e03e85848d371a9c34cc7eb0ee11a5e44a82851755195e54691b9149117ae2f28a2a8bcf0f3c7f44241a2c609022f2ca270bd628b22c8ca1914fa291c06e916a8b1f1aa49a0457b8c561ebc23692088a6f098c45b4535806e172c5a4450788e2143c2838d651db1029e01b886f114a029a270c73309430d6464b449d83c61ce476c445b87b21b7a1dbc18118810d16517902114b10ade34a87c90dd2146c711427f805a0eda13dc84f263909c693d8ea883a7074c15f8226844307542ea4177943a16dc54040bf943616dc53f40bda02a48f205dc14b0f1502a664380808113158c041812d22b602fc054801b0112088405d82df252e060c0bf8409188e47a49a385fb0c32185c98f857d0b5a09c205dc2210152006c0968563017621e430c87a71e2a311c60484d1191a02f428e906b0f62225205dc221011202a400d80bf22b604b40418563017605dc13d8c8d04fe0adc6048582856f17ec138427f8b9a02ea13dc083025a088405d81770112456c05f80a90ac6311c2fc85fb08b645b4138c6b926e905de2b19391268e418205dc2210112456c05f80a9003604b40418563116205dc9c88c4723d217e49a385fb08b632fc9a6827f107a21348e780bb04f60e5c6e58271056d09ee1108177017e02248ad812d0ac6020c9c89347188e17ec05485f908b632fc13f884d0176473c9a691e9116209ec14182b7904e2b1c8b7427f81064e4468285b1265a2b0453b8c4f1475088605485631b5e13743568f1520b2092411182831fb105de054801b025a020c0bb82e508124a5a0bbd15b017e022405485631ab205dc51e8a7915122cac55141779ab24d340bb4213907a21042428e2e82ef217435c85b1024317ec8cf40898152006c05f915b025a020c2b18401272a048494b8841107a05dc1728c4723d217e49a385fb0c32185c1dd84bd1c8208c41388089042616c413f84370b9a22b411082b7044e3dbc38187c31d9214d213fc5b1067e1734110c6b910ba2b020bbc12108024e54054801b025a158c0bb8c090b12147403089de82ef02a400d812102ee10040968083252e21049ca915b0ac6186482c861b0c2e17941dd8e4104ee09c47718435044215ec436845d115a4d04250849d239e20a2110c5632475048620080a9025a158c26e8f15207241641248e40815304b40908c470c3202fc8f482ed1f3e10042708249008e09fc7ef839b0bf602a429b88390ed61f0c11081c703d21bf44408ac1156a4344556422189c204b409091e90492311c1768f9f0802011c7ef853710721dac20480a90c320f0413d827f0736456c0bf85fb0106158c994857d044245dc1048345236114de0968121188e18648ad82ed23d23e7c20080a911621384124804704f63f7c204817f0ac617e405f8f07108a4ca435387610afa02ec41385a90de24b22054c12d0242311c30c91e905da3e7c20084e10492011c1cd915b081205fc2fd856301523c1c994857d1102029a090c4e105da158c0c181810bce048478a44e185da04b4042856319ea060c1cc90a1038a1384054884489c3158c176808519ea060c2f38f1509c2018c0968399214207140de90cb1baa06043298589108a01e41cd80bf22b604b49ca8bc9061a0ccc4299375052e21fa29acab91e1a1d4a1dbcf991571076e5608c6f155502fe09680850ac60edc0ed80bf05da145c7cf8399107241648f48f150302048427090a10a0606dc94d4121825a0e4c7cf84d519da) (ReplayFast.packedGroup 6 0x16d60c091448b4f04d42c1858508da4aa40334361826a1b4a02ecdd10c3201741768b4c842b1a7c7cb8f9082eb0774492857f17121b7a0afc2c50fc23dd402a82130d39042e1628437172e40a40ba8e8481cb0ae42f640d785a2030c1804043941e00dc021810b148e057c8be8a430b6a035c527889922b236045298a271482064c33385ff0ec2158c8b9808901ca169c09540e58e5600dc9ab86a71d3a41a4227848e81af283c0858a4702be290c2da80430e5600dc3fc86f514a61ff41b093170b9a289c8b980e5148a035c35381b5010a3f9c95b82150e11035e37a8a53006e010c507810b148e057c52187fd262e289c8b980e5148a4dfc2e6888514921fe42da86e312d229340168c1501ae3e146e08461180d039601b881b0f4d017630c80e51112017237ac7f910f2042c01b83610dea25ea0afc04302be293c2e088851132294c021869314c1057e08580430e561fe4648410b80861cac01b83651752172c7ff8a2714824bdc527810b15e62922085c0430b962212021c0370086291c1b285cb00b621e4964872f11fa01dc513404386d2236c01b88e306c21d0498b85cd067e289c021849714a5010e51385fb0dfa283c52185b50cbe292c44c8043148a4dfc300815e808722642e687a71dfe3cac82f84db01823e9c021810a91c702b447448db91c60da446d88e98b82294c01b88e891b7283c1b488da91d34c5c24b8a2691c70da450780ad11b7290c2da865f22fa32ec52047d59c461f54262827891af292c56b80a911b2293a257cac1095e294a45dc2dd195922963538d9a90430cfc9468f9087d707bc1f583228fd3170c428848b0e4a32642b7856d01d616aa3e9c1e3167a4042331c85d0cc6106239dc2cb1efd1ca62c480c11fed1c8e0f086f18b9240ec5b245f5a0d63bd483c8ebc89530d5c2a68547222a3bf221cc435104210e224fc5bf21c512661688118892f01dc43c80b705e200dc6b784970ac2158c3b08e570b21125e43c8077006e35bc6a5833f016e125c11e800f1f8a0ebc17888790b0a160c060846505da1bbc1f28f390b2237f4507449790f201dc01b874110de22cc6b780b7075e0bc406880e910f200dc6b7874110de22cc0688bb105da1c8c1ed840b04521c2c43f8773028609f60f08ed88453005432c85a9207a280c2c28587194e48f2074cbb105da00dc3a0886f116635bc6028f070e46495c1ed840b002a1f2c15d824f0de21d0401b90551f7208a4414849f095233742c340b780ee0bc401b887914da02dc2e6873b01d229a42b085f51762034413e85fb1d12126479685851e2e3c1c66e92a92722125c59a81be84fb0bc42e6873b0bea09f42b08879006e2ec406882ed0d723c1c39183db08160054127888107361bc68e4923d0de202d42d447238ac21bbc2c28587249e142c3178153162909f62b0847104fa46022fac879006e17346b744998ac217ec7448f2d0932161201fc607007d03a643c8077006e17346b7807714e229b443c8037167e0cfc52082cb0c7625c450985b501ba2d146fb822f19563e942ac80e8816f21e403b8811251d01de43c8077016e17d494785cb262117d62fa80b685c7094436a8dfb229902de03b8a410596172c178887900b64a3c60281b90e460b8c7ac84ef018202da391ca7314ea29c43bb8b531c1621f203bc723075e172c43c805b18524b2403b92cc8e473f1437e471d87e61062277c5cb006e183c92a856309de3b44330812e8e2321ac45c80c10aa6161204dc09b06491bfe97892fd0729016e01b805a8caf195c53f413b813a04ec08c46e996a2319423783cc8b8f05540d045c58b8a00dc76585aa86cb029c01b8bdc84cf04a41c9413383ee0d92053c267026600dc2e68d810e76029a133c133006e099c7e48aa284cf17340998b750cbe099a1afc31d240904ce099835f0b821cac88887e9174a15bc0778d1920962d7c675867119850d7e1af85cb151204cc51280370e563ffc8888ba9147a294c98189e286bf04cc3958369006e22cc811937482670d7c3b08133155a2afc55a87110d1a3a9c01b836914f217347f2804514a64c0c1658e75106e2a242a98869170230621b4c36906c300dc5f5435f806e17341af897b0e821bfa1afc037262e49c47f2874126062ca462441a587b64c02099c73502663a6c2e381a506be22cc2b084711fd6161c85986a30d4a33ac5fa435f82661cd41af836116fd0d7e09987350b8e06940534133806e04cc374835f13511ba6099803719f217340998267806e35ba099c1330b9a069601b872e8267294c5448a2501ba29e45a5911b1479032e26f876c80bf18c472c805f01961ba43508729034a49e426a8c9a80bf43c402f8e2100be00dc8758b711b02439202fc05f1cb1046e0a8813280bf017c00787b11175017e7f2805e80d73e3c675405f806e1c7408d88791166099c2b187d321d61c8c8ac806b00be04aa3e9c71d006e046c43c88b304ce45ec2b180890c621f4c8ee90f10cc2229416f8d9b01ea1a8c5c48d8e84cf158c0448631242a1f2c7838065244a2c4413385fb189e01aa45dc23d00d522968be871d07de164431d8ca3256a285244ec7492385226e0658cca8237046c01b8b568e5300dc2b18b951785046e72c872924b103962b1861909e2049c7d5811b01c921de764830490db3464426848b0ca6431a42ac3cf0062)))) (q (q (ReplayFast.packedGroup 6 0x29ac2d7897a812b1d8454a88bd0c521a144be8095114619cc3388a97095625ee42d8b651f511f1e15392fe812b18a45498761152a22f43428531012a28bc4bd8ac90fe61f1c56d885d151a16c418f497b92f618a43b08a950d0a22f497a82a5053621dc6de497b8c521d8454a88bd0d0a14c404a8a2f032e285c36d8c8906a2254642d887795261d8454a87151f522a3c34f8b54901b156441b40b1826a018c239858913be3be405883928d0b20343428a96901b20344518623111d20363b08a95012a28bc43b8685152e18a43b08a9510b621747d485b1186a2eca342c62915261d8454a89290e2a25d2314c8bd271218a454b897b0bf612ac4558761152a20144a8885a8c53203440788ab0f5e2c2c57c8629033210ec342897d854e060c298801492f733bc9c44951a71222f43b08a950332065c3dc8e8512a1251e162894692d72a5c255885a925312ac49448bd917a007454948bd92d6025445e47c78ec221dc54a4049849e09240248015099e38443e34975951e00ec7d4497183fa2a3a4b5c761152a1fe45708a8f10b621747d488858b6222124b4c3ff20ed24a63b0885b152910e654788d9087102564948a93012a12ac3b08a9510ba216c2d88a171bbe095c88293890f7200c44a8ca8d128b1c4c5474941858a3f3a49dc78f04c524a604a84ab0ec22a544948a8f10b624ce3fc8761152a1ba47d44929812a1d8454a84ab15c11ba61b186e8812b24a454b809510e229144ce8a8d0ec22a547ee8a1692532a5c5e68a92812b2a5c4ce81c9151a25dc5488761152a02541e7922703be250247fcd1916be3d34327903c91b712ac42e470390a242da255c761152a23fc45e82dd0956236c2d78a6b00aa1c0c3108917067e07546d183108e07172446d44ab89562a4c45e85af14d61e143bb8a8d0e062a42255c8bd11b616bc535833f0ec22a5450b834b148a1724212c2dd00aa188425488ab1ed619fc0cb84ab084a245c33d81f710a203c41994917826a2ed41b0483183aa0c3c41844ab85ba01541628437062244540ea84ab026a252a47fc8e3148923a63b08a9504aa29aa471c34b142d236e45e876115160cfc54a8a170b720d4c1a58a6b148a234454688db152623a4547871311c523a6018829891c71d8474148db8ec22a5445e8a17069629144688a8b0b721fe47d48858917b1d8454a8a2f10ef0d4450b481b8d820bec43f47fd8ec22a5453d85af0e3f377c50b45af8ec2095454a451d812e0b5419141f3812e07ca27cc80309f222f218fc7390d420c7a257c53103fe1fb48cb833c894f1d8454a85b9142d05060a08761152a0d3c56d9057151a00ec547414186da1d8454a84151a1602761ce82cd069e0bfc1b989550832403420b81410512059404e892888731c4c54642ef8ec22a5413dc85b04ab0d4c50b421d85d6492a01dc255041a1c7c34f8c23007638543cf927b1fd617342d887730439095638f869f184600ec3cb927b08e24d043ab82ee843b1b7c95484af04e1083693d869f033b213c2b3884480771b7c2388c650e3e1a7c93d8feb0b9a30740e4934918461dcc01d905104e2030477c820d04aa4aa41768ceb161a06749168393073621fc56088771479067638f869f24f63fac2e6847118ca4d24611803b20a209c436f825525522c3410692cf068e43148c085b10ee60f940ce92ef04f6312443e84eb1ca9067638f869f24f646047f585cd04aa431401d84712692308c82882710dbe4aa45868c6507ca22b40338c1d0ee6021424488ff033a2b7410e821918920f6c621887e84ab083438f869f24f611c46328c23269200ec82882711df21b7c9a089df05de23a46b5852b25de0e52106c20d08e2319436f871f0d3e308c9a4803b20a209c412a927b1fd63be42e690c523021dcc422884f1fde0bbc9548067259e2c3481c881b134249f2177c71f08e2307424288db041e1c1a106c47118ca1b7c38f869f18464d2401d905104e2083412ac56705dd083638f869f24f63fac2388c6518464d2401d905104e23be42e685b1218a460460e81c9108a213c1068067259e2c3481c8254841b1c7c34f8c2308e24d2401d905104e21b7c93d8feb0b9a431460e92a311d24aa40aa889311b622d410e8219086900ee2388c650e3e1a7c93d8feb0b9a16c48629181183a072461187a90f7223a401d883d109e16bc10684390726095640d825524f910e60a9814f04e109566018ec90ff908362d7871f0d3e308c3d4803b24f643147f585cd109e20f43dc88e908e2319436f9181183a4d243b9919923f609c470d92a902aa0954242848f0a3a206c93e84a7206210e4162843b041a202c38344a79a1e27ac2538a3b145a28347648b0e8b5f1c7c34f8c230f5200ec427883d0f72300436f847118ca49ec7f585cd0b624d2460e8773095e09c49548485268216bc6a784e3030647ea2d7c99b1c22238a257c5fb10fa12ba01dc71f0d3e49ec7f585cd08e2319460085b1218a46049a488450076159c2448bd50b5e13ac60148ed8caa061201dc71f08e2307434f8c2326ca00ec4068de891d3056c7ef827091c7238c2c48fdf1f45238e77c913f072d236e93d90c508e21c7c34f8c23162e4d0428f918a9037449c53247fd8fa628ec5a38a648fa7273c42e433186623272397c3630fa51bd63b7876b236214ac64446df8d4a41c2369c7e11051) (q (ReplayFast.packedGroup 6 0x198e2b082e51c263c1c075462986fe4ca22facdab10fe28c41d78a6c8b5f0b9465645a78b96016a2d1cdcd00cd025e04b87d481c71e9c00585550b1a3d0c43c8365106e0b2c16782d11cb2168c2d88c150b2611e404f867907e20ab44738417069a038a2d1c7a7001615547a18837059630a4021459f831a1c722b5c9df0b11150e0078a6489ef2e2421c44ab898a130439e44a79756050224fc2c10509119e1d682fe8873162449284730dae481a206c2631a5107c635786bc813f1e4c168880c812b07c40d5800718d5002e3b08a9500162a2c04a8a6b19aa285a04dc09f01350e3e1d08663176d0d265c486d1238d0d162df8ed685df20fc0f2847316b50b0e351937c853b0b443374255909a1a9c0ff8df5222a33dc01480cd01da427485640958ec22a5404a8255145d0a5e1dc82df06c60c4a04ac2c3053a24cc5498b070ec22a540058297139e0252161c761152a002c14b92448547230c4794297852e1d8454a800b1516129c471885c853b2a3c3b0829d15290a6e16e835710a22e6421a80ed22cd0a5e14b8761152a0a6c547829d853a1c54549429b853607fc522429b948a0b74428829b052e09f48578a930e1e445414e84930ae10a763b0843915290a5e14b8a168537285c3fc8877052f002c545876119822a5213ec35705ba0cd212ac00b0585080e3b08a95001615844e780950ec22a540058561139e0954583820314d509563b08a95001615844e7825484f718b442442558ec22a54549885915ae25d2101c5af10b905ce36a8ced02fa054400b409591b62a5a009d03b0281002e04a8a8f0016004a0a0c135233e169a009ca930ec2004c54a411d8e7209f2005c5c900162a343988b6520761c8c3d68ed88017002c1018a9709561d8454a80951ac22a3a04ac00b012a29ac01d8a8d04aa04741018725152e21845488ce718de2bc41cd808b145d047612a827b0b92188c43a809514d61cb40ff811d14b20504517814d212a0d642b5411d83fe17243118875109e002c04a811d20d636740b99092823b02540058623052e047444a429783fe1cb42e4884f010a150c20686811f0e330a08ec1ff0b9221d4427803b0016025471f8277052e36743dd8067036a384c128811c852f05cc89e923d13dd09ee3b08a9500763ea44b54255948a02545358761152a0d240058d190e3e29ea0c7cfcd0d762bc20a6c135233e0d82005c09514d61d8454a8255029a1d8454a800b14f616dc50b414d8ec2217454a40138e2a09ea005d2f5052e2a5c0058a9309561d8454a885b15c225c443b400b852e2a5c255809514d64bd4005829b0e1e004c65a814d07660ec40c782bb0ee6046a0c7c761152a163432f897910fa17ec3c5849f11fe13dc546905b151d053643f84170ee60aac08dc8270cea20a2009c297152e12ac04a8a6b0cbe25e40098a591a160e845db8c5109f610643668a17031e1e2a009d2f500260b944a9829b0c9a4bd4009800b0b46167c08d814d04962a34075854f08ce173a14dc29712522a5a08dc2e51c7e046c1cc4297852e0254535829b145e050465e8a5885372f3414bc09514d61d8454a92f500260a5c52c8141145e0a6c52283491aba07a44a8429b90a2422a14bc761152a4bd40098297148a214417281fb10ee461a14bc36d012a29ac3b08a9525ea004c1a4829703d20a746478344852f21dc14d40138306004c04382a3052e197443b827a852f004c15180870306002c04a8a6b0cba09ec1778a8d052e296419d814111a228ba177c761152a1c4c8418a8e852f1d8454a80950026060c043865d04f6101c387858d0a9e4b4c338849e80274bd4009427b812a0bbc535414d8ec22a543898e69151d004e04a87fd14d5002e29887c7012a29ac3b08a95052e004c52c8d0b00162a5c255885b0742314420b877305561fec7158a9280171d8454a809514d6004c52c8141145e0a5c0a6800b117a29141a48d5d03d22f346d08ac910ee448a0a6c761152a0254535801314b205045178a8d029a291484a8a8f0e2609ea0a6c761152a02545358141145e411c5e68fa8802702545358761152a0a5c0098a45196a0d2414d870f029a0e3c54b8b2f0bea2a343f08944871f02545358761152a0d2442e8629151e1f8436d8fa8829b0a5c0098a450f8602545358761152a32d414d83490a622a440a6838f152e217436d8a8d19ce3ea4637868f0e9e3a141cd82311fad1b6e3b08a950dc60d2435984af21f228ba257c3af1cc60b2c74a438f8ec22a545c58cbd1f510a6e3b08a95012a411c535414d8ec22a5404a8a6b06922a3c3f787f705360a84823809514d61d8454a8713151a32f47158a970ee61ee443e8af10bf628bc402814d071d004e3b08a950a620b940098a970956216c387885d0b6212bc474897b151e473c3fb87130db62a344a98fb30a9e168c0758467096125ee0ff884f13ae3a12257c629151e213c257462989561d8454a809514d62b8454987e525ea1ff2009c297002618a43b08a9510b632f4474c761152a1fbc6d08fa9186e2b2245ecbcd212a1fba314c09511d117d63b08a9510b61c3c7d485f50f3e1a8466842978f860254535865f0ec22a544bc8629113e2a5c255885b117a2a343898d0d151e1f8414b8a910d7221fc59384ed017522f63b08a950ce2025453587fd0d0b163424f46298ec22a543388673012a) (ReplayFast.packedGroup 6 0x6941c68841006e00846b380e9026a3f9413585890b06172c3d185c711d909ae090808d049e08a4008838d108200dc0108d6701d209247f2903b0a1e019c0ac87a311d9070e046875f0242070c1764229811a1d7c09082ed0902070e2328b0283771b9453441a5811a04841c082ed05be210401b80211ace03a41248135034a17345ed8037038611a44d98ae70376019c453858502b221bc40e8dd28387160c68e850f0a021da20ddcbdb006e11a44d98ae700ce229c6af881d10dd06965ed80370b9640ec5d488a90b0616144ef89b315ce20746af41218042359c0468249024217340a0419f9102029a090c021011a09245d580a702424de41c94121811a00dc0108d67026a384c1248123015e019c090850b027317342c34121806e00846b382651c2603de057813881d3093c1248089242a416400a85291d460d1c1c68d1e811b00846b38037011a02cc420929305d902ce709812f073102360108d67006e023405980cb9c2602bc1cc40b3811a008416f82ed13be3be4722408d8166023428785010ed9023601080b3088a359c09a808d17b641cc31783910a7a172c1768b351366161a059c0211ace04d474f408d8042359c09a803700ce023483490410f3a26cc2c485870b9618ba046c02100ce085c42086a70d42373c09c805d884218ba010cfe5006e00841c4838b02f6384c02e812f015e0994091808d1ffa04e4059888d0c560f6c06540b39fca02341ed808d1fca00841c580370712384c02e8135025e02bc091817b1ffa03a405382650d4e2f0c1bf80b30eda1dcc827806705020c5c37540e9966a1db41ed80b389be31f42808588811b00dc010838900ba0994353868b1c2604bc00581351786048c05a80af06fe3f940218bdb12d245d40468d8101d102362e08d510cea3ca4317405d806e00841c48e1307163c1c35785631d82018c75a805d17b602340dd8c052589023601b8f070ac201742b180211d820e244b48153179e080c2a986af1c260e2c0868b33096612f428f86651cb2178a02ec021071600dc78385630712384c357817b1fca3ff40d24021806e017405980211e0e1abc128923f011a45345d781f122424d6403284ff09fa25a46fd8899005e1fd401b893903f21cac973821d0b9a359207acdab21ed0236010923f103e1dcc1cd887f014d00ae1288fdf0d0d00860598fe5006e04d407a80f71c261ab41c380210b82102c7fe877108a211546198e4f0b0d008601b80f71c260e1c1bd82c90d5a03d4059805d00160f947f28043011a22645ee8dd11cb20f6c0cf80210bf6221c890876b0ede1fd425e84550bb615544a68a6906821bb40f48b2c804300dc5ee8fe51c260b24220804306da13c477a806102c203040dc8591005617ac17f830104d600842d884a680430084654402b826e058406081b90b224bec70e83250bd617f417f802b060209ac13a866f01be035450a408d806e03dc70983870d5a03d409a80b300ba002c053808d0ede1dcc0e1812110f90236053803701ee384c35680f5026a02cc02e800b09a611440e18c5f1a3a30cc2fd84bd001608a4516894d011908a603b8c4f25ee4a045378cf314e9070e7f280a706da16c42e5805f037216442ff85eb19523ec401040f781ea04d4059805d006e0bb483481c30ece0e5c14f8229073600dc09a90690d163f940218bdd1ba241ac44584ff0b1206e407b80c11c4e17aa14fc2ed006e04d483481c30ece0e5c1148dd120d6222c27f8fec8387070c01b813520d20bb407a8fe507b608a48668bab053e00540bf907d25522234278837d0ed90a7e14f923d103e1db2114c0f51fca0f6c01b813520d21a9c3458d0105da02cc02e80a7084210a42e0840b045110a600580f70bfe17ac62780b6884313a405341c3806e04d483486a70d160bb407a80b300ba3f943b18ffd072e102c8d8839b1132029c2d3800b16de03da07ac135016601740058fe5008600dc5ed840108523404834852d0d161a9c213842110e61b2c07a85cb0caa070a214cbdb014e25a402e800b006e384c35684d9070e1dc43b7869912fa1f8c2928773180a36ac87b85cb115210a2296cfe5008601745ed8969026a02cc1f2803705da340483483970d161a9c124875d0ece14b499480d31b02352496f82cb06860c9235ec13501ea19d62e093768a5b002c01b92a919d6019c0e185230a5a19d481d857d19ba195233ac0370a2215fc66e8655115244e20e1cbf5159603a66a48eb3248502ce01b82df1c2603a41dc9175247e02cc5bb40e9885e00dc16f8e131fca03a441f81350ac248fc1cd901507863adc1538ffd010a070c5d784ff09fa456424a85cd22be12c2332c5cb0d01070e61380a681d300dc16f8e131fca3c1c6cd8b77265205fc0748ffd03860df472f41c396821db4827901481d31d9c5a090150a0213fc2c4405d9fca00dc2b180891e0e03a4208805d053e2d0480a84d5207103a62b18969226e136c30b90590bf241cc124897d072e21044d2405d806e158c783805d014e02247f283db08223ff40e18c470bee137468090690d4e03a4274c5cb00ee016c6a440e9806e158c783805d0112196c2e080e8838700dc2b18f0700ba029c2fd9059244a32bc0e142e3966e1b120b3d2ab05c504e62e68cc2804318d42aa85db0bba305401086670cca04e40b384e911d6089210ec6af0439))) (q (ReplayFast.packedGroup 6 0x84359841500ba00dc015836517ba0112015c0210d660044087802d001600dc01580a7262e10542fa402b80421acc20a842f00b600aa016c0210d660044087800b1fca016c0218773224a36ec0168a8521ca2a7c30f8a20805b00843598011224a1dcc6dd802d00b61dd402f8a82805b0174016802100220174557804d15621dd46a686b3082a00dc2e5836517ba01dc6a482df027e1c3c5bd404d806e3f2402e802d80b62a047f280430f9a2a6a010c05b00ba004402683651fca010c1f780a711321e9c7768e59001600b403482cb1cc621a446f834100422a045418a7d07d607b434a87b5142a37f46fb819301aa0e6c1d584ab0f121d3463c866880433f94021804d014e0d94034805b00221e9c72c800b06da155401085fb0146017437e8aa481470db47f280430022013405387a70016016c1b28e590aaa01a401085fb05962d4c37e8aa680d310bc51982af0df9017e217801111321dcc02f8df30dfa1cd42d9405f8ee600443d3800b0aaa016c02e8fe500860fbc44c8eed1cb20db443483ed0042237c2fd889507361bf4071404d9fca010c1f7805f0f6201a41658c4f06820ebc7318b6113f6403425785fb167607b445c81d10e220a8c02640698022050c7f2841500b63e0429a85eb1461017e578803700be4c5c519405f90fa17ec37e405b80be017400880ad00b601a4046c10f00160044053814300ba03d2034c08d00ba017c02d8011015a029c0a185c10ac23d0c01b8d81168628dc689806910fa1d3400585fb097a3c742fb408d815a029c2e0805d006e02346c08496811b02b4053805d00be016c0088143021e03d4005405b815a029c2e0803700b649c4022c0770089022625585da80bf017c23586a30ac200dc2e08c330b0e366c4ef405f8ac200dc330805e80d301747758af1016d017e2b0805f19d60d1202fc05f05da17042b0801117ea4ca49548cc715b211c439a80ad216601a438588110f5a0472034cacd0a0e18ba02fc56100be02bc1a2405f8ac200dc330405d8f62388439580111fca017402f8ba5209603bc01d8d1916be2ec442081070256465405a86bd260e354491e86711949017e7dd803b1fca017c00892f7005a01a400585cb00ba029c02181430d7221fc2fd839b01121a2c4208cc301823be40dd839704623acc3a78a3681133f9402f801125ee0174053814310fe0e6c39580370112210c09a8e7d03f2092c7f840899fca017c00892f700d20174053814310fe0e6c35c85fb0016172c0dc872b008600dc2c280c11df206ec2aa863d0112021404192e91fe211d40f485990166037495740898e5600dc04480870dfd022639592f9002901a600884ef0255017e02e872b002200dc02f8563011204ac45993250d3e2ee4484848f05d9017e02e80a70022002c01d81430be9017601b8bdd015a00ec015cfe5008606e40088899005a1e9c2c885eb059602cc0058657005615547c68e6680570b2c5b08a83150a29a450a8b3125da0fbc80687b51bee0a3c466402185960d0488d8cb90dda237c0d785dd0bb6028c0b4844d0cde23bc09d84670231004601080110aa6158c10181350daa33b40a8810d005601744468f2300d22eba02ec02b0042004409a8ced0ac61b54086839b0406154c02e80a7184e2ebc02f8069897a178a015c021002204d467685630daa054400b8171005605cc01b85cb17ba1a0434188a900d2405428484fd175d01a667686d502a2059a008c011004200dc7838069011a0bb46809069024602bc09786a70ec60e4406580e917ba40ec1dd8217084103a62fd839b01d218ac0cf40e9a0d618ba065c0371e0e01a404680f720d102360348021006e384c356838d011a1dbc22880cb088a3bda065c069006e384c1c686ad011a1dbc22884bd1e0e03a416f810d019615ac005805d0bf639642ef40cb80d200dc709838d0d5a02343b7845105be172c918408d804201a401b8e13071a0234222888d0ee631c4053408d806e384c16f806908ca16240a789de80d300dc783801100423f940658e1305be01a43ac8757072a0a0c7ef881f011a11a423580670f82079c0ad847f0fca203c4048585041212b2046c58902b6277a034c037004200440658e13011a048409c846900d2019a090c03700420044065808d1c260b7c4ef40e981d22c02059c6ed064e4b54534408d8b9a00dc0108011034a032a02ec011004200dc2b08f0700ba023409180ca811b15842e081a480bb048401b85611e0e0044010805d00ce19d4059808d01970bb46679068811b00dc02e80671c2611a4269808c816702bc70986ad09a60e1202ec121006e158478385c10042092402e85831aa2032c034c84105da1144111405d806e00842b085c1024201a41e3824900ca3f9402e8f9f10820bb41118b0108aa10b4317405d806e00842b085c1024201a41dd83c7078209240328f070706384c5e180b31eb60172034c24907220e5442082ed04462c0422a8068824300dc2b08f0700221d543ab826520d21194046c4830e6d00460108d67026a0234124812110820bb400885c102aa056403381a588ca30ca0acc50f129505563b48ae709a630cc0334011811a04841c682ed108200dc0108d6701d2093c12481351fca06943b48ae709a6136403380111866172c3d18655030a05640aa8588834b048417681c3089e023412782290022) (q (ReplayFast.packedGroup 6 0x1796150825a8bc31c8c37887ad13050cd61788351070e008c51242998e4a0b744278339066a4174196817f232a00541898407053217843d7912a8bc30d6443080210532410c03387bf07ae022a2b8ca6903a216dc509405183fa15c2027c28900a1012e027804a8ba30d648fc4001859e0002090c835024103de30480f682171c9c08543319bfe04ea02ec5bf00b90856390821480eb07c403a432f83ba0cc2196c32d065d108642684208b9b174432e45cb8ba218ba2e3c5d10cb100662e88018802f174400b44e38ba2138a26fc5d109bd13962e884e48b8b174432a400b8bee002a2e0c5f1001516ce2f9800a825f04bc00545a78c2e002a2c8c61b0015049e093800a825b04b4005456b8bd2002a2b4c61900151346268800a8acb187400545638ca6002a2a8c64b001514d6324800a8a5b191c00545258c2a002a28fc61300151426308800a8a0f183c00544db89b6002a27ec65100151336266800a89bb137400544d589aa002a277cfad001513a62b4800a8967158c00541478ff204e2028c25f0c6d012e0258050800300040a3410b86c6042a257cf131ca5128605f8986842b128410a415f8e7e057a212c363084912b64368e86892f159491d448f80c63b32040c08102751206879816c852b172414a44398e664d6a198c1e508710cbe197833088ff019431c44578076115a023d091008d01061e2804088cf354c09f445580ca4c7a228d2f51f790bae2018d3e82670bac099444f8e5a1b0a226c561230111161728e3e888316fc8da442f86ae41ba0bcc7e702f110b67ef90b488531f9c73544218d4e37d2205c5c91b390fde3538fae87db1a9c98443e7a1fa05b21a2c561068901261288048817f02fc09d43db8c563de213dc2eb04f505de0bb813e87771aac9c143b7a35606ba1c6c82302d90e2e99f816687134cac0b64387a036150a1c2d06302cd0e0e72e81ba870336c409d437d95a2059a012c02506f900be2b3872d1b3200bc95f919a86ff2b5c51c422b8bf2002a017c1ff0ace30fc115802f1aed0df6515835314190dee39381ff109e3dcc607836b9082426a1a7ca3d02da0d3c53c4369a2fe06940dd8b3102750d9e42088510d56081c354836684032afc100816c86cf03ac19e40e1819e0382054c0a926590d9642d885d0e26354c83140a98152217446b834b1439003e0078ede868f003c88341db801e076a15ac00f05690d0600788d2864f003c2a84325801e3c32020c00f00810c2e00788128547003c4dd429f801e3f42135c00f2431099e00786c884cb003c690424b801e2b3a11ec00f225908ce0078fd48453003c8a34223801e439a10bc00f137d08260078e728407003c55041e7801e26420e8c00f14ed070e00788b48377003c55c41b7801e0daa0d7c00f14a106960078abc833f003c4564173801e22c20b6c00f158105a60078a8682cf003c51d4155801e288a0a7c00f10a504fe0078ab28277003c5554139801e2b1a095ca5f1ac22972092c1d5205d04862ed85e102da34d208fca3d0bfe28c2087c00f138503de0c8866681eb1e3c6d540e98aaa3b4c2ee40e3990e2872070c5bf0b09037e0078f9114a24dbc53b40d5801e2b92068c2b30cde243a065c46508b902de0078e39158102ce6d880ad8e26279a053c2d10955028e176826680eb1dac024876880d3093c20385ee8087003c4c88a651572045c08984aa805720e44268043005629c2021c00f14ee2144891402b801e29dc387871315aa29ba010c1ff109e159c34f8ce480230794449400f86d200840348a6914263f9402180dd0f6228ac008898d001d008603480211fca1ec400880a2804302b40108fe500860d04008800f073a0f9c3d88d0f05fe026c5c8802b011a1ed445f85570d223982010c0751fca010c034802114fe0fdc50d40759fca1ec4008807500d2028e010926280eb3f94021802b015a0d04008800f073a0f9c3d88d0f0c76322c46f80e101be1bb4011829306e6029c0d580a30016155403a85b1055e2d92056cfe50f6201a42f5802a8147226c3d34075918201d2034c06900421d04648408d87d237f203bc8af009901a67f280111132029c06887b10056004400780230bd5017e73a82d905b61d2447b86c10ef2073a02ec2b91b1a120c1db8b4e80b70c2c8f2404d823e17f42ef40459e4e0edc87040378e9e08cc3a6402b80562e7c0158037015a029a01bc0210022003c1b38023146100ae7f2802114fa00448c84021806e3f242e58011001e0d943d88f41004208f443c831f2679008601587b10b96004400780211fca34940218e251a1e0cfc2b9804509161712022c3650022003c11e8a2c805700dc98b85cb06ca0044007804500423f9469280431c4a343c19f802a808b172c1b28011001e4c440218e251a1e06e4015c23d161e2832010c36510f201dc6a440118b9a011405380110f4e002c010805b258e29a42aa805d14e229cc7f28043238a00aa022c02b004201741b480b6805700ac1b28021008a172c515887900ba00dc31388fd251d0116938802b805600dc6c08021145600ac44c803706ce2cfa015c021006e00ac98b8a2a8057004402d8fe5008600ac3d38124805700440158e0503c60232016c1b726bd00ae02e88111a910086015805b1132029c016801100421acc0a18fe5006e21fc98b83af0bca28c2016c5a70057) (ReplayFast.packedGroup 6 0x409d877302da092c2a182b5059a059c0f181dd03ca43fc0ba90871c6d092e0e88fc70082070c4c1815502ce0d3439981d703c204d45d5889520d611cc3944235825e002a119c6a51ab50636118906b072104f602989490f2904c608685fb0262080a044c089035e000409d82b50596364c0b34089800204ec09e816d0bde236404441638b122e246834089827a05b42f788330592000409d82030376059c166854307fa058c04485ff096606348f7800b0732300425e8231001e1d4a0dcc5b11e7e043a044c163027a059c166854302da000409d8203037602240c68caf215106362598ef91d51060e25e85c082c704f4000813b037617ec0b382cd0a860b24101877301120ff42d3859120e647bc033839104e60914161812e81130b44167816d0f0620d40f386350112371c0b6413d800204ec3b9813d0a860b344af8166827b080c1df83fd12ae225408681531b1617ec098835d0aca24aa098c83522c10456097856b0d462112016c083005a011a089c359062504462b184fd00290236448888f0aca2be203bc1cb03da06ca002c3e91d760552000c6b30be20a7c58386b3053e17c43b981d1000212cc2b48895073600142a183e9011a02442c4858500ee002c086823301b311b471b409183a2150c1f481bb027e003c1cd84b30d1e032c25e80a70ea6160c11b8239012216cc29485bf0c6216c41f482031c361fdc0aa8193083619ac155853312b502460ad85430736079c086813119e235d41ba823302c605ec0d782c905b60c34199833703d221445f4879302d102362a18569112a12cc101809102b6032c053858301b216cc0988cf102f6023206cc54307360744101852901b23a1432d859b02aa39a406f8c7681b3150c1018181030602361cd81d102aa023463b8167067e037c184937a819717048c4800a814f3a946a291bb0b6502460e88569112a0e6c25985890b0a01dc005815119e215a4259800b021a150c1f4806f035e423c11940779d4a13fc8d385b3240e12940a88d5480df15a4259925b001500162b4889507361bdc835800502a9010e0b381af0372389a002c1d1000a0f9413382e50ad212cc1ed804308261aac354812f009b4a5c70d85b2808706ec347800f0af611b425e85890ea63be46c1400582ce37f4101400183a21acc14f81bb0be21dfc3be87750406079c3b986350086150c0008005050e01cc1f8804d00de00540aa81931c52199c2d8810f081a15841ed906b112a09ec03b80ed10a232342d4407780ee0742037c2030c6a07441f8854302aa01cc0e8820303ce064c71486670a6616c408783db081a121c835889504f601bc03bc1af01be106420e813d1a5636e2037c561197e461407584530b9d013631a85430376079c2fd86010dee0ba413a816711e21804347804d0ba63e140538836809b01bc3a982351032013424c8836800b0004359829f0086150c10181d103761dfc3be868f03ce1dcc03b84c30ea602442fd8601112a1bdc17482c70736059c47289070476001416781a705fa0c0c1a680c68123150c0dd84c30a2618d42ed85df0ea6154c2aa810d046205a41ed906b09c60e5c42082ed0906032a03bc0430a86080c31a81d10d660a7c0dd877f0efa1dd40f3877300ee04fc0898091031a19a4206853b125a24c418e88f9022217742aa85bb022a0fcc0b780d9035d045631a81e7031a19a4206853b125a0c7408885dd0aaa05a42a985b105ca04541f2826b02de034c4288be0831b06440c683f8822b18d40f38669081a14ec496891f063a0fcc088816f0bbe177406984c50aaa11f40b48be910a23092089c1d103ce17ec3008895058e098c1cd89110b2e0fcc0c6928880ef1acc14f80430a86080c31a81d1037617c43bf877d0eea1dcc03b8113032204541f98315126a080c29d8668822b074410181910c6a079c04886690b620d7c101863502c604440b785dd01a6154c2aa8169109a16a42fc85aa82271dcc03b863503a2079c29b407783a2079c2fd8601112a1bdc131839b0b2e058c1f9818d1d0a01dc20c40018d660a7c0218543040618d40e881bb0be21dfc3be81e70ee61f0c3ec800f0fb61d1400085df0bf6180444a86f704c60e6c03b859f0b2d00060dd87450fb6003c3ec87c30d660a7c0218543040618d40e885f10efe1df43ba81e7021a00041f283f304ce219419082250c02176c17281e70aa6155440c841302d2068c1b392968003043410186350ee6000437b85fb1756176c22a8555202614840b440018c6a07440f3816700ee1ed400082631bfa0e6c44a85fb116d01de0b3833f06f6092a000c63500021ed413182750b2e20642cf8c9f0bb5010e0e883e90406079c0dd877d0efe010c31a87d90fb61d1c3a281130c02098c2cb81150bc620d41bc404383a20fa4101863503761dfc3be87750d1e079c021875300ee08dc11c8601009a0b1c1b8891102aa064c944404383a20fa4101863503761dfc34781e70e9617f478280430bae0de416d82d90955010e101863503a20fa42fe836d0bba010c41b45fd906a17641bc40778ea6176c11c855b00ed044e3ec87db0e8a177c08a811307f117e624985c68087150c16c80428bef22542fad0ff03be2eaa2f9c5bf264d17c60dd81a50eea04ea05cc2e701720ce22f7c1bb0eee06922f5c1670cbe217442d82170a720e2a2f4c4ab0bc5))))) (q (q (q (ReplayFast.packedGroup 6 0x386435381f10ed2136c26e84d512d2005483980a286fb1f443e743438d4e1fac1a143098ed21e7426a8066831b0c24764818d02cd0dee326849308423c9c0fc856c849b005412683ec86f321f40b6437182b22be217dc8371f1221fc62b8dc90aae014c17d891d06cf009c362435f92d210da1a7c0230a850d0e26d87688643136c29a85c0863b13542e040978516025a184cec9035d0af6093800a843f0edc1a58a1b19922882100c03b08e249ec36f8739043e080425f82af021e09c406082bd17fa2b4c36e8773176607249548309063a06ec09f81a502ce05a41a386950f8a1d3425e8adf060211d441a8592863b0c24100803b043e49ec25f87d2861300ec10f82010e7211c415e8ad324f612fc087830905860dfc51a42c3821e0b0a184c03b043e080415782710e7211c415e8ad31df22ff43b9927b0b0606ec09f81a502ce055434a87c5069a0d0c0e881af12ae0e1c3a684bd0612002a15ec201055e09c493d86df1072210435184f7255233ac5d9888f112a0af418e816702aa0d341a181d1035e109c699431d867e3b240128427066d0af610082af0dbe09c435192a9176622541cd873908e21b840e4927b09ee030401d821f097e043c15e830506fa217a15ec201055e1b7c13886a325522ecc93d84f70e7211c43948166840300ec36f927b06420af46ca827103723be48bf82010d1620e442086a319d60c7442e81bb026205b410183490bfe47ac005431d86be0cfc0b6816702aa080c1a4834d068617fc0e881af001616cc19b85292229080601d8321057a09c477c927b1b2a06e439c847117fa4c2c3de8503040221f41a7835f06390d3e42e831d840617fc00542bd8e7249ec1a78feb06e249ec1a78ed701821b7c42086a3015e0d9c1bc903b023a09dc1418397063a0c8401d821f157e28e415e8f8286f300ec10f87d306e10c761b8885b0e2a0c721b8c5fb06910d9e19f86df0d4649ec1a78ed719d602bc42088390076087c39c84570bf60c84764833903f6083c76c87731fbe372c1cb833510fa28f21afc85906fa0b0e5e082c314390d3e2fd8321007616c42e4834910ba21641be82c308cd0d260dd81a519c605b2190c73924f611c424e8ad310822e242c4905325810c7601d821f062b05dc42e4309859a16c42e48467058606ec740816885870d4456b8a20857b0b3491a85431b12284210fc5390e7211c479685fb089a21041a28b890dbe1a8c05785bf120a337423a8487043e0af40b68abb156a3d2c55f42bd910235cc1cd89690725087e1a28739089a14e45c484711e5a17ec10f816d156a2afc1a78ae0855349ec25f42a581e2257204ac51f01290a7e3529368852304bc2d94259821a0e5a000c259000109ce284852500cd09be25c852f20690966311825884d3065c74242598002178414f424b852200020f5c8ab128d06a615e82a5105506361a1815482eb008c0b6413180021dcc098829f174617c2098c0010ee617842f7816d097e20fc5fe411583c60c5a04ac4ef0b81022642781ff1fe10006000813b022a04c40b685ef0112150c0b688d90046059a044c001027600ec098816d0bde0454000813b0112080c0dd813f001e05d40c681691b261ddc0f381671b922d4c0d488cb11aa0f7446189010e321a546318d9f243a07ac04a418d82da163409f869506da079c3b988d90e66059c0b18233013220dc34a87810f0637240d482e911ba157c22584490d9d05d609f816d04062d4c74885550aba05a409f86950eee04ec0f3877311b21ccc0b38dc90352232c2ce89010346058c0ba813b0e3216fc4828b5c82eb33ac1a241638d4611ac36c413d87fa34ea098c115000204ec3b98131077e0abc44a4131800204f4098813e827b04f408a8001027602243b986e302ea12cc04688a1112a1fbc1e783d115f20f4c213843308e616240aa81670966150c77c8f6900f216cc12c8bfd1a66058c0d74175827a000404481bb02762d4c2aa8f2f02d1058e1fa834306462c3c0f481690552044209ec001055e04ea08ac11502a904c601d813a822b04c40b680010276080c08a81670082079444b85430372070c09d824b03a20fa40c98419073e19b40b1411583a2080c0c9813102da06ec04480010276079c1a6826f04e6150c13481151bfa0f9413382e5007604fc007869502ea31a409e417589ce06347554115826205b413985430376000409d826f03a2080c0c981e7022a05d2139c1d11d7e080a137c1d1069a080c0c987f903863f1c63a854282c71fe40f3816304de04f20b1c1d10276092c63b4131800204ec04482030ee617bc09885fb10f617fc259815504e6059c238816284e712cc76a81d103c30d3417f413182aa06ec3c087830eee17bc0e880010276080c0f38773032604c40f040b18e6602c2125c4e101bd04c608783451a0e2e2409841e191020ecc02989350a31075e1cd83af112a05b20bac3ab075a04f2098c167189e074208ac77309ce13d427d878102da41ac44a87dd0ad10226000813b02ea17bc399877304960224058c1e317a60d243704089800204ec0ba85ef04961ccc044887903a2080c0aa8193059206ec3b9816704ca0d344c181d703c209cc1f1806708e61b6441c841907ca0e4c0588131022909ce3c087830eee080c0aa819303ce04dc16389110519092e2a182b5059a13840b341758112) (q (ReplayFast.packedGroup 6 0xf5401b805f10ce00641ed82950aa6095c31e84a115b6010200cce370c560f1425984d501960062068c0111c6e00dc02f80d101e70f6c3e940e7909a0b82049c4b301261612068c01100c738dc31583d707aa11b42e482950a92245c2598e510036222428884e50a5202140cd840a803312cc315858909ea143467f401180c617d40088063175603449ae883d0572017400c40d18022018c1ad8887108e01f40f28623006e017c0e1801902ba0364068885a81b30e0442e40d18e2606145384063802213c406788950f320d6c0e185c900c62652037c06f09be09340ca8161132605ec4ae406fa5e61a6a015c4430ea10046008806f175615dc01585bf0b0e119415c935c80df004401b802b0b1a17ca015c01100560242031d0750269013e0058ea50b6500ae31185c9009e05342c2858b1ea211b45e68c948023033c03783db00ce450c031801100de03442b480d901ce0f6c01b805f01e6057406780670ac2077c39f82c1093e3dbc113830702de0714422802b10b602043898185943a335454d416f8b7e01f412d8483010e020c81e85c70b590576809852081e7039c2c08569019e0f6c03385bf0ac20b7c13d815d048201f439f848308821514271801508ba375441c8d0481b3004401b805f158a16fc2b0848b20261cb422440d1819e018c053c89301b22252031c0cf00de0f6c0339143096e00dc027862311fe04e489140118022018c0e1406f80de0246087803700be2172037c6230b920534048806e812712cc06580a70b0501be02f803701264cb200cc6230ad217145d5862d06b6070c06881a100de03cc19d80190309034635687cb188a410426c8243002901068678a62806f00dc020851917550106020803701a238dc1ea83d70b9211b414a858b061a1492089ce37078a07743d9847305de116c2c440d18b920534048c1d521fd01b648b8066809f077425f40418406074402f8155009e01b40aa820303a2017c020804f87360f1463b8542808300dc16e88951616033c0894037806e010431181af03a205542e4814d009e0f141ea83d7056a150c14a8c2b0ae5013e00d82b909e2033c0ea83168083010401b81c306b50106133803710ce080c3cc87f9008206bc0e881e700be05545c6819302d2013c2b48bab04ba1074349813f00de0ad419386ed1d2236e42ae81ed01a101be9108baa809f1bdc44a8b930a8500de0dd80410276074402f8091034a09fc9768b31006e188c11884bd035e0fbc0aa804f02d230ac06e8835056a0b5c16a8329078a2d04147810d00de18c431e84b30b8101be0b480dd03ce16642308793031205ba027c1a5026204ec2b085bd0b06117c5b388ff027d00de048827f008204ec0d281bb035e07441f78b3125da12f4098832503ce017c10181c3006e224c2fd85690c6a055426284c30982064c714841d0ffe387c28e804f004d00de10183ef03ce0e6c1e284190b3e150c0c8803700dd02465e681af03a2080c15181af03a2080c0488bab07aa039c1f7805f02aa064c20e82ab065e2134290805d20264d72197c3d5037604c409f800f25b608c40ef8696812306bc0e883ef0406017c04882a382d203865c68154812315840aa819308320e6c44a80e11615010603181dd097e074402f82030082070c2a18011073631dc0aa40638f5207940ee9207065e13dc44a806300ca0c3c6c2405f81220f6c02f40d99616070a02fc33f01be017c16e82a3012218ac29280d9065a2344071432d85ba35dc6cc90130e5a0cb2071c10f01c60d4c5378c8714e1038e08780e314350a8e048806500c6037c19f85250529024606f82dd067e38dc1898311019e477a02fc0df05ba0cfc28c805f1c6e019c067831280bf0cfc06f85250a322eac16e80d900c60cfc06f85250a322eac02f8295112a018c585806d8386224a02fc05f08da0f6202fc3c50a86018c19f80df03a2149429b813b0122034c847813f0d1a14645d581e705ba0bc43b98d230a0622340d28139019606ec3e282a310a205a4036805e854704e4069833903d20a8a1ecc3c50a860f641cd8063067e037c0e881550a4a14dc04880d3211e14645d580fd02020fa41ed829504060d1c335841b0a660aac288888f03861cfc219882903f607dc295807d09a61fda292c83b0a4914de90181e324fe2e240678cdb1c6d024609d80df05ba0cfc28c8bab0a6e20ec427885101b205a4067829500ce043c60a855f03861ebc2bd889519261354048455f91262c7c1e280ca8a6f0cfc06f851917560b7429280d9019e0a5403383db02d20b9c087807d182a13442bd80cb03864b7206cc31301b21622292c561026a0b9e0fb82e68a3f134403e451987aa450a18dc31b10aa0632284c20505cd13d625985850b1219cc27f85c08973019414a409b8136031a252ca2118ce287a22cc08508b112763dd831e893306ec66f813e863f019c5d5858502b62252000c5bf0ac22b3429c83ad063e17ec000837888d739842a188370596258c0d7445788ca163a229c60d05d224f2225c4db0b81112642693550b4910ce39f822688430ae461e807c818b210435786ad01890fe64218c3d02690f8e26a876e87bb01d457b43d3824e0f4c6b4812e87a71374356876883df1f7c0f78c5287a31aac68d43ad863e08021a1c7391a8105f61a184d52066002c2e0817d04990e7e26d89688147) (ReplayFast.packedGroup 6 0x443cf8c310d42341c0e1401180be001401d813f0022059c0e881310376003c34a80910a860b34942874d106e12f493d82af04e21764065409180be00142388039040600440b381d11f8e070c3d490650e6220fc0aa8539069a064c1a3810f1b521ca202fc005002200e401285390fa50136167829c80330b3440c88af12060e8c13a4005809a004401c801900be07440b38543000a080a00cc0110032059c0e8804d0a860e741f48039040637f40aa4019802200e404f8093002200e40268091013e009400c88c519aa284416683e9073a316c4aa923705fe0dcc0d3811705123d7c47088dd0b3a3a4c7b2409f804a02761c2885c803300949198a5b146200641ce82ff10ba10640818a188123055c2df85690b0a004401c80911456024e5368de3142502460088039004a216c0608569009a16fc049809119aa02746818a10813b28cc2f587130d2628d2048c0251532296c518801910b61c5c04e408989ba115a026c04d0ac200e479181350966154c41f801100be074410181690112374412881c30f3203845d7930d035e12f48f385e3021a33b2044c0110072013402f813b02ce079c25981350346210c2a9883f026206ec1928cb9035e022409f800f16a60b443a7874d046213140fb81c70b3a072448c92a48113004401c804d0ac2017c2a9816709660c9465c81af026a09ec00d883b107e081404484290e4a1394382857b20d611da02fc561014d0136008803901f604ec02683db0b7e41ac02f8dd102de070c3498799027e0c7c124809110a211143318c0c8123097434687f90406059c0e881e7031a099c0d782cb126e32e41f581ed1032243c79a815480bf01341ed906b0b7e00e407d8203002204c40dd832500be02441728cbf210a003c3a78231072e111477c84870b0a161c7ca827b22d102460dd813102ce07440f3818d04ce06bc3da82cb223624dc65c900d01a615745af813f001e07b4255874c80bf16fc008856900bd013601c80fb040604ec008816703a2079c0b48347009a37440b781c30aaa1e647c280e1035e0b942d7813f0d1a01e40eb8155021e18fc6fe8dc107e2027a03ccdd10bf62eac44585dd04920962026c0fb00720d1c0b4813b0022059c0e8836d026206ec192804d0aaa3e1441b82d100f20fc41f98091098a130c1a0409190c61f643a640798022059c0dd8169009a155441b82d10592074465c81af1f0a04c40f3836d00f2003c3a7874d098a19bc2ce890312322ce422186c505ee0bd420b40798022059c0b4804d0aaa3e1401c83470406074408784130d561aa437185550376079c6e08c1508c2034c2ed85e325da17ec08681a501224ca2026c039068e05a4101801102ce07440f3887902aa043c1a68b8d032606bc172804d07ca37f43da807881f7004401c802502ae0f6c835818510ba216c2dc870f032212b435581890d4e03ea0c8c011007200941b28a1a81f712b45af8d190d5621040c08a0301f506265908b5e830b055c0088039004a2a6442d8adb0e262a7c54d83bb0a422d7c35480d301d645aa02fcf2d00be16120abc0390022029e01287d280f30eac0ab404d82de15a400880a720d60f2423685891df201e402640a78ad2029c093839282df15a46e881c30f32225406d906a82c3021c2e341578cce13cc2294019803229b2079c6ad09a61da206dc4d5001602be1e9812d0f95024620986ab0d52213c1729195255202bc0aa8b0b03ae37f41f2833d040e4a5a037c72703f21c1a027c04f0b0500e601c889f0c4617240ab403980de158425f806f161200e42de85610022188c2c180c10122119406d802501e603ac1dd8ac481e72d7c56240db83a2059c0aa90970a8502462b0809080df17241d6816f02d20584259813b0022059c0d281d103ce04d40d18155069a01bc2a182cd073a0fa47bd8e750d1e1a4433782fd06e6105c48182ad1ec901be0b7813b034a00440b08135003612cc31180390b92197c06d80f304a2162c22f846d20d62254278877300de2d9c09f40db82d2055409d81a503a2079c09881bb01124bb409c80db027d05be0b081350072004441d816f02bb057456d817b817e21720b7c33f05cd022641f872d0112020c20382a482c317240088995012205842a181d102ce0b341ce8167018207840aa4161897e0044012884b10b9057651c8a21234a2f02048c6230b92265425f858308ca11b40798ef90121056e767898a8073188c2e48039113e055e2a78e510d12055c7b340398b920044311803903a206bc133815502ce056c0b48b091df2057407992610a8505760088f2f1e5a11941ed8561031a0244930822882b7059c089c2cb1856055201cc5c90022188c01c8b090d0a030477c811301e63894891838b076e04e4785924c822700443428f2d08ca0f6c2b0818d04460244687822905fe0e746cb9116812341ac176849d1f42225201cc011031a0244031803b08e21a843cf803881e73be4079815b078e01e425340f389e248fc068c061094d02461008063a65a448c05f87172349017e77c804e8083013c2c4401987d2296a008c019002238dc1ed80908033006416e80111c6e18ac1eb83d507b611b42e4829506ee018c48b858b107e384c5e687a5061a02e410281bd0de900de5548a63156e293c8b88a848033004471b803700be03cc0688011078a38dc315811307ae))) (q (ReplayFast.packedGroup 6 0x2605c806b001206ec0988005011a0d7409d8057027e1a3409c801902d200e42aa804b114643242a18e6102ce0f3c29282dd2286392414a404b837604c40d2813f027604e40f3820318c60da466f8f45056e47340d5828f04be11e413c403980d606947a282b7166e4bb2004c06b034a015c09f87c9011a04e409d81e7000a10544bb82030012314c0f480390ee6223414581370d1a012c27c86be807300e415280cd096615a40028e0f112a2be46b184d5036a11b428888390a464702004c01900d600144bb82030276015c09c81a5027e1f24046868d02d215546098d2703d211ec23c8787106e00640b48555000a25dc1a3835d059200240b383cf2286392415440098592079c00282cd001201342a181c9124e0efc1fe821d00f2017c44a408d80d6069402b813f011a06ec3e28131035e04e409d801902d2079c002841518c607bc8e6836903da097c15891f31216243c461803316a502360358019000a25dc0d78169021e055406e8c150ad200e40728543131a059a02bc06b027600640b481e7034a00143718057040602344b18543012a04c40dd832504fe113c2b386ab0d5242ac04c80d325da1d3c087914f0472118204ac2a1011b01ac09d8057011a04c40dd8325035e069413f92ed0e9e00641a382030dc605a40f38005021e055406e8cab1f1a391c2ac856908c2215418d81ab045e059a046c06b035e015c00c8169000a043c0aa80dd011a15a401c831b1916150a046c019182a05a202bc01900d605a400288a303ba059c02b835d109e43240ff8543059a1cb422785670d161aac61d911509121c1c29585311cea025202bc06b000a228c00c816904520c9404686230aaa015c06a4019800a2c1c00c4097846e28da030c197080a10f2022c969087500660028019079e09342df83db1fea450c88e84a6803300642de8242803302e4035813b003206ec098820302ce06940f38005008a21440d6813f027203441fe8403222a150c85b811105160da47a2902d04721f52022c06b00320c942c68167034a06bc022813f027232e40308569044d018609881bb027e0adc0f384990aba156c23e8c63124207b433c404580d604ec00c827f0376059c0358155035e15840d28005166208c42df83db16be122c0228af901a6280c4c683970a8500663a1806b0406059c0d281e7000a082404b8561027601840c681af0596081c09f81390f921a342df82270ad2221c5d5825d1a5a156c6698d9f03921e1c23f80190492150a113c00507b62be4035813b034a3cb444a845f0ee62d9a061c78d04c6030c0e683008173025c100406b8172025c03540b9840201aa04bc6a10f3e2ff2035c25b000a025c1e780b900d6096412a8226812f02e4363806b84b6001404b83cf017201ac1c08255054501ae035800504b6025c1e7871704aa00144388f43079e07248ff85f684ab1cb4045406b8172025c12a838104b600144388ff503aa01ac15142a9975613c212ac71704b6025c05c924510a200144388ff507b6447402d406ba12a423c12a840500d50a8e56b8aa4846f0d4450f40978172025c1c08a1b178228ca04bc0b915b608dc156823701720aa4151871704b6001442880d1222a100c85b811110b225b41c285b908ce287c2528b05205a1dd404b423781721c5c922823704b50aa612d80b915b60cfc1548061055b273c1618ad71469018600288510ac203442df8f09222a129c2438061092e44ea154c11704b50a96259856908ca1374065858881a300141ae88510b7e1fc433d80d1092d0a8e50c914b14610a86002835d022d0a7617691ec852313a4088827a850715848098de0807315a401c427b889616cc0968014807300141df827b09e200e4277427b800a0efc44a84f1057a137426d875f05da25a494c425b8172087c4e78381049a063456d8259944216e454f40898966022210fc85d043e2162072c005079e0d8c062824d07f22154278814f019e385c71980e4849b00141ed8055048320f402e42078e5a1a9c25641e1907a0bb42428c5881730aa4002897703c216c412181e1048216c4126917f027200141ae82070c46228c05f817718a607a444788750ee635c424b905b08be160c41d80b8849b188c2d88223000909060f085b10486081c12042438ac2188c00288a318960dc44474241831a057211bc1ad0009038629680e0845325dc00240379af600da0f0c005133a0784113c13910b107860f080050c461724111c875089e42ac0f2d1951985078600288a303ca078409c8207031a217a103c0050c46179a0f2c89709d5078627581dd800a228c7e0408d800a228c311805712ee12cc046899d18960a0c9418af9019638c20d9c1ed047e06ca0ebca0319d61154874407f85ba0d6403f41c59df6176a0e1c4790f2619bc11b87d7124e31aa0deccd5143506d62b2831c821320840124035806a042406041a19ea628ca0c8c12d0aa216ca0c4c5c30e1e04e424586a706f62b8c8a44185813e04e20b7c41d16fa10620abc84f0369045e353884f0e5a07fc2b38ce4821b059c07dc0b503a103862748aee8183122c99192f5006902d61a68154813f122c2e1803507761cb432792f50ade4af499182ed016a03ac1508ffd0731024e093806681232bd400a405f8e86223440f8393021a048c26485e28073049c91f401189de0a42002c0050072) (q (ReplayFast.packedGroup 6 0x80c0b3816d03ce1b8c0bc81310376003c011822997da1a3462b8dc9058e241c0dbcc631f361d3a0bcc0050406059c0b680d9029236ac002816d0f1e1e4410185ff06da079c6e4812191020ba4478827512361a340908e91106e009c59288188243048417c82f7088640da0a4c561042e017c4b484fd036d03660028167069e05b2027c791127500260278033154a00245708aa88013013c0bd804f045228cc00480050e861584027822914de03643fc8a33155a26040118c4f15e2297427d817914920cc44fd814904da233a114c005009e2ab45198981006608a411580d9045b4e244b981b4845744347a18aa7009b050c6e386b91e6e1d343018275098a174c0268836837f22ac0df422981b2013c0de817a844f12cc02f8217073e002a0dec8ab0379085e06d805f20e639041c9824905da019c26e85910015036602780d883cb036c02f91ee83670b2c3468275058e206448381cb0365036e2d3879b01b506de26d822a809f00cc1b28033009e2b12063c4790099013e6b0804e80d31f2c034404f809e06dc0198a3514e20ebc4c2865f004631bc7c48af1189e297c55787730f1e17ec06384b30f16064402f80db026e05243e585b30612019c435853510823e7c5d38a4a818f00cc51a8a71075e31bc557802314be2bc44c280c71502095c42d86bb02f227ec52540c79f122bc43c78dc705d223941d78ead0aaa20dc168885b0d760c146ef80c6809f358402741bfa23e20042a6824f20e614f2027c04f009606fa0abc5bd10a20b94175815683bb00142e4854f003a4e242e7858b0a5e3ed44ef8494809f35840ee88ab037a00cc5578a35130a07742de82c5036e3d0c455865f11921ae438785fb1af229543e187f7164e0a1c2e9804e83bb35840dfc0330629013e0a180231f0a20dc7c486b91b8e0b44301804e837b141c2968fb6836f00140198d611569012e455804b12e64e220dac5c9003a468c3e54179800a16f4172885119064b643e5801515ea101c12783910cc6384c6fd81510072137c9704103915612cc28381911f6e02ac29a86770029013e11284ab11ba131a019c0330206013c0ae8adb15322a9c6fc8a7f0e5a2d7c2df84ad19c646540da415d840e1f4a0abd2f51a09041e426856f07ee0bb497a80150b5237ac12890d6809f00cc0818adb0e5a17243fc8a1b020e1a9c0ae8561009d041e39685c9154e377c53f8257109a122c2b783bb22ae33740da8ce2820700140198adb1559013e9cc848b229100ce02781e5000a040c28381bd14ea2afc2598033020e05e40c88157149e3a845e54179800a2afc0118a62820f001455f8033037a29d41d79134809f06f408181dd009e041a03ac0890fc21a9c2598179061201d40f885910b664aa458e404f837e12cc28381911d0a1c9c2e4854f041214d400a81fd05764c8c617804f036e08b424d90b2837f3d0439385c90a9e08242a8853510fe00543b981bf0285082628384b30d0244f42d941dd820600140288a251bbe2a22027c8610e4e17242a791d90966141c0c88e85109e0f44097804e837b040c0de81dd03cb096442e41dd80a206f43e941078fa6014639385211a32122c5af810700a204420dec0e102ba141c10440998ee602640a141b58bf6330a0c4c1cb0d6e056e17b88c3106d040e081818914de056c0de8a9882b7056c554418982062aa439382c502b61f4c0c2c5bf03b9056e0ad803514fd056e6ef8a1a8207056c42e810304b206844e74103800a06d442e885b02b6040c53a91a5031244940c28c5114c5040e01a81b510ba056c019854f0ae22bc40ad803310b61c3c0da885d0ae20ebc3b981430f221e3c35d86d30556371c20f8b9105fa0c1413a82d102063c420dac85b0e1e21740ad81b5139e09642d882c503bb00142b08693095a34645af8107232a330c2c38e850b8e142c2a285cb1f6a20a20dac85d0b62216c387817502ba06242b783bb16be2adc67589fd18e505d60b281748343163434985210b7e2d7c35c91950bf64c9a0bac87d0bf608220b2c7270ee6050c3f08e9882b7001455f885d144a0f9c2db8035151103062fd852116be16fc0f2403394662b6c01980c11456077407081a08183001451e80c110fa28e42fd8209013903060da8a388067001451c8175144e28cc4b28a3d042e28ac4a782291a1a000c57d89071222089c43e8005147a18144b2860304ea08946d58a31146e3b3c01987c310ca1f6c060864102de28b40ad81650aaa0b5c16a85e880671d3c3a68f9b098a00cc3764229800a28f40a182278d26068210bc005147a06d443e80050bf6047c104c0ab04d2007200cc547033200620dac0050e4e28f43b981430fc23a64103821710b905d65198adb147205d451581b503bb28c466a8a0c836b1fa40d0ca2d1bbe28320bac0af14710396002818d12c60cd206ac0050712216a068c00502e902be1ae80ae81734bac50e40af86d6113a051c1ad031902663f080a2812b0b1400e88ab06ba0184219885103f607dc64492f50ada3d3a046c8ab07fa4e2400e82c506ba30ec216806114aa322203cc3fd0a8501ae1da81cd1f25017e0938b35015d015e274852d0b86153c8fe86810b6622ac89e404b8b86153c8fe86890cee4bd2022c1a110b100e629684e90b5100462e084dd002100661de8044801300145378857155900160048b070009) (ReplayFast.packedGroup 6 0x246004801902da0994055802b0b920242055d1f702d90246004802b02da059c0e880230a8602ac042caf10a9e0244172877301ae021420485b505fe162c232846d09be2ebc09a80d982524ca206bc73f0a9e1dcc3e581f110520b040a040c18f3a168a048c4b30a0e0242055c00902da00ac32f81670276079c03b40918322017c190809080d3002409f813b02ce00643fc802b0156079c0b6813b0046150c32f80770b7a158464188510f9601a497a90bf002a34142938b32815707440b681e7035e099c16581ef126e22e47e681ed039a02ac40c890f05663fe2055c5bd0a0e1c4204dc15707fa03fc246910e813306f428380ab1f6e4e240ee81990a6a1194236806712d20a72035c2c506ba44542198333086e0184078905480330024015865f02ce04ec0b681e7003201da021c3fd19b10066004802b02ce006411e804300e605b409d81a50f0a01ac5b8841503ce258c0d782cb0616180c302826311f604b2039c6a70966141c0c88321211a00544b491db0639010e004816d0276059c00c807303490066004802b008602640d985430fc222ac1628727250e20b400c8b34813305940b64043805600240b3816d013603442a181030086180c43e4043801200ac09d81670e8622ac09f809b01a2150c081816d00d6079c1628099166a04dc0cc83bd008610fc1ae81ae81371dcc04cd389005501de46481ba80eb4e642de85610e5a041a039d1a90a85010e0f782cb0d1a04f2015c009027600ac0e8816702da010c038caf30349010e021802b001204ec3fc816d04ca0744101816703ce3e2462b8dc910fe01c417486bb121a239417e8305051a0b447994043805605cc004816d04ca074410181670276079c021816900e604fc01181db10fe313c2a181bb0ee617fc35387e103c201d2039c68d243a01c42cf85970fbe0a4c629404380560024101800902da07440b3813b01b2010c024c13115e1010e0b6826503a2059c0f38f8918ae372462782e90bf617fc472829100be2bd40d78267008637f404d402b8012080c0b3813b02da079c0398169009200ac0d2823d0f0a062c2a1807703760c94002846b0c0e18242ab81db1f12014c112891d03120d9a03bc23d02da04ec0d287850406030403b84b301120bb443f887d073617ec13d8dd50cb6423426d8b33046901de0b6813b034a1e142ff830a80e33e2462b8dc904c500ae024800900e605a41a3820302ce04ec0b681e700e2081c2a18099024206ec19281db1f12315c6e4839b00a6089448e81890d8a00ac0d782cb0382009a015c3fd05ca0e44118802a80e305a4101813b02da079c09f868d00e204c40dd800f18e6181c30481db1f122c9c112805303122474952407181a2150c3468169040605b40f381210f221e3c35d8dc905d2239403881af059620dc18085530aaa490492e821680e3079c11288eb0a861fe40b48347040605b40f281550bfe01c406b811912b10126004820302ce04ec0b68077034a08f406c81fd040605b40d28b710f0a10540f38f8918ae372443f887d1b560894131839b0bf6235402481af059604b6486812d100636e4158412d8fa20df40f983fb0645012625986a707fa0b9485486d5072204b4024812f049e42342e08015054238b203bc00900e605a41a38203027601dc10385430276059c0b68169013204840dd8bed064a079c0ed8c571b9208943ad81cb02b502660b687730262026435387e10bfe15540e2420781a2059a03bc16702da079c09f80d906da01dc09081bb001e08a2090c87d1b5617ec113407782da1e3c3c8877b02620db434681e71b92089446e8121035e0b2c0f7823f106e01dc46141219b921e3c3c8836d03ca17fc09041e589660792039c009027605b42b08073047a0c6c38784ad040e2d7c0d683bb0b7e1aa40dd8deb207a487c2c2431b801201cc18d8166863b093c1f684dd20d10c6e09d8203047a05b40d2820703fb06ec1928bed0f0a1b042188e1e818307f43f683ff049e3f6a039c00902760304039813f0e1e0b140c2c18500a106ce0b3818b93d605b20a4c693026101ce10181670dc601cc09881bb001e03641b6858d02da079c7c48c571b920b1c029890712464b6c5938f9b17d2146c223847c80e705540b3816d00e603646d5814882f303fc8878545088101ee1a7816c80e71d0c0b680230a8605240b685ff03ce008c2a1878f0f221a346e48881009e0e6c03d851300e603fc0d782cb027b06cc41b40ff85ca21445e382eb257501ee0f387f902da17fc31a8071081a165c03d8669030e03fc39d813d035d01c6038818b081a19a2060c009027605e409f831b0376002409d816d018231ca18dc009027605e4349813e800b00141a4430b800a0de2184c0050669047e002811e860f00141f340b7800a02da17fc0050ddd076e00281da85f3001482242f7800a4b7a17ac005251d0bbe002830a859f001481542c9800a0e32161c00507c10aee0029342856f001492142af800a1202156c00507110aae00292c8855300146a442a5800a43da11ec00504790a8e0029124854300144d9419f800a067a0b9c00502e50a3e0028a5282db00140b6428b800a29e213cc005147909b60028a2484d3001455f425f800a2ad212dc005154509660028a8884ab00141ef424d800a1efa121c005155908de00287b6845700145334179800a)))) (q (q (ReplayFast.packedGroup 6 0x181430188370e7608bc0618260809700840f3816d00260694000808f02ce00640d7813b02aa46a42a186e301c201cc0b481bb04fe0c9406e82cb106e070439d822f0ab22cc40d5889c808741cc02582490085023e000802100d3004c03c823c805705b44b1834e80030084009802b0406059c0b680010046150c100927b0d422ff43b98e151b560ef40938591057a16cc26d875f1fb2196a000c021000200aa010c033031a01a40478a2d004201142b385c92156088c50680d30a0e16dc60a40218026023c019818d067e01a44e7804510b21c3c010838a811f00cc072804480d301140518033808a00ec019404580d209e41368351008901a604880690026023c154409180d2023c048835100264b32048c0690012023e0098078811b0644190801480f317241d64069802601a412f830715ae09a2035c5bf075901a60098069146a0e141bf4069802601a41a88a21259a287456b85b1075901a60348ae108cd01a6009900a8097024c8f740458026097c01fcae104d1004e009803f021a004c012803f802600fc0c688f5015d00fe009818d067e00fc022816702aa0d340e882c5009607ac399938911561ee41618199222a028421f404b807e0114025813f02761a340b3801302aa0d340e888ab058a05a40c6801d0b921cfc0348387059a01ac52a8e750a0d01ae009833f11560634162806100d5011601f85e1009601e45168a0d0b6e011203cc03f00260d4450e8013004a22ac162818d067e01e40f5830907fa023a03cc01306a200940c68a1b0d1a1c4c1a8896104da0cfc45582c500c2197c18488c910360ff450f87730f9606fa01fc04b0026063401f8167040605a40aa834d03a201e409f816d0046150c04681bb0262003c43f92db0736475a03cc167002604fc0c6813b0d1a0d340e881e702da008c2a18079037604c417d82f303b501e634681e50bfe155444082f3106d00fe009833f031a012c01f8a3500f228cc01282c501e21ccc5068a2d1462328c13c8965139e11c47898d1301220b941fe8095190a02aa04ac013004a06341fe87331462034c07e8d33183e047c04c409180261ccc2388f13012e0e1c0488555012a16442d387b9023a019a04ac69524f6004c19f818d058a03c43998acd04e23be404e809508ea128c6c886f2813b1a8c06585b319d614a488a8d32812b11c468387730f721d3485192a881231a543218b530b2a164c32280a505b203f40e185ff183d01e64e78c86807f012c4e78013004a0d4403c8a151432287431d8013067e063416280f106a2258413687331d1a025c1848dc91e6e00fc174827511ca02442aa883505ca11c425781c92482026418186a3073604bc854409196a6031c2c9407980260d4402589cf0171012e00980790122059c07d801300960632048c07900260634012804b8122004c0c685bd0a9e012c9c480ed012a173c2868281049902462a785c3271203b404a86d70b9d01e60488167002606340aa834d03a2027403c88510e7e03b42df84411f2a34142a280d680f3443c0688078813b059c0098155069a07440c6885101da16fc682811105d6033443a8591092d0246048809c81e307dc7bb40ed8906121c88a910e8123004c01280910319035e07685c6813b02745198a31146a0e9c506409d80260094009818d0e7e0c241fe8178810b1d0c467400d8812003203dc2e510a2320c076840926a615b2038ca111bbe295a024c87d0e9a17ec0c14013809217840094049802600ec038801302ce05b403d81d11d1a012203dc13f0406079c0b686b30ff201ec1b68001011a06ec125800f0d2a372401f8f37010a098c46e89430e3206da046c08d029e0272042cdc9007e021205bc59100cd02763998797016e058c17640718fa601c40b980130e6611c42df8685170e1ee408e8ed900ce12ec10c926480e301c404e409190a2158423885bf170e0d140488e4f090e4452038c07104b6378c13640b78e661e5c5e18233026901de2c885a700cd01c6009807700e21f4c36f927b0e6616fc2268685170e0d1448286a30f723da466e811d0b52116403389690b4e145c2e340859e6e0892038c7d30b7e01c41d290de80ef004c03b80850fa502ae04c88390d4632c409792968133308c94f87b9024e47ba048c7330b0e30cc3dc8f691a661b62046c7330d421e5c789823302c611cc21c812323dd021617283fd06ba1ccc42885610fe232c433d8bc302c6372c3dc83bd1a76362c1ca40778046437a038d1f716c900662e48963035a113c111854302d21a2c73b8506802701c400c870f001200ac0b3816d00ee07440118543010a01242e4884f0d4e1f84732879d040a004a042c16d03a206bc06b804880ef00ac004817502d901ae644806a80e3002400c8167027605b403881af059601dc0c781d080ef00240b68167027e008c2a1802b02761a340f388ab003a1f0c03b81bb009a026203bd3890ee605b463881b480e300ac00480190e1e059c0b680d10a8601a413280b702da09940e881670b9203442a180ab010901a617285c911564e24162835d07fa02341bb82c2803300240b3813b02da00640e88071003200240b681d10056197c0b3813b03ce01a404881af0e4e01dc06bc93703d23994426811302d101a6004801903a2059c09d816d03ce04fc346806902d202440d78267059622e42ab921d118d) (q (ReplayFast.packedGroup 6 0x2057c03700420cfc057802b80020b1445585610b7a4414019802b0866266c92b87010036065c4b3869c815f008c01bc001015e00dc4e780b8815f000401b88d9015e273c9b040af80020b74010833f1c9200dc06388d9139e18d42ff885901761c3c35c80010bfe0b1459a80af222a22041cd8b63030e307a063c021067e02aa061ca0b086502ee5408a7f074e2852055c00105ba01542d38525058a11b42c480bb061e10cc0fb80ab00f902ee000852505ba01542d3846d0b121084055c4d1019500de00080ab006e02e646c80a98152000205aca4706962862055c00105ba03b405540b38002214495d842e815f15143f18828815700042df80550a9611b42e74037806e16c401080010b1a095c19f873f012e01542a5846d08823cb42c385fb195e108204bc241000100de00082dd0b621cfc07680550a9611b42584021804200ec01b809701a902462598090812f008401d80af006e02ac1158021012e026414782d3006a096473a80a1057502be01b80ab0042028c02882c910b902ae0008021006200dc9c48097860e2172035c0010b6244144e7404b8dd2000201fc0010e361a7c39740098c0a180c112804b001100de000802100d600fc01b809700c602ac0a18037012e00fc0108b5f01a621fc1678c8b10b6298c38b8a5c815702ac01b8097007e018a055c0210d4e122c2df856119fa1122053c00106b2045a04bc03f006e00bc010408ba34a1e1405f402f80020b741ac872d065a35dc8aa908f03fe045c045840f25de05fc01782f91f1620c2048c8bb000101ae87c885c806f000401b8031004101763968090806f025c01f80210076029c035805d109600da02ec0010b1a21342df805d0ac20a0c99385870a160152035c001109e0b741ab8e4902d6021c09a88450d521ac434e8cf721560f2c213806b0fa5029e00080210966029c05587d30b92141c8828061052a00041b1872d03f2074a055c001109a01740128054814f0084052c00105ba135c02a84cd08da14fc2d38510812f0004010872d012e17240528843107a0ae48828295090a115c706803307960afc3b28284814b00042e4872d06c61a9c02a8e4906ee18842368549122e00cc28881f921da0f4204bc15d0041023e25986a700ca169c0be4087909e1422037c0870106173201fc021011e00ec01a80a1028600fa00fc0010a9e1c942e491d90572018435581f900de0f4441d83770b0618cc24d801e807f025c42e803f18a215c2051c0010a9e1c942e491d9057212cc28382090b0a44140308551202600cc14a81f91d0a071c160827702350286000854f0e4a17248ec82b90fc20284030807d2076494482986d28143000435382b903f20f440ea883b06ee071c1238632813b17242a78fb71ca21a240ca85cc813300040ff83590531025e010808f012b00040189388812721fc1cd809181160002047c0210fa601ce01d81a080e34214290406d80020d64173406b8c4215242e482950b4219fa01fca110b6e295a010c06d04be00fc036822b004201c4147873304da3fec035825880e31384000406d80e201b4010808f00f201ca047c001011e01c60008021012201c442d885d0e1e16c46288bb70ee617ec0b1829f06c101c6010873300d601c2048c06d00421ccc5098ddf00d629a2047c0211c12216a039ca5f14e2463c1c78a9a80db0004010807300da217442d8e0902ed021600081e312dd01d6288851f0b1101ce010885b0e1e01aa036c00111b20082035c001089a2e241a2406991b20002025c2db0b390086010804b02f5018600085c9029901362e48424809700846b08314808b02ec43f4043800212a4455835700c21dcc0a187cb1055008e45580010ac216f48828c8300464454201864d17f242fc282862103b243ea011c00109520d5c42885610b7a441413e8efd00ca056428281a925e900860108022806700040ef81d5207601b2015c001058a0d8c2de8561245e25045dd854d0c420564418819717f2447c6448432804300040218561004216f40958033220a216c3878139052a153c12e806508821a747128147005601144c08bb718a218143018085028501163898a4b05a60e845db8c5106ea1ad492940438002158401085bd220a2144641835910b61c3c09c82950a9e4b640ef8441002a45540fa807c80670084283885b00ae04e2015cccd14e100962d38f788047097c6b082428043216c059885c803300041ac885105ba158470988451e122ddc06280eb0ba24ca40a88254802729c45378a6d074e284a002c2f10003001400c8013034a00040e8816702da2bcc09d401980020094019400580760012004c6030c0a0894457804a800b01140348013000a08f400081d102ce02d4009806b00260694101816d000209940e88167068e22042fd81b902aa1be45784005800a00040128009002601aa002c0a70003008401180050002063400c81668047008c00980790009008e010801304790016000818d000a00840158166800b0084009823d00260084101816d08e2008c2ff8dab000a1dcc1a14023804205b40b380230a8600040c6801304021a8402187a117f9012e46e8f7c8003023c01d80130042059c0f3816d009600040dd827f064a0132000c04b0042079c0b68013034a00040478167003206bc09d81552352150c165878500ea05a418580dd0aaa) (ReplayFast.packedGroup 6 0xc402f80430026042c8918561109a035405e808502c601540a8813701c201f4234849108ba086c10884cb0a0225a43f98183086a020c2de81868217010c426810b0062050c00980d500f232c40068015273236ac54c81271539042e0218031015e017c00980c100c6035e25980d5017a021402a817b0316134422b40c1896601e40208413026e169c08640af8966004c42680e7032205ac5af80250d520434000403180260354021807300be4914018806300f214942d740318d4e035405e808502c60154018817b031e06243108183031615fc26980f30df61172020c4b3109e06740ae815f0d5204bc020409d813a139407191cb1016033c14a80670af2144202fc05f00860264891405f80860254021805f10b1026e00980bd01aa1c9c02a82c50062035c0858969115606841c9408b831a25a40bd80cf018101ce353884d0ac205740c4405f80e6273a02ec56101aa036c02f810d247a04b41488249016d010e02e80432246022c17b8d87056d022e021801300f204840d540118966035403c802f02b603840628011019e062c6ea806708d238b4030865a80bb004c05e8085031e0354082812b00860a54922402980260354042810502a202f41fe90a9132600a41058437086a362c33e80328087010c045805d10b5022e02180130136054442883fd0116082c0bc409b815e216a021c0430136492489180790026035442d81270705026e021801302fa448a021c04300260b140a881c9032e3d0c045885b0d82454a045c0bd07fa026c0ba404380861fe40d4808b10b106a60218785154a1fe40a1801302fa02bc57040438286010c0d491a510b106a6009817d1585010e0a180130246216c19f81a90086037c0d5c05b248906a6009819702fa037a02dd03b018d010e0a180130ee6035405e8085058a058c02a815102f6063c062818b00b611a426980f308ba053c6b690a9008606866c580f882fb158406a8079005e32fc42886630d5a031419b817d0c51065e2b0801301aa02f4042805502f603140c5846909a647820cac4b300260354005812301b6017c086805500ce0e4c067859124ed064606a84b3108900060eb8000831f0fe400040b1816200020c6c3dd00010316062800081cf039c000418b8842000208ac115000104960928000831317b4000405b80b600020c3d1670001060e48b8000829b0534000417d96ee00020bdc2970001042e085800082f309f40004175853600020b3c8a500010596569800082c70884000415fa02600020aec2e10001056e8a1800082af234400041518baa00020a3caf7000104f6373800080fb01f400041378d620002099d105000104b65a08000806300c4000405580aa0002095d2b1000104a622a8000824f220c0004123a4420002090d22b0001047e9138000823b43fc000411ba2aa000208cc42b0001045e847800082274254000410da02a0002083d0170001041672480008207385c00040ff9b26000207dcaff000103e65b1800081e30d5c00040cf819e0002076c2dd000103ae1868000800b00141aa40e5800a073a071c31700010386189800081ab0b7c00040cd87820002065c3c3000102f61dc8000816b078c000408d83aa0002042c363000101e61ac8000807f145420640218a9a1a02005c00105be488402f802104e613bc005808d09aa02f2010c00100be0082017c00103aa04ca010c251247e1abc80a879b07c5004e0008021007e037c4688021007e037c009802f00bb0bd41a982f6807f0004010805d007e035400989b700f208548a98785067e006e000887d10fe17ec1cd80611bba006c210407980ba00fc009802100f202ba02ec001004200fc16e833f0a4a392425c8054807f000401f86e9010a273c02e8013043d023e00080310112023c34e408580ba00fc03fc0010e5a122c57185bf012e12b4809900900a9017601f80130002425403f80a700ba1cb4151839b084603e40e4887f055d00fe0098021067e00fc06a80b5015e00040f18739020a1cbc1e6883f218611bc04287730a06143c6d580ca815f0aac1a582f6807f0004468801302720a9466082f6802702bc00980df0041004e05780130042033406a803f02e9033600980af00420cfc06a807501690326064800080eb0004066803f0e4e00c40af814300ea0f3402a869d0d62042c41e84850426119440a8709096a1794107849f1bca0c6203ac001026a152c2368dab0b4e01d206bc7e70a8220a206ac28f069609b2066c00103f23d5a057c0130132004c01bc8070001004e010803701be00dc01080af000200dc01084e101a2004c389806b94360d4c5374013806e004c42c800100420cfc05c852505ba16c403580cd006617ec2ba40d1943a0d4c53840c7800214942e4814d220a07dc0ea80c70529033600085250b6201ac0a68295006607dc063c2c1086502e6000852505ba16f4641910500660c4412a82c1086607dc0fd8450802700dc0108013015f0a2c1a9826c8027000401b802109c2038c01080190286004c1a98c51142100de01b802104da0d2c147804d000200dc12f88d904861c4c037c30710b100de05780370172033400ec2c51156153c00e873f0b9208b4063926514aa19fc03787f6819b02ec01b40c780020f34917922713360a9c5c240bb8a0e12cc00085c9271201840ac801b0d3902e601b804d809a))) (q (q (ReplayFast.packedGroup 6 0x2e3407b81af00f2048400a803101b602dc00840158026005c00f813f0d1a1fe42fd8607002206ec098800f0cd6343401f874c802312cc06d810d002100360098017003e00540068009000a074409f813b0d1a00840d78019037604c4007887d0e9a008e30285d3106e335c16b8d0d095500660918018804316f42b081330066214403c807b024232c4083819b20764bd401040198b7a158481d81330b062cd403384ff175e053200ac013003200360098017003e00140e881550406064c004813b0ff200342ff8635006205f406f82671b5622043c8878f0766098c714841d121a0512006c013000a07440aa82030326002409f813b0d1a1fe400680df04ce01740098017003e06ec098800f083221f40a583b10c0e0b1c488874f083a0a240b7400d8012035403c8851001a32c400a81110e050066004813f02761a3400980170a5a13a400581bb0262003c0244009802e004c00c800503a2150c011800902d215545db83270bf60092004c013004600140e88543003a00643a1813f0b7a1584099802901be004c00f8017056a06bc0e8854307d20e8414a825d05de0c8c0f68e91001100a603c80b88047004c00281d10a86007400c84b30a0e008c0308103029e009603c80c68047141c02b4019802600140e885430032007600980170262314200cc013003e005c2a181d104060fa41d0813b0ff205540c9801d00320d1c0878c51176e03dc27d879104c624344979268803b004c00b815503a2150c67081ae800b001400e80bd023e066404280bd0256020a00ec02500460014026801c8047001401180850055001600b8013004a04ec10185ff0062001405e8085018a017c3e58401028e05c407c4005802e007c00985430276009410185ff0062105409f8029035e0ad419383f50aba156c6d58c571e7601640278225122616740f68be30656001407e81011ee100a600985430ff203b4014805509ce00b2018c013002e31cc0dd402d8026005c00f82030c6a17fc09d868d02d2043c2aa8643106e36fc07482d908f21674496853b24e900a607680550f36019404282c510a20bac05987e3099e1db450380c2804b02ec0098025096602f406a813f02761a34042815100aa072406d81bb0262003c016818701f225a43a6851305c5009600b801f002600a415a81af0a86080c20a813b027e00940b48b45064e156462b80591e760894163859d122a07b44ff8ddb01ba0012012c097004a0152014c0f10155007e00981e6802f05b4009c01300621c3c00b8029003e0ab4442869f01fe042442e4029807a00a4009403d807a007c023805b00d6018c00b801301aa03bc5af8d1914060604983809f02c101ae01e81430062005c387809280b7011c00b8013015e030403140478062005c387801301aa02f40958163010a054402a810502f604d409b829500fa067c242845708c6132c10c835e807b005c00f80a70026035403980630026005c021813501aa01540bd846d00fa134c2c7401f8026007c014c0ff002e0834442932c803f00f4014801700621c3c00980d50132037c023885d0b62016c01a854f23b201ac00f8625207600cc071815f00fa07e48e5401f80d600c438780170a9e4764014801301aa053400f86ab011a07e43f3809c80d700a400b8013021a0334065846d091e1884019858b0282007c07581f9102e4cea02dc01700520264018870f139e061407782c10151011e01480170132037c00980d500e602843e9403d8026005c0ca80c1015e00a406f801701461f4a01cc0d5247a03ec5e885b28053026c00bc0170052080405880168053005c018870f0026035409e80cb019e045200bc0170062090c389825e802f00a400b8039265a00c405f871302ed00e600b8029007200c409c801300f2048402d87d2807300c4035871301a1005e01e8029006204e438780130ac216fc06480810a9e04cc22082950066019408c807d0026091406680d51a2a4b8c0238a03024a005c41c8038810300c499680ad010103262df856100621c3c00980d500f22144006812100b632c400a81730a8a42dc298882502b2093201ec029006204e400980d50246032401e814f1c26036481d854f0b9201843578251024a4b8c08680cb12fe11b43f184950b9d036601480df0fa500f601881390052032400981230e1e035403c802f0a4a016c0b9803d023a0384067807d166a019c23280f309a6152c288882f0afa0864137403d80621c3c00980d5021a11b43cd854b104a1f2c085807d007a0362085c013021a0e6c26991f70a210326009812301aa15840be80a90d5e3c1c128812504a64b8c086846d0a023cb2054c5bf0ac200c4387801301aa0504054810d00ce054c619923d01f61194208817f019102a62df856108da152c2c3844100f900a601881390e1e004c06a812b02c6021402a817b026a04142a5807d052a11044e78029015100c642d8031002603fc018815701bd02c6009806f816a1ccc05887ab0f7201b60678118806301bc018806d04d901be0378013011702f406a808502560414041c18f052901be018806e80db4464145405f811605ec0678b3480871a9c06a808d03f2492a018c05f008600c403680630026035405e8085025604140c7829500624912036c01301aa01e44278117022601b42048f8f00fa046c07080cb10b216c401989ce8063) (ReplayFast.packedGroup 5 0x1e4008800f010e05a460a887d0b6217ec0a6400f8016045c089800f09261c342988d18802b002c00c80118016083400985430022005400080050026005c0048003064a09fc0b4855506dd00560b5800a8023055c00680170026150c0088c5103a10046002800b000208dc0524009800a004c0dd4005801600143908e7b016a376470a806d0016004c00b8005009607442a183a1001a21fa002c0090022002c0098017008604ec0068005040631c403040118026150c00680150022074200acc51002d004600980090276004c00b8085001a001400d8202801f002c009826b02250026005800d014e003c00880430016022403e812f001204a403b40118006005c009800f03a204ec6be8542801f002c06b808f0015003600180170016004c3b987851cf604ea005c001001a0804005400d80161a8439c847102c9002e0008013047900160018aed002d000e000801303490006001803b003e005c00981550276000c371800503a2003400581af01be099c00781a3000205a431e855501ba1c9461583290b320b5c0f4847508c21c1c3e187e1164e06ea007c013003e001400581af001a07440aa80030dc600040b4863d0aaa037460a85b1029a30ac2cc85fb05ae0b544d54001802a0002005c0050015003600280010146000a004c4b3001204bc01c40099b46005a002c00d0003004c00b81550006080c00281af000207445c68169029236ac0284001802600140d7820302aa00040b48f8d0006035c0044001802e004c00480bd000a080c001884d0ac2059c0988dab109a15840b3819101ce2d7c3548000800b004c00b82030012000c00781d1002200642ff80048033213c259809103220574020815f0d52169c2c8812f0252019a008c0710005003e01b80028013004c0aa85430012003c0e88011035e005463f8168802b00d400140118016003e004800d812a000a004c0170026080c2a181550012074400580df1ddd002e04c80028013004c00b80030406021403a400580260d1c1018155021e32ea001c00300de004c00281d10a8600747468002800b01a4001c013002e007c006816900161554004800503a204fc09d868d002206ec098800f00622d4c30286031a1a000c3a7874d00a623dc0d884c5123a009c07286c48023004c09d801302d207443fc8123002240ec0aa8061005e023410e81af01be099c0f490188023004c00b801f02d218f42aa8203021e03d42ff864301ee22041d8840d1941002e0098017003e002400281d1027e04ec34680110cbe002c0dd8131001e21f43a684ed1a1a0112008c01700260014004800d02d2055425981d10276080c1a3810f0326)) (q (ReplayFast.packedGroup 3 0x4c0068003002e007c0048007001e06bc09d83250002074443e802325d9000600b8013001a00042a180071b56022c10140018002004c002800d002e002400183250276001c13f836f10fa174c9764007801600ec00980050002005c00f8009001a000c007827f02760c94008854301aa00540e8887d25da13b4686913516620e6c1d98231058e014c9718907123a0a1c11d8007034e0d9a00ac00b0026004406b85428023001400b801f001a000c009800900160004192813b001e09fc628836f10fa4bb40e884ed226a016459883a900a6089411c893f1186182c0b4865f00fd003e0058013001a005c00a811701a6) (ReplayFast.packedGroup 0 0x5803b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473893 : (runProg 6 (evenMask 217) (s2473893,get4 s2473893 0) p2473893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h76 h84 h100 h106 h122 h125 h127 h191
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473893 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2880 u64 64) u184 184),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4007,Z935,Z935⟩,Z1563,Z2333⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4126,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1773 100),Z2483⟩,⟨⟨Z537,Z3517,Z537,Z537⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1940 70),Z2640⟩,⟨⟨(R u71 Z730 71),Z3925,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R u106 Z2161 106),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2900,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z994 84),(R Z4028 u76 76),(R u84 Z994 84),(R u84 Z994 84)⟩,Z1614,(R u106 Z2366 106)⟩,⟨⟨(R u1 Z377 1),Z3305,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),Z4144,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1833 100),(R u121 Z2519 121)⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,Z1336,(R u71 Z1991 71),(R u84 Z2677 84)⟩,⟨⟨(R Z791 u76 76),(R Z3944 u76 76),(R Z791 u76 76),(R Z791 u76 76)⟩,Z1485,Z2209,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4064,Z1032,Z1032⟩,Z1640,(R u63 Z2398 63)⟩,⟨⟨Z421,Z3323,Z421,Z421⟩,⟨(R u84 Z1202 84),Z4165,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1860,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3756,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,Z2040,(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u65 Z834 65),Z3967,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R u106 Z2252 106),Z2805⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1715 u36 36) u42 42),Z2446⟩,⟨⟨Z493,Z3412,Z493,Z493⟩,(R u121 Z1251 121),(R Z1901 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z682,(R Z3903 u76 76),Z682,Z682⟩,(R u84 Z1410 84),(R u121 (R u106 Z2093 106) 121),Z2738⟩,⟨⟨(R u84 Z884 84),Z3987,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1532,(R (R Z2301 u61 61) u173 173),Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z4011,Z950,Z950⟩,Z1572,Z2345⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3199,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z4130,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1778 100),Z2487⟩,⟨⟨(R Z552 u140 140),Z3525,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1301,(R u70 Z1947 70),Z2644⟩,⟨⟨Z745,Z3929,Z745,Z745⟩,Z1466,(R (R u106 Z2168 106) u122 122),Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1000 84),Z4049,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1619,Z2371⟩,⟨⟨(R u1 Z385 1),Z3309,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1158,Z4149,Z1158,Z1158⟩,(R u100 Z1838 100),(R u121 Z2528 121)⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1999 71),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z802 1),Z3950,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2219,Z2790⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3028 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,Z1216,(R Z1875 u5 5),Z2570⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1382,(R u100 Z2048 100),Z2707⟩,⟨⟨Z845,Z3971,Z845,Z845⟩,Z1517,(R u106 (R u100 Z2260 100) 106),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3095,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4092,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1724 106),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,(R u121 Z1258 121),(R u6 Z1909 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3909,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u84 Z1419 84),(R u121 Z2102 121),(R Z2747 u125 125)⟩,⟨⟨Z898,Z3995,Z898,Z898⟩,(R u63 Z1538 63),Z2309,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z981 84),(R Z4018 u76 76),(R u84 Z981 84),(R u84 Z981 84)⟩,(R Z1585 u127 127),Z2357⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z584,Z3550,Z584,Z584⟩,(R Z1317 u122 122),Z1952,Z2648⟩,⟨⟨Z755,Z3933,Z755,Z755⟩,(R Z1476 u125 125),Z2185,Z2771⟩⟩,⟨⟨⟨Z88,(R u57 Z2926 57),Z88,Z88⟩,⟨Z1004,Z4055,Z1004,Z1004⟩,Z1626,Z2382⟩,⟨⟨(R u65 Z402 65),(R Z3313 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1184 u20 20),Z4154,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u100 Z1846 100),Z2537⟩,⟨⟨(R Z627 u69 69),Z3691,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u71 Z2004 71),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z809 1),Z3959,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1496,Z2223,Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z3041 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1048,Z4074,Z1048,Z1048⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨(R Z468 u76 76),Z3376,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u57 Z1226 57),Z1883,Z2577⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,Z2061,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z868 u20 20),Z3975,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1522,Z2276,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3100 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 (R u100 Z1733 100) 106),Z2464⟩,⟨⟨(R Z522 u76 76),Z3446,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1269,(R u6 Z1918 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3913,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1436,(R u121 Z2109 121),(R Z2752 u125 125)⟩,⟨⟨(R Z919 u20 20),Z3999,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u63 Z1543 63),(R Z2323 u125 125),(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2895,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z989 84),(R Z4024 u76 76),(R u84 Z989 84),(R u84 Z989 84)⟩,(R (R Z1610 u64 64) u160 160),(R u106 Z2361 106)⟩,⟨⟨Z368,Z3301,Z368,Z368⟩,⟨(R u71 Z1144 71),Z4140,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1828 100),(R u57 Z2503 57)⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u7 Z1967 7),(R (R Z2673 u20 20) u36 36)⟩,⟨⟨Z781,Z3939,Z781,Z781⟩,(R Z1480 u125 125),(R (R Z2196 u59 59) u171 171),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2936 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,Z1636,Z2387⟩,⟨⟨(R u65 Z409 65),Z3318,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u84 Z1194 84),Z4159,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R u100 Z1850 100),Z2548⟩,⟨⟨(R u6 Z635 6),Z3703,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1372,(R Z2033 u36 36),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u65 Z826 65),Z3963,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1508,Z2242,Z2801⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1055 u69 69),Z4081,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1682 65),(R Z2432 u127 127)⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,(R u57 Z1234 57),Z1890,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3899,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u84 Z1403 84),(R u57 Z2080 57),Z2730⟩,⟨⟨Z876,Z3983,Z876,Z876⟩,Z1528,Z2294,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3158,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,Z2471⟩,⟨⟨Z530,Z3498,Z530,Z530⟩,Z1275,(R u6 Z1924 6),Z2636⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1454 u61 61) u157 157),(R u106 Z2152 106),Z2757⟩,⟨⟨(R u84 Z928 84),Z4003,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u63 Z1550 63),(R Z2328 u125 125),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2881 u64 64) u184 184),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z937,Z4008,Z937,Z937⟩,Z1565,Z2337⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4127,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1774 100),Z2484⟩,⟨⟨Z540,Z3521,Z540,Z540⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1941 70),Z2641⟩,⟨⟨(R u71 Z732 71),Z3926,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,(R (R u106 Z2164 106) u122 122),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z995 84),(R Z4029 u76 76),(R u84 Z995 84),(R u84 Z995 84)⟩,Z1615,(R u106 Z2367 106)⟩,⟨⟨(R u1 Z379 1),Z3306,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4145,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1834 100),(R u121 Z2522 121)⟩,⟨⟨Z612,Z3651,Z612,Z612⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1993 71),Z2678⟩,⟨⟨Z792,Z3947,Z792,Z792⟩,Z1487,Z2214,Z2786⟩⟩,⟨⟨⟨Z141,(R u121 Z2944 121),Z141,Z141⟩,⟨Z1034,Z4067,Z1034,Z1034⟩,(R u1 Z1647 1),(R u63 Z2399 63)⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,Z1204,Z1866,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3794,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R u100 Z2042 100),Z2700⟩,⟨⟨(R u65 Z835 65),Z3968,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,(R u100 Z2254 100),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3084,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1720 100),Z2448⟩,⟨⟨Z495,Z3415,Z495,Z495⟩,(R u121 Z1252 121),(R Z1902 u69 69),Z2594⟩,⟨⟨Z686,(R Z3904 u76 76),Z686,Z686⟩,(R u84 Z1412 84),(R u121 (R u106 Z2096 106) 121),Z2739⟩,⟨⟨(R u84 Z886 84),Z3988,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1533,(R (R Z2302 u61 61) u173 173),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2887,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z978 84),Z4012,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1582 u127 127),(R Z2351 u42 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3200,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1780 100),Z2488⟩,⟨⟨(R Z553 u140 140),Z3545,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1303,(R u70 Z1949 70),Z2645⟩,⟨⟨Z746,Z3930,Z746,Z746⟩,Z1468,(R (R u106 Z2169 106) u122 122),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1001 84),Z4050,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1620,(R u106 Z2372 106)⟩,⟨⟨(R u1 Z386 1),Z3310,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1163,Z4150,Z1163,Z1163⟩,(R u100 Z1839 100),(R u121 Z2529 121)⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2000 71),(R u84 Z2682 84)⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,Z2220,Z2791⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z3029 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,(R u1 Z1658 1),Z2412⟩,⟨⟨(R u106 Z454 106),Z3372,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u57 Z1220 57),Z1879,Z2571⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1385,(R u100 Z2049 100),Z2710⟩,⟨⟨Z854,Z3972,Z854,Z854⟩,Z1518,(R u106 Z2261 106),Z2812⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3096,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1727 106),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z516,Z3441,Z516,Z516⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3910,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u76 76),(R u121 Z2104 121),(R Z2748 u125 125)⟩,⟨⟨Z911,Z3996,Z911,Z911⟩,Z1539,Z2311,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2892,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z982 84),(R Z4019 u76 76),(R u84 Z982 84),(R u84 Z982 84)⟩,(R Z1586 u127 127),Z2358⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,(R Z1318 u122 122),Z1958,Z2649⟩,⟨⟨Z758,Z3934,Z758,Z758⟩,(R Z1477 u125 125),(R (R Z2191 u59 59) u171 171),Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z4056,Z1013,Z1013⟩,Z1628,Z2383⟩,⟨⟨(R u65 Z403 65),(R Z3314 u127 127),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1186 u20 20),Z4155,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u100 Z1847 100),Z2541⟩,⟨⟨(R Z628 u69 69),Z3694,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1369,Z2011,(R u84 Z2686 84)⟩,⟨⟨(R Z814 u145 145),Z3960,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1497,Z2229,Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3050 u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z4075,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1676 65),Z2421⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,(R u57 Z1229 57),Z1884,Z2579⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1394,Z2064,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u84 Z872 84),Z3976,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1523,Z2281,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3101 u122 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4097,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u106 Z1736 106),Z2467⟩,⟨⟨(R Z524 u76 76),Z3488,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1270,(R u6 Z1920 6),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3914,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),(R u106 Z2147 106),Z2753⟩,⟨⟨(R Z921 u20 20),Z4000,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u63 Z1544 63),(R Z2325 u125 125),(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2896,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z990 84),(R Z4025 u76 76),(R u84 Z990 84),(R u84 Z990 84)⟩,(R (R Z1611 u64 64) u160 160),(R u106 Z2362 106)⟩,⟨⟨(R u1 Z370 1),Z3302,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),Z4141,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1829 100),(R u57 Z2505 57)⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1322,(R u7 Z1971 7),Z2674⟩,⟨⟨(R Z786 u76 76),Z3941,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1481,Z2201,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2937 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z4060,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,(R u63 Z2388 63)⟩,⟨⟨(R u65 Z411 65),Z3319,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u84 Z1196 84),Z4160,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u100 Z1851 100),Z2554⟩,⟨⟨(R u6 Z638 6),Z3727,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1373,(R Z2034 u36 36),(R u100 Z2690 100)⟩,⟨⟨(R u65 Z828 65),Z3964,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1509,(R (R Z2247 u36 36) u42 42),Z2802⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z4082,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1685 65),(R Z2433 u127 127)⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,(R u57 Z1235 57),Z1892,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,(R u57 Z2081 57),Z2732⟩,⟨⟨Z878,Z3984,Z878,Z878⟩,Z1529,(R (R Z2297 u61 61) u173 173),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3178,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,Z2473⟩,⟨⟨Z531,Z3500,Z531,Z531⟩,Z1280,(R u6 Z1925 6),Z2637⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,(R u106 Z2154 106),Z2758⟩,⟨⟨(R u84 Z929 84),Z4004,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u63 Z1553 63),Z2329,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2883 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4009,Z939,Z939⟩,Z1566,Z2339⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4128,Z1105,Z1105⟩,(R u100 Z1775 100),Z2485⟩,⟨⟨Z543,Z3522,Z543,Z543⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1944 70),Z2642⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,Z1462,(R (R u106 Z2166 106) u122 122),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z998 84),(R Z4030 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1616,(R u106 Z2368 106)⟩,⟨⟨(R u1 Z382 1),Z3307,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1155 71),Z4147,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1836 100),(R u121 Z2523 121)⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1994 71),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z795 1),Z3948,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2217,Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z4068,Z1035,Z1035⟩,(R u1 Z1649 1),(R u63 Z2401 63)⟩,⟨⟨Z433,Z3326,Z433,Z433⟩,(R u84 Z1207 84),Z1869,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3795,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1379,(R u100 Z2043 100),Z2703⟩,⟨⟨(R u65 Z837 65),Z3969,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,Z2255,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3087,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u106 (R u100 Z1721 100) 106),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z496,Z3417,Z496,Z496⟩,(R u121 Z1255 121),(R Z1904 u69 69),Z2604⟩,⟨⟨(R u7 Z688 7),Z3907,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1414,(R u121 (R u106 Z2098 106) 121),Z2742⟩,⟨⟨Z889,Z3989,Z889,Z889⟩,Z1534,Z2304,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2888,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z979 84),(R Z4016 u76 76),(R u84 Z979 84),(R u84 Z979 84)⟩,(R Z1583 u127 127),(R Z2354 u42 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3204,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,Z1307,(R u70 Z1950 70),Z2646⟩,⟨⟨Z749,Z3931,Z749,Z749⟩,Z1471,Z2170,Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1002 84),Z4053,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1623,(R u106 Z2374 106)⟩,⟨⟨(R u65 Z396 65),(R Z3311 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1172,Z4151,Z1172,Z1172⟩,(R u100 Z1840 100),(R u121 Z2531 121)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,Z1354,(R u71 Z2002 71),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u1 Z806 1),Z3953,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1493,Z2221,Z2792⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z3039 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1043,Z4072,Z1043,Z1043⟩,(R u1 Z1659 1),Z2413⟩,⟨⟨(R u106 Z457 106),Z3373,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u57 Z1223 57),Z1880,Z2573⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,Z2051,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z863,Z3973,Z863,Z863⟩,Z1519,(R u106 (R u100 Z2263 100) 106),Z2813⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3097,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u106 (R u100 Z1730 100) 106),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z519,Z3443,Z519,Z519⟩,(R u121 Z1261 121),(R u6 Z1914 6),(R Z2617 u179 179)⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R u121 Z2106 121),(R Z2750 u125 125)⟩,⟨⟨Z913,Z3997,Z913,Z913⟩,Z1540,Z2313,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2893,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z985 84),(R Z4022 u76 76),(R u84 Z985 84),(R u84 Z985 84)⟩,Z1587,Z2359⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨Z596,Z3586,Z596,Z596⟩,(R Z1319 u122 122),(R u7 Z1962 7),Z2652⟩,⟨⟨Z769,Z3935,Z769,Z769⟩,(R Z1478 u125 125),(R (R Z2193 u59 59) u171 171),Z2779⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1017,Z4057,Z1017,Z1017⟩,Z1634,(R u63 Z2385 63)⟩,⟨⟨(R u65 Z405 65),(R Z3315 u127 127),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u84 Z1190 84),Z4156,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u100 Z1848 100),Z2542⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1370,Z2019,(R u100 Z2687 100)⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2230,Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3052,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4077,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),(R Z2429 u127 127)⟩,⟨⟨Z477,Z3380,Z477,Z477⟩,(R u57 Z1231 57),Z1886,Z2583⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1401 u20 20),(R u57 Z2076 57),Z2727⟩,⟨⟨(R u84 Z873 84),(R Z3979 u76 76),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1525,Z2283,Z2818⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3102 u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4098,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2469⟩,⟨⟨(R Z525 u76 76),Z3491,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1271,(R u6 Z1921 6),Z2632⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),(R u106 Z2148 106),Z2754⟩,⟨⟨(R u84 Z925 84),Z4001,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u63 Z1547 63),(R Z2326 u125 125),(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z991 84),(R Z4026 u76 76),(R u84 Z991 84),(R u84 Z991 84)⟩,(R (R Z1612 u64 64) u160 160),Z2363⟩,⟨⟨(R u1 Z373 1),Z3303,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4142,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1830 100),(R u57 Z2506 57)⟩,⟨⟨Z607,Z3641,Z607,Z607⟩,Z1330,(R Z1979 u167 167),Z2675⟩,⟨⟨(R Z787 u76 76),Z3942,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1482,Z2202,Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2938 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z412 65),Z3320,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1198,Z4162,Z1198,Z1198⟩,Z1852,Z2557⟩,⟨⟨(R u6 Z641 6),Z3746,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1374,(R Z2037 u36 36),(R u84 Z2691 84)⟩,⟨⟨(R u65 Z830 65),Z3965,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R u106 Z2250 106),Z2803⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,Z1687,(R Z2434 u127 127)⟩,⟨⟨Z484,Z3388,Z484,Z484⟩,(R u121 Z1246 121),Z1895,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3901,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u84 Z1406 84),(R u57 Z2083 57),Z2733⟩,⟨⟨Z880,Z3985,Z880,Z880⟩,Z1530,(R (R Z2299 u61 61) u173 173),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4124,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1768 u36 36),Z2480⟩,⟨⟨Z533,Z3501,Z533,Z533⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1935 70),Z2638⟩,⟨⟨(R u71 Z727 71),Z3923,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R u106 Z2156 106),Z2759⟩,⟨⟨(R u84 Z931 84),Z4005,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1561,Z2331,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2884 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,Z4010,Z942,Z942⟩,Z1571,Z2343⟩,⟨⟨(R u71 Z313 71),Z3198,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4129,Z1110,Z1110⟩,(R u100 Z1777 100),Z2486⟩,⟨⟨(R Z551 u140 140),Z3524,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1298,(R u70 Z1946 70),Z2643⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1465,(R (R u106 Z2167 106) u122 122),Z2765⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z999 84),Z4048,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1617,Z2369⟩,⟨⟨(R u1 Z383 1),Z3308,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),Z4148,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1837 100),(R u121 Z2525 121)⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1997 71),(R u84 Z2680 84)⟩,⟨⟨(R u1 Z798 1),Z3949,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2218,Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3027 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1037,Z4069,Z1037,Z1037⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨(R Z443 u42 42),Z3327,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1213,(R Z1874 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,Z2045,Z2704⟩,⟨⟨Z840,Z3970,Z840,Z840⟩,Z1516,(R u100 Z2257 100),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3088,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1722 100),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z512,Z3424,Z512,Z512⟩,(R u121 Z1257 121),Z1905,Z2610⟩,⟨⟨(R u7 Z691 7),Z3908,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u84 Z1416 84),(R u121 (R u106 Z2100 106) 121),Z2745⟩,⟨⟨Z896,Z3990,Z896,Z896⟩,Z1535,Z2306,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2889,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z980 84),(R Z4017 u76 76),(R u84 Z980 84),(R u84 Z980 84)⟩,(R Z1584 u127 127),(R u106 Z2356 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨Z583,Z3547,Z583,Z583⟩,Z1312,(R u70 Z1951 70),Z2647⟩,⟨⟨Z751,Z3932,Z751,Z751⟩,Z1475,Z2174,Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1003 84),Z4054,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1625,Z2379⟩,⟨⟨(R u65 Z399 65),(R Z3312 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1178,Z4153,Z1178,Z1178⟩,(R u100 Z1841 100),(R u121 Z2532 121)⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,Z1360,(R u71 Z2003 71),Z2684⟩,⟨⟨(R u1 Z808 1),Z3954,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1494,Z2222,Z2793⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z3040 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1045,Z4073,Z1045,Z1045⟩,(R u65 Z1670 65),Z2415⟩,⟨⟨(R u106 Z466 106),Z3375,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u57 Z1225 57),Z1881,Z2574⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,(R u100 Z2054 100),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z866 u20 20),Z3974,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1520,(R u100 Z2266 100),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3099 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1731 100),Z2462⟩,⟨⟨(R Z521 u76 76),Z3445,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1263,(R u6 Z1915 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z709 u143 143),Z3912,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1433,(R u121 Z2107 121),(R Z2751 u125 125)⟩,⟨⟨Z916,Z3998,Z916,Z916⟩,(R u63 Z1541 63),Z2317,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2894,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z986 84),(R Z4023 u76 76),(R u84 Z986 84),(R u84 Z986 84)⟩,(R (R Z1609 u64 64) u160 160),(R u106 Z2360 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1826 100),(R u57 Z2502 57)⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,(R Z1320 u122 122),(R u7 Z1965 7),Z2658⟩,⟨⟨Z775,Z3936,Z775,Z775⟩,(R Z1479 u125 125),(R (R Z2195 u59 59) u171 171),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,Z1635,Z2386⟩,⟨⟨(R u65 Z408 65),Z3317,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1193,Z4158,Z1193,Z1193⟩,(R u100 Z1849 100),Z2545⟩,⟨⟨Z633,Z3697,Z633,Z633⟩,Z1371,Z2025,(R u84 Z2688 84)⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2233,Z2800⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3072,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1054 u69 69),Z4080,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1681 65),(R Z2431 u127 127)⟩,⟨⟨Z478,Z3382,Z478,Z478⟩,(R u57 Z1232 57),Z1889,Z2586⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,(R u57 Z2078 57),Z2729⟩,⟨⟨(R u84 Z875 84),(R Z3980 u76 76),(R u84 Z875 84),(R u84 Z875 84)⟩,Z1526,Z2285,Z2819⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3104 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1757,Z2470⟩,⟨⟨Z528,Z3495,Z528,Z528⟩,Z1274,(R u6 Z1923 6),Z2633⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1453 u61 61) u157 157),(R u106 Z2150 106),Z2755⟩,⟨⟨(R u84 Z926 84),Z4002,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u63 Z1549 63),(R Z2327 u125 125),(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2899,Z35,Z35⟩,⟨(R u84 Z992 84),(R Z4027 u76 76),(R u84 Z992 84),(R u84 Z992 84)⟩,(R (R Z1613 u64 64) u160 160),Z2365⟩,⟨⟨(R u1 Z376 1),Z3304,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z4143,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1832 100),(R u121 Z2516 121)⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,Z1334,(R u71 Z1988 71),(R u100 Z2676 100)⟩,⟨⟨(R Z790 u76 76),(R Z3943 u76 76),(R Z790 u76 76),(R Z790 u76 76)⟩,Z1484,Z2203,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1028 u5 5),Z4063,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1639,Z2395⟩,⟨⟨Z417,Z3321,Z417,Z417⟩,⟨(R u84 Z1200 84),Z4163,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1854,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3749,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u100 Z2038 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u65 Z832 65),Z3966,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,(R u106 (R u100 Z2251 100) 106),Z2804⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1693,Z2435⟩,⟨⟨Z490,Z3390,Z490,Z490⟩,(R u121 Z1249 121),(R Z1900 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3902,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,(R Z2086 u42 42),Z2736⟩,⟨⟨(R u84 Z882 84),Z3986,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1531,(R (R Z2300 u61 61) u173 173),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1769 u36 36),Z2482⟩,⟨⟨Z534,Z3505,Z534,Z534⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1938 70),Z2639⟩,⟨⟨(R u71 Z729 71),Z3924,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R u106 Z2158 106),Z2760⟩,⟨⟨(R u84 Z933 84),Z4006,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1562,Z2332,Z2878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473893 ok2473893)
