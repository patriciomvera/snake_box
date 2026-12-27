import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2457433 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11275477032) (lf 286739) (lf 286739)) (lf 4094009381) (lf 15101206733) (lf 140754468831452)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 12986944728738600452128) (lf 3277079)) (node (lf 14832345243) (lf 4094124085) (lf 15638257893) (lf 3375445)) (node (lf 125906229469349) (lf 55531042086981) (lf 69826438324271) (lf 57349))) (node (node (node (lf 188423) (lf 15436226662) (lf 188423) (lf 188423)) (lf 4228259887) (lf 189122443116568) (lf 140754602934462)) (node (node (lf 85772108734596) (lf 737364) (lf 85772108734596) (lf 85772108734596)) (lf 855785096552431766) (lf 7181492323) (lf 3424553)) (node (lf 12819112095) (lf 103916399665309) (lf 16712016041) (lf 3375461)) (node (lf 100617059377319) (lf 114362498449544) (lf 140203773485263) (lf 1089620))) (node (node (node (lf 1286289) (lf 125354526933016) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 68725987057749) (lf 3219847)) (node (node (lf 2214797333) (lf 126458870415456) (lf 2214797333) (lf 2214797333)) (lf 31339638497305) (lf 13134550210374361710628) (lf 3391797)) (node (lf 123705863954585) (lf 4228309023) (lf 129758144315562) (lf 3285391)) (node (lf 89464347826474012186542088) (lf 7315497029) (lf 1153052362329948336) (lf 17046741118))) (node (node (node (lf 1695889) (lf 138549740404776) (lf 1695889) (lf 1695889)) (lf 3691405347) (lf 69825498701855) (lf 3260685)) (node (node (lf 10404369013426501148690) (lf 139653681234026) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 833265998702641304) (lf 13208337187768711561254) (lf 3375425)) (node (lf 93469629776035) (lf 140200551833759) (lf 139104127639781) (lf 3187075)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 8389615707) (lf 15033171975)))) (node (node (node (node (lf 1335431) (lf 12215001142) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 6241820741) (lf 1153060608667254972)) (node (node (lf 3422773267) (lf 136351656640566) (lf 3422773267) (lf 3422773267)) (lf 101167217803412) (lf 141302345490641) (lf 3244315)) (node (lf 14832345237) (lf 33539064504349) (lf 16712016103) (lf 3178841)) (node (lf 1368103) (lf 1630279) (lf 16040943847) (lf 1187973))) (node (node (node (lf 1237127) (lf 16644186232) (lf 1237127) (lf 1237127)) (lf 7449468971) (lf 12765696389844770185290) (lf 141304359002337)) (node (node (lf 30238650343447) (lf 15704342612) (lf 30238650343447) (lf 30238650343447)) (lf 31339772813353) (lf 7181459491) (lf 3195179)) (node (lf 12819095703) (lf 139100905971885) (lf 61030211084387) (lf 3359079)) (node (lf 127005338427555) (lf 1663051) (lf 17248936173) (lf 15033475168))) (node (node (node (lf 1417349) (lf 138548666662936) (lf 1417349) (lf 1417349)) (lf 3288719401) (lf 68725718556749) (lf 3350935)) (node (node (lf 101715094446217) (lf 139653010145376) (lf 101715094446217) (lf 101715094446217)) (lf 8120639513) (lf 129757943210148) (lf 3359031)) (node (lf 1335331) (lf 69823216705591) (lf 59930565189709) (lf 3391859)) (node (lf 101716705222823) (lf 14832738507) (lf 1007667) (lf 11274616839))) (node (node (node (lf 1433759) (lf 12080283700) (lf 1433759) (lf 1433759)) (lf 92484965266054652776169490) (lf 15101321423) (lf 3211535)) (node (lf 2214830107) (lf 94905178124558541550665770) (lf 131407143297191) (lf 3547567)) (node (lf 29140078370853) (lf 1144019321196232862) (lf 15906676941) (lf 3416479)) (node (lf 129205167055019) (lf 16040730831) (lf 8523833403) (lf 15436144742)))) (node (node (node (node (lf 172037) (lf 1187924) (lf 172037) (lf 172037)) (lf 11879686309) (lf 1826967) (lf 1720444884831944766)) (node (node (lf 46732801122323) (lf 12482986042) (lf 46732801122323) (lf 46732801122323)) (lf 30239992635415) (lf 1013431976714698912) (lf 3211553)) (node (lf 2214846487) (lf 4094074925) (lf 15638257833) (lf 3391835)) (node (lf 56628540153895) (lf 1695943) (lf 17114718439) (lf 11275378728))) (node (node (node (lf 11342651529) (lf 17046839422) (lf 11342651529) (lf 11342651529)) (lf 11879702699) (lf 53332555817045) (lf 17249050873)) (node (node (lf 10671562903) (lf 15033172058) (lf 10671562903) (lf 10671562903)) (lf 3825655833) (lf 59930162520101) (lf 3178801)) (node (lf 1318945) (lf 1135011022429913244) (lf 59930565173291) (lf 3539303)) (node (lf 8486285992611741450374) (lf 58829979607107) (lf 17248936113) (lf 15436128358))) (node (node (node (lf 918828892453732484) (lf 102265856147496) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702697) (lf 139103322218653) (lf 3547567)) (node (node (lf 828750302635278472) (lf 138553766936676) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297269) (lf 1892455) (lf 3522871)) (node (lf 2886000675) (lf 69823216672799) (lf 68726792429645) (lf 3252619)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 206716307046456) (lf 12214255623))) (node (node (node (lf 139273) (lf 126455917625396) (lf 139273) (lf 139273)) (lf 33538661834773) (lf 140202833862815) (lf 3326223)) (node (lf 2214830101) (lf 103916399583387) (lf 127558852591782) (lf 3227973)) (node (lf 88253503491431971867082756) (lf 1441185969377509408) (lf 139104127590605) (lf 3539325)) (node (lf 1417261) (lf 14966972615) (lf 2072701) (lf 16644104312)))) (node (node (node (node (lf 1220741) (lf 15033573472) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 8120967253) (lf 141304358887615)) (node (node (lf 46732801187861) (lf 128655343566906) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835849238) (lf 6913040483) (lf 3227941)) (node (lf 6375596059) (lf 8389107741) (lf 16712016101) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 14027382981) (lf 17114718383) (lf 12214902838))) (node (node (node (lf 630801) (lf 102264782405656) (lf 630801) (lf 630801)) (lf 11745452199) (lf 51133398294557) (lf 1157564759124410592)) (node (node (lf 1253401) (lf 16643981402) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 57731139018789) (lf 3309873)) (node (lf 6509830173) (lf 4228341815) (lf 109412288176132714901618730) (lf 3457387)) (node (lf 26940786663461) (lf 15705145547) (lf 15906513073) (lf 16644087928))) (node (node (node (lf 385055) (lf 125355600674856) (lf 385055) (lf 385055)) (lf 3959857203) (lf 53332690034767) (lf 3227913)) (node (node (lf 50031738740763) (lf 138553901154406) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 61029808365607) (lf 3506491)) (node (lf 6644129827) (lf 140200551866551) (lf 15906726117) (lf 3449251)) (node (lf 58827831877675) (lf 5302214727) (lf 16712007864) (lf 688135))) (node (node (node (lf 1187977) (lf 139650057355316) (lf 1187977) (lf 1187977)) (lf 11363446580124630417428) (lf 1843297) (lf 3195157)) (node (lf 85837127663781805736280084) (lf 855787295844155546) (lf 66527500755045) (lf 3342663)) (node (lf 125905692565667) (lf 6644392003) (lf 69826438324327) (lf 3441023)) (node (lf 7315234859) (lf 1712209) (lf 14020088513050138345532) (lf 17046757502))))) (node (node (node (node (node (lf 548899) (lf 12080021521) (lf 548899) (lf 548899)) (lf 7315234853) (lf 1712333) (lf 140754468831420)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 123710025212113) (lf 3424537)) (node (lf 10805813397) (lf 4094124061) (lf 136904835916005) (lf 3391829)) (node (lf 125906229502117) (lf 11953940561512599404548) (lf 69826438291535) (lf 1089543))) (node (node (node (lf 319495) (lf 15704342545) (lf 319495) (lf 319495)) (lf 7449485359) (lf 189124053827608) (lf 1153061708313116862)) (node (node (lf 98966516703364) (lf 15033172052) (lf 98966516703364) (lf 98966516703364)) (lf 104465886920854) (lf 6913024067) (lf 3457321)) (node (lf 10671579287) (lf 139100906021045) (lf 1908905) (lf 3391845)) (node (lf 127005338443943) (lf 127556637982856) (lf 140203773452495) (lf 737285))) (node (node (node (lf 1417361) (lf 126454038577176) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 53332555767837) (lf 3227907)) (node (node (lf 3825410069) (lf 128657893703776) (lf 3825410069) (lf 3825410069)) (lf 66524279119913) (lf 13134568224772871192612) (lf 3424565)) (node (lf 123705863938201) (lf 8523341879) (lf 130857655943338) (lf 3309935)) (node (lf 89464347826477860678582280) (lf 7315628109) (lf 1153052362061512880) (lf 1187975))) (node (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 3691405331) (lf 69825364451407) (lf 3293453)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424628740264) (lf 13208364209916567142438) (lf 3408193)) (node (lf 1351717) (lf 860289795624386718) (lf 139104127639757) (lf 3219847)) (node (lf 129205167038635) (lf 7449862223) (lf 8389615675) (lf 15033491552)))) (node (node (node (node (lf 10872733828) (lf 12482723857) (lf 10872733828) (lf 10872733828)) (lf 11611234469) (lf 6241820693) (lf 2089087)) (node (node (lf 10109040946669330530323) (lf 138550679928886) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103366241058964) (lf 123710025113761) (lf 3277083)) (node (lf 14832607389) (lf 68723570860085) (lf 1908967) (lf 3227993)) (node (lf 30239321546787) (lf 56630151012419) (lf 17114718443) (lf 10200743941))) (node (node (node (lf 1368199) (lf 16912449553) (lf 1368199) (lf 1368199)) (lf 4228243495) (lf 12765696389844770185242) (lf 17249067257)) (node (node (lf 10256524826167014998022) (lf 16643981396) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339772813337) (lf 1876069) (lf 3260715)) (node (lf 14966579351) (lf 139100905971869) (lf 61030211084363) (lf 3408231)) (node (lf 127005875298467) (lf 58829979623499) (lf 16040960209) (lf 15301640197))) (node (node (node (lf 1417373) (lf 139648178307096) (lf 1417373) (lf 1417373)) (lf 3288703017) (lf 68725718556701) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 126459138850916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 127558718357668) (lf 3408183)) (node (lf 2617548835) (lf 69823216705583) (lf 59930565189677) (lf 3424627)) (node (lf 128105521160359) (lf 15906480331) (lf 811059) (lf 11275395112))) (node (node (node (lf 1695903) (lf 12080332852) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 17114603743) (lf 3244303)) (node (lf 1946378261) (lf 94905178124558541550665754) (lf 130857454854342) (lf 3424579)) (node (lf 55528357437477) (lf 1144019320927797406) (lf 15906676909) (lf 3441021)) (node (lf 129205167022243) (lf 13893198023) (lf 8255266907) (lf 15704342535)))) (node (node (node (node (lf 303109) (lf 737297) (lf 303109) (lf 303109)) (lf 12685025453) (lf 1630359) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 123157785346106) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947558) (lf 1153045214564941984) (lf 3277089)) (node (lf 4228128799) (lf 4094074909) (lf 16712016101) (lf 3440987)) (node (lf 56628540137507) (lf 15503843527) (lf 16040911055) (lf 12080021509))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 68725987057755) (lf 141304224751841)) (node (node (lf 12282175639) (lf 15301640282) (lf 12282175639) (lf 12282175639)) (lf 8120639543) (lf 55531981545509) (lf 3211569)) (node (lf 2214846489) (lf 1135011022429847708) (lf 61030076801067) (lf 3359083)) (node (lf 8486322024707362447494) (lf 12175256455500821782594) (lf 17248919785) (lf 15704342533))) (node (node (node (lf 253969) (lf 11274977320) (lf 253969) (lf 253969)) (lf 11879686313) (lf 123160135041180) (lf 3383707)) (node (node (lf 828750302635262088) (lf 139653278580836) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107875993) (lf 61029942616163) (lf 3359035)) (node (lf 3422871587) (lf 96114251522628260181950494) (lf 68726792429613) (lf 3375481)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 17181909224) (lf 12214919222))) (node (node (node (lf 270353) (lf 128654940913716) (lf 270353) (lf 270353)) (lf 29140480991253) (lf 17114587343) (lf 3490067)) (node (lf 4093911069) (lf 855787295844155546) (lf 1071984270166769830) (lf 3342661)) (node (lf 88255274378863047984037892) (lf 1441184869865881632) (lf 139104127590573) (lf 3359103)) (node (lf 3288703019) (lf 16040714439) (lf 1711436586065690716) (lf 16912449543)))) (node (node (node (node (lf 1351813) (lf 15301640209) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 6510256153) (lf 141304358756543)) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465954168998) (lf 7181475939) (lf 3162407)) (node (lf 6375596055) (lf 68723570810925) (lf 136904835899561) (lf 3342687)) (node (lf 96218610196643) (lf 13356277897) (lf 140203773485287) (lf 12482723845))) (node (node (node (lf 368669) (lf 10201235480) (lf 368669) (lf 368669)) (lf 12819226795) (lf 68725718605901) (lf 3162371)) (node (node (lf 18143619768341) (lf 16912449626) (lf 18143619768341) (lf 18143619768341)) (lf 3825639465) (lf 59930162274341) (lf 3227955)) (node (lf 6509830169) (lf 4228341791) (lf 131407546245323) (lf 3178861)) (node (lf 57727649128485) (lf 5167996997) (lf 1153052362330144976) (lf 16912449541))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 69825498701915) (lf 3178765)) (node (node (lf 50031738707987) (lf 139653412798566) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 61029808136231) (lf 3522875)) (node (lf 11208532131) (lf 140200551866543) (lf 16980484331) (lf 3473785)) (node (lf 58827831894059) (lf 6375989323) (lf 140754200363192) (lf 1106004))) (node (node (node (lf 1319057) (lf 102266795671606) (lf 1319057) (lf 1319057)) (lf 11363464594523139899412) (lf 6510338141) (lf 3227925)) (node (lf 10805813403) (lf 103366643761306) (lf 57731273498665) (lf 3162443)) (node (lf 125906229436579) (lf 11880144576919061954627) (lf 61030076833871) (lf 3473791)) (node (lf 3288703013) (lf 1513254010252525584) (lf 1711436585126035516) (lf 10200743953))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080783412) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 15101206733) (lf 140754468700348)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 103366442524836) (lf 141302345490653) (lf 3162395)) (node (lf 14832378013) (lf 8389107771) (lf 15638257893) (lf 3424597)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 69826438291503) (lf 1106053))) (node (node (node (lf 581639) (lf 15704662122) (lf 581639) (lf 581639)) (lf 3154468903) (lf 52233044189259) (lf 140203706269886)) (node (node (lf 1237015) (lf 15301640276) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 6913024035) (lf 3522857)) (node (lf 12819095707) (lf 139100906021037) (lf 16712016041) (lf 3424613)) (node (lf 127005875314855) (lf 127557309087880) (lf 140203773452463) (lf 1089626))) (node (node (node (lf 1679505) (lf 128653061865496) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 68725987057741) (lf 3260675)) (node (node (lf 84626873552489231146975240) (lf 136354475212896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3825541145) (lf 13134568226422339960868) (lf 3506485)) (node (lf 725166411895472272) (lf 8523341871) (lf 1941613) (lf 3482023)) (node (lf 89464347826477860678565896) (lf 14027432139) (lf 1153051262549885104) (lf 10200743943))) (node (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 69825364451359) (lf 3326221)) (node (node (lf 10604478619) (lf 139654620758136) (lf 10604478619) (lf 10604478619)) (lf 1116994424494424216) (lf 13208364209366475784230) (lf 3440961)) (node (lf 29139809902627) (lf 1144019321196298414) (lf 139104127639725) (lf 3375485)) (node (lf 102816082649251) (lf 14027448523) (lf 8523833451) (lf 15301640199)))) (node (node (node (node (lf 1089541) (lf 12483436602) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 5704818709) (lf 1720444884832075870)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 141302345490593) (lf 3391773)) (node (lf 1302559) (lf 68723570860077) (lf 15638257833) (lf 3277145)) (node (lf 56627600613411) (lf 1468216364241534982) (lf 16040943823) (lf 10201636888))) (node (node (node (lf 1630343) (lf 16912621692) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 12765696388745191309338) (lf 141304358969569)) (node (node (lf 10256632915856673923078) (lf 16912449620) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 66524279136309) (lf 59930430972003) (lf 3309867)) (node (lf 14966841503) (lf 851282596235411612) (lf 61030211084331) (lf 3424615)) (node (lf 127005875364007) (lf 58829174300739) (lf 17248936169) (lf 15301910628))) (node (node (node (lf 1679517) (lf 98967321215016) (lf 1679517) (lf 1679517)) (lf 11215841098488869093392) (lf 105180088500219139439820828) (lf 3482023)) (node (node (lf 720660063086346376) (lf 128658162139236) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107974313) (lf 129757741613220) (lf 3424567)) (node (lf 2885984291) (lf 69823216705567) (lf 68726792478797) (lf 3506547)) (node (lf 97318121808009) (lf 14027432133) (lf 203417839222834) (lf 12080021511))) (node (node (node (lf 1695919) (lf 123157382692916) (lf 1695919) (lf 1695919)) (lf 31339638579221) (lf 15101321375) (lf 3260687)) (node (lf 4093878299) (lf 94905178115550791936065562) (lf 130857454854310) (lf 3490115)) (node (lf 55528894308389) (lf 1441185969646010416) (lf 16980484301) (lf 3473789)) (node (lf 837765199746654370) (lf 14966972619) (lf 8255266875) (lf 15704580202)))) (node (node (node (node (lf 565253) (lf 1187930) (lf 565253) (lf 565253)) (lf 15906250925) (lf 14966907031) (lf 14093884496544365527102)) (node (node (lf 46731190542357) (lf 125356808634426) (lf 46731190542357) (lf 46731190542357)) (lf 11437260579666835947542) (lf 1153045214564843680) (lf 3178789)) (node (lf 6375612447) (lf 8389107765) (lf 1908965) (lf 3490139)) (node (lf 56628540203047) (lf 1892551) (lf 16040911023) (lf 12080685108))) (node (node (node (lf 237585) (lf 98966247473176) (lf 237585) (lf 237585)) (lf 12819243183) (lf 51133398294605) (lf 17249050849)) (node (node (lf 12282224791) (lf 15435874394) (lf 12282224791) (lf 12282224791)) (lf 31339772715033) (lf 59930430971973) (lf 3244337)) (node (lf 6509830175) (lf 1135011022027194524) (lf 109412288176133265261609034) (lf 3391851)) (node (lf 8486322024707295297670) (lf 12175328513094859710530) (lf 17248919761) (lf 15704563818))) (node (node (node (lf 385041) (lf 11275026472) (lf 385041) (lf 385041)) (lf 797232803100295312) (lf 138553297830044) (lf 3178761)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 57731273482279) (lf 3391803)) (node (lf 6644097059) (lf 105015911309487) (lf 13429720636300764741676) (lf 3408249)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 140754200363192) (lf 12482723847))) (node (node (node (lf 401425) (lf 136351522422836) (lf 401425) (lf 401425)) (lf 11363464596172608782372) (lf 17114587295) (lf 3522835)) (node (lf 6241394717) (lf 104466222637226) (lf 130857387475110) (lf 3211591)) (node (lf 99517145063587) (lf 5033730115) (lf 9298226494919463764140) (lf 3383707)) (node (lf 3020251173) (lf 16040845519) (lf 1711436586065690684) (lf 16912539772)))) (node (node (node (node (lf 1613957) (lf 15302008932) (lf 1613957) (lf 1613957)) (lf 3288719403) (lf 8120868889) (lf 140754603065566)) (node (node (lf 83418980732527781374738436) (lf 138550948364346) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465954168982) (lf 6778806339) (lf 3227943)) (node (lf 6375858207) (lf 68723570810909) (lf 15638241449) (lf 3490145)) (node (lf 100616656707747) (lf 14027382921) (lf 131407411994831) (lf 12483338298))) (node (node (node (lf 630813) (lf 10201284632) (lf 630813) (lf 630813)) (lf 16040452267) (lf 68725718605853) (lf 3187075)) (node (node (lf 1677910037) (lf 17046683738) (lf 1677910037) (lf 1677910037)) (lf 3825639449) (lf 13134568226422340206660) (lf 3277107)) (node (lf 87046200935750735069642768) (lf 8523341883) (lf 130857723322570) (lf 3309933)) (node (lf 89462576903014139050622984) (lf 7315497035) (lf 1153052362330144944) (lf 16912523388))) (node (node (node (lf 1302673) (lf 128654135607336) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 53332690034719) (lf 3195149)) (node (node (lf 10404224882845128286226) (lf 136355146301546) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 13208364209916567371846) (lf 3309887)) (node (lf 11476967587) (lf 140200551866527) (lf 15906726093) (lf 3506553)) (node (lf 58827831861283) (lf 7449731147) (lf 8523849851) (lf 737287))) (node (node (node (lf 1450129) (lf 12214501430) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 6510338081) (lf 3211543)) (node (lf 10537361557) (lf 104466155389082) (lf 66527500754985) (lf 3195211)) (node (lf 99517413531813) (lf 1613893) (lf 61030076833839) (lf 3506559)) (node (lf 4094042157) (lf 1712335) (lf 141304224522429) (lf 10201735192))))) (node (node (node (node (node (lf 1335429) (lf 12214255633) (lf 1335429) (lf 1335429)) (lf 90673421238059478307651620) (lf 1843409) (lf 139104060407996)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 123710025212065) (lf 3195163)) (node (lf 12684861589) (lf 33539064504365) (lf 128108608659625) (lf 3490133)) (node (lf 8412490009117514285188) (lf 125358017388676) (lf 13503516619794991923246) (lf 1089553))) (node (node (node (lf 1122439) (lf 16643981329) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 52233044189211) (lf 17249067261)) (node (node (lf 30238247673875) (lf 15435874388) (lf 30238247673875) (lf 30238247673875)) (lf 3825655861) (lf 7181459523) (lf 3162411)) (node (lf 14966579355) (lf 139100906021021) (lf 1925227) (lf 3539301)) (node (lf 100617059360931) (lf 127557309071496) (lf 9372022478413690945710) (lf 15033171973))) (node (node (node (lf 1286277) (lf 136349643374616) (lf 1286277) (lf 1286277)) (lf 26941189365801) (lf 68725987057693) (lf 3326211)) (node (node (lf 101715631349911) (lf 138553498501216) (lf 101715631349911) (lf 101715631349911)) (lf 8120639529) (lf 129757943210180) (lf 3522869)) (node (lf 1008894837821505680) (lf 8523341855) (lf 68726792478821) (lf 3359091)) (node (lf 97318121824421) (lf 13758980293) (lf 1007715) (lf 10201653272))) (node (node (node (lf 1695879) (lf 102266661453876) (lf 1695879) (lf 1695879)) (lf 3959840787) (lf 12913153249393756454942) (lf 3162383)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 131407277777063) (lf 3522881)) (node (lf 55528894275619) (lf 1144019321196298398) (lf 16980484325) (lf 3391869)) (node (lf 129204361715875) (lf 14966989007) (lf 8523833435) (lf 15435874311)))) (node (node (node (node (lf 73733) (lf 688145) (lf 73733) (lf 73733)) (lf 15906218155) (lf 1531274456545656852) (lf 1720444884832075838)) (node (node (lf 46730922074131) (lf 12482936890) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680295) (lf 1153045214564942032) (lf 3522845)) (node (lf 2214846491) (lf 68723570860061) (lf 16712016103) (lf 3359067)) (node (lf 56628003282983) (lf 1468229558850871302) (lf 16040943791) (lf 11274616837))) (node (node (node (lf 9739988966106397196292) (lf 17046683665) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 1810525) (lf 17249067233)) (node (node (lf 100615985504407) (lf 17046683732) (lf 100615985504407) (lf 100615985504407)) (lf 3825655849) (lf 57731139264549) (lf 3522861)) (node (lf 8191210140627843104918) (lf 1135011022429913260) (lf 59930565173323) (lf 3457383)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 16040927441) (lf 15435874309))) (node (node (node (lf 1679533) (lf 100066832859176) (lf 1679533) (lf 1679533)) (lf 11879702701) (lf 139103322218701) (lf 3514795)) (node (node (lf 828746454143238280) (lf 136354743648356) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107974297) (lf 1062977070777794724) (lf 3473719)) (node (lf 6644080675) (lf 69823216672815) (lf 68726792478765) (lf 3539315)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 2039929) (lf 12080701492))) (node (node (node (lf 927837191354318982) (lf 125356405981236) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538661834789) (lf 140202833862863) (lf 3293455)) (node (lf 6241361947) (lf 94905178124557991190806554) (lf 1071984270166769830) (lf 3178821)) (node (lf 55528894341157) (lf 1441185969646010400) (lf 16980484269) (lf 3506557)) (node (lf 1053937981860438178) (lf 16040714443) (lf 8255135803) (lf 16643981319)))) (node (node (node (node (lf 1122437) (lf 15033171985) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 14899789974) (lf 141304358887647)) (node (node (lf 46732801155093) (lf 126456320278586) (lf 46732801155093) (lf 46732801155093)) (lf 11437233557518980268054) (lf 1153045214430625952) (lf 3195173)) (node (lf 2080595991) (lf 8389107757) (lf 15638241449) (lf 3277149)) (node (lf 88858040197222780681601030) (lf 15503843527) (lf 17114718415) (lf 12214255621))) (node (node (node (lf 368657) (lf 100065759117336) (lf 368657) (lf 368657)) (lf 16040468655) (lf 68725718605909) (lf 17249018081)) (node (node (lf 819742003801809030) (lf 15704342618) (lf 819742003801809030) (lf 819742003801809030)) (lf 66524279136297) (lf 59930430971941) (lf 3260721)) (node (lf 2214830105) (lf 1564735) (lf 109412288176133265261609002) (lf 3441003)) (node (lf 1384489) (lf 13826097355) (lf 17248919729) (lf 16643981317))) (node (node (node (lf 647185) (lf 123156577386536) (lf 647185) (lf 647185)) (lf 3691421747) (lf 1826911) (lf 3211529)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 61029942616103) (lf 3440955)) (node (lf 3422904355) (lf 105015911309471) (lf 13429788191944845393964) (lf 3424633)) (node (lf 1400875) (lf 1695823) (lf 17181909176) (lf 12483354682))) (node (node (node (lf 663569) (lf 138550545711156) (lf 663569) (lf 663569)) (lf 11363464596172608782356) (lf 1144037465621381278) (lf 3178773)) (node (lf 6241361941) (lf 104466222637210) (lf 1908841) (lf 3227975)) (node (lf 125905424130211) (lf 5033746499) (lf 1957999) (lf 3408255)) (node (lf 4094009387) (lf 8781650092566125297862) (lf 1711436586065559612) (lf 17046683655)))) (node (node (node (node (lf 73735) (lf 15435874321) (lf 73735) (lf 73735)) (lf 3288719399) (lf 8120967193) (lf 140754603065534)) (node (node (lf 99516339658901) (lf 139650460008506) (lf 99516339658901) (lf 99516339658901)) (lf 101167352037526) (lf 6778806307) (lf 3408169)) (node (lf 10805829783) (lf 103916399665325) (lf 2040041) (lf 3514795)) (node (lf 127004935774371) (lf 127557309087940) (lf 131407411994799) (lf 688133))) (node (node (node (lf 9887797121271134814212) (lf 123155503644696) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 53332555767885) (lf 3195139)) (node (node (lf 2214797335) (lf 125359358771296) (lf 2214797335) (lf 2214797335)) (lf 8120639541) (lf 13134568226422340206628) (lf 3375413)) (node (lf 123705863954589) (lf 4228309039) (lf 130857723322538) (lf 3342701)) (node (lf 89464347826477860678582308) (lf 6241755205) (lf 1071986469257216176) (lf 17046683653))) (node (node (node (lf 1433745) (lf 136350717116456) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 69825498701903) (lf 3244301)) (node (node (lf 10404368998033204142098) (lf 138554169589866) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 13208364209916567371814) (lf 3350935)) (node (lf 11476983971) (lf 140200551833775) (lf 15906726061) (lf 3539321)) (node (lf 10994520702001000833058) (lf 6375989319) (lf 8389615723) (lf 1106010))) (node (node (node (lf 1712273) (lf 12214550582) (lf 1712273) (lf 1712273)) (lf 103916265447589) (lf 6510321697) (lf 3227927)) (node (lf 12684861595) (lf 1548349) (lf 66527500738601) (lf 3211601)) (node (lf 125905692598437) (lf 55531042021443) (lf 69826438324303) (lf 3539327)) (node (lf 7315267629) (lf 15101206735) (lf 139104127525053) (lf 11274616849))))))
set_option maxRecDepth 524288 in
private def p2457433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9442cc85c29503096412b887a94ff126424d88d494fb26740e046678ec2199a53dc25904e929e62ef85470be529de2ee85f294eb01fc03d849494e7162427547058eb21c12392c7590e4929c620d87fc8d071d643414a6f868629b612b89f5054e299a535c5130bb129a625085791445299e3b586cd05291b4637486d094cb17943074a638b92183a022c74700fe01ec020804508a6294422a4a618c4e297e2c8861c94bb25843064a5b94a6184252cc07f00fa15dc2bc85c10ab6209252bca190c19295627c8671104125ce4b985d094670cdc19e8a3294a725842e84a518c6a1252527c56700fe01f431885130b89293640082d91009292e19e860e8cd719ac02d4a498a02131a523c5671219291650f82948e3b1c7c38e47338e6614da521c545099129062f1830b0bed25fe2f1897e947f14842e949fd893227f251ec5f702da1dc43638274947727142fb4a398be628de4e2860c946b01ec03c80b305ae0342516c25704e9286e03d8079054a0acc1648a1b1011284e0b689388e8f0114020874708d6114a3a3ca1310221d1c516881894670bdc4064a31883220a2517c07f00fa18c428485c2945b10644148a2b8c62262a514c07f00f2289e1ca850f0749289604b82789447064426f4747890a1d1c4c5882894430a4c50fc7790d9b1d643664a198ef21dce3ac872c8e8f20c450c87731009194e2e687470ca61afc3908279081a13023b9c8150bce20442428a1308ae10bc03f807d057e287c329870f0ee610ac306861101aa15dc19b833d101a0bdc2ff85c094332054408842f1062179c50c88090566115c50f86530ee6270250fca170ea61c0403f807b00f2174427b83a5074e10541be80cd143b02342074a1980f601e450c841d14371ff405980d094330b3c50bc41d0ff92856020878901660282509c04500821152508c5670991283e16d85d4923f247c25f4a0d835613d2505c1ab09e11b9e1b786518ca21b9a504c57909b9281e12f829491e323c43924a0585a20a12501c57909bd28062bb84de93ff177c2a385f493fb064427049fb86860a6231fc7630c7d2416482805a93f3095c14a43b38a7214dc1de83b2939f17942bc89ce93ef0c041b7465b857e096418082748c7b196c01f463b8c7a18ea4fac3150bed1d0e04b82768b0f016c2c3866f0e321d0a4f9c1d903ba10ac21480d701b60ec41d589028df71d8437d4331878e0e1a197c33100960cba4f8c4990936235c2c488dc93df06a427849d7872e275a4f6c3d500a211442ba49eb87a20e1a4f4c5f913cf1d944f2c6530e8e17324f1c39309d5278628584ec8d4706240e0464d8d4619343ad85d08acb04141ea856493bf101c24749dd8bce27024edc19b03a127660ce829e93af164c27549d583560a7a4e9c7b30a8e1eaa4e8c21700a1273e1a1860e939b062427649cb85ba175a4e4c2dd0ba9271e2f989c592be1d924e1c51f0bb127061a186109227244c30649598f5e25643d549bf830226f628b84c89377060428b89b98ab21322338c3950749192602d86490ce126de18582ea936b160c30649b385a217624d8c3230c0d26be2b480508d4b194435246a18eb21a824d6c2d5135714842ec49a9934617da4d3c5b5099d256600a801312b126962b68564934723c436149a1893213824cfc1a509d92676391869e933711cc4ccc5a30c39265e1ca84ea932b08fc037491392261dca4c9c2d10bad264637186c18ed21b024c7c5210ba91c8e3b48722931b26242e8498b8a3e174a3abc57909c91b2636487750dc1192e32587568d0b1d8434249898eae1d6437249878c220f8c30746878ec61a1a4c2c32305ed260e23789229303144c2e9497f860a17da4bec64d0d4525ee2e686bf0eea1d1a4bcc57300a125de2c8861e92eb17dc4b9c7550ecf1da43b3497192be1afa4b7c5090ba525b6290896292d7116c3084969880e12524abc9570d45259e2bb84ec8e0f0c0417446c78ca21b1a327c64f0e0d2596383871f0d891c0e3b4870292c70b6c2ec49618ea6257e3ba877292bb1ca43a9495b886617da4acc4990981255e3a2875a8d3b1d4434e495585d21b4e32986d292a709644a8c013002209e24a7c5610c052536236849492970e5427846f78ea21bda4a4c4a10b99251e2b38608923b2474360494585a20a7a4a1c6370ba525061ca850f09e124fe34586ab8e821aaa49ec259061609d2394c7750e5124ee1e880509273126425f4929879224a205dc2570ee61de4329864b0d7e1b84366827706de02ec14a4937843a077a49ac4cb09920f4c2b58050925f0fcc497493383d6150a498c5890a851cce3b287750e6524be121806e925b18ac30e492b893614e2494c3cb0c01249e3138620924b15bc30149238c4e24862cb861c923f1c8c48ec7690ea9246e41f809710d91cbe3a2872e9233064c0ca88f591ea001248bc35d08ea189248ac1910525244e3298700920300140b7890092231784458490f8a7e150c10c83cb00a1243631386029217162c29f49098c4e1802483c5e7116124163348641807e190432e463b8c760012481c005120300fc31d87610cb523fe14988fd8ea623ee3ba86c88acb15bc02845638aca158c02848f98692183a47bc3150be923d602d863f0ec619a2479c66900b523c6325876a91df0b4c06848ed833e13c2475c2c7109d23a615982bf10c9) (q (ReplayFast.packedGroup 6 0x1dd64b8877f0ca21de436686c304b20cf418082bb15ae0db453d81b90526174c2eb85130ee92cb64298b2d0832217a596c85510a610c422d87c90f1e096419e83010c221de43bb877f0d9a19d435e86d50ca20bac174842915ae036c06c815906f220cc31f867d0bae02ac15282d7052a213a592c2c309fe2c92595c1b915d92ca640f87e712091d863a9895f0fe91d663ac876110960b5c4464b278a12236a592c5d10eaa1b043b14b2396361322590c4a70db52c7e12c8748963b063c0c688f49637058c32d4a5d94ba174258cc5670b752c5e059829c962b0c1c587c16904e924a62b0853d0c02180c4948b0e96271b5c38989f305d12c462b086010c06131c1e88b0f8216114a586c6510efd2c2e28984c896130d2414a4b07894215e436d8b058eee1832581c50109d52c061a6834b12092bfe4b788c095fb036c48145d58a12175240ac55b0c011bce40a80090dd9001601780050de52bee12c86da95f317a42f788bc95ef19fc3354af58fbe2bce36d877692e30cf43b189710c212bc616382bf10991d8e180876295df17a42f3889095db097c1494aeb918a10cc45c4ae986720c141b64aa383d62a8a15cc2b9109e0b2c41b42b985720adc4194ae7910e151c4414ae5824e0392571c8c9086622f2570c8d309fe218a56fc23d0482058256ec1a909e92b6e0f58acb0a7d2a6e565853c9517142c2754a138bc6177c44c4a03827612024fec5e10bbe22da3fcc4a114051f8e3f187f5867a18423f8c8e10a8e234a3f6ca7f0a8e12f23f4c30513fd1f8e4e0887a8fbf0d2430847db912e221412f834905d11f5e469886311b627f444647d38036006414447cf8bc6177444f47cb8f96213c15888328f970b1415788368f8f22fc20f88408f8722fc21988b28f7b17842f188908f4b1bb4219874a8f2300b401584f48ea305743a8478582da24f23bac88305ae21023b4c50f0bb11d8e12c82bb02da09d23b0c339055e0db23acc13b058a0dca3a8c20b030905ae0b5893880171e84005474f8f321d3a3a6c7bd0e991d2e3d4874a8e831ee43a0471f8f821c7a38cc7b50e311c563ca87148e231e34388470f8f621c3a385c7910e151bf63ce86fc8ddb1e94376406f8f1201ba36fc7890dbd009e00b80268067005c019400f80e2007c007406f8f0a01ba004c00900dd002e3ed800a8e9f1f4c005474d8fea002a3a5c7e300151d063f8800a8e3f1fe400547198fda002a38ac7cf00151c463e3800a8e1f1fa4005470b8f96002a37ec7d700151bb63ef800a8dbf1f0c005406580ca002a031c063001500b6016800a805700ac0054027804e002a033c067001500a6014800a807f1b7c01f40058dbe001202dc71900b519863a086608c8f1d0432346458e82191235bc7410d6d19be3a8866e8c871d4432146eb8ea21c2a34cc7510d3119fe3a8867e8cf71d4433d46598ea21962374c7630df91aa63b186a88d2f1d8c34b46798ec619e2353c7610d4d1a6e3b0869a8ceb1d6433a437b8eb20dea36dc769151503e63b480f88dab1da438846bd8ed21b5235dc7750e1d081e37482068cdb1ba4336408b8dd2022a357c6e90db519ce38f86728ccb1c7c332468f8e3e1c522e6c74f0b991a363a685cc8ceb1d2c2e6437b8dd60dea339c6ed06f509a635e82688cdf1aec13442078d5e081a07cc68d01f119b634780f8811719d404546658ce6022a02dc66f00b51986336805a807f199401f465f8cbe00fa323c661007d001632380048c8b191400246438c8600124f4c5df13d127ce2f689f281770aac05d4919804624622b2c07b0ac923e624c8a9a8eaf12843ab43fb89f6284a055c0210155093603a824c827b01cc09e409d802202721c7c5e911f105c6009817082e7004c0b940ad804202b20ccc0230331065e0118196871b00941c64383804a0e3a017c0150705003e007802e80ef01dc1fd409b8022026a56cc5dd11ed27ae2ee860e926f00744f540a180320282051c0190145095603e8254828b01ec0a24033804e00ca0f9c1f3126d24be016892e816f00a405b41b3805606ca0d7c02b035d051e03d8146836b00ac0da41b1805606c21c3c01d070d061e00d8186830b006c0c24aaf80322aba198c01d0661146e28d85d895af04ec15e836e95ab013c19a4949872e13d23a4c7690e922522569c5230b891d1601883a48e731d1439c4ad18062034a560c2750d871d6436147358ed21cd2334c395073d19762ee8ac50afe016c33487630cba2b042a7854d007d2b3e1c284ce959b049c17b45658c0615943024acb8aba157c02846678cce016a564c46b0c412b1e26d8292958b111c561c31d0bed2b062fa85f3063a0c6c222803e957f08bc1168292957b0d4455dc4610c212ae607b82768cc700fc38c8662956f10cc4504ab58bba17d2559c499114918fe31f80048de31d443784ab183d20bd2557c0fd01452ab60af82f49557178421985f2955315e43064aa788ae1832552c385098d2a8e17e82f501fe243a4d7c56b135d1cb63ac872d09bd2a8612f834905d50d9e0d582a286cb0d9c0348364953f113c2288050953b0134027832c953713e42e8895d09c12a661448285020e028254bc30511312a56315898a95270abc548c25f06720a4a547c62b0ba52a362908a0e95171d242e64a8982ee1322543c62b12dd26560158994950b16641ad861e9507) (ReplayFast.packedGroup 6 0x1ab4345815896d7268c5204b6985821d0a5b1c9a304ed2c8e16b89c2828f033c0688103028d25c64b88247011618c443049718116091c31888ad12e2264622d88ba92e30aec19e899110920c042f489710c2223443bc877f0a261b0c366865114f60db40dc8aed084f222c183c2d70bb1022e123808b0be218e2103c559098d022e04587790d86192c10388c710ae231416185d109ee13fc45f85671645081e045830710be0aec123808b060e22ac41387ef0f6e238c42f87770daa1de436185e904b2251c5b188b908621b6c214842b0752036c06c820712e2237446785610a8214f43a885ad09910c1e183841911590c1e3bc864b084e0b0c20c8306942314045084b6591ba126c4674b398cc21a4a59ac3a90a791fd60d3829a861313f40c885d111fa2bb2056c2590611022e2f48b65118e23143fa88a3083a115c45188b108c611942f48857166a22fc41f82c3102e1e9c3f08259167217443aa87530ebe1b6c47d833d0c1e15dc5b388c10b0a129426c84a311e619ac149863f0cfe036c04880ad01152d9e282899696cb2ae45b1c45b16c3228420c88b88c0f15843034ab98bd21fd2184c30915712d7e1e1864096b7106443e499184b22642213c41910a5091e17382470f9e109c43c886d10d610cc5ad41f9861a17d40fc82e882d7154c0b54b0984be2c225aec33d16ad2d6e5ad87770ece25fa5adc86b10da116c3fa4b57860a04ec1b74715900a002438a4b2d8a12265a213c247084e218c4578b2d1191109e17382470f9e2d5c15d8426956f110455b4427848e0b9c3e7842716af215c57fc855067a2d52213c259048e0c2c17387cf16ae22c419e8aff0d7e1b1c369895f0ee20bac308842714812bfe19e8aff11620b9c3e788c5114610dc520876b0eca192c4af85d10c1e13dc27e8577132e23025abc2e7048e1f3c5ab4b59820a034a5abc25906160cf45aa87a30fba204c450844114821d94369895f05d2183c3088987045211844aa4b558866116c52089c50c212d4e16b8a6a96a3126427d84c0969f11343238716969b00243854b4b80121d025a4c57911ad2d1605980ce8eeb09643ba82770c8e020c34580de965b0aec2208a410ed61b0c20c8785165a239257fc78515fd290e12c830b0b0a08a446082e90a121b5c35786c30ee229ec3c285f502c6290c45f415984b21dac3b286c30cea1b4c17582e902b214cc0f0803b02d2037c048827a92ab096418586610cce1a2c5a28a410bea1124225863d0eea07e44aa86be968b09643b587650d861b4c5a282ea968f14cc0f04b4584b2251c13b809101bd2d0e20d8834948b02945224b41883221b259fc50b132d2cf624f849d0c7d2cee2bc88c28e370c0419e85e904b21afc369895f05d60ba43078611023208a41f184678c921c6c2334b378836212258fc15f03d92646180899096230ce4446472193ca1c8425f41c580e201d40e24af7852a2afc57b80aa946b202451a87fc949f293c40e493f81be24fc0f04aa7894e19d24c8c09715ae264413b46b78106037c34586b70499251e12c8309013209da494c5590999244e28084c8898b05b426247618ac6180a123c24710d221b44c5841910e9091e57c8247114623244638857128e23141618b35117e1d8435f86c712be1d7c2e884f709fa1074460883f132e2ce42bb8aa68ec32be44518857166a22fc16188c904b21d844898457125209e413b816305fe253c461841d107e2ce42e887550e062c7c20788c106fa141426549299162119423184571146215c59a88bf0586205c3d387e104b2024404b883f16761de459c85d10eaa1b6c59b88c312522c442bb85050c1e23041a584a3094a23d259bc46508c62c8459b4b399672215a59dc8570c96174459cc4f709fa23041ca89970ace165427884170992056c05981ae966f12a431f8b3711e5244e57c88a310ae2cd445f87610586232412c8b3904f209dc0b182ff129e230c58388c10a02132c4cb837d0aee244c2074b3995f2228c42b8b35117e1d8446487f51146024404c82c31162205c3d387e104b21de43bb864b0cea1b542e8842b085213dc06c82071622230a3b0c85704b21d8259bc34b0b02183a3b0c42f0586102c3b04b358586096427f85d10eaa1b6c24c849b1182230c599c3950a1629ca4a3c24715f2251c57fc981117d251e42b82590ec61afc4f2849915fd1d8613b82ff128d091e57c8247115e1d8420c88e49663159c266476190c61d84596c98111a52c9e20d884a8ec309642e987630d7e279424c8b26848f2be459682470ec2116c597c419114110fe221843f0c812c56161877584b22c523b0c419165a0b0c4568761060f174427b84ff09fa229445383950ace13c4264815b0015091e57c82471176238c22d897113022342123caf9048e0c1c22d88a111721dd459749f3883620f23bac45b10261f743d1845f08c2096420d883d0bae0a9416b887f14960cf43b183010d7e23ec36989e5052a2afc175849d093e23cc043863e860f2be43fa42478eee1b543bc825905ce1dd445587b70fde209c45c843108b619d4215842901ae036c06c83a912e2233c10388dd1252158430186010a82042c106823d08a607b41e8815d0999081e1bc87770daa1dfc4f984a907560ebc297863f0c7618f4479830702d2091c10347758eea116c59787790d861d8a597c9811165))) (q (ReplayFast.packedGroup 6 0x10dc2f085f68f3b18c44b747898f320a5402387950032006c14582ff00dd123602387950f320064003801b05120b6c38581910f62121e31b896e87d30c4458741fb862209d4063c1fb06d901262208a40808f001c005800700921d3451580470f52001c1f440498f3201243e08343008e0c543d285dd0bee29b43b88651018d0fa620c8740848f0f7c26e4049808e1ea40038a950091031e3cc82a700df2ee41b740498e82106400540478092011c135806f066a031c3e0846b176a1e341f482470f320124003833706721bf417a8bdd0c490fa600c8017028202c40664247800e01bc3a6824705c7178437642478f32095c153800700de1d3418a8bb50f1a091c052829514da1b2c360891d0f41091e18a8019002e001c06681310f421bb41b784370dc61d9c4fa40c7800e01bc3a68315176a1e343cc8257054e1e1c3c18019002e0d0c2ee80c7052a0294066813106de1b9437086c312be09dc307898706a2020457b40c78bba0c543c38783001a1b2c36687670d821b943bc8ad9176609d45ef836f0c22183c4c38203078603d41118115120901be5da878d000e1e6412b82a70032005c06387c1068601bc22b86ed0bce091c24689c1148a0332123c0c70f82001c03786ed0bce115c3cc8343176a1e3412b82a70032005c4e087790efe1b343288295014a03340988487048e0dba037c6350f32095c06387c1054e0d0c17180a5052a1b2c037800708261bb42f386db07d2126424d87b10e3213ac27a855b0a1a06bc11c853e87d3007400d8b3085c72ed43c68019002e033c135898b175e0b8a037c799018e1f041a18bb50f1a011c00c80170aee2eac06684170f1204c40a080e507e601bc11e83e905fa1dfc3ce865113ed2eae063879904ae1f041538343014a0a5436687790aee0fa600386ed0bce183a065c24306d5031e5da878d08d618a430e86210486032c3c480c701620fa424a47898f12006400b80cd082e050449740cb976a1e340658baa95cb1e640238007066e0ce4310861f0dfa11bc2388ae497c70c541a18257054e1de43bf8be18d861b343288275052606e45efc31506d927de153833913ed2f7611e806f0b4207ba5d7c01d002e148c5d74bdb8c22261c2334bb5800e2ed45e2874087d30fa40374bb5800e2ed43d4841b00151e9600387a495cb2b94037823d05f92f66098849297af1ea45dac51f17692f562ca823909d92f4e2bf866697a3007400d84f709950d461a8829502361842262c551098a0efc2f94bcf810603725e6c35101520a525e5c01d0036145c2674bc988b6179c308842b066e035417b4bc7800e002a5e2c41d0f412f0e3e98794978317a41a68aba81e70dc4079836c977f18a430e4bbd89ee2ed62038bb4957f0d3c55f860e977707a429f4bb98262029400c8017017e03343c64bb786860a4a525c5e914952ed600e8017074d2cc659887ac976717744fa4bb18b2613b25d7c407074d247e27f816d123e1742065c019002e050409480ca975716645d54bad89d613c42ca81ae893b127424f863a968b006400b8b449757165c0374ba981322e9e1c0837f12052e962a983170bf52e8e28f83a697430ca419580509277180c3008329065624ea4e8c6030c02132408589d0973f1b442e64b9d82020bea5cdc16d10c52e6617b820d05f92e5e112815103bd2e560c084c897270c5415d816d1725299e1a1825714ce2b625c9c7250d8612fc5c8c5cb04e92e3e1ac82f48e972064004874a9203059c4804b8d8636154c2fa4b8b893e096c36d4b8985a20a6a08ec0250c82047205bc123016d04761ef811d11e52e1e27f85d0970b00240144b8388c626d25c0c58909d92dfe1ff848e96fb118c3064b7b8c6a18025bcc41d10812dde0a682e8923b102c13b41e1923a09da0a6c14d03ea07825bac14f02e52dce251867496e31d9435d842896df1abc3b84743857a1d0a5b6c01f00461f940b681c092f315c44bc4a75838a05b440d474794ea01ec03f8747092d2d5624d89e48ccb096404880db0cc9091e17f86048117022c43c886d048e2d5422d886a96ab0cf42f4886d16aa18425b4c47f06dd2d761628b5c96ab1ddc3b3897f086621aa59cc447061e17da595c223045a070a521c2030be9091e045824710ee18c45214aff84ce0baa521c08b10da21d43acc41910d11c6e252818d09bd022e04588630e360aec431875911a6290c3c247598eb2290e363877115c629023acc8630582239418588c904b224f4457844116d22904425876b0ee21b343288a6b05ae22343ac833916551dd63208135049223ca160c2c111911c6e045824711ce18c438d475990c61d64535471b8116232447282c1883222ba0acc0810155022e12c82470bd2022c0ac87e10f4e205c42b8631118e0c2c19e82bb11461dd430889870c1e290c160871b0ed61d943b886c30da619444a382eb06de04644aacb3902791c6e2f4881705760c2c3f08a410bea10dc2a2871b0ec624f445f816316151dd615d830b04b21de43bb877f0d861d9c35e8651128e2904175836f086e1124087877485830c2c12c82c116d21afc36386d30ee20bac5208119086e25524b8c6c304ed05662f4897115fe25c418585e904b20cf45aa8b6d088229043b286d312be0bac30889870c1e04643ee881302b12db62f48b551141056612c87650da60ba4114805b0cc2) (q (ReplayFast.packedGroup 6 0x202402e805f00c2010440c8545143528562bb85890c1e20843bc849909f6064439640459012010440c807f00fa017c02e8061008a15dc50a88290a42170c2df86310a8a20b450dc6f3142f10cc4ee89c514ed285602285770b9e182c50a88210af220942918a1693bb116c4ee4a17808201fc03e85c30b7e156c31c4a158a1a13b40cf86de808b202403f8079008a20a415988050ef2192c2e884f714a92016404834300be0174030860f0bce1bca022c809068601144028a650c1e20942ee882d0c622052402c52110120d0c3bc8a1512c6201250ac8110d9a1b0c03e8079054e095c49d8189039e074c0b182df144a1ff2020c04110211d1e07a836e8ce30c5412b827687430c64021c44b0bed01065b58831177220b42ee8a1700fe01ec03c805f00ba010c0208061008a12443798457086e0e8433889c10c22202405982cf019a0cd45578a328ce32ee44168a1716d620c42ee8747105201ec03f80450922017402f80610de610dc1d08a1b0ef21ddc32587670ce217444fa882109fa29321d0c45700fe01ec03c80d301a2023450a8415101227043bc83a10e0a0df42074bd180f601e402080a301a519c603f80791436174427b867097970acc14c4bc7885217cc1d485450a792f1604b827c978705ec1454bbd8b0a27aa50bca1710521d1e31b87469777178c18285f492c325845324bb98c6a1d1a5dac1ff06d9072e15181cb05392ebe2a384be975716e41b74ba19432183a5c2ca9510612dae3178746968b0c8c17a4799853e1e6414e421983d61502083c289050a041c10c4b31850a2b6e18f832100a12b2e14482850992132c08383d3043308640284aa388562a7e347877c9537101c28583950cd22a6c54f838706620f4c5518acb135e11b4248811f082d2b2e2c9846907ed2a8e2ca84f389e608cc2df4a9f9536142c20389370cd12a6e404850b072a101c1d28b6713ae13c42ca89af08da105c0588033033e009a54cca9908a21e9438883250c052a663028601064e1c424f6c563065618124e8c7250d862e4426049af901200243a7473f8c1e261c08a822311e500fe01f873f0aa926962588b909277095c1538292800f001c49d4979800e2e824a0c007170924d600389788ec3001c3b0490f800e2742480c00715b51ec60038aa280cb001c03247ad800e2a6a031c00700c500a6003802880cf001c033402b800e00aa016c00700591e4600387908acb001c2b247a9800e26ba3d2c007153d1e560038aca8f1b001c54c4741800e27b2388c00713491c2e003893480a3001c02845fb800e243a2b1c0070ac5122e085810105f10f1e1e383b683db082c0f6416782020392023c28705160b6c0c3401d8c52180200dc3150bf500661c0837f1201005e0b3825b04f1003616a898e800f011c003800d0f2a005c16882cf12821d0200bcbc3001b003415280070f4a0af4388400d808e007400c8017000e2f1c5988741083a10643c687a90166033400687b1072a105c24583a0801b006c3d6800716621d045e3841d0f1a011c5a282d30e1613fc0b685d10eaa1c8c006840d16a12cc65e38bd7008e106c3c682d70f4924f65b5893c8b3f167c5dd4ae58b36187a536c39507450c46188816f04f9003600d87ad02da1c8c36083fb16a209f413c820506260032522c40707411e1e09b80950cd91e0e18c843d0bed003600d87ad0f0e00341e0837f0f0618f2494c4650c21024e18e809304f9240e2bc8a648fa709142df47838f06003412e825b0c751f060c488f88f730e2447c47b5868e24123d2cb45008d045608981150c2116b631285ad0c411e6611f81b08037006c52287b88e9b17d42dcc7670dc50b8e0c482a28037001c2dc870b0f322f4400e80190036133417185450ace1ed43a685df0ba21d543b385f511ee0bfc14587948f43177c2fb4799854a0b0c5e145b9800e011c2dc82d3128116e600e801700362f2c28b81d50b720e9a10fc22b043d1e260a9814b04e9087e10f836c8dfb098c36d46ed8102240a171c01d003624a2037c40f083a026a023c007008e1e543cc82e304be1bf43c4874d00de1e8421b86ec8f13006400d848d86460a2a037c00700160b8c2e480470f2a006400d87a50f121ea43e980470f2a1e6400c801b0ed61dc4366864b0ca229b43dc8ae50516123417f806f05311e9600387d3008e1e5400c801b0f4a1dac3258a6d0f722cc414447a585c6172402387950032006c3c4c5f705fe0a2a171c0470f2a1e6400c800700361e2419c86fd0f820a2c191874d0f4a0b8c3e080470f2a001c00c801b0f421ea414487d30ed6192c53687b916630b7420d871085c70bfc00382e30bed1f063cc878906861f0431787890f320d0c3e0833715912c3e2ef874895cb1e641a187c10c5a2b923c4c7890fa7011c3ca82a50fa51e2602387950032001c00d87890d961b3c36686d10e461c0c39786e50ebe29b43dc828905160b6c16e82ff0e161c441b7836d0492092c099813b026e1ea42468637177a25bc3878a450f5a126400587870f06003427084df07c223cc3208381097a0f0c060840e948b007400d85130995250652287108f13001c3c486e50c9625043a08a6d808e1e5400c800700360a245e2878d05b21c2c2e884ff17a21eb2522c41d001525063cc82930312011c3ca8019000e006c14482db0e1606444a087b0923b) (ReplayFast.packedGroup 6 0x2d460c4c2b862a0dba614c50709e1309e27a85930b2a0022612c2350b81308e1fa812d04860022610c397001200b210ac5c30b76085412a4c1f8d32197a604c1ab0012168c4a44b57860a2d5c60486e28e2316643884c1d80660e9260dc7671555018627681ad00c130662d185a512812f7e1c884168d2b0d6431242258b1e07d612885be8297052c11281f50d292f4e2c08bd296bf2a1430f87118b2e25022ffc5ff050e027c388421f8312064403c888283730c5410f836d04ea07ec0dc869583321a540b946ed8bba0d0c26c84a30dd907fe18a85dd0dca1dac3bc8bdf06de2b644fa81ff0e7e03d45af4c178832229a60ac2d705aa00ca609c6291591304616a85d8981f0b241598836981b0b244224c0b8bda17ac44846ed862a0a9c12b860f0ef21ddc3bf86c30d9a1d9c3288293052a27d447b81fb04ee1e2407b83c30dd9295e2bc8a570ff130263b3895a980f1814300856d12f130163b1849912f5079e0f38008864f0c9c192805098070eac4824a998c6a2a62399c49b13fe151c39945878c1e261c2c34bb5840a2ed2063c201018d3006157826103162eda4adc7bd12b52cc6598885909fa232a598c4f909fe216a00dc01b16612a6600d8a989597006c56540078036001a4bcc01b12f124d600d89348ec3006c3b0490f8036243a480c01b12011ec600d87b08f5b006c3d64009803600223d4c01b0f511e9600d87a48f2b006c3ca474180361d02388c01b0e211c2e00d870a8067006c019492f803624ba028c01b00a117ee00d85fa82cf0bec17a812502cd23fe27e819111fe17425d8c50b17612ffe00d8041001200b42774bfd893213e425e4baf89362eba5fdc2d3162d2fe63178ac89697006c5a54bf78c3e20b41514107803606045ca84cb07a6041a5fac5cb052d2fce44081911181262e31b898a95b7006c56d45b98b722eea33cc6790d21158e00d85630a7d2d3600d8b4c97e3006c4bc85671549247e00d829f09e2247c2764acd825a2b3253eca7d16a12fbe50c880497db2fac47385e111792fae2ee85e7117527b600d89ed0c012fa600d8567154a243a5f3c3eb076d252e288894a95bf05dc56f4493892616d42484bd1886e29da5e7c4f910e12ee629183a4970715e443948318a4620c234ac69b0d292ce60c8819302e12ca6216842902322f3a590c46f12412c7e20e88349473177451c4b1d8bba29dc4e289c0960f082412a4ab781120372550ca4b138a2eea538c19f03a1299e4af8a4a94ab06b42764a4f8db628de3bb8614946b177c51b8a7894632eec516c9c5157128a62bc8638942b219c12f88649413279c2f949e382520d8a4a0c01b128126be20d8842932b2adc451843711610f3616a82fd02be06c21d1c3a3074a0f341c3491f825224ba418c03103a520b6120804180360102414c01b08ea00244d7802b104300a415147ed8a4e1fb200cc013003107e62f181f8903b1794583481980462c72408c2c3123d20263d78b2887d30aec1f447fd8bc62ce23efc5eb16411e462508a088e2b178c5dc416b89f605aa387c5e717051b162f487de8c9f17a455041ed84722c7a069c15d03d901fe00d80090e1d01864f1805f803600243c8405d82560a8a022c01b13290106004802a8037011440e8515142a2084030805f00ba1ff438a8045103a010440c801b062a151426484c71022058c1be844114aa01fc40482a704ae01ec35f86c511f6193c20c8829081e0234069482586922bb2410c82d008a293a3fec045103a010440c88251052204420d87fd0dbf0b745354281862a01ee1538a2c80f302cc167829e8037204402088191462011440e801b00f205ec36f40799022010440c807b050201e41444281808a20741408a6a80f720440208819050a01e616e8a708037017c02e80610e2a006c15282bd17a21ff200dc06100be017438a881100822064220841b00f21dac00d40798d862094414806100be017438a8045103a01ec03c87fd146a095c18a8277011a03340528a67106220062898a8e81a71ff403d8079019a034c51a80a505be28a414b880103222082155c097055609da5f2c2dd0bb12f761a180bb13812f5e22f89b497730c2c2fa4b8585be17620fec343127506fe10081fd037d2dae28084ec92cf06244b34045808a28520c3c15d030d298e0f5853e94b3067414d4a078672281a022c045170908861b783730442093252ac04108362062526c257052d27862c889e0946716144f5822b100928be51d860e944b110453b4045808a01fe03f8a14943707fc1028372942b20a4412c04110321064408480d83fa0932402c49909bd01fe1468a350082206420d881080fb0b1c5c340459012011440082af00fe18e4410807d10522e1c3a9895f100918e61578343093213ec0c884df0e621cbc368877b14c62eda03ec79d00f901fe03e8809008a2004157857700fe1de43258b87105218e451788208c7318c452c407f9012017c02e8041103201844ee86f280fb2024022880106860104305807f00fa20b42ee8a1b0c72151c50a88248c73286c41685dd10120d0c02f860b00ba0dac5128825093618e430787770ece1cd42fa853705fe0c140eb82f5101918e6305804100fe01f42bb85790b7e170441085090c7128960208809105a01144008a1b0bba0d0c305807f00fa285650a85bf0b82147c31c4a1b905a)))) (q (q (ReplayFast.packedGroup 6 0x17e2cd8ae51336187423a805f0476150c61e83cb008a2f9c27a4b6f8c6a24943d28c068f6b17743da4b138bd62c4a376c0230dd91cfe03a873e952f09645b74a1394262a5a53ec4fb14f918660348618946713e4519418f89f6063a60cc4a118311cce2ef873292d7179c4b549b78bc626da497c46b125d32de1738cb68e3f11ac38f4d4d84b211042f189e71481352e039807506e535262b084c89a8f15f40ca8c389a8b159c3004d4384ee17b435f4d4191022a4c42b4d3f82f62b2a69ec3d1098d34ee2bc8b0f0eee299269cc41b112534de16f85da9a5b0cf46964d358422171263fcc7f01a61502699c2df14d534b618282591a5934c612f8b9f152534be33a81fe9a5b0af404b897192e207fa695c5c5046e169a050c0fd01412ebe27d8bae945322fc4648857118628a44404d298eca17e263ecc7d11a5349e50f82989a4b056c0154c7998f2223a691cb8310f134864548579115d347e36b82ea9a3b15cc0bc84cc9a37196c4394d1991aa221c549885c98c30604630493f86da0dbc10e810f127d12f620d8836877f0efc25e4d1790de12644384129824204a40684cf999f2235a68ac441114d34466418d109a2704841b14d11911e32d4576887c998b178c6624cf9952622222f6c5ed19f12fde12f86da8f0b0b0c3c24b5f86b22d7c5fb429189c20a444f24d0f8ec6214a64fc06b00da165c1b1862298970d7c30f47e998962a5c64687c30fd2327a686c97f1125342e088813c9a13341c41d8419107d341e20f841d114506d611c815f036934162f48afa9a070afc4384ad185b2027c0a18ad09a032de44524cff83d6058267ec2bf106925760c4895c99f708ec17b4cf984b2279267bc6cb05252aa62f28aa899eb0c0415f836c99e703d41104805888a154453b422b900a08ac307430d8aa60c3455a4cf192fe225a677c10900a11bfe2bb89ea80ef1bfc03b4ced8bba1dac0ff87b5868a1ed2675c189053528960b58553144912061ab8355169501de4798077026a1202674c55119a628964788a2499c705ac4788ce299cf107c3fd4ce580e601d41b84c6998d2214a671c553062e2ad2670c80f0832205a66fc5dd08be1184479864119bb111c18c85f6831f063c2c28804897b0f0c25e4cdb883a21223a3c75f0ca21d543b383190e8e17da66cc7670e4615445fe83bf14ed335e012802309c133562c283450c1d010e18e8042830f082c0c347b587421ed2669c3810aa212f2668c31306dd2e5e5cb8538999f05b45d74ccd858e0b244194ccb912e15e444c4cc99496223a663ca4b10cd3316185825905d1330e09b89049937326c4724cc186ae0d5400449c7938e183a558cc3d156132fe17b82fb047607ba65ec8230fd61ecc0ff88de9863236443088e3111630c443b4cbb842e0cd2618c2b7186132e618a8874996f0cf45884cb590a6064443e4b9397261daa659c8ad166e231a64fcc9f118532c6045889c995b18342bc8cac98df31bc3064caf90d205b442948eb856623aa656c9c1110d32ae3158a849953216c2bc885c994f22bc652c41d1095328e2f28a5c98db31b44304ca186862212620c8830686310264fc4411151327600481a71889326e1a18888988b31140044c9985160a1416e80a0945b28b44bf4c978f9e17da64ac97f138a292a649c7cf0bee0c1444f8bb310cd2a4e0c88a9299230c1418a886698e323046388892991f229c20c88c098df1844637857919112c46588889e991b22744498c8b8882223a644c33d112d321e15f8878990b069c1514c83867221f2640c25f111107860f085d098ff14f411e854098fb22541c7888298f7066c0b04a81868621ea50aca81142931e61a4887c98ef2314423841b115531d619e889498e70cf444e4c718af2292a637c33d113131b60b6887686132274471886111160adc19c830898d722a420c88c2952f31742fb8a79152d31a620c885696df178c1828b6f148123fe15b88fe98cf2324632cb27115d318e084810b05153186166828898bf0b3c1444b6f96de0ba2184c89d11162364471830910c131764bf8894984b090c6124c5b95b60a2a62cc029005a105a62bc2b30ba11e2650c890283731e240dc4c5595e21742629c89b10ea09641754c5184b20c04175495392a61e6a5c1cb8310e12c365868ab8989f237c2bc88d8989b0afc15388889897284c44e85ed11bd31264568419118d311e4528b5d883222fa199c04d009e0cca586cb0d16b931160f281609887303c2e84c4190b2232c4668883120628645344c3f80fa218a61ec243047614fa61dc36106be00224dbc259136d30e625084de986f22a425088a697e72fcc42b4b499692237261ac8cd0af2232a619c2db0509295e2f28a5694ff29fc46684a1119530c612b88fe985f04a409182fc985305b415d81c092bb13e4402895d0ba130660c7857d09bd1c7e236846900121c7a492c32912492bf62e085bb0462082428b825494e305d45384acd8a2e041a36ec19f18510d4e36e835294bf141c276482981ae2bf2410c47508e6010230dc46b14c1186609382fd159a08340f744158c3211cc52f861b0c2e20a40d682a31042105456e4a5f8c3211cc23a85910c3e0d7c02f461994be18643128c1918130d9c01582a28c330d7c1b086191812019c02f492f8166105c564861d06c224ba616c1a105450a860d082a09833) (q (ReplayFast.packedGroup 6 0x14746c64a4588ea11cc00449418042008c52687d0845f183411786109033158430084c70ec70f44487476186c20022318c60508a21d820b3c26b060209d40b38b57195d083e42a87631165059e61e88a4808f18c4023406780da0daa023c3230c0618141ea87ad02ce083c0288c9902120574023406580ce019403180088f5b0c8c3018605129e24d42b9810118c605ec65f474f88b62ae23a5c46b1b5d1d2627f8cce8e3f26d42c183df09c51c662e5825b04ba190c40c866b0b0a137a379c5eb0e9111de21683bd0be501fe15f81fe8083101c5dc402d84b23012013c343054e095c4b840098016262c004800b18b22a5423b400b969637cc004802d004e37c400584190e96316428585150a46291437984570e3e01fc1c38331169a179c02689410012010438c8a5d054a0adc14f874e8e3315dc2bc87ad0e3137c65a58009005a009c6f84df3801200b401384f71be637c45a54df3801200b427b8027074a101c4a08a8f08ee105a6f8c3a5080e002c20c874a9bdf159c4844ded85b61da26f5c389082d37a61ca84169b7700c416c80b11b7600b26f3c8af0882239a6f2c2ff1239378e3b482d10f3916e62dc8ae8950f123c24a8105028915ee1d7857b0a6925d64ba85d0944f17c4483c76905b60b44543890687f30fe45134de188b628b24c8c99111cd31965f3853c95c72b8c4734b1192be27723cec79d120f14245f2890717da2cdc63284871b9200ac2848be51bc220dc420883d08b6277450b87770a8a151c36a8b11108937860158de1083621f26f0c509083622944508a170a8e22a41ca8a729b57106c4564907890e2324284848711020d0c4638907005622fc6e48dab0eca257c6efc60f1bbb15dc59f4dab9a1a17cc53c8545118616242cf84ed1b5614fa588c4290b122cd2065c2fb05ea04940654a81962232dc5404ae795ce222a3f8c7f111cd376e45988bb0a8e22da6ecc34310fd00ae4b7802b02f6244c6ebc5a916cd375665b8aec8057142401542f386420bca6e9c46b091d361e4e083431b0e1de26e8c879111a19c44734dcf94962a043074dcd8bca179c45b4dcb830601426c4c6c30e0a0af445782ab012e223413e8163117a106c46489ad10c605b446985191b12239c21b840f06fa132a6e4c9951176231c21888ac9b8f11a45ef43258c06180419287a49b8b1b0436d8b8b04fa09746e1c63b062618f26e0c4a90db525c618a897099870db41b7824919852a960288935154936fe1ea84529b7b24dc2484dbb82ea34fc4ed800907220e8a6dcc175033a07424b1c255046208d417a463385b621e445782d5111a095c16f884b117a31944648d8911ce2fb418a87430d7e27944b182d5111a0b7c15285d30b8e21e412b88af1096025c63288c90c66239c18a843716c536de3f189c519252f8618a8343176607fc5f0877092c31b340ff41138686258462b41118226044414a42b18562211a67bc18309912e565ca88028a0f141c5ca4955961e33da074c10f01d225526dac54d0a9e197a6d9c3590c411c6600487189b6314c417449cd939a0a4a6d7cac9048618722d2c5a50c39312e2cc8c4a9b5b1b0c03d4c9998c632622b5c56b0b7d35066a088c09b57057c0d74da98322070a105c20b03dd363e0c082d90509297e0d28a5e815f02bc6c74da59b4e106446088811b4a22fa6d3c8a710fa22946d2c4f918ad368e44784191125368658d88709b3f224c19c888082ff1c2c0bf805085430a941508af0964b2c944294d9d8bda1d4a2dbc5b7046214fa6cdcb310ba136661cc85be839f00c40e74d9786be32120d0c2d30062068253ac80314ea1ffa6cacc4d11d221d26c9c17b0999364646f849b11a1363e167829c82fb094c0be81d482f305e42644d8d85b2041a6c5c8dd119e151c47145d58c561752496c591125935c618a8d708d930a543648c2a9b1318cc2e94d878d9a27e251dc5dd147618326c2c343111535666ac82fc846708dc11984ec9b071c9426182730ce9078e0f1855f0a7d2b560268ad4805700ac01684f09b0321bc12b8882905b13c441684ea9aff18dc69b4d7d87fe12526bdc4a10a6d2bce12b8af29af3177430889c5156935de1a18ae6945f17745174d758d7e01ea4e3c5dd138d0aae12b82aa9ae704541b74d7184ae0a9c5b14d219a42229a128c7b30fd6208c48241d38f561f9440d8904834309440d081d29a8335044494d6f85a2270a67dccfb05f535b62e285bb046e095250cca190ff135ae2a38872966f2cdc4564d6988362102656ccad194218426b3c3430529359641d82b110f91e263c4879093f30a9c4fc49d981662762510ca210c1d2d8e5b185f6986706046194cdf8686177455e89c111e6337c320877102720c643734d6384c6190a6b0c5691549357e0bd8cfe9abb012c0c1870a9ab72b6c00d82870306027c0284d59973207ba6abcb531119355616a851a8ddb095c15386ed1a5d354e1ae86208a4b14945c243cd853a0f341514d518c22183419b85770f6134be2ee825706860a9c6974d4f8bc617a44734af58bd2097c57a46ed8dda2eda69bc5211a6d30f63a1884097e30d7c31585990c3d2fa62ac8c3c96af0c0412c87430ec620ca3a2c4070e892b9631e865f0c761a64048827704f60aec0b9433b8676314232ec5810cb9266e1738b568c3304b430c459b8a2a2fa227ac51517e1) (ReplayFast.packedGroup 6 0x37a464c811f1b79398612683709cbf394c6bb8ddd13d5397620c8e469cb722642a388949cb315442a688cc9caf11a42368008941b28340324e55926e123a729c50b1415310628f8a8f18813946465854711a93106620826b08f2022a620c5f11bb6149462082bd1c813106219830b04b20b9c6058b631c8e025c2928e408baf173c59185251b7e17c46c588cb15ce175c0c882dd1ad6310454a87f0988317c4573881b0f561f946bb89608baf17c46c58c410fe218ac2eb4c418be2362c62084f70bb137061308dc091db23b40324e4b9c9622fa727ce4d119a154c1284e4d8a9e151c0e94e4b8a8e230a724c5470aa6208c48288d49c8f22a42a388a49c8b0a947238e4510c1391e6df82a51c8b0b1c4e18d8a9ad735ac4374e41908a151c42049b588de188a091c12301c9091e4da8583048d247e48f829a9c7b0d0c03f4e3b88ca0d1c3084e33862a247269ccc8b1b46226a645cc8b1a721e6c40587d50a1228ac44e8e3d0056390c4338a8f1c66227c41c8e3b1a6635f44284e3d9456227469c8e3d144e219a71ecd391c8220e471d8895145638dc44e8c8b0eea1da44284e339126106c4474133868204cc1b84c8b9a72121c4498a2b191622720c2c15b030934e671e85191122223c5158e33113a10dc69c8b53152a227c5f287ce9a73223c41c8d391c7a390e28989429c7b38f441c8e41911e262c69c4e3d952a227c5778891112e225424c8e3b1c7a224c22d8af310ce38fe28f8be49c7b225c24c879b10161f545158637113a272c69788669c772c8c43d4b93972623da71cc523150529460908a508bf738dc2fd8c0a9c6f1ef444e45fb95de227c31484518b16205422887a50bf618c271ac3e30446199a719ce331316224a719c45b152a227a705c46d016237a26f6c41d1071375607a8e0a920b336451989048f831f04151427984ba024413c4db788de1882661c2c519851f3e3e78db692c30a9c4b04c7b8be231ea364c2570d911fa62f887e8978b0a346ea479d9bda1e7220ac28d08290d2e2f4834a91d30af45e2457b894215ea150c2a111d116de11b85b69bc737b46f14c3b907620f448e88488823104414e829f00ca365c4108bdf1875104653584108e2320e420e888e882302d405984111c661c443124e3380ca30ec5908c769c6337f41b4824303cd11d620b847508e6079a717c131092123be01888ee9b0b36144734999933221926baca451aa7354c0044d4f8672266a0b0c17b02c1323645688a1111e20ec4cd88a298f72eec6464a5994b2019251ecd4f0f9e227251cc17718f5288e2198a388eeb0abc51e416b8932064415785f70ed61dc439287730ca205ac51189a106de0db41f081390ee925864b0893a95830abc12b8ac097532ea413e4ac182da2b025dcc25702da27946ba472184ae05b43904a3d862a095c51e49a9935209d2560c1ff062a2b024cbc50f072a265c27885771771275616b80b313aa0192505c39514160192716c8c116772cec4644e2b993213ba4ccc34310f10ff61fe83a48b4b28ac711435d8c4226642d2835d0011388e4fe8e2311bd38a600480b1082d389e2c58e2588d618726bec25717c30aec5f04b7f862a21a20a2cb7f1c4a05146be4e25820a35f2490c4731241388e2f588ba83cf01940f385a081c7038c17e4e2198760e5c5064dfb9bf622ba70fc45b1551116622c842898070ebc6014e1d8672380a6fbcdf7114131e663c88ae8bf708342fd4e1b80d601a42d349839306304c62587609c330cf4448412d8c3e04b430e4e17913e096443c4c0b981622642f788b69b870e1c1cf47638ec618026b0c5151ac10be62f087670daa17dc21582ff01aa0be26dfc85d0a8e2162188c2370011005e00b83111b8609f236cc2ef0db210b2302c6051b7e180a70ac7b100c92d6604f8b58953f2a7c2144e1384aa16fa49ac597001115ce2b98329065624d400e45738c5215ca67bc09f19ed384631a87a51ada18242028978803b1e9400e4cf7859e0a1a2b9c6030c0a15cc3d244718ae633da237c46f08e1383e31685d29b97372c1424b0b8ab22c2a238c47100111b6634786d88ed30b7c3b44c118a1a3042706c6671c171ac41104e0983d6131c4a483c70431139e69284e70991381e2c6858f001138161888279002e09f412e8313174d371615d816d09f6126439186c107f61304188827907820dfc2e48dc480cf01ac0334e0384be2e7c57649498a7e0fbc2a0459d8b3a252205bc0b700da07a417a82430b4314fc2a183cb076d02de05b8285050e061c05082fa816f0b4405b812583d6019205bc2f505f637e409280b7001211cc2d0841707d6150a579caf31381380630e861f150a37fe0968008978b0c545e24dfd80d601b41b44dfb886222f26fcc2fb05ea04941b5435b86ba0d6c0044a3988b628e2684c1eb05f50d2e2c2834b0c1d2dc62198b711555128e25186da964318bc59046dd91c6239464a889a833f0e54032819f0a0a05ec36e8b67099200cc2d583a4833f019428583a309e2067c0194c779a1231da29dc3cb17ce14ea6fbc45b114537d6577860c8a7714ec2754df3886e22ba6f8c55d080a16ea6d7c1a50a1a2e0265fc8ab086e22e264cc5950b26002262cc8e31476239261ec2cf162d30163798776977306245104b578b222cfa5a6c62f08d6188a020c03100812d2e0c48b6a949b))) (q (q (ReplayFast.packedGroup 6 0x29ac42c4ad3854a26aa564c80f0ece290421b8812958712c45ba4ac1887a25d24b9c9730be52af61828974957713b443182c311c9276e164884a93b32f0c03243df871a0f641ef8428893f127c13289e48d231534348418f831e16141a28ba0938b15444ec8cd28eeb27145e845618992158426340bd853202f4207440188020e141d345618ea20e1452a40d39a92158463f84c7078e0e1403680d314a913b6276877510f214645f2898b18cd1dd651588e709da262c18a8ae317da27d43b58d891096355c12b89da89db1dd44c588d310c62aec43c84ed119237ec45788db09f620bc3df87f70be22fb44d4c16d05760c544fa8b9313521dac2a9825d04b61b0c5d489d08eeb218c4698abb10f2262c4648a2b11ce22bc5718bed0eea22344ea8b269577262c71f8c6694ab14fc2a083ef076d290e17a835706aa00221eac04f07aa35b2509ca1f1229276e7218519151e276c5f2887893b7146454788c91456174c153831513b62c2c0b18de717da26a24edc315054e232451585190b4a23846f387a113521dac0b18675094213246eb88da8a370b6c28d44ed9456239a0d4c06509d606a427649d991e229da4e9c7e7103e1ebc4428ca1158127360598b170f3207ac6608bdf18460fb42a148cd8b1214fa3f8c37f09811e0e036819b18891b9e18d8a4317211ace71d866717a62df2353cbd5160e16fa34dc577169506a60d48c208cbb197441a8869083a21d2334c46f1aa5197617089c28c5b349c4ee45d793b201922d7c59908dd151e31685471c1e11ac2cc85970b5e002424a81211591151e3168e2489c329544da43db907a025c450411f8ed61de455e865c80ff17c40268d8b00fe390427085f1009a362c1ed87f1023e01fc72085d70a8e208c3f589d3068619a46b58ac10dcd19a62f8804d1b1601fc71f8e4089c3147c1838ae687b717c40268a951b1501fe72385f1009a362c20d869a809b17c402687f11c8e1064725862f08d61d2c490807f00110aae12285c080ff17c402687f10c5e101c20e849502823902026c2ab023e29fc2f885dd009a1d543ad87530ece1cbc4af807f09ee148c1238ddb1b7e38ec3c1866880ff0f6c7258407009a1d7c328875312be1d6c39787550bba0aac08f8a7f0a8a17c403f8dbf1c8a2cc427082470cd20d1c08a89eb06e215dc3e9407f80fe0b244e68e4087b70aac2ee804d0ea6257c66a87550ece39645eb811d19ba393a08ec347157501fe15585dd009a1d4c4af8cd50eb61cbc3aa8735023e29fc4e98e5900fe13e4466881b186a153c4818aa914960d1c270863d1c9e047435383db172e1d5a270c5dd009a1d543b383a11c8d01fe0db82ab0bba01343a9895f19aa1d7c328875b0e5e047c53f8e5919ae091c270834700fe393c720803b006a0c6409b8e0c89c30aac2ee804d0ea6257c66a875f0ca2274c72c8ce50e8e2ed43208e4f0d660454730407f93b606dc03f8d6b09c235da03fc04d0ea6257c3ad872f0bba047c53f82ab048e335c66a875f0ca21d543b3864b13a6396418a89f51a9601fc1a38e4f0cce00ec6ea49db809a1d4c4af864b055617c416982d915ce35dc6b589cf1979013608f85f113b6148c02649db9c8a366a026ce47083a3904155811f14fe274c2f889cd0ba213e43f2881b009a0b4c16c8ae71a5e35aa026ce470832392c203841d1c8200c41d38745070e01342e7800b0826028c067400b872200c46dd80d100ca05040ba89db001527362f882a505660afc5738d6b09c300c46dc8064845b138411684dc93930d1c6b94963975617da3b4c62b195624846ba46e78a4a36fa34dc98b1c951a462a78aa9120604743c84669823e29fc1558cd713a639647278e4918322332274c40715a50f9e21e8ac28557047c728413384ae25ec155411f8be2394c57381330b221fc42bb811f1b1616941a1860f07ce35ac18a8be3017636fc3b48e4087cf17c408f8a271b1504ce2f8811f1b1616947298ae702661fc427486371c96376c21989dd0eee1d9c4fa83e689e72c443b244e98be2047c4b78d8a87cf289c6b541338be2047c6c585090a8a18ac6ed85bb0266392c1ae8c8b188235ac2ea89c909d239021aec62b06ba0f9c70044e9854a17c47298d4f15cd04ce2f8811f090e362a08fc5f11ca62b9c72e8e4b023e1fc42c882491cb60ce472e8e4b0be2047c3f885910492396c7298ae704be0acc09986e50d9a192c62b84f7139904ce72585f11bb60924159813309ee17443aa8767142610dc72342498c5e0666542846f0c3904ce31785450b7a16ec12283ff15d2380472d411f9cba392c2f88e5315ce0acc2a285dd1aee04cc3a38c5709ee047a07ac31913d628bc3bf80f50dcd047e4eb811e8267394c6bb85f115ce397c3bc877f0c96194462b84f70266066420e8e468333016472e8e4b080e274c2f88e5315ce0acc6728e59176a190434885451c8204f41b88c2b048a09246b585bf1b7e0b643a284e9106104ce279810d1932274c7298d770be22b9c1598e5f0efe19446728e59176a1904348863d0d361de43258c5709ee1b3472e8e4b09a2151420385bf048a04cc1b88ae906da342c0888e5b05fe2f2c130818903322ec40db8009049e258a279ce530be22b9c72f8e590ef2192c62b84f71cba392c2a28e4f07ae047e20383950cd2047c2368c9909e6002208fc407167e) (ReplayFast.packedGroup 6 0x2ba419b8343101620bc3178a851b6d0a6e0e28807018a315c4c48ce4838b071403887ff04eb0b4c2eb420f8f1a05d403241c585521fea0b2c5e50c21031615280710ffe0b2415987fb0bae201a038c0c5104e0b1c0298055006e015c01a8039041e2024062882709fa059441585d100ea01c43ad897d0386064440381890ebe194440781c5083a1fea0e2c079037a200a0b2c165100615540298055006e015c01a8039041e2024062882709fa1934062882702ca200c0298055006e015c01a8039041e202427e84b100a6015401b8057006a00e4107880900ea01c4062882709fa070c0c88807038a058c14282cf19cd05960298055006e015c01a8039041e2024062882709fa06dc135829b0eb625f40e28a7502ca058c40382750c6a338213ac0c5104e3384062882705521fec13a860b041e02cc2b384070a2a371c58c8d491a550aa620e880e85370314413805300aa00dc02b80350072083c404828989fa174213ac0c5104e0b1c0298055006e015c01a8039041e202427e85d10512031441382c7105e09d4415805300aa00dc02b80350072083c40484fd036e1d6c3af897d0ca229d42b3890d05fe352a144c0c5104e09d44158b6f19c109d6062882700a6015401b8057006a00e4107880909fa09d416385d084eb031441382c704ea200c3af86510eb625f4417805300aa00dc02b80350072083c40480c5104e13f403a807100e6070c0c48191100e0dc419b829b059e1fec5fc841f102d09d63af8651018a209c16181bc818b031427641bd862a352a0b2c05300aa00dc02b80350072083c404807500e20aa46d440c5818a0a944e140c584ea200c10781b7018a352c67282ff060a0cdc4058165100e0d0c3b4882e82cb28145c4815b036201b411c8a42818b09d4401805300aa00dc02b80350072083c404807500e21b9437086a112be031427b84fb10362a3c41781651366058c4038191037905960298055006e015c01a8039041e202458582511366273c40340c58d421a0c401805300aa00dc02b80350072083c404807500e201cc0e281c302c606240c8880705a2251414480a5011a03140b2427580a6015401b8057006a00e41078809036e09ac15d83151a961b94350827503a613ec53a4275889a208c18a82bb1a961b8c3b386e50d8617c4585816304ea1724147444d862a0aec6a586e30ece17c42ef828f93ea262c6e4420f8a061134413828f02c600dc01c805300aa015c01a81d309fe0b1c107444d966600dc01c805300aa015c01a850304a228ac4158e4d145620ac59985a5144e11344014503851e0f861ca85051a4a13c2147c03700ae00e402a803500a62ccc128828f10060f84413850310561b9c319881a8dcf0b0c0b684ff0e9226740e2463387c2209c4078419102e10743fd85b99c1616e2281c28f10060f8441382c3006e015c01c8055006a014c50881d302da13fc10743e187c213b6515882a87c32ccc2d2828f100600dc02b803900aa00d4029825107c2113618a82bb0e9a352a1f0c05700aa014c01c80350a8a393428184c8851f0a3c4138a2b07c10a3e163803700ae00e402a803500a62ccc128807500e213b4226882b0c66074c27f849b170e1d543ad875f12fa19440e1819f031201d40398079100e204c2f586db051e0dc2319c19f0a0a11c604f847115491136599819f101e106440b8e0b102610dc22685b999322d9a226c03700ae00e402a803500a609442ef844d03a515565b7881689db01d427684f709fe206c0cf8acb0992358416785450ace316c403882b0b72202a276c28b09630bfc4c68d4a889b01fc27f8972841f083c2e843e1944e20aa176c2c3170d09ee2ac88cc841f255c0e2418d841a1e920b2c0790ff5053e42580ad11ca107445740f78e3606344d083e1071903be077843d0876198a077c5f70be60c642a88662815b13b429086330bb10126024826b029e03bc47280ad011611e4360830b04b22aec13b827b10c6059458a87850fee004c56487670bc61c542fb83c301ee191c01f871705da2b9c22684a715c902b605681b7041d02b60a780ef0092239436087670bc60c2c13585f7190e02b2077c7670e2a178c18585f7078609ec101801315921af412c833d198a26dc07786630e7a1b6c10184b10a621552107c5e304b22b2413d80130ece0c2c2fb87150786083c36d427b8d820964185827b0ece178c2fb840b0d82196c02488aa85db1d9c2f1830b0e2a0bb42fb44e1923a1f62176c3c31592178c18582590fbe1b6a0a7c7670bc60c2c2fb8049197e1d9c2f1830b0bee1c541e18ad30c5e2b2435e86c104b20afc32d86db12a209dc05686e7134a053c32f803f0a4e2c3c253853100fe0ba417683370672020c32187e70fa2164428084e08fbf178c254854f0fbd2b0e4528437116523d63f787b711e9188e2cb84730c451f7e35e87df0a622b0a569c7670bc60c2c4ca85f6958720a4176420f8406307c561404980921d9c185820f117a2474457420f8ece17c42a38dc9148107e60b1828080931af43b385e304b22b6419e8545198a075c0fc84ab00fe012446688a709321b6a024c6c10ece0c2c12c80490e8624743608767061617c410788b11afe30ea0fcc76715b2096435e833d03f22ecc1e18ac9136e03bc3608ad312a2198c39e8555198a14c4573c5e315f52b4e15282bb15a6)) (q (ReplayFast.packedGroup 6 0x843ea85e90ea6257c01287e7067a377a010c0210fa200943f381b5187a067a0dac0250fce0d541ab8009072e3264506402180461d4c47d81450fee00844fd4145804a2d5c3f340758a2201ce1ca88ec806f00943f3896f14561fcc01287e70c56289c3fb87cd0fba177431b87e1004a1f9c010843308b62ecc6c3876f0fa21c744ea8c110f8a00cc1fc8a02804b009401b807309ee174a039c025006e01cc24c89810fc901ce011801f19ae1cc435280750fca0514039814519ae1cc43688025006e263c15282d51281051601280370f9a2a3401287cd19ae1cc401b87c9028a264c3e84145806e00944e587c50da2008c01082b5052e0a6412f8c8b06861da43fb4075804a00dc4c04025828a1f143f78025054a0acc16381be804b1fbc0da81450f8a1fbc03a87f7006e008c010802508d624bc12487d10faa0ce45e581c50d9e1fcc39781f8828b1fbc20f87e10fde01d43fb8bf90fde00dc03a87f7059202e43ee833703861f441b0835906be1f54522800912461fcc4cd81450fc1070e3f781c300421fbc01b80750fee0b2401182990d9e1cbc012846b04921f540e287f303f32efc22885770fd6128427241c58042008c14c86cd0dca1b2c3b3897f060a10bc5ec836e8387107c3f04075836a01d43e88037004600840128407038613dc27e84f90f921f940e2834305321b3c366872f0ef21d5c3f58559103216ec37f87f2838b1f4415282ad159a1f320e1c1c30eb6315a0e1c0370046007c012897d0e5e1d5c4d084e30fd61f942bb85590b8216ec12285170f920adc0e14075836a074c05980371b8e01d4004814108da25a203ac1d3038a01d40598023004a07e42e8875b0e5e01943ab8c8517d21faa0fcc4f709fa06843e441c5838a1f9203ac2a5016600dc6e38075028211b40688495073a105a03ac0b3001201d461e82a080eb011403c8074834715a45674037834600dc31a87f2838b008c01288f9054a0b2416387c50bae1f220dac1c50fc100de01b87ef004600940da81f911f106d601b87ef036a07e615282c9058e0acc3e281bf8f92175c3e841b58fb207e401a81b50f9a1f940fe87d10fb200dc3f78023003e1e0401287f70bba081c2e887550eb61c0c3b3897d0e5e0e843ab87eb0ab226fc3ee87c9086e24745e881c1037e0bfc01f816305160f0450e4207836a1f3401b87ef09fa1f240c082cd0bae1e320fec7d9006e1fbc0da87cd03fa13dc27e87c9083a36343e241fd806e1fbc01180210ba21d6c3a9872f11f62fd466b41f9806e1fbc31781f8836b06d43fb862f0347068c3f041f988321f820e2c4190fb106d601b87ef0046009415f81a30fc206d431a81c50fd61d5c2bc872f0eb61dec2e88a6509fa0cdc3e48bfb03a71f1420e87d8838b00dc3f782bf0fe60c540e287550ece13843ee41c5804a008c01b87ef11f21f942ac85d109ee13f426487c9037b05dc03241b583461f840128023006e1fbc15f88f90fca1f444a086cb0d9e1b44360872f0ebe1d5c62b87eb09ee156431a84c903f21fca0d1c7d9006e10643f74037836a18ac0d187e5145618dc3f087f30fee008c00f8025006e268439886a50da230a40fe87c9135a1f4201bc02109ee13ec3e485d90a4a0b543e287d102760d0c01b41b58c561fdc0d187e5004600943e686370fc206f42bc87eb036a268427d896d0f9106d63fb872f0ef606d43ea874f0fb906d651587f30bba01940da8d50837b28ac3f985dd0932008c01284e50e5e1dec30681b588b61f720d1c1bd036a068c51587f30bba008c0128513038a1d5c3f58559040e2c2c3a8853f0a8216341e341c58f9a1fcc3958767051d06d60da81bd8c561fda0dac1b50c6e1f820dac7dd0046008428985d913660a943e883430c59068e0d1851b0f99068e51587f30c561fdc3ec87dd086e28ac3f985dd004229bc6aa87d0800f060400384ce818b00d42f08433155617dc214842b040a0ef4076803e80eb0afc3e6407398521f22038c505072a13c469284ca80af09846b140558f7a17bc45d405380d201ac5218df8807328ac45c4035806a209c27680710ffe00d4413803905b6200c16a880704ae0b7c3fd82a5062a06f437286c30e86203a01cc035104e01c44d587fe806f0a9c3644035806e00e4029805500ae00d415481d300e613e440f839509ee01c447687fe80e703142e880730ebe19442814073818a17443a988fb00ea1d7c328882f05360cdc0d1859100e5068e1b180c51a960bfc0e281b505e901d61b18189038a201c0628a91101501ce1b180710ffe068c062807500e616ac19b83708b570d8c410862485530aa440744978b56125a154cce100e21ffc28b805700aa014c01c8035006e10743fd8745072a0aa440445df80ca056c26445558c22184c2e48ac68a07071440380c500ea01cc1a1837086c701c43ff83631296207a226c0a51bd10d8e67082a980e21ffc29181c5100e031420382a9105618d41b1882f0686339414d86e109f2257c40d89cf1032208a1b1c0710ffe148c20382a9105618d40e28c13150609241b1846f14a10aa606280710ffe0aa437286e30dc21b34325876712be1744226882f0c5e2a0c124846f1016123c258c42f12fd113627c881b038a201c03887ff0686273c4f5882309ae156449d8b94849318bc1248a850b2e19a2154c1c5100e031403a807306e2) (ReplayFast.packedGroup 6 0x15dc03f8a2285af0ad401c82d7015a149416842d78a4a0ad44b68b4285a311045d984f309790ad628f82b5135a215c2ec82d110da0b5c48d883f182a174c01c89951c661dac38286c3081e23a41be816302da2e8c4d388be856b220415a825f1916147c2ec85db10da0b6c42b8a8f1bc623045f280ad0c7e22fc51480b70c720c842bb890100c918fe440851f151e176c4368de3132a02b41a186370a8a156471689c68c6f13240bd8064856b147c54785db10da378c01c89950bb20b6c5f9885711822f9441f80ad11020d0c152891114420ad459d86cb0ece1b6c6868bd10932151445f8e0900c9176e28f8a8f015a22041a185d9054a24443d3826b004e095c333891b0a4a265c5f9456b945600aa213c3b107560764147402b884e121c01588c7152a2642015c56b10922a5447384271bc621dc5f6802b166627546c88af3111515ae6d588c6884f262c46388ad084e106c2928848884f15ac1358a95118e2644456802b11a2236424c8bed11ce32c42138675083620743bc884911be18446c282d71399109e213856b8a3e21dc5f2856a884f147c6598257084d15a65a8840d0cc1151e71d822f05dd146628c813c893b12742604519856e1a4a015c5191286231c0158b53166d00ae28c8943152a222c6c2856b0dbe21dc12b852510c22a5447388c70a3217641528bed00561d344cb88d88a43056c0d8451b86b21ec2289c5691a79100e35482ee87fb03fc09143db81220264147439395f22bbc44f43078a46100c1d342d585521ae20ccc39307f905ae05985230e8a068447781410722002207ec19917d900e654a803881370a1c142818705f6014c07e80e4807300e44c588b0807322842e78039015a22ec5f684791b920f6c43f830711660b5442a87a31bb2198c157886b0f3a22d424c84fb144a063c31c8ce90af2160c0b588b70c7e0bfc18283190ef21ddc64582a10e0a1b3437e80b70cf6300432480b90136103a1edcb2313e50b562e7803907b637242a380ad117622843d185210c6e35fc507883d10d6025c2ed82d5004e21fa1edca3f12da21ac51585210c5618dc45d80ad11620c545d987710ca22e1441e8ad7135a37621e6cbef0c1d0c1e4c0802b0c5602b2015c7a30c161a745f688bb07b621541e68513060e146c015886b0d36275443f469b97c6199c34d860e8a37144c1e683db10aa1a7445d88b517ca176443582d70a350c1e1838dd8879b260431b83cc8a371e8c43f8dd90322199a1e6c3cd10790f6e34e88bb0f46149428d886b1aaa21fc1ed8026879b228420d88b082570d6430f83f517e22d7c095812707991a762e78038865704241958286832f0b7c34e8196856b0ad448a466b8cd60a622b6c56d0c111e160ed81d90d051e0646c88c110862c3442d477b907e20dc421874d10791d861aa87f48e9b064439f47499ac2014239fc9dd143e2eda2b5c5d30c6e32ca108c04b0ad608443854029805203321afc35f0ec1068e074836e8037060416681a300351cf63df87af0af21eca398cb3112e51c6e03f85f28e33238c4ff88ce8e2f0b3c01487988e2b06fc4f246ff8a9e153414c423b8012011411d81608ddb2acc45346e7854e07fc368c6cd0c750a3e1b18298840f0b2c14c40ef95860a3a02bc2071195007e00f8056806b00d407746cf806a23d201fc035007d1b2600f80351c791a4601a86908d67007c01a8bda8d4b007c01a86b28d4300d400f89a8823f007c01a811e8d0700d400f8c028cd700d400f8e348cd300d400f89048ccf007c01a89608cc7007c01a8d7c82d700d400f816a802f00d400f80168cc3007c01a8dc48cbf00d400f8e048c9b00d400f87188c93007c01a8ba6804f007c01a80268c8f007c01a89708c8b007c01a8cc28c87007c01a8be081d3007c01a80e88c8300d46da4005803e001231fc01f006a337a31ec035003e34ba31dc01f006a1bb2319c01f006a34b2316c01f006a33b203bc01f006a01da233c035003e119a2d5c01f006a1ed22c3c035003e161a2c6c01f006a20a20ffc035003e07fa24ec01f0939144600f803517a5140e00f873e8033007c01a8018887f00d421f44ed803e2cf2271c035003e2c02270c035169d133e00f803515ed114600f864487f3007c31f43ed806a007c589438f803e190a1b1c01f0c750bbe00f803511e50b7e00f80350cd50b2e01a801f0ccd0b0e00f80350c910ade00f80350cc1016e00f803500b50ab601a8646855300d433142a1806a197a14dc0350c810a6601a863c852f00d448c428f806a007c43788831b021eac42c8be111a1081e438885b13a623620fecc7b0be5070e0e188ce83f323ac55e41f78b322d320e9c5c1184a09520e1c8d70932070c46b41c59456222a0e1c89b10be34c444441c186462e7430241bf9902226a0dac54307da168202ac0551c6d051656e8a4480c300d400f86bd04be0e3c362834916122afc1a883e315ee016c04386ad0db6193c17781f7168d01365ad8880806f0134555402588da326200fc0250fce007c03a87c8803f1f6401b87ef004a1f9c00f84ff0fca018420c85b90fc1018601b81d30fdd008e64c8060803f00dc3f780250fce007c15b82cb05861f443e287cd004301e40d58064803f00dc3f785d10fb200943f38023003e1d543ad876712fa07040b180210f9a2db450887f31c661f72010c1450fee))))) (q (q (q (ReplayFast.packedGroup 6 0x17601c88b9066e22f422b8e5700ba2a645f586110eee1d9c3bc864b117613dc11a8025080e16fc2a28ad905e72284435841d0b7220f202ec039117222f419b805d10fe0d941598a99048700e445c8beb14b5017601c88b9047e0d5444880c5157221ac3bc80790c9620f416485d0804b0fd4121859b0b2a009442a805d007222e4163857708ae0bcc52e858f1b990bce42a8039117213dc27f84fd116622d42038567142234d46b6405d807222e4163857708ae2fac52e84fd0bb500962ca857708ae00944488df51c321dfc328805d117606ec1828aa106da151407dc24509d101760128891018a2dbc43540258b1e165402e887f08ae15dc6ec86130ef2192c3bb876707ea009407d41b9862a199c12b81b881f700e445c860b116a169c11b823d18ae00e445c857709f222cc54c84e9117615143d489c715b210bc435849701f60bca02ec0391172182c1fa857708ae2a645f581bb14ba163c02e88b50b4e13e44598adf00c901760d2805d1931163e2c78e568b2b185c2ca863517d9165630b88bd0aee115c30687790c9616522edc0251169165601c88b90c6a22ec0dd85d11cae165445a84fd10aa228420e883d0b7216be302886a8487090c6ff459b8b5e22f21c9c41d10790a5e20e88a084532c245e680a7052d087620385150b7507ee2a8829a837700e445c82c90bb620f2087c499048e19a2075c249117903a61fe82f4818b00e445c859b117a0b9c1c98e19021e292c18082bf1572261c06280e906dd031618082590dca1b8c36186bd04ee0ba462882290232020c07580c481d300e445c859b117a0b9c70c8393021e261c5258301057e045434980e90dc60db411186b281d30c0412c86c10d7a09dc1748c51018208a4074410f8602096415f87790eee1dfc361864b0d7a194432d82770ba20ba4628836f03f60db40dd80f1043a043c35b459b8b361a4c23588b08d3713f445a459b8b3604c434988b10c5e25a22cdc0391172166c450841d083220f4458863f8c5e24ba2cdc03911720afc31f85d110fe27dc37180491176189c53088b509f2166c459463f8eaa1d7c0248651117627dc31f887e8d2700e45b0467b8c4e312c522863f924e248c1af40fd81fa1ef2302c5f1007222e43d185d109ee00c403a88b509f222cc203874508020e4430288bd0c7e00240d0887f0cc31b44364463f88da02c40a08491019a042422a4605880e18bc2358e390bff25a40a080088b7300e445c85db0ba213dc2dc885500ea0b6445a810709f222ca2dcc0391172174403e84fd116616e445a45d7807222e40598079187a0b3c2eb8dc710aa011427e8e0b1169176e01c88b9054a0b1c15988550bae21fa259c37f0966007c4f244778b222d9a1a9c05b06a508b624c89a1045a065a1eec43b08ed071643e805703890dd62f389f513460c5449e827d085610a451d80eb07ba0dd21f6c5eb0cea0fb22ecc921150a35d20e0cc070f5a0c8c48686050bfe070463182d9030d174e2b38a110a02060c70844778bc21c4c3b58476867f065419f82928ac3158421d84370f3e0a6a2b0c7a31142112414d40fd8be22fb44fe862f0b1603f213dc27b0b121a9a292c2df04c619fc05544f3858e13f40c885d111fa2f2a25ec2b3068610d423d89c0886b1dfc3288b68883f230420f827510850eee04f870a87530eac21a842883171d4c47d895f0eaa20940c5806086eb2ecc3b286bb0bba18441a383150a8e1a1c21580df16c6097406e436b815a17744c5831500ae26b441d887d1bee2f7217bc87d196a0b761a1866685b738ec38782ca852b0d0c43e408181020a520d9c55903650b5e0048469150d090629f8b070b81015e4c58056836701940f58d5f0a7e09040d942d1802a004420742b59a9e20ca095c62b12ed015e54a805681db18ac0958db280af015c6b782b500ae03b420d8b23106903b615a8441015a00e422d8a2d191617c45f6845b088217c45d983150ed61d9451d870512be1aec308822f1c7610a42158bc9066e0f7406a8ad505960bbc5cc86ef0d0e1ba402880df01ce103c06e8375077609740178b550769037e04180eb01b9031606f868705dd026e16e809a80af0ad416b82db0a3e02b401c845b0be22fb402b84ab14d60a941688be5018a32b42ac8560818b116c22087790eee1b343b386d514ee2474214842b040a0ef4076836b08b60c541a18793109a21c448a80c505ee0a821b5c9f510c90b4615a84bd0be2015c53582d7056a0b6c15280ad0072116c5f6844105a228b464542d18956116c22082d10eee1d9c36a8a77123a10a4215841b040a0ef4076878b106600fc150877b05ef0ec400f42d1995a03be6a8806480af0ad416b82db00ae35a415a82d705b6015c4d782b505ae0b6c02b80ad0072116c24c80ef05a22bd464589dd142e1ddc03f87671bca02da168c2b505ae0b6c02b84bc81df0ad4056803905a22d0a02bc51f015a00e422d85f117da11045f2805701de1f3c1d485850b060bdc00887971ae21e4a17bc4990882116c3e782f70c22266418a891d0ed619d412b884f09f61a8217bc45b08821ddc3b386d514ee2474402842b040a0bfc06a80ed05ee33ec14d836b021a0bba1d4c45b0c1a1ddc3b386d514ee1c6c21485450752139e10c806485b70b6c2878981072a2d9c27885a909cd0b6e28782b5015a0e545968a730072) (q (ReplayFast.packedGroup 6 0xd64151820b039605fa07fc35903920a8c07f815f04720bc46ac40ff86b20bf407f81c905461ea415a8a450b5a177a15ac1c904f7365c032420b8362164458185010d2a0fc430c8bfe833b0a8c0ce80648393072403241239ab207bc025812283930d640e2c1c903ca07120e4cc2f036507165228695016a24d20d9c2f504f60bf202ace2317da162c02a4167801a15dc471829d05460a944ae405580ca00942f0805517da146c44587b1126607ac2d08a630ab2003402a80250bc2238c15983370a8a17242e388d102ce16cc29d88d909f2315c3aa87530e4623ec25f829302c6062467f416792422fb2056cb4d0c46166400440578062148c203846f092a123c1d3810507a21152023c00d0f6e226c46e80db01ae0a3a015c25f173e281a006ca2b0056015c05681b31316011c64585cf10d237244bf8259004a1dac3618de108e218ac0e481c510760af4400800d02cd07263158a2b0056015c0238c8b100234dc68788a4815b38fc6b7896d039228ac54a80ac838b00ac10580571ac902b60238a81147a262c056802b1916071412f87cb0366009422d87810fc6284c15a42e18a6e1e1429a420b8056015c4c580471916320c64641c99456241a0d9c56b1316015c45140f38dca1de40798371130e38ec28c411f834e395a076c15d0415026e20181de808f262c25880251146011c04d80ed038a28ac3b4802b015a01fc50b40478392011c515896d0056015c434876906d5011e53582a50392009408f809b0b4a03b40e282e1008e262c0158dc900ae1e7c45488a710a6228c3b480ad1a4206cc6fb8e1f0e9a153c51d877704c2098c18c82158daa0a3c21441c99c8634cc07681c50b9e1b7c515802b1b92015c3cf885310d2095c321876908e106ce22d8c1b1609047e258856b023e14242c8892d0c5632ac700835d042a17542e183f1039213ba08fc5f1013600942d280ed038a02b424388a31b9227743bb87671bc627d443440b7946a333c392811e8137262c3b48a2b0056015c6e480250bc203b40e280ad1bee27043bb876713ea21a42fb82ff144e06cc4b6809b016d06ce0768c3303650dd6085833482572aac2fa831510d903b64c58a2b005603b4056812b135a015c42980251b9237dc6b7886905762ecc3b2895f0d760dd40b18caf16162292095c4e101db0d6409580ec89c328ac4c580ad0056015c6e48df7015a015c270851f1a4226cc5bf8a3a8a1f1c3c2a344e18a1e282a258c0570ad5125e12c80d90cea347a244c135068e0dba239cc8b113511c605688e4851f0ec41d5828e87df2ac42a0853f1bf20fbc52144358c1e10d45174085836e13f41728ceb0ff10206042808080c30b3c4bc8cf71b9500064c3825f00c200042674467987a0d7c059847317bd1136282847113b1070631381c087eb189c2ec403984ba0e3a012c0391172009459788b087270d3c5de42e380ca07ac4a4427b81fe03920ddcabf0b0d03f603281ab03d6167452140eb85be099c1c74025807203ac43f8025114222e445e862f125e0e4a012c3f501fa06ec01c80eb10fe11e445c8025116e09ec2e8875b0ea61cbc4af8e53116a128466a89031552091c1a3846684f703ac43f8497007222e427e8855007203ac43f88a1117209d41c94025804a22cc1fa81bb007203ac43f88b9114209ec45a82e30ed6192c20e85d1107a13f42eb85af10a90b8e075887f0072228445c82e302d60e4a171c0eb10fe00e445c83f503760094459827b116a215427e85d1089a03f43a9895f19aa1d6c397847909120cdc1a38e150aee381c3068467016a0b8c38f4489807222e41fa81bb01d621fc01288b304f622d427e85d1089a03f43a9895f0ab2183c2bb8469824a14fa226c75f0ca21d4c4af83f501fa22841d081bb11223864182844c84f715642c485011b5e2c0c13d840518c9031603f8bba804b031443581bb007203ac43f88a1004a22e420e883d00f202cc7298189082e1ee445a40c5837600e4075887f1142009445c80c51122107441e80b31ca601946e38417116a33041c487c087eb0fd445d4297880e2a1a075c29701d621aa226c36f156a0db42fb8bb50ac2140a075c0391172228420e883d080e16e43aa876716de22ec22688bd01d618bc6e984b1112111365b788bb01fa228401c88b9083a20f42dc875f0ca21d4c47d895f056611e41a189eb138215dc59f88b519aa1acc08a811b06e213cc5e5824510aa062416c883085e7304c3a58d1312d10a5e179829711750bce0628891007222e401287a301d60d0c36486610d9a22d422689f884871a5c0b9405d89f225ca012c3f5117606ec01c88b908d622f45f5802508ae090c27b805d10fe37644e087790eee1dfc32587670ca211a418a82f288d317d41b68545048a06b62de84890b7d01761fa88bb037600e445c846b117a017422b84790f4606b44488e19157203141828a2d14621dfc43583c30ca230f41b78bb5107a107409b84e0835b090c72b805d08d200e445c8c2d054621540d6869a88d311a472b805d07f9090e1fa81bb08d622f42348e5700ba115c1218dd91c32166c1fec3fd03ca01921feca4307fa0bf22cdc46b117a0fd40dd805d1cae115c1218dd90b2b0a8c2c7c1a700c9125e72988b487eb2dbc4358297818a2a64448405d88d6395c11f8039117201744488365018a21ac03c82971079) (ReplayFast.packedGroup 6 0x7242f282310c1e261c10985770b0204d414c812d19a1084e2f2811d0a22183a103c45b004904e6106854b0146079c2a48471041a126c11c8231004a116c218874f03421dda09ac139026a081a096c1c905ca0aec1fe824c8147083401285eb09560d4c3138545024e19ec2ec89210146187430f812d148a011411a89e10b7a148c0e140a38c4e24842ec867b0b32164452280090386249c05880310242242448680d1019a042c16c80a2834317ac36a81a1076210a20d0c6d50db610ac132858c80af0d7c2d18e2100c900762cd886d0c5e00742c88e24803b017c0e48871003a21bc27c802510e617ac02b81a110ee01fc4b9843710d106860e48871003a21bc27c80570ba21d5443980250de6189c0d085d910cd0686173867b1429015e20181c8803b21c40e485ad0b3a00740d0886910ee32440e4886700be21cc25080250bd610dc2c583db142a13f4426841d00ae20d200ec59d0c5e219c02f8873094200942f584870ace291c00e8865042634c4274884c8b5f1b542f58dc10de6098c14781188b5b07244348419049221b22d2c4370ece1b545e3459d90da166e3ac81c88b17279c48e42af91d6082c157824c8af709646a1456b8a16247a11fc079047e30f207bc4fb01ed00d62f0803488eb11d46e843a98bd60ea22b1c5f100aa2b122b0c5f100aa27d2170c5eb05c110d62ee84348abf0d0c37340f7800603da005c2d900150a4639482908233172408c455d8bca1a922a3c5e116e1005600a865e8a87302c637417f82fe11ca287c5e70a1d0b6e2f382da8a83369c0f3453b883e1f5a1edc5e315790f5600883da8037145400d43cf879e0f5228fc5e71c75146e00a8648800b005400245099a360832277cc3f08e106662858198854f0a9c33844e180d21e0a083c2cd020d137e2f5857a8963394c54d448f8b222daa243c6271305120668181b488eb321c2384469982e06d2216cc0d0419107e570847088070afc0d0c2c9106a2bc413a83c680af148c0d0862f00ad0ff6286899e87e321dc15f81fc87cb17a4308408582a224fa006c00d01090f260068b48878f00346ca43c5801a1c520dfc00d037d0dae00686ce86bb00345b2400b801a002a1adc00d0db90d660068c5886a700346c5432d801a1202184c00d19f10bf60068c3085eb003464d42f1801a32e2172c00d18990b4e0068c52856b003418442b1801a27c213dc00d05c90936006885e847300344624231801a1eda106c00d11b9082e006888883fb003447141e7801a22aa0e4c00d10e907160068846836b003446b41b3801a233a0bfc89711f22252077c00d00be231447188ab08e21104077889b1bc20092077c00d1156231402f88e300aa0094238845b01de11c422d84410eee1d9c36a85f708560bfc091c0d51a12019208cc429085a046455b405f8b16017c234812302fe06cc0da81c903ce07a40db8055004a07f46d287550ea61d7c391876711f6194410484f912b208340e2820b0aa6224c6cf8881006a0c1412f82b30d720db419f824c841b05fc09181b3036a07240f381e9004a07f46d287550ece082424c8055113a2fdc445420b82fe048c0da81c903ce07a40128da50eaa1d9c219897f1b45082646088d9086633c20fec8d1112a1f0c4bf81f98ed607be3258da483d300340f441ed8db61d520f3c00d02fe06cc09188cf039206d40f3800d11c62bac02a800d113625fc3b288d709321c540f4c27518ed079e02f858b08d107262c581c900da01a40f341cb966231520e4c00d036a06cc0bf812300aa162c522862503920e441ad835f0612072c27b8dc9038607e46d141c3801a070a0e5c58b0392017c0e58be7009e0f1470941cb8b16017c29e41c9801a162c02f817f00ca298c0e48475016631da0e4ca450c4a278c23a41b580be162c29f89e102be019207fc767004a32444ad889315a621b202fc55f036a03fc02f85b30a762e040f6893081ff00340da855f0aba15140d9817f024601542c580250392072c47188cf11ae071424c876501fe1c520e5c1cb016611d45f3854303da0e441af82a2839701546d287550ece07f462441c982fe049a0e2cbbb1556224a0dac55d024617642d985b5036a0e446e141b58b16245c1ad80090c4a07a40da41b38ab62434313881503660fd42c5810b065a08342b141b38ab6189c2c5860313da25e41e4853c8363003460782b11111048e091817f8c5e389a0b3c08d019904ae28a84c88247048c093c00d18ed048e2c585590a7a048c28a8127078a0f941db41278b7e08c4104825500620e941d38391078d048e2ac890a81ff162c059847507220d7c31282a3148a08e40da40e98e4a0fea01bc03704f600dc036835907f900de1ac8037038a356409180e8806f00dc522800d04920d6414e82d3059a0a8c0d282a501fe0b9c146802500aa1a542bb8597001204340b3807f02561dac325817f1972049a0bfc5d10f8e13e420f416791a2059c46c4127801a0094305805511c623744678d8b11ae231457588470bea1ccc09d876d12c61ce4113857b06a500de0068359053a0a94151818901fe00940bf81b114fe057c55681b305fa0bfc09382490d2a15dc01b88dd119e235c42f871909f61cb43b5403794fe366c59887550eb61d9c39784df11b200dc460417f86b2302207fc1c906b20a8c07f8aad171e08e40f7804f0096))) (q (q (ReplayFast.packedGroup 6 0x40437f812f066e0cb402b847308e20c142888a2e809f140428984548097013c025845482a31404011408186be07da00ac025002a02040fe80f19532001a040c18502a211c40f38437041a01fc2f5801505ce08c42a282f5055e02041e4852b14920df40b986ff07420c643b589630e0a03c420741738b0217ac288855d08ca2a7a040c2f508e210dc2a785eb041608c42a28173145e29940da83190ef21ddc52486ff0e0a1b3436a8dc106fa1a142078081051e2ca20c2c15108e201fc105820d046215140c283c90a52141c31e81c8830b01fc0a8847103ce10dc2a281850a0e0bd41788a2e830b05440f38437002a0b9c10681b502e711c42a7820b04620bd45178a6506321ddc37f86850b5d054600a8249000d020e041840e82972a9c33a84a90a6214bc2c686d880f71b5c3bc8172802b05441e381c9041611cc19c81e7041a01ec1a981fd09560124371877702960124365854f09560c041058339046224ec0c4848f036a0c2425081930bda15ec35f8099002a0a020a5c1fd041608c423881ff12061b0c0dc407b804a11cc0a881c906020f1c1058339037e302c0f3820d046215140c2814b036a128437983c5092e15ec33a8e030e561afc04c86d7032a064c03d82e902c6080c29681af0a9212dc1ea829909ba0e2c16541af937a06ca0a5c185036e11cc0a881c906020f1c1058339037e302c003820d0462134430d8471035e34142f686751c061ddc35f86d700f60ba4101814b0a9205ca0d7c47302a20724180820b067206fc605820d06ba14c450882e902c636b436b418588e605440e4830104160ce40df8c0b041a09340c18135036a28440b1807b0d7e1b4c6d885ec8307093423983011816082c0d9835d17710546003815116de0d4a0b9c2eb05d2036406b852d03b60a6430a8463059505462398c0b041a15140b9891302a226fc1264173830209340bd8183037e11cc60581e7000e08342a281510a02174c52481fd060a00945d68437073235b4317858b0a520d6a0a8c20b036a04d62508d30802b05cc34c8640800f08340c281b50942054423880250bd600540d98545026a07f43138def148e042c229867b0bb2082c2398a9d1a62093428b8006826b005409a8185035e06cc28a81c9041a00940c28135002a06cc0e381df024e07ce1678d3f0e2d077e0e481070365071e2a7823903ce06d425085eb04621a3436d858b0d1e1b2c17f83190dfe071c6c78126838f082c0f384310bd608c412682af0322255419f834105961a0c22c41af804a079c10681b5094217ac18a858a830b00540d9815108e215140d785011226123c2c884c716060e6410885bf038e06120d7c015036605442388545082a141c2808913091e1644263817b035e2c0c1198d9882a300540d981510a8a05720adc4c9098e1d443b183d10bfa2e742294151841a04d40da84a10bca08e433a87791c3e009204dc227013504e62d58902826b049c0f380150366151409c81350416095c0e481498a2a18da09ac239026a03e40e44135826a19ec0fe413980ca11c42a28015036608e40ae81b5041a04e40c4815b099213dc1038a56827300540d9854502ba04e40da820d0a2a052423885c9047208c40bc84c709920e140bb817b00a2072404580e704ae0974239820b01660a8c19b8cc112062f7c012877708ae10c410a413988e200540d9820d0a8a04e40a8815d87c2244a0a8c5150a8a06d4481877f0ca22ed415281510166177c14f4151878e293415741398a2a0cdc17a80b30bbe0a8a09ac5f10b963534096c25708e600dc10540f9859e1042070c323148d032612b820a8147172422d8aa30c1900560a8813903ce083405184710bca12ac1a9854b0a92126c11c823102ba032412b825b04ba082c07087790eee1dfc38286c30e6a194400a827104da02641ea848906da0aa414c85110d5a07cc29c83b10049005611c80150862009200ac2390836103c0e284bb002a039613a82bb0499038613585e50462240c532811d130e184410981df036a160409a845b05321a1c21f812d01320c4c07080f90dc503262a2820d09560d4c05181e7027211cc23881c91362039411a8127091a02342a289b1085e12ac11c82cf05b20324105824d126e0a1c3bc89dd00490a1e3828773081e12d453481b50a1629b20efc5e514ca16040ef423588e60724191820d08e2179411a8287059e049a143c0d5085e11c411c820b004a116c55189dc81cb04e423984ab06a615144d8832301460a14195818701ca08d617d8cfb01d9077e08e898705dd061e03480ed00a505762398471041a0cdc17a8127030e072419182cf168a0a140ae8064830f0d1c1a283370bca08e4118825b04ba02cc5fd8b1705460934152818902da077c2bf845f0c1a1de43bb87050d861cd40c384430132005420741df82da02e4165836b0caa0dfc0078e5314fa06d20c3c2a905321ab41b181df075a24aa050c323168a2614050828705160b340c34151814611c411a81b5027208342f2854b093619d43bc890308e208e410681b50792207422f84610936179436d872b0cea1cdc1728343068a0bbc16f86a90dee0ecc0ef815100060e343ab43b385de1ba42f2849b12560ecc00183770f221d5c27d819685cb08e422d881c846b083405184710bca126c11c802508b6142c1ca8a8b141615dc17a8a4e825b) (ReplayFast.packedGroup 6 0x174427b824f1442373c3bc86c30cea13542648da1112d093e2bb821c814f302c3aa8753014e1b044af85171b9e13246658b1b1a45029e6058a810eaa1d4c127895f11f6172c28f8dcf130e359c1498abf19961cf4000815505be346405384a7071d094e11a8a991502094c4418887110a13e43c4890307121de432585d1188601041574253846a009454c8b6f142a0f1c53f8c0b1502093c2a085d1083a08840d086db13ca2bcc18086cb0eee1afc231846504ee373c04884ce849f302c3aa875312be373c5fb8cca846b2a646058a810c6a08d444688e1113e094c12788d284a70acc24d802b1c0602940c4850b072a37a42368e2a846b18d411a824f8ace1404120c763149108d65b784b1142a0f1c60582350ba213dc12786c10ba213dc6058241083a1b6c4eb825310820e54705882c84a7126c25785091131093e50a83c70d961ddc14989671b9d0906452823d80fa08ee03a8852846b302c3a9895f1bba373a119ca9d0ad908865e7886e83c716242ad86350b3e078c3d28609064e10146f8850d0481085e5b783c6842b22a424d88a480c3018438b8571070a364a109c275030908464538203883a210a014c031005107de2f385d114ba1d543ad875308c61194379872f12be096c3fc8cd5032d07c613a824c83d7214413a883883cb061413a8af083bb077442141df8bce118c1ec842883bb09d442d41db82da15a20e9c371101a0dba07ec2310e461b045c5827909da1fc41b540cb8ea615dc5334067864603f4033806503d6032a0e3c2b3152103f619180fc80cf3854032806703d616820d7c5e90bf5028661e80a083070e5c20981828073096c01c40d98bde036419d41a78ca208820d0c895170e13e44288075112d062e1c4822c830f27044404185859233f20b0c16118e2230a0c1ccc106cd05ee46488bf1102215c449818b00f905ce46188c91c5a044c440416188b6150a0a8c3cb0771052e1638862827f179c22d8a5c827317ac2938015046214d421385368257115c4ef407b867a179430a807b0eee076439a8d7a808f04ac0238e53036904ae02381b50f4a15bc227863502561404487412b827e011c0da80250f4a15bc31a85e50256079c0df852706ba279435f86750e6e06cc1058473002a08c41358139078e251c0a5857719320434170414b8ade18d42de8253030504fe3d2856f0c6a0c9209cc4f70a1a1c8412640478af2128401281e70f4a07c421785e50a4e005411881390cea1b5c39b85351af60ec454c8473067a01ec0ee8465008d04e63d2856f0c6a0c943d2847304b204ae0e483290c05011e239820d002a14dc0ed853504620b841d7804706062bfc1b5411f856214fa078c437141103b61a78585032a0f32040cb73071d01b6018851d074d01ae4458037113901a61518417023e019202bc51d009f2a240324015809e001c2a28b7b06a6015c2a2812b0a8a001c00a804f00da08345bd81fd0a9e15340da806502c6038c238817b0392079c1eb823101e21b0c47481c50166371a02bc06d000e0054071847107921514034863503fa0204004813f0a2a07f40718471099203b409c8473030e30bc10b805700d504fe0718471065a04fa040c63503fa038c238808106aa04fe09c8472810318d40fe80e3027e11c2034c06d000e005407184710792013c10685450c0207f40408069027f04e423980e780ca079464281a70fea02cc0734139860a292c3bb8767004a24740f3406980d2038c23885e5066e0d5430784730eee01240e4823b00c9020604080e38c5e2c84625835f1b6d026e236849080db394c00a406b80d60cbc19a832d01c5015e13f829c809f001c0368635009e005402b810080f7179419e86150eee1b541d481a080af015c003406d800e013c1ff80150a8a0d4c03d806d0b26140452f85bf0422095203dc20d036a128403d8471079207f42a6854f06a6001c02783ff07ae0054118854503ce03c4012842f06b6145423885e507ae01b402586750136006c12a85bf07e60e941cf8033070a0b3c6ad409b83fa11c464a85e503920bc45d9825d04b60d64517876d08ca0d1439c809b06d60ec429c410180d6371c059829681e31dac3bc813880f7001c02783ff00da00542a2862f090e165c1a989b50b76145c02581d2809f001c02780578906121422b842f041a08c42a2802508d6395c23685eb08e201ec3d281f1049e17042e28577193206d425085150366152402b407b8a8a30942388015041a0d4c0fe8151036a0f24554835b0eee0be411e8afc80af03c4239833d034228da027c42f002a001c10682310a8a013c1a981b3090e18d401285490a9611c42f58a9916de180c23981c905fe0cf412c814b00f5013e00a80070a8a013c02b8e530c6a121c040c5a70439015e00a800700d21e9431a854500ae02cc0328595082e34741cc8c2480af18d414b404f802a10bc003804f00120544040847107920d6c196858f00ad039e0b08a3904f5015e004806503ca32742458a4302c232ea027c0070a8a00540fe842f041a01a405a804f00ae11541e880e70c5e0d7c31040e7836a07f4106847107920d6c19682a3053a062407387a10ed61dcc61c84f70bbd039e17882cd0a42133202bc10d085e08c4073813f02021bfc097832d06c211cc23885111929013e00a80b5021a001c0fe842f041a08c402780e7027e)) (q (ReplayFast.packedGroup 6 0x2f2a006c51501a5001e451887d114e15041a182b30eaa1d4c3af895f11f619444478cc90bd21b14549834b17820f8c00082cb00d10016016800d0956159c06a8231047211c40f38007041a17940ae8127036a0f24250802508b610c470f804700f620743bc87770efa09d405187050daa1cd438e8061011210a41d484df0a6e07241d88157007200141fc8689081e01dc02c80de81ab00342b3802d004a035409382c118d607a4059815d00c2100c06c841910ae38b4460821709fa1d6c651872f08ae37ac3c840d99146214c69088a709fa04fa06ac025001a159c0168127058231ac0ae80d50bce10644408e2d11820d0c089860f094213f43bc88570cea293412b859c81ab0b042f3812702ba31ac4518d21114e30dc43e845b022613f44298a4d15e61672050c8a313ba21f2039c4fd10a501a609d86b103a50036016800d000e08341ae81b3004a049c016823908e2116c0238275049a394c0da84fb00d2387c0e480e90ef101a661e8079066e062450c8164808f00b411c81e7086211c422d85e504620bd4105816515ea2bcc3bb877d08e6072436a87350dfa370438e8323075210ac21480d507620ebc17d83f903ae01dc2c08536801b00b4160802d188e0284016800d004a179c0348419014200b403e8101008d01a603e806910a601cc0f4887c81430094016800d18d600b43a9895f1552028420c88c10bce00b43a9895f0c1a27042bb80d9110102863a9895f0bce183455489c10aee229c06c887c80d322a445288a71a4213e46518113058e01a443e407393821de4325823c801b00b401285e708b6118c23288c3117e01cc4608e2d09f205cc08980470eaa1d6c3a986f30e5e257c61c890302c233540c48153066e065c15180a10019011e45f88c109f201f40234073804a116c01688bf1146230c2f380f300e62204095875312be292c3078893066e01940d5818306ce02d4613412b883a01f4095883e80e722fc08984f709fe01cc42b40f388b622fc23284630bce15dc2c082c305be1be406c80f3110104ae13a885681e7134445187a701e601f4080c07510ad03ce24d87550eba1b6c00f837f07620e0c33940d9872a2832053c2f514c901a60f48852808f05cc0f48856805b029c034847103ce011c0c68b6f036607240dd81b509322a6423981af04b20c0401685cd049a1b1c13a87430389011e03481e708e218d4106804701b206d41e48025153211cc095820d09420cf42f28015046201ec52786150872099413387770e6a04e2034c0a700d22dbc0c680f311a622bc43c841d1ca62a6442588db113e009413a85ef026503ce0538069020207dc20e818d16de03cc0e581d9036e0afc2e881dd04ea13e442040f3814e01a408081f7153200940d7841d031a2dbc2ad85270c6a1d543ad87530ebe192c36086bd0e5e257c328851f0342335438782ef0d5203cc15f81eb067a078a0f5c6c112a61c8c0d7841d112a13e424c81eb0db605b4109c7f10c9903ce0d7847910ce331c19e81e5080e15dc15580f283b308840ec41f7837601a20f1c25906022ddc32d41a19912225c43885870c1e088c67a4101831a2dbc43482bf114a040445386ed09f217443aa8a991a0a223a080c18d114a2dbc43481e31b5e2c944474069814e18d403488af0342159c20e8e530202212a0d0c06911a6036446d8a991816227c5b781a110f104ce01688628203101c28a821d0166171470d8dc7062101a631a80690ace0094053813315322dbc12781f709ee101c10e85c51c3608dc0048e57020107de0fb85d1042631520fbc75b0ea61cbc4af8a4b051a226444b88671996240c3fc82bf066e06240fb82a3001b02cc0064217858e0a22099c5010c6a159c12040699532009406c80a716de04cc0348b31083a053427c816b108105360b5884280d3179c53f841d029a07643aa806910e6341444c41d98396084c2e840698af21d6c3a9872f12be1e443078a4b07120cdc41c80b300d1053646a88710902225c6ce85d08267229445388691a4213e415f8a531991036e27c878881b3394c053c0a708e20bd406c818d04162dbc0e48257078e149c0f381b3037606d424c8a9908e606bc18080250cea173470e802b0266125c36b86c7032a0b4c1748a7b01b602ac0a686ab0d01036605384710c6a08340238d45014e0d74238820d0bca005410582f503ce08c454c8473037e009436d89e50b9a19d436586bf0d5e1cdc5b781c9078e0c044a38c5101b21d0c17080db01f715fc26740a7814e2dbc0ec8025031a03ec46d887911a62a6444f85ef034300b410b8862831b2dbc2ad86351532253c0c68a9d14a903ee0ec80250bce029c5b783c70ab6149c31a8a991502285407d82331106221424c89e481f70f1c37087531b36174411081a101f633d2119c5e712be23ec0c98dcf1ace0a4c26d84d909ae0a420ecc0a70377156c2c4853f031b18d440a818d0c61064e4af88fb0a3e06ea053ca991502302c11a8025014e22bc44688e1113e236c159825f026a12844f285cd10c6380c01586bf0d5e064c10b84ab16de21e4180865b01b21d0c2bd82e902b20764121867c842f22bc31a841d080e148c42580410062002c1d38387126e08ca053c2351532302c54080a7110e221425089030ef219d45b78a14814f094c10b8567046a009454c8c0b150218d45b78a15014e) (ReplayFast.packedGroup 6 0x125444e810504b2107422a800d10920f444308031060d01f600283f08087001402188d111a600ac46587ab00fa028c598841d1082022c365816b0c76220a051c2bf0ba21d54045c767000a23447198024808700b403e802b080e028c05c80a5008613dc59884f909fe00c40a688db0f5e02ac1d388850d860df414082a7096e12bc6c14043805601f405180a5057e022c46d8499005a17443aa87230ece2e2c5c680430db6095c12e888d0a3609d45cd84c0811700b415f802b0ba21d543ad87530c961c8c3b3872f12be25645c68067011602ae05c885b029a1b2444240a5800a239c46c802d093213e415f85d10eaa1d6c3a9872317161cbc4af86db005a126412380a50a3e0092052c257014a06dc0c58040814b001424c87bb10c231b410940a380fa00ac6528055014613e410140a3830a00b42e887550eb61d4c32587230ece1cbc4af8959171a1074421808b8932091c66c862c80fb0014016886f10f200ac110887110ee1e4c03e83c710ca174407687550ea61d9c66c895f004a24745e882050742021e16d829880fb001443882211a2e21e4437879310ee2c7c012827503ca00b421b85d10e621d543ad87530aa61d9c397895f048e147c1d0866880e30c2c2f68d2880cf00b427f816d05da1d5439187670d822e2c5c68043098a09e414c851b093900ae01580619c16142c64c81a880572d5c002802b03ce07240e2809708e207f41188e53004e082a015c02b00c22ccc00288ad114a085403f8811047501865998b79005a00ac02a807f083a12c4422802504ae126c0784055800a336a016c00500a900ae58f8868801b05b427f849b0ca5001e11f852100f10016006802b000a291c6f7810b000e114c1fa8a9c80570014003801d004a0034015823103ce08e4218805f0cf60fd4106835d041611cc50a833906022d5c01683ed0dc611f44fb402d836a082c12b86f28057001433d800500be0014003801d001a013412b802518d617ac0158a7f0db61d54051402b800e0034002801d004a31ac02685eb00ea00ac20c88bf10ae126c5dc83f5060234e2015c00d000a009463585eb00ce0fd469c400d800a121c0028629153211ac1794007800a017c0038005005615cc0938071036a293412680610416009410685eb026a0034239402b800a00ac002805f000e0014012820d0bd601f401681c316de049c01882d90c4e301c5ac808708a501f600283950b2229840a28064800f0014003802b8056119c093402b890e0012003c00500be0014012802b0ae6049c0268a4d00e201f469c833904be022c20c80070d963502045c8a711fe214a03ec0e1000901c6038838512f21132015c005004a2dbc0938c6b009a17ac159807d14fe00b469c833904be022c20c802b1c3a02940c48bf30a460b64018862703a2033c06882830ac9022e0938005114e23fc3138853180e249416c803116b20144043c3d1060d00b65b7802c80fb0acc002802518d617ac0168d3900ce106445f849b1c3a06244f0406784be01d44528853093607b403e402d824e00360e08004800f230c44088c11126097c3794005805a00142ad8025000e0034043823908e2079c0e4845b083607140598b3304ea06d4045824d08e60aec0558067036502ae118816d01561de43bb87250ad102ae27d816d0bce063c28f86110e1e143c16d833701fa1954151869f001e1a8a043c00d000e0094002855b005a0b040f48b33011634e404380678a2a056c03340878bce049c05981e91a0e100c59881cb0eaa1d6c3a9872312fa257c4ac851f010e116c4b58419027e08bc19b8869114a214c453858305be0a8c32c8189001e30a2043c723114621b445f885703b62302033c6071ac20c9a006c007004a00142ad802d001a08e4238845b0bce049c03c8c3d03120cdc5998275036a1c5c12680610c22057c0d98779023e14fc27d87731401003601682c1000e00b400682c703d231a2006c007000a00b409381e9059e02cc61e80791ca627343cc8dfd00c234e40af8d9b01961682003c025005a00341e38007046208e423881e70416072422d843113ba179c12b841b1b0e2bcc3bb873f02aa1b54214842b06f2021c08b8451008f1a040554007805a0b0400683c7000a001c012855b005a01342ce815d0a2a0d0c12b80470832230447f804f10ad011e12b88a3114e1cfc0278cb4801b011c002800705ce0032023c005000e156c0168d3909ea04941f74007804a00142ad802d00ce011c2f78007047211c40f381b30416116c218874f15ea034c3bb4007996e0b04003807b85660132003c2e70a4e0134599825f000e01ec119875280cf019c11c847103ce06cc10581c913ba116c21885e70eee2bcc069c6d505622cd421440678582179c033804d166627043bc864b014701ec2a04067878e149c22d88a3117e2204436825700ce2ccc03d40678686179c3aa87530db612640c94047804a00140168047047211c40f3820b08e6116c21885e713ba0c8c3bb86d5024610aa023c02d1a7200b41608047000a0094016806700d207bc3bc407b98ae106445f84f9118101a62f380a10832061a023c02d058200141358025005a179c22d846308ca1e9c45188bf11020acc1a18067118213e424c85d101da1d543a9875f05de0b7c39186fd0db623ec32886970cfe007c1bf8d0717fa13040558bb51672)))) (q (q (ReplayFast.packedGroup 6 0x2ed4481803e82bb225c10b885082071ea40818492812700340f28093021611c411c80250866116c178818d0aee2d9a049c00d03ca140426884ab02ba21b407087a7119200944518e330ed61dc436186511416024c44041a18aee288a0aec1a103ca003401282c116ce05742bb8545144507960f2810b08e208e407780150792288c01241e58582079400684ab03f607f4460886d01c2215c18a84fd00e2062a0fec00d0956079420c81fa82db06ac0b641fb90d203cc3cf88a3114e214c18a821709fa1d543a9875f03161d9c4af8651088e111423d847f02722aa450d803e83cb079408584710472079c22080ef083600541e481c5138e0cdc5fd82f483cb0b040f288c110da1e9c07081e90abe22020f2c41903d221a4079879f114e0c5443e834305ba079421a84d70315068620c80f2832711941f2402d805a0682078c02d032503b601680ec810300b4078404b805a0202002c005009505ee016817a83ef00b41f341f1805a162a0f7c02d0b4903be00280ee83db00141044037800a00da0f5c00506e90006016800083cb00b425e41e3805a12ca0eec02d0e61076e01683c483b300b424f41d7805a25ca0e8c02d07bd072e0168d30838700b44b141c1805a1aca0ddc02d048d063e016818e837300b466a41af800a2b8a0d5c0051b0906a601684a2834f00141ad418d800a0d620c5c02d12e906260028474830f00b46e74185805a2d8a0c1c02d1af505ce0168d7082df00b43a3416d800a0bf20b4c005189d059600282b482c30014639415f800a0cca0adc02d0b0d05560168b2882a700b41d04145805a140a09fc02d0df904f60168350827700b42154139805a23da09ac02d130d04ce0168674825b00b436d412b805a1f6a092c00508a9048e01689c0823f00143dd411d805a183208bc02d0c1d045601682ea8227001446f410f800a222a085c00503f90406002887681fb001442440f3800a22b2074c00511b1038600288c681bf001447340d9805a0ba206ac0050ae9034e00288d081a300b42f940cf805a14da065c02d0a69032601685f4816f001443040ad800a2272055c55303f5029e32380c11855010e01684f90ba21d4c4af875b0e5e010c3aa8cd909321c8c3b380a50ebe19440538115068e1d1c16a81d2814f00b427c8499048e010c00b805b06321ae46798974814b00b42a985f5040212fa051c02d09f217443a9895f0eb61cbc3aa80a3061e2b02051c02d0ece0c3427c8499048e336433484e31251027601685d10ea6257c16d829906322b0204bc02d04b21c1a035c02d000a237c3aa87530db617b412b806a81270d0c0dc406780fe15142c4853f0a16101c03385bf0b6e2c1a01dc03b02d2092c1f4827d06e6097409e86790139019e203850b0b75017601689c8802f00b4087400d800a00b4006801703fa07240f380ef002a0d7402e8025013203c202ec005002e003411c81fd0392079c22085610ed6106c0e2876512be1c94077820d002a06cc238805d036a0f241fd81f1014d017600b800d0392079c285805d1416032202ec005005a07f411c8441166600541ae8a08802f100c002802d001a005c4518869114a22b403388af004a017c5ab843300fe01744534067800a00b445688a30f3e019c45384f90ba21d543ad87530ece1cbc4af8b8d0ac62f5c08e866880cf001401688ad11461e7c03a8e5316660094429804d1152081c21984ff016d005e0068b5d000a00b40068b410832231c18a8017119200945ab8437118213e44ba4017800a10643d388c700ce215c03a81e91182013424c82570032009a006c017078e00340e482bb057a09340b581c48057001401681fd098623c42fa4017805600340d98017000a00b40e4805f013200540fe81b509320bc44f385f4802f00ac00681b3036a12640f38017000a00b40e481fd05e200644bd8276803300b420589e70ac1005e002802d005600340f381c9036607f4118825d0032024c1bf8381081a12d425c82f10bea268c00b4093801a00ac0da81b3003213ec12681c904ae082c0498275000a00b40f381c903fa071404b82f10bea1dac38280aa812706d427d824d04ae082c25b8275000a079c0fe81c500e2025c4748965081d00660e4825d04b6079c118847901460dfc1b18709003202e42114019805a00140da8471014a08c40f3837f00721ad4204840d04ba07f40e2809302da05bc13780190bf21dc409b81a68127097412d89390e4e1b1c13e80930636146a052c00504b609740f38409081a07f42a984bb0a360c7413e86c3014902ae038840e814707240f380a308e200140f381fd00e2103c38280a58ed62eca051c02d000a07f4205827304e227443b585f68133001412c812c811711244e24087805a0c74225809916c501c621b8024808700b42c2822a801b001400688a50056229c27c88ad10d2101c0218071115e18bc2ec8dd3111e10bc1ed407189f217443a9895f0eb61cbc3aa8025000a00b44568a330f3e1d9c5c68cd907ce021a021c2bf10d10036002802d0056010c012805f14fe0034468807f01e2001400e8d8104b200dc44a400d800a010c02f800d00fe009421b8407005629fc317801d083a11ac2ec89df092a012c3a08071125e050464f807d815a30940044071805a21140388838801b00b40028407008618bc02f801d11be01f423585d913be) (q (ReplayFast.packedGroup 6 0xdc00e802501fe1d540ae85d1191e13f40148856809703cc01dc41901c100a61858433083201cc0c54011801a0044280809300270184203839500ea3072008c025001a004c008810b039211c41788029007315646b0806505c60edc10c4029836a08c4085820d002a0f2425081390eda1d9439c895f0306137c065851f1552240c11383b1084a0b7c01c89e8804f1dd408e401989421d543a987670e6a257c53b80cb084a2aa2008c02501260034008801911b6037c43c831501be101c28a88af086e062c20e84fd109600a443140198022004c049800d080e1454013821100520062013c093001a145420380110026009c01d8019009605b201dc0f300520152013c093001a145420380110026009c01d80190cba012e13d802c807721a40148b1e804f024c00680110026009418a8027003209ec0168057086e062c019c41d010d00b605a83570539006628a840708da05040588491082e00140f5801900a60e6c3a884ca804f14542038029005a009c019841d0f16157c41b4033862a20ec3cf887d05ba0d0c26b80bb13d5009e18a85d1031610dc013402d816a0d5c0ce402988da050405880310922001400cc40119de0332008c01111b6037c43c8315004a024c00688af086e38cc20e818b0ed6212c27e86c310c600ec0b588e1111a062425082570031004600982e7004a00443c9810110e221a421b8029109a13f410b818b03ae1d543a9831706321c0c36a895f03721c3c28f809d05de0f041de868702aa103a014c093001a004443488710076348c4398b1f09420094049800d10d2040421b8793080e05ac020806d10ca26641c4837d139e34ec51780f5138e1de41318261062e19041c7828f06f50046049800d0a2a101c009802500220844016827b00660e941c88009009605b402b8029083a1744043c4fd1065015e3cf82f680971d84032402d805a012602a80f2805b00ec0168437083a21143c583150af2157c5178837066e039c024402d807620ec4548315005a21f41a180bb139d00b601d802d0093101c0048e5705ae0e4402b85a902a20fda01dc515080e15640fe8e07044a14f42df800907d607341d240278f3e1d543a9875f0ece257c32881f70ac204e40dc82db085e10ec2a286ff053222a450d82250262395c24840118126003400980250022009c3d780e9114e216c21b866300762212013c00d012600940088013004e00ec0b64027801a024c01280110172004c23c80270052174427e878f0abe213c01dc0b31b8e0024016c35501cd00a621b87550ece1582013c79f10a60c5427e821703161d543a9875f08761b044af86510372147c01d809c802302e428a8407036e05ac02083890722002410d8029002223543d780e9114e32844428437062a07fc12b8027038628bc3668091022203ea008c0110356043c089890304ae12840998778802300b421b8049002205cc3cb40499c6607ec2af876b0eca12843b9813312be1d5c12d870f0a3e065a016c79f0abe21f2014c5590449004e0498479002607240f284708027004c01280930052236c06f8879113e385c64880490eaa085c43188af029e10dc0a080b10062059c0c24029805a0404014830104b20584074811f0026024c079841d02f203f4236836d06de0504058809709fa02dc13a803106ca0334557812e805b00a40128093192200b419e800d080e14544348437123a32543b88577170619442ac87d306d900b60148013021a00940498c9108f2029c02580490eee1b8c12c8c91114e3224016843703e2292c2998a96809701243bb825906961c3c15b870d084210dc48e81850ed61dbc008804a8053009404981ad10cd004e0098473012607240da847108f2021c0f34013801a050c21780250026236c06f8879113e385c457830b127a07c40b184a103fa2382009c093001a14540a18013023e040407480ad01e609640b0830102f20dbc1b6841d0262091407e809709fa02dc0208031072210040048125021200a40cd8177039d025e12c85d103c21d543a980911a0a06a44af84a507f20512009c093028610bc012801310e2219c4348c911926062c64a876b09fa134c099884d083a28540b588348027003423c81ad04b201241858a41127a06143bb876b0eca1dbc0b180130da607f42a18465014e118c02588a711aa32240f88c950a66025a025c0490eee0d2c02582de814f02e420e80a680971bac33f830b04b20564210866503e2129402541fd8a2a26e20d6c2010e2106363b3895f0ca206345dd41438126101c012814310f204044338869192210dc19e8a2d03fa070a0a1c093004a050c0a7800d0e2209640d68c91009208443aa85d1014e10dc0f884d31929029e02486e304b21e7c41d833d014d050e04980250286236c06f889f1c2e22bc6488049086e07c41ed86cb09aa13f45e2886302d622320a1c00d012600941008143035b096428a840701d20584180817919ea0dbc12281310922115c40e81130ab2381c0d641798dca1b84325813312be17442698a4a8287024c012800d040201243bb814308ae2ae20a1c515080e12440a187a900ca05e43a44201815a225c3cd888f192210dc0c5855f09fa21ec0b5885083fb115c71741fb8f66157c44341e5836a079c2398087821601243bb86e30616096411880870c660cf4525805d06de04d42c28518831b) (ReplayFast.packedGroup 6 0x115c232842d0ee608b41c48417016a38c452c408589f20b2442040838592210a00ec00103d2007401dc2c7016d00760f480010296009402b80011a7228b4163845b10ad004e107800c80030074000850b01e6004c01d4057886e015a00ec00d0002067c0008061003901f66ae800c80c700342038a4d05b200c40be83a707a60352004c00d080e142c16c803114e206640318c9903ea002202ac00d034a0b342b5401d80022d5c006801d150200042858395166601540cf800d1ac2142c6ae8051072a275c41684f10162027c2ef841713b2151422b82ff1af20b0202ac0010fd21d944af8025058234e468388ed0e9e05ea00ece530001001606b843906061e1a000c00100aa0072000c00501d201f405b801d0002017c08984a1015a18fc0e5810e80fb0074000805d001a293400e800100e318bc2038523006238e41d3846f1ca901ae233800c803b012c002c01d000a015602e8000803b049c002c00d0002001400e805509ee29340354055803a0014000805f001a0004012806d191e293427e885110ba213c182825f00a9007600e800100ba0074093406f959a0032036c0f900190076006800500021454526801d00d7101c317846b1ba625a41e78105024900760068005149a145400680250ba21d543b381ed0ea623ec0f98d410832344469c40058002017c00e800500bb11ac317806a800b000402f801d0c5e24bc317846b193e11ac317805f080e277c4b480050e82050403e401d804a007462384f9191d007603f85d103ae1d542198767018a224a000c00d004a007406f8161015a03a4000805d021e059412f89bb02d2044c602818680bb037c074803d016e085c3a9895f1206044c01fc5590292003201ec5170105007600680250002007446d889f060a00f44468a8104be23fc43189bb11c212840f888ae807b22bc21b83db09ee13f40418862803b00940368a81003a225c442830504be229c21b891d03e232543b286d301e214cc095401d80da2a04012800100ba0c1401e801d0ba200fc3b2891d10fa22a412f8d3a807b003418284ab0a4e26ec01e8217109e214c12f891d04661d9202ec00100de06dc02e406d801a0094000806d112e229c21b83db09ee107404181f3108501b6012800100e201b400e85d1042e13dc0418ca910a610dc64a4083820e0032022cdc7008901b60068001111e01bc0c08c610a2e0eec6f6401d867a1d543a9875f003a1d9c4af8651177625fc387890300da0d2c5da83c304a101c60068025000212ac2938559137601bc01e85d1042e13dc42984c9083a001c419403d867a0c143aa875f003a1d9c328891d177625fc3cf803c80df00943cd888f02ba214421b87550ea6192c27e818b03ae1c0c4af831706321c3c28f81b9013a0adc1ee83c10d16020c06e405d801a223c428841d149a20e201fc95f11f6061c48184d71996071c443403d976a0f0c01f401d867a05ba000c06f007a2a0400088cb11a622543d588a5012e13dc5988419117e0034452841d003a2102000c06f007a2a0400088db115e227c446849909f20c1412f81f10ba21d543a9875f02de1c8c3b386bd027e23ec32880a513fe036408a808515d90006006806f007a2a0404380010f5e229c02e84f71662323c049801d80160102000c06f007a021c54084f90ba21d543ad87530e461d9c397895f11f625641868a330002007402e8070810f2a0444b879b10f613e404385d119c6064427987550eb61d4c0b7817f0e5e257c47d801702361552038c87d18f2097c09e81c080df01c401ec0d301d213e424c80f301be02b408f85d10eaa1d6c3a987230e5e257c1a581bb02c200f45fe837f004a01b40ec80eb025900f603980d301d213e42e8875312be240c24c875b0e5e06ec1a5875f0ca21d54381872301e6047c5da802500da0b6c0ec812d05de19dc39d826707f2155c1bf803d077e01ba038c0711196234c44a87ab18ea229404b8b3104ea2de204bc5d107b61d543a9875f02de11240c64071812e236c457889f09f201c41ed4097812e02643d788971912229c02e8b31083a053202ec3050ba20f6c3aa87530ebe05bc224876712be19441868ab914960174335836c8133126427c85d10eb61cbc3a9895f14661d543918767014a256466c809d0049025e02581e91662366c3aa87230ece256404b8099014e34e40518024814f227c0d783da81331f0c62e4097918234546784093860a13e4442884304be024c36586e3161202fc1b740938ece2eec256812c800301b4051870f110631f412f8349104a00040d4822881230c640c54087912e1e6c44f8043112901ce135800c80db0d340c940299556034421b88a2802314140328b67072a27bc2d18a451c5100360068011039200a400881c9001a03941e34029857a071200ec7670ffa2f0400b4011880600360068b57002100360088025003a003402f8099041a06d4250810b05e207c40f3400d80220034317846b005201ae2038297129a04845fc40298022003431785d908d624bc64f874b0bfd0036006801108ee00a409340578866228a02ac4a103e2228c429843309fa062a014c04b005211a446040298052004402f8c6b09420134008801d04ae009418a81f1114610cc2b081330ed5014e3d48acf00a100a6008801d00be09d4014811301d202dc250806b042d00a613a801100be))) (q (q (ReplayFast.packedGroup 6 0x1c3c2c187790eee1dcc36a81df09b9002e0008025000e00140da8001001206dc0e282e70366126423881e7086e002c10581b105ea00442328463003203b42c28195138e045c25a87790e0a1b3405e40198012003421b801305be016c17786b9015602045e8801f0ed61dc41bf87050ca2103c06081d28027002418c801a80230024006843702462c743bc87770efe154c2a8870502661d9c36a813f0ca2098401a815302761ae428d82ad081e1a2c06080dd00b2074a005c0510025001e0008005036a06cc238800708f2002c126818f03ce0094016820b0c7215dc1e48583000202e4008846505be1bac21140118012048c0f787768017002c003c009000206cc2388239004a10cc22d80ef002100160008009001a001c0e281b308e206d4002824d19c613ec239833d060a12640f3808b004a10dc48e81a7145a1dc42c184650ca21912003c001000a006423c8473036611c405c8007001200040da824d031e0cf4182820b055e0c2431c86cb0d9a160c35e86e50346193a003c04d000d0016000801d036a06cc0db81c5004a0024006800103ce11c4239833d060a12640f88437123a099c13281a7145a1dac3b885830b0a11943828651000a0b7c177836b0d3202ac1bf802b081e01a406180c6803b000400481e7003211cc18281b5036612640b581bf03e2009200dc13703850066000847301de005e000800908e200541e48aa0802300040048471041a0f2451a400d800208c2004c10b000300dc014800900920004008801d001200cc0224001802e00340de801109ee000400d801900ce132c046837d007a01042078023083a1c044af8056808300f400b80010036003400884f7115e348414a89c70a8a013a01ec017000206f400c80670082004427b842f00ca2a242708e570205006600884f70002018c02e8052802f004402184f90089004600480210012012400b80110012333401e81b0802f002403a80170022012c01180190049015e0048843108a273c41b40198ba21d543b38703086e0b440a9841d0012210c42285790031005e02b85d1114e22bc3cf8d211152009400b80198ea6257c3ad872f03721a4400c40578022012e01c80008023004400480488023004401bc00900e9005e21e80908023005c01280110012000402f807f006e0ae40ee824900ad008e0048ca6802f00940088009199a008c0c581dd040a366c3aa872312b21d4c4af875b0e5e0c640218045002e329a022c0090421010e0048d008047008c6f940418012049a00bc51f002d0046008802980120082008c1b7001200a40d88c430eaa1c8c4ac80110012107442588410086210a008c009107622bc4528011114d00a60288009002500461648042801f078c16f400980020024124804b000200241248009005200440148041008a007420c800e801b26ec006401b8036003203ccc3d001901d60cf800c80e736ec006407180e619ba037c07304d101a6039817080cf0a2c0064063863e003202ec321001901560ba800c80a30b34006404d859e0032023c2d9001901160048025000200a402b805f006e010447581d70a8a00340a4802980020024124804b00522d5c00440298012017c0008037004a01fc0fc80288083293400640098012000401dc00d0a2a01f46b08adb00a2027c4ec401d90a613f4453400f90ae13f44604009801e034c004803b016e2e1c3a9895f0eaa037c05c801d008206ac0878135004a147c03080e90372126427982b7027e011a00ec04b001f0074004800105ce009402288eb001e1efc469841f09de22bc3aa875b086e1d9c36a872f174a075c0a980670aa202ac46d853b055a1bd424c868b03a204b41bb8118801f018400688eb01722cc46cd80230eaa1d6c3a981dd0e4625f4397895f11f601fc4ac8527001e21644658883043e147c1c9870f06862edc2928bca801f23ac0c582050172147c18c80ab002e195c650885b02b6003c5958116808b0074020c001005b00341678079162e02cc016804480472cc421b843b0f3e214c4528085114e338c0c7809c803b0b040048025003a015c011850b009a0e54599834300fe13ac2bb89c68047015c4758b311b3607740c587550eb61d4c10287230e5e257c4ac80a100d22d7420c846511820c6400b401d801a0004011850b0039008e02b800d059e000458b89cd066e01fc63589c703ba15e4043401d80460d5c0574009801a0004020801d01a60b640188523080e2b44004817d074e0144089833107a6139a020c04b003b002c13a82c1036e007403d84190f4e22fc03a80548013037c13a8009008206ac074838901b5015602188c0803b06dc3cf88a510fa0acc0218075114d000600e8001004301740934001800201540108001054a01ba010c0010042015600e806b11d500860008275003a01c403d401d803a020a004c00d0a1a2b44004879500c50076006801d000201540108ccc803b0074041c001010606c4475800b801a0104291800a810701ec000401d80020a9400e8083000e3332043c2c710b502161638852800f0034003823f187a02cc62f82851cae0da40908129082e027c0af839d024a026a041c00101060b2413a80fc81070004152806f000209d40418085000209d404180250002276c0db828d054a0b2441c884110760cf41828499086e28bc64b81f1145a160c2bc876b04ca) (ReplayFast.packedGroup 4 0x9402f820d002a08e400580050076001a005c003000e01b401040078002002400680070016082c001805f002a06d40d9823903ce0094106843301a21db439c84df0ed61dcc392876500221174009824d09f62ebc6a3800f0fd9004e000800300be005411c8523004a083400580050bb2011c018806500aa0e8c0ea80730b62245c0a3401180120034250808104c6098421980d10eda1ce426f876f0e3a1d9435d876b0ee6151c1d483b107f21bd403b838d0afa0654272400b800601ac003c021000500160008009036a10cc06887650942076a001c001001200940f38437000a0b9c00184ab08e206d4003820d002a0f24250802717a2271c040846508c61dac3b6833705ea0d0c1a287050e7201e416f82b7019e032c0e286f102ae0eac1d8806f011e00bc2074007800600e4002c001000611cc01f801680070004004800d000a0b9c0da81b3093211c400381c5004a002c12684fb19c6063c16281e7086e022c008800306860644009829b05320bbc16d80a91a4d000e0068009093213ec21b801101160b140c78ce30032004c14d829905420bbc34286fb05b611943bc877702661d9c36a813b02320224038800314f20ed200cc00d0012338c24c83470b560bbc16f876b0ee20a6c37b877302660c6409b80950cda022407b80708023)) (q (ReplayFast.packedGroup 1 0x40048025000608e45ab8b3f034211c2001c0090002000c002862f0bb211cc18281b500be0834250801501921d9407181da800b000c01080010006) (ReplayFast.packedGroup 0 0x300ea018400080ef002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457433 : (runProg 6 (evenMask 217) (s2457433,get4 s2457433 0) p2457433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h96 h100 h105 h107 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2457433 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3982,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),(R u100 Z2048 100),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4069,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1307,(R Z2459 u64 64),Z3427⟩,⟨(R u70 Z668 70),(R u32 Z1482 32),(R u120 Z2674 120),Z3707⟩,⟨Z886,Z1710,Z2821,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1118 7),(R u44 (R (R Z2245 u36 36) u43 43) 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z469 u73 73) u106 106),(R (R Z4114 u106 106) u109 109),(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R Z1373 u123 123),(R u57 Z2499 57),Z3510⟩,⟨(R u71 Z720 71),Z1513,(R u120 Z2691 120),Z3775⟩,⟨Z929,(R (R u100 Z1847 100) u108 108),Z2846,(R Z3918 u106 106)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4025,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),Z2341,Z3320⟩,⟨⟨(R u44 Z540 44),Z4141,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1389,(R Z2565 u58 58),Z3564⟩,⟨Z772,(R u32 Z1540 32),(R (R Z2751 u113 113) u125 125),Z3823⟩,⟨Z975,(R u6 Z1924 6),(R u120 Z2909 120),Z3938⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4046,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1231 57),Z2392,Z3376⟩,⟨⟨(R Z606 u5 5),Z4161,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1422 u96 96),(R Z2618 u59 59),Z3614⟩,⟨(R (R Z840 u89 89) u113 113),Z1579,Z2784,Z3866⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),(R u57 Z3111 57),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),(R u44 Z2128 44),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z385 1),Z4074,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1319 u89 89) u122 122),Z2469,Z3445⟩,⟨(R u70 Z677 70),Z1487,(R u120 Z2678 120),Z3725⟩,⟨Z898,Z1746,(R u120 Z2833 120),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1126 7),(R Z2297 u41 41),Z3293⟩,⟨⟨Z480,(R Z4118 u106 106),Z480,Z480⟩,Z1377,(R u57 Z2506 57),Z3519⟩,⟨(R u71 Z729 71),Z1525,Z2701,Z3784⟩,⟨Z937,Z1852,(R u120 Z2887 120),Z3924⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4030,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1168 32),Z2346,Z3328⟩,⟨⟨Z567,Z4146,Z567,Z567⟩,(R u32 Z1394 32),(R (R Z2589 u113 113) u122 122),Z3572⟩,⟨Z792,Z1547,Z2759,Z3835⟩,⟨Z982,(R u70 Z1940 70),(R u57 Z2925 57),Z3945⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4052 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1237,(R u107 Z2413 107),Z3384⟩,⟨(R u6 Z635 6),Z1450,Z2639,Z3620⟩,⟨Z856,(R Z1584 u96 96),(R u120 Z2791 120),Z3875⟩,⟨Z1045,(R u71 Z1994 71),(R u57 Z3118 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3994 u106 106),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u107 (R u105 Z2209 105) 107),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z431,(R Z4081 u109 109),Z431,Z431⟩,Z1336,(R Z2483 u108 108),Z3470⟩,⟨(R u7 Z691 7),(R u32 Z1492 32),(R u100 Z2683 100),Z3735⟩,⟨Z907,(R u107 (R u100 Z1777 100) 107),(R u120 Z2837 120),Z3906⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4014,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1139 71),Z2330,(R u120 Z3301 120)⟩,⟨⟨(R u107 Z507 107),(R Z4132 u109 109),(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 Z1381 32),Z2548,Z3545⟩,⟨Z739,(R Z1530 u96 96),Z2707,Z3792⟩,⟨Z947,Z1869,(R u120 Z2894 120),Z3928⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4034,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u120 Z1196 120),Z2371,Z3339⟩,⟨⟨(R Z578 u108 108),Z4151,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1405,Z2594,Z3579⟩,⟨(R u1 Z804 1),Z1553,Z2770,Z3854⟩,⟨Z1001,(R u70 Z1949 70),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3949⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4057,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1275,Z2418,Z3390⟩,⟨(R u6 Z644 6),Z1462,(R (R Z2644 u113 113) u123 123),Z3635⟩,⟨Z866,(R (R u32 Z1612 32) u64 64),Z2796,Z3879⟩,⟨Z1057,(R u71 Z2002 71),Z3158,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4000,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u44 Z2235 44),Z3246⟩,⟨⟨Z440,Z4085,Z440,Z440⟩,(R Z1347 u59 59),(R u57 Z2490 57),Z3491⟩,⟨(R u7 Z701 7),(R u32 Z1497 32),(R u100 Z2687 100),Z3756⟩,⟨Z921,(R u100 Z1826 100),(R u120 Z2841 120),Z3910⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4018,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z2336,(R Z3313 u96 96)⟩,⟨⟨Z527,(R Z4137 u109 109),Z527,Z527⟩,Z1385,Z2557,Z3550⟩,⟨(R u32 Z755 32),(R u32 Z1535 32),Z2726,Z3806⟩,⟨Z952,(R (R (R Z1903 u69 69) u97 97) u109 109),(R u120 Z2901 120),Z3934⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4041,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1223 57),Z2384,Z3353⟩,⟨⟨Z596,Z4156,Z596,Z596⟩,Z1415,Z2607,Z3595⟩,⟨(R u1 Z811 1),Z1573,(R u120 Z2780 120),Z3861⟩,⟨Z1013,(R u7 Z1971 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4062,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1293 u58 58),Z2435,Z3413⟩,⟨Z656,(R Z1478 u125 125),Z2649,Z3651⟩,⟨Z878,(R u1 Z1659 1),Z2817,Z3883⟩,⟨(R u6 Z1067 6),Z2011,(R Z3183 u58 58),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3983,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1076 6),(R u120 (R u100 Z2049 100) 120),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4070,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1312,Z2463,Z3434⟩,⟨(R u70 Z670 70),(R u32 Z1484 32),Z2675,Z3708⟩,⟨Z889,(R Z1716 u36 36),Z2823,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1120 7),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R Z3261 u125 125)⟩,⟨⟨(R (R Z472 u73 73) u106 106),(R Z4115 u106 106),(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2502 57),Z3512⟩,⟨(R u71 Z723 71),Z1514,(R u120 (R u100 Z2692 100) 120),Z3776⟩,⟨Z931,(R (R u100 Z1849 100) u108 108),Z2849,(R Z3921 u109 109)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4026,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),Z2342,Z3321⟩,⟨⟨(R u44 Z543 44),Z4142,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1390,(R Z2566 u58 58),Z3566⟩,⟨Z778,(R u32 Z1541 32),(R (R Z2752 u113 113) u125 125),Z3824⟩,⟨Z976,(R u6 Z1925 6),(R u120 Z2910 120),Z3942⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4047,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1232 57),Z2396,Z3378⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,(R Z1423 u96 96),(R Z2619 u59 59),Z3615⟩,⟨Z845,(R Z1581 u96 96),Z2787,Z3868⟩,⟨Z1039,(R u7 Z1978 7),(R u57 Z3112 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3987,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u70 Z1089 70),(R u44 Z2130 44),Z3211⟩,⟨⟨(R Z391 u41 41),Z4075,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R Z1320 u89 89) u122 122),Z2470,Z3446⟩,⟨(R u70 Z679 70),Z1488,(R u120 (R u100 Z2679 100) 120),Z3727⟩,⟨Z900,Z1758,(R u120 Z2834 120),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1127 7),(R Z2299 u41 41),(R u120 Z3295 120)⟩,⟨⟨(R Z496 u43 43),(R Z4120 u106 106),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1378,Z2541,Z3522⟩,⟨(R u71 Z730 71),Z1526,Z2703,Z3786⟩,⟨Z939,Z1860,(R u120 Z2888 120),Z3925⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4031,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1174 32),Z2348,Z3333⟩,⟨⟨Z574,Z4147,Z574,Z574⟩,Z1395,(R (R Z2591 u113 113) u122 122),Z3574⟩,⟨(R u1 Z795 1),Z1549,Z2760,Z3837⟩,⟨Z986,(R u70 Z1941 70),(R u57 Z2927 57),Z3946⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4054 u109 109),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,(R u107 Z2414 107),Z3385⟩,⟨(R u6 Z638 6),Z1451,(R (R Z2641 u113 113) u123 123),Z3625⟩,⟨Z858,(R Z1585 u96 96),(R u120 Z2792 120),Z3876⟩,⟨Z1048,(R u71 Z1997 71),(R u57 Z3122 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3997 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R u107 (R u105 Z2211 105) 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z433,Z4082,Z433,Z433⟩,(R Z1344 u59 59),(R Z2484 u108 108),Z3472⟩,⟨(R u7 Z694 7),(R u32 Z1493 32),(R u120 Z2684 120),Z3737⟩,⟨Z913,(R u100 Z1778 100),(R u120 Z2838 120),Z3907⟩⟩,⟨⟨⟨Z188,Z4015,Z188,Z188⟩,(R u71 Z1142 71),Z2332,Z3302⟩,⟨⟨(R u107 Z510 107),(R Z4133 u109 109),(R u107 Z510 107),(R u107 Z510 107)⟩,(R u32 Z1382 32),Z2551,Z3546⟩,⟨(R u32 Z745 32),(R Z1531 u96 96),Z2713,Z3801⟩,⟨Z949,(R Z1874 u5 5),(R u120 Z2896 120),Z3929⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4037 u106 106),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u120 Z1202 120),(R (R Z2377 u106 106) u109 109),Z3341⟩,⟨⟨(R Z579 u108 108),Z4152,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1409,Z2595,Z3589⟩,⟨(R u1 Z806 1),Z1560,Z2771,Z3858⟩,⟨Z1002,(R u70 Z1950 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4058,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1277,(R u107 Z2425 107),Z3408⟩,⟨(R u6 Z647 6),(R Z1475 u89 89),(R Z2645 u123 123),Z3641⟩,⟨Z868,(R (R u32 Z1613 32) u64 64),Z2797,Z3880⟩,⟨(R u6 Z1060 6),(R u71 Z2003 71),(R (R Z3179 u58 58) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4001,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,(R u44 Z2236 44),Z3247⟩,⟨⟨Z442,Z4087,Z442,Z442⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2493 57),Z3498⟩,⟨(R u7 Z704 7),Z1499,Z2688,Z3757⟩,⟨Z925,(R u100 Z1829 100),Z2843,Z3911⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4021 u106 106),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),Z2337,Z3317⟩,⟨⟨Z528,(R Z4138 u109 109),Z528,Z528⟩,(R u32 Z1386 32),Z2560,Z3557⟩,⟨(R u32 Z758 32),(R u32 Z1537 32),Z2729,Z3810⟩,⟨Z964,(R u6 Z1912 6),(R u120 Z2906 120),Z3935⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4042,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1225 57),Z2385,Z3372⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,Z1416,Z2613,Z3596⟩,⟨(R u65 Z821 65),Z1575,(R u120 Z2781 120),Z3862⟩,⟨Z1019,(R u7 Z1973 7),(R (R Z3104 u108 108) u122 122),(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4063,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1294 u58 58),(R u44 Z2436 44),Z3415⟩,⟨(R u70 Z661 70),(R (R Z1479 u89 89) u125 125),Z2651,Z3661⟩,⟨Z880,(R Z1661 u41 41),Z2818,Z3884⟩,⟨(R u6 Z1069 6),(R (R Z2034 u36 36) u56 56),(R (R Z3184 u58 58) u64 64),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1077 6),(R u120 Z2051 120),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z376 1),Z4071,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1317 u89 89) u122 122),Z2464,Z3441⟩,⟨(R u70 Z674 70),(R u32 Z1485 32),(R u100 Z2676 100),Z3710⟩,⟨Z892,(R u100 Z1731 100),Z2824,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1122 7),Z2278,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z474,(R Z4116 u106 106),Z474,Z474⟩,Z1375,(R u57 Z2503 57),Z3515⟩,⟨(R u71 Z726 71),Z1516,(R u100 Z2693 100),Z3778⟩,⟨Z933,(R (R u100 Z1850 100) u108 108),Z2850,(R Z3922 u109 109)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4027,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,Z2343,Z3323⟩,⟨⟨Z548,Z4144,Z548,Z548⟩,(R u32 Z1392 32),(R Z2567 u58 58),Z3569⟩,⟨(R Z786 u96 96),(R u32 Z1543 32),Z2753,Z3830⟩,⟨Z977,(R u70 Z1935 70),(R u120 Z2911 120),Z3943⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4048,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1234 57),Z2398,Z3380⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4166,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R Z1427 u96 96),(R Z2620 u59 59),Z3616⟩,⟨Z847,(R Z1582 u96 96),Z2788,Z3873⟩,⟨Z1041,(R u71 Z1988 71),(R u57 Z3116 57),Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,(R u70 Z1091 70),(R u44 Z2132 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z421,Z4076,Z421,Z421⟩,Z1322,Z2471,Z3452⟩,⟨Z686,Z1490,(R u120 Z2680 120),Z3729⟩,⟨Z902,(R (R Z1768 u36 36) u43 43),(R u120 Z2835 120),Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1129 7),(R Z2301 u41 41),Z3296⟩,⟨⟨(R Z499 u43 43),(R Z4121 u106 106),(R Z499 u43 43),(R Z499 u43 43)⟩,Z1379,Z2542,Z3524⟩,⟨(R u71 Z732 71),(R Z1528 u96 96),Z2704,Z3787⟩,⟨Z942,Z1864,(R u120 Z2890 120),Z3926⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4032,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1186 u56 56),Z2351,Z3335⟩,⟨⟨(R Z575 u108 108),Z4148,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1403,(R (R Z2592 u113 113) u122 122),Z3575⟩,⟨(R u1 Z798 1),Z1550,Z2761,Z3840⟩,⟨Z989,(R u70 Z1944 70),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3947⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4055,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1272,(R u107 Z2415 107),Z3386⟩,⟨(R u6 Z641 6),Z1453,(R (R Z2642 u113 113) u123 123),Z3629⟩,⟨Z860,(R (R u32 Z1609 32) u64 64),(R u120 Z2793 120),Z3877⟩,⟨(R Z1051 u69 69),(R u71 Z1999 71),(R u57 Z3123 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3998 u109 109),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),(R u107 Z2214 107),(R Z3237 u59 59)⟩,⟨⟨Z434,Z4083,Z434,Z434⟩,(R Z1345 u59 59),(R Z2486 u108 108),Z3488⟩,⟨(R u7 Z695 7),(R u32 Z1494 32),(R u120 (R u100 Z2685 100) 120),Z3739⟩,⟨Z916,(R u107 (R u100 Z1780 100) 107),(R u120 Z2839 120),Z3908⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4016,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z2334,(R u120 Z3304 120)⟩,⟨⟨(R u107 Z519 107),(R Z4134 u109 109),(R u107 Z519 107),(R u107 Z519 107)⟩,Z1383,Z2553,Z3547⟩,⟨(R u32 Z749 32),(R Z1533 u96 96),Z2721,Z3803⟩,⟨Z950,(R Z1875 u5 5),(R u120 Z2899 120),Z3930⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4039 u109 109),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1210 u96 96),(R (R Z2380 u106 106) u109 109),Z3351⟩,⟨⟨Z580,Z4153,Z580,Z580⟩,Z1410,Z2598,Z3591⟩,⟨(R u1 Z808 1),Z1571,(R Z2776 u56 56),Z3859⟩,⟨Z1003,(R u70 Z1951 70),(R (R Z3100 u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4060,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1291 u58 58),(R u107 Z2427 107),Z3410⟩,⟨(R u6 Z648 6),(R (R Z1476 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3644⟩,⟨Z873,(R u1 Z1647 1),Z2804,Z3881⟩,⟨(R u6 Z1063 6),(R u71 Z2004 71),(R (R Z3180 u58 58) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4002,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1113 7),(R u44 Z2239 44),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z443,Z4088,Z443,Z443⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2496 57),Z3501⟩,⟨(R u7 Z706 7),Z1500,(R u100 Z2689 100),Z3762⟩,⟨Z926,(R u100 Z1832 100),Z2844,Z3912⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4023 u109 109),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1152 71),Z2339,Z3318⟩,⟨⟨(R u44 Z531 44),(R Z4139 u109 109),(R u44 Z531 44),(R u44 Z531 44)⟩,(R u32 Z1387 32),(R Z2562 u58 58),Z3559⟩,⟨Z761,(R u32 Z1538 32),(R (R Z2747 u113 113) u125 125),Z3816⟩,⟨Z972,(R u6 Z1915 6),(R u120 Z2907 120),Z3936⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4043,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1226 57),Z2386,Z3373⟩,⟨⟨(R Z601 u5 5),Z4159,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,(R Z2615 u59 59),Z3611⟩,⟨(R u65 Z824 65),Z1576,(R u120 Z2782 120),Z3863⟩,⟨Z1022,(R u7 Z1974 7),(R u57 Z3106 57),(R Z3961 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4066 u106 106),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),(R u44 Z2442 44),Z3424⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),Z2656,Z3663⟩,⟨Z882,Z1693,Z2819,Z3885⟩,⟨(R u6 Z1071 6),(R u120 (R u100 Z2043 100) 120),Z3200,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1079,(R u120 (R u100 Z2054 100) 120),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z379 1),Z4072,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),Z2465,Z3443⟩,⟨(R u70 Z676 70),Z1486,Z2677,Z3713⟩,⟨Z894,(R (R Z1744 u97 97) u106 106),(R Z2829 u56 56),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),Z2280,(R u120 Z3292 120)⟩,⟨⟨Z477,(R Z4117 u106 106),Z477,Z477⟩,(R u32 Z1376 32),(R u57 Z2505 57),Z3517⟩,⟨(R u71 Z727 71),Z1517,Z2700,Z3783⟩,⟨Z935,(R (R u100 Z1851 100) u108 108),Z2858,Z3923⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4029,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1164,Z2345,Z3327⟩,⟨⟨Z559,Z4145,Z559,Z559⟩,(R u32 Z1393 32),(R (R Z2588 u113 113) u122 122),Z3570⟩,⟨(R Z789 u96 96),(R u32 Z1544 32),Z2758,Z3833⟩,⟨Z978,(R u70 Z1938 70),(R u57 Z2923 57),Z3944⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4049,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1235 57),(R Z2404 u43 43),Z3382⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,Z1428,Z2627,Z3619⟩,⟨Z854,(R Z1583 u96 96),(R u120 Z2790 120),Z3874⟩,⟨Z1043,(R u71 Z1993 71),(R u57 Z3117 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3993 u106 106),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R (R Z2142 u41 41) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z425,(R Z4079 u106 106),Z425,Z425⟩,Z1333,(R Z2482 u108 108),Z3458⟩,⟨(R u7 Z688 7),Z1491,(R u100 Z2681 100),Z3733⟩,⟨Z905,(R (R Z1771 u36 36) u43 43),(R u120 Z2836 120),Z3905⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4013,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1130 7),Z2329,(R u120 Z3298 120)⟩,⟨⟨Z506,(R Z4122 u106 106),Z506,Z506⟩,(R u32 Z1380 32),Z2545,Z3534⟩,⟨Z735,(R Z1529 u96 96),Z2706,Z3789⟩,⟨Z945,Z1866,(R u120 Z2891 120),Z3927⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4033,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u120 Z1193 120),Z2369,Z3337⟩,⟨⟨(R Z577 u108 108),Z4150,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1404,(R Z2593 u122 122),Z3577⟩,⟨(R u1 Z802 1),Z1552,Z2762,Z3841⟩,⟨Z1000,(R u70 Z1946 70),Z3052,Z3948⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4056,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1274,Z2416,Z3388⟩,⟨(R u6 Z642 6),Z1454,(R Z2643 u113 113),Z3632⟩,⟨Z863,(R (R u32 Z1610 32) u64 64),(R u120 Z2794 120),Z3878⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),(R u57 Z3124 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3999,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3245⟩,⟨⟨Z437,Z4084,Z437,Z437⟩,(R Z1346 u59 59),(R Z2487 u108 108),Z3489⟩,⟨(R u7 Z697 7),(R u32 Z1496 32),(R u120 Z2686 120),Z3746⟩,⟨Z919,(R u107 Z1789 107),(R u120 Z2840 120),Z3909⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4017,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),Z2335,(R u120 Z3307 120)⟩,⟨⟨(R Z521 u73 73),(R Z4135 u109 109),(R Z521 u73 73),(R Z521 u73 73)⟩,Z1384,Z2554,Z3548⟩,⟨(R u32 Z751 32),Z1534,Z2722,Z3805⟩,⟨Z951,(R (R (R Z1900 u69 69) u97 97) u109 109),(R u120 Z2900 120),Z3933⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4040,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1220 57),Z2382,Z3352⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,Z1411,Z2601,Z3593⟩,⟨(R u1 Z809 1),Z1572,(R Z2777 u56 56),Z3860⟩,⟨Z1004,Z1958,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4061,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1292 u58 58),(R Z2432 u109 109),Z3412⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),Z2647,Z3645⟩,⟨Z875,(R u1 Z1653 1),Z2806,Z3882⟩,⟨(R u6 Z1065 6),Z2005,(R (R Z3181 u58 58) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1116 7),(R u44 Z2242 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2497 57),Z3509⟩,⟨(R u71 Z717 71),Z1512,(R u120 (R u100 Z2690 100) 120),Z3763⟩,⟨Z928,(R (R u100 Z1846 100) u108 108),Z2845,(R Z3917 u106 106)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4024,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z2340,Z3319⟩,⟨⟨(R u44 Z534 44),Z4140,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u32 Z1388 32),(R Z2563 u58 58),Z3563⟩,⟨Z769,(R u32 Z1539 32),(R (R Z2748 u113 113) u125 125),Z3817⟩,⟨Z973,(R u6 Z1923 6),(R u120 Z2908 120),Z3937⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4045,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1229 57),Z2390,Z3375⟩,⟨⟨(R Z602 u5 5),Z4160,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R Z2616 u59 59),Z3613⟩,⟨(R u65 Z830 65),Z1578,(R u120 Z2783 120),Z3864⟩,⟨(R Z1025 u5 5),(R u7 Z1976 7),(R u57 Z3110 57),(R Z3962 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4068 u109 109),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1306,(R u44 Z2448 44),Z3425⟩,⟨(R u70 Z667 70),Z1481,Z2662,Z3690⟩,⟨Z884,Z1701,Z2820,Z3886⟩,⟨(R u6 Z1073 6),(R u120 Z2045 120),Z3204,Z3981⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457433 ok2457433)
