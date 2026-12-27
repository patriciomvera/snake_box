import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153052362329948336) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 1089543) (lf 99517413531813) (lf 99517413531813)) (lf 15235342531) (lf 105181121531399715726917660)) (node (node (lf 1302663) (lf 17249067261) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 16644104312) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125765) (lf 1585320401457348640)) (node (node (lf 10671562903) (lf 3162407) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 14966972615) (lf 131407277777063)) (node (node (lf 14832378013) (lf 3539285) (lf 14832378013) (lf 14832378013)) (node (lf 855787295844221098) (lf 138553766936676) (lf 855787295844221098) (lf 855787295844221098)) (lf 999917878962176198) (lf 59930565189677))) (node (node (node (lf 73733) (lf 141303956054201) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 14227767301) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 14228267092) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 8302034753247350751392)) (node (node (lf 10330428900450345598984) (lf 3375413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 846777897163456660) (lf 126456320278586) (lf 846777897163456660) (lf 846777897163456660)) (lf 14430150867) (lf 57731273269289)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 136904298930389) (lf 15906676909))) (node (node (node (lf 1630343) (lf 876603) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 16912449541) (lf 57727112224777) (lf 57727112224777)) (lf 47834058006599) (lf 69825498701903)) (node (node (lf 46731190509587) (lf 3244301) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 16912621692) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 59930430971941)) (node (node (lf 7969822190145161576584) (lf 3522881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3825639465) (lf 119860995244116) (lf 3825639465) (lf 3825639465)) (lf 121510599237843) (lf 16712016101)) (node (node (lf 725166411895472272) (lf 3178861) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341807) (lf 12765570287955624935450) (lf 17114718443))) (node (node (node (lf 1417361) (lf 2089087) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 13422878792) (lf 128104447385737) (lf 128104447385737)) (lf 7896134315035445444742) (lf 122610245099727)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 139648178307096) (lf 3288719401) (lf 3288719401)) (lf 15906611405) (lf 1062977070778040516)) (node (node (lf 981886983952629915) (lf 3408201) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973658265) (lf 123159932829786) (lf 101716973658265) (lf 101716973658265)) (lf 1761367) (lf 131407546245291)) (node (node (lf 8338730055520019054755) (lf 3539321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094042145) (lf 1810525) (lf 16040960233)))) (node (node (node (node (lf 9518817198302440767492) (lf 1859763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 1089553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 139103322218715)) (node (node (lf 1695903) (lf 17249067233) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 17046757502) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614601) (lf 123710025212121)) (node (node (lf 14429642899) (lf 3326247) (lf 14429642899) (lf 14429642899)) (node (lf 1387139475112755220) (lf 125356405981236) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1712209) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3473751) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855786745484361882) (lf 138553901154406) (lf 855786745484361882) (lf 855786745484361882)) (lf 999917328870719638) (lf 13429788191944845393964))) (node (node (node (lf 1122437) (lf 140754200232120) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 14630469637) (lf 127005338443943) (lf 127005338443943)) (lf 117111747322053) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 14630920282) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819308711) (lf 139650460008506) (lf 12819308711) (lf 12819308711)) (lf 14698602707) (lf 66527500509225)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 136903762026649) (lf 139104127590573))) (node (node (node (lf 79791760533807327459983364) (lf 8389369917) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826474012186542088) (lf 1187847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 52232909938719)) (node (node (lf 46732801155093) (lf 3162383) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 98966247473176) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 1603340847951945764)) (node (node (lf 87421711769747) (lf 3178821) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279119913) (lf 128657088397396) (lf 66524279119913) (lf 66524279119913)) (lf 121510330785941) (lf 136904835899561)) (node (node (lf 1335331) (lf 3211631) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 121510733439179) (lf 16040911055))) (node (node (node (lf 1679493) (lf 69826438225983) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 14362402902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489704943750) (lf 140202699612319)) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702697) (lf 116559507521576) (lf 11879702697) (lf 11879702697)) (lf 6376005711) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3539273) (lf 2214830101) (lf 2214830101)) (node (lf 1116994424494424216) (lf 136354072559706) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 188022797295638) (lf 131407411962059)) (node (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969645944864) (lf 53332555816989) (lf 16040927441)))) (node (node (node (node (lf 1204359) (lf 25233924200) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 11274616837) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55531042021443) (lf 121510733455517)) (node (node (lf 139273) (lf 17249018081) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 11275477032) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 123710025179297)) (node (node (lf 18143619768341) (lf 3457321) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (lf 12396644407632502292496) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (node (lf 8389107771) (lf 139653681234026) (lf 8389107771) (lf 8389107771)) (lf 119311441764505) (lf 15906726061))) (node (node (node (lf 1105927) (lf 1040509) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 15301640197) (lf 15503515811) (lf 15503515811)) (lf 7822338331541218279556) (lf 1826911)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 15302008932) (lf 15906250925) (lf 15906250925)) (lf 129207314784459) (lf 15369789603)) (node (node (lf 101715631349909) (lf 3277119) (lf 101715631349909) (lf 101715631349909)) (node (lf 12013854871) (lf 123158724870216) (lf 12013854871) (lf 12013854871)) (lf 14698569875) (lf 128108608659657)) (node (node (lf 53328528793625) (lf 3539301) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 136903761928345) (lf 61030076833871))) (node (node (node (lf 7379382255801213173892) (lf 141304224653501) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 10201653272) (lf 92919941079177) (lf 92919941079177)) (lf 127007083520195) (lf 123710025195727)) (node (node (lf 83418980840616371454885892) (lf 3293455) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745452199) (lf 117657945423896) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 130307766132963)) (node (node (lf 120407060603027) (lf 3293509) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639513) (lf 119861129461846) (lf 8120639513) (lf 8120639513)) (lf 119311307415701) (lf 15638012073)) (node (node (lf 11476967587) (lf 3482023) (lf 11476967587) (lf 11476967587)) (lf 17114325179) (lf 122610245066907) (lf 140203773485287))) (node (node (node (lf 918828892453732484) (lf 141304358756543) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 15033491552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 44535120453641) (lf 9371954918371161129118)) (node (node (lf 1237015) (lf 3522841) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 125355600674856) (lf 12550840499) (lf 12550840499)) (lf 7449862223) (lf 1612349146718330918)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 122610110882003) (lf 1071986469458690250)) (node (node (lf 55528894341157) (lf 3506557) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 68725718605853) (lf 15906709713)))) (node (node (node (node (lf 1597587) (lf 206716307046456) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 12482723845) (lf 56628003266595) (lf 56628003266595)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 12483436602) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769540) (lf 141302345474257)) (node (node (lf 84626873552489231146975240) (lf 3195179) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 846777897163571364) (lf 117660227125306) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432137) (lf 57731273498697)) (node (node (lf 10805829787) (lf 3375457) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 136903762043081) (lf 139104127639757))) (node (node (node (lf 581639) (lf 1040491) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 15704342533) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172896167501956) (lf 53332690034719)) (node (node (lf 7748434236364146507923) (lf 3293449) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 15704662122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314768067) (lf 15772442819)) (node (node (lf 119309428072601) (lf 3408193) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167016493206) (lf 136352864600136) (lf 101167016493206) (lf 101167016493206)) (lf 186923151433796) (lf 15638257833)) (node (node (lf 6509830173) (lf 3457383) (lf 6509830173) (lf 6509830173)) (lf 1135011022429913244) (lf 9150562459341049888920) (lf 69826438291535))) (node (node (node (lf 630801) (lf 140754468831420) (lf 630801) (lf 630801)) (node (lf 128105521160359) (lf 12080701492) (lf 128105521160359) (lf 128105521160359)) (lf 118211393151171) (lf 140202833862871)) (node (node (lf 99516339626131) (lf 3195157) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 125909316706469)) (node (node (lf 120409073901723) (lf 3227975) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 128657222615126) (lf 16711622837) (lf 16711622837)) (lf 990910679573217428) (lf 7449976939)) (node (node (lf 12013854883) (lf 3424633) (lf 12013854883) (lf 12013854883)) (lf 17114325151) (lf 999920078253867162) (lf 140203773485231))) (node (node (node (lf 9961593105864873607174) (lf 140754602934462) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 15436144742) (lf 96218878664867) (lf 96218878664867)) (lf 12101532526851584983048) (lf 53332690051153)) (node (node (lf 10256524826167014998022) (lf 3391779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466531) (lf 138549740404776) (lf 1466531) (lf 1466531)) (lf 16040730831) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 105015911276715) (lf 139653010145376) (lf 105015911276715) (lf 105015911276715)) (lf 122610110881943) (lf 1071985919098699946)) (node (node (lf 125905424130211) (lf 3441023) (lf 125905424130211) (lf 125905424130211)) (lf 14161584323) (lf 68725987057741) (lf 17248886961))))) (node (node (node (node (node (lf 286739) (lf 1153052362061512880) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 1106053) (lf 125905692598437) (lf 125905692598437)) (lf 14161633475) (lf 105181121517887267174711324)) (node (node (lf 1433735) (lf 141304359002337) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 16912449543) (lf 129205167038635) (lf 129205167038635)) (lf 128106595147973) (lf 12986944728738600452128)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 117659824472116) (lf 33538661720085) (lf 33538661720085)) (lf 16040714439) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (node (lf 855787295844221082) (lf 139653278580836) (lf 855787295844221082) (lf 855787295844221082)) (lf 999917878962176150) (lf 68726792429645))) (node (node (node (lf 172037) (lf 136904835801273) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 14228168788) (lf 11342766243) (lf 11342766243)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 14362001425) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 9445746397716005191840)) (node (node (lf 10330428900450345582600) (lf 3391797) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819308723) (lf 128655343566906) (lf 12819308723) (lf 12819308723)) (lf 14698586323) (lf 66527500738633)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 123709622493337) (lf 16980484301))) (node (node (node (lf 1122313) (lf 745531) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 16912523388) (lf 57727649128457) (lf 57727649128457)) (lf 56630151028807) (lf 69825498701855)) (node (node (lf 46732801122323) (lf 3260685) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 17046683665) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825639449) (lf 123159530176596) (lf 3825639449) (lf 3825639449)) (lf 119311307530437) (lf 15638241481)) (node (node (lf 1008894837821505680) (lf 3195245) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341791) (lf 122610379350227) (lf 16040943823))) (node (node (node (lf 1679505) (lf 8523735135) (lf 1679505) (lf 1679505)) (node (lf 101716705222793) (lf 14227767303) (lf 101716705222793) (lf 101716705222793)) (lf 8486430125394151096454) (lf 140202699612375)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703017) (lf 98967321215016) (lf 3288703017) (lf 3288703017)) (lf 8707854109071898132676) (lf 1062977070778040484)) (node (node (lf 981886983818403986) (lf 3424585) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614280873) (lf 125358956118106) (lf 136901614280873) (lf 136901614280873)) (lf 52232641372183) (lf 130307900334283)) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 11806195463340117327904) (lf 53332555817045) (lf 17248936173)))) (node (node (node (node (lf 1204357) (lf 1728691) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1187973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55530236715075) (lf 123709890977949)) (node (node (lf 1695919) (lf 17249050873) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 10200743953) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906183) (lf 141302345490653)) (node (node (lf 14429708439) (lf 3375401) (lf 14429708439) (lf 14429708439)) (node (lf 11363464596172608667668) (lf 126455917625396) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412361) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 123709622509781) (lf 15906726117))) (node (node (node (lf 1220741) (lf 136904768684216) (lf 1220741) (lf 1220741)) (node (lf 15503532199) (lf 14630821978) (lf 15503532199) (lf 15503532199)) (lf 125907840344261) (lf 9298167940976811278492)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 15033171985) (lf 15906218155) (lf 15906218155)) (lf 129206509478091) (lf 15504023779)) (node (node (lf 119307817394327) (lf 3522869) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819308695) (lf 116561655005256) (lf 12819308695) (lf 12819308695)) (lf 14430134467) (lf 13282196222757233557544)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 136904298930377) (lf 9298226494919463764140))) (node (node (node (lf 79791760605864921497911300) (lf 68726792364093) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347826477860678582280) (lf 1105937) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 98530627489893313900199942) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3211535) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 102264782405656) (lf 11879702695) (lf 11879702695)) (lf 7315497029) (lf 1603338648727093284)) (node (node (lf 102815008792731) (lf 3195205) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 136353669906516) (lf 66524279119897) (lf 66524279119897)) (lf 117112149942421) (lf 128108474212521)) (node (node (lf 2617548835) (lf 3285391) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832476190) (lf 121510733439131) (lf 16040911023))) (node (node (node (lf 1417373) (lf 1720444884026638398) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 14630469639) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 140202699579599)) (node (node (lf 7822230218758660702340) (lf 3424537) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686313) (lf 117659019165736) (lf 11879686313) (lf 11879686313)) (lf 7449747535) (lf 1892455)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (lf 188022327394326) (lf 131407411962027)) (node (node (lf 29140078370853) (lf 3416479) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969377509408) (lf 51133398294605) (lf 16040927409)))) (node (node (node (node (lf 1335431) (lf 206716307046456) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 11275378728) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 139103053766861)) (node (node (lf 270353) (lf 1157564759124410592) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 12080021521) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128107132035269) (lf 141302345490641)) (node (node (lf 13745439023113) (lf 3506473) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (lf 14027448525) (lf 1071983720075411622)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (node (lf 33539064504365) (lf 138555109113976) (lf 33539064504365) (lf 33539064504365)) (lf 123709622509769) (lf 139104127639781))) (node (node (node (lf 73735) (lf 1024107) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 15301910628) (lf 15503581351) (lf 15503581351)) (lf 8412634141899923931268) (lf 53332690034775)) (node (node (lf 14161207443) (lf 3178761) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 15435874321) (lf 12684992677) (lf 12684992677)) (lf 120410416439491) (lf 15772475619)) (node (node (lf 101715094446217) (lf 3309887) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819161239) (lf 125357748158536) (lf 12819161239) (lf 12819161239)) (lf 8043744303020015894674) (lf 128108608659625)) (node (node (lf 6509830175) (lf 3359079) (lf 6509830175) (lf 6509830175)) (lf 139100905971869) (lf 9150593986187843240136) (lf 61030076833839))) (node (node (node (lf 7379454313395251101828) (lf 141304224522429) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 11274616839) (lf 128104447402149) (lf 128104447402149)) (lf 118211393167559) (lf 140202833862875)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 119856968712216) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 128108474425541)) (node (node (lf 120409073885339) (lf 3342661) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279021593) (lf 123159664394326) (lf 66524279021593) (lf 66524279021593)) (lf 121510330671253) (lf 136904835670185)) (node (node (lf 12013838499) (lf 3252619) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 122610245001371) (lf 131407411994831))) (node (node (node (lf 253969) (lf 140203773386943) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 57729796874309) (lf 9371954918370892693662)) (node (node (lf 47830433718291) (lf 3162395) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 126455112319016) (lf 12148170915) (lf 12148170915)) (lf 14027448523) (lf 13208364209916567142438)) (node (node (lf 85837127663781805736280084) (lf 3211601) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 128657893703776) (lf 103916399648939) (lf 103916399648939)) (lf 119311441748167) (lf 1071986469458690218)) (node (node (lf 88253503491431971867082756) (lf 3539325) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1450199766641705027) (lf 53332555767885) (lf 17248919761)))) (node (node (node (node (lf 1597603) (lf 206716307046456) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 12483338298) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97926090784102505085681668) (lf 123709890928797)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 13422362641) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 141302345474209)) (node (node (lf 10330320810210796666888) (lf 3178801) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 846777897163571348) (lf 119859250413626) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101206733) (lf 57731273498665)) (node (node (lf 10805829783) (lf 3408225) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 119311441666201) (lf 139104127639725))) (node (node (node (lf 1122439) (lf 1040475) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 53332690001999)) (node (node (lf 1220629) (lf 3326217) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 16643981329) (lf 1433647) (lf 1433647)) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 6789122479188201341064) (lf 3440961) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954029718) (lf 138551887888456) (lf 104465954029718) (lf 104465954029718)) (lf 186923151433748) (lf 136904835915977)) (node (node (lf 6509830169) (lf 3506535) (lf 6509830169) (lf 6509830169)) (lf 1135011022429847708) (lf 9150593986187843141784) (lf 69826438291503))) (node (node (node (lf 630813) (lf 140754468700348) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 12482723847) (lf 128104447402121) (lf 128104447402121)) (lf 127007486173379) (lf 123710025162911)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 3260743) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416524441) (lf 136353804124246) (lf 12416524441) (lf 12416524441)) (lf 972894631594852500) (lf 61030211084363)) (node (node (lf 15235080355) (lf 3449251) (lf 15235080355) (lf 15235080355)) (lf 1144019321196232862) (lf 999920078253801626) (lf 140203773452495))) (node (node (node (lf 1302673) (lf 1153061708313116862) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 15704342535) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077023240) (lf 53332689952801)) (node (node (lf 10256777031044682629126) (lf 3522851) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466515) (lf 139649252048936) (lf 1466515) (lf 1466515)) (lf 13893198023) (lf 128108608643271)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (lf 122609976631447) (lf 1941613)) (node (node (lf 99517413499043) (lf 3506559) (lf 99517413499043) (lf 99517413499043)) (lf 15235326147) (lf 68725987057693) (lf 1153052362330144976))))) (node (node (node (node (node (lf 548883) (lf 1153051262549885104) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 139269) (lf 125906229469349) (lf 125906229469349)) (lf 15235375299) (lf 123709890978005)) (node (node (lf 1695879) (lf 17249067257) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 16912539772) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 14429659287) (lf 3227943) (lf 14429659287) (lf 14429659287)) (node (lf 1387141674337476644) (lf 119858847760436) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 16040845519) (lf 131407143526599)) (node (node (lf 14832345237) (lf 3408215) (lf 14832345237) (lf 14832345237)) (node (lf 855787295844155546) (lf 128658296356966) (lf 855787295844155546) (lf 855787295844155546)) (lf 972895731106496662) (lf 68726792429613))) (node (node (node (lf 303109) (lf 140754200363224) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 14362001413) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 9298167940976811344076)) (node (node (lf 1234000593027235859) (lf 3350935) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879686315) (lf 14362484822) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416606375) (lf 136351925076026) (lf 12416606375) (lf 12416606375)) (lf 14295916739) (lf 66527500738601)) (node (node (lf 14966579355) (lf 3539297) (lf 14966579355) (lf 14966579355)) (lf 95509714816837451367415836) (lf 136903762026697) (lf 16980484269))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 17046683653) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 52232909938767)) (node (node (lf 29139004497941) (lf 3293453) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 17046839422) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 1269787) (lf 3391811) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 125358553464916) (lf 8120639541) (lf 8120639541)) (lf 119311307530389) (lf 15638241449)) (node (node (lf 1008894837821472912) (lf 3309933) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8523341883) (lf 122610379350219) (lf 16040943791))) (node (node (node (lf 1286277) (lf 8523735103) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 14228185172) (lf 128105521225897) (lf 128105521225897)) (lf 8486466154191170060422) (lf 122610245099679)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 102265856147496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1695823) (lf 1044961022799544484)) (node (node (lf 981886983952621714) (lf 3457353) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614280857) (lf 126458467762266) (lf 136901614280857) (lf 136901614280857)) (lf 188022797295686) (lf 130307900334251)) (node (node (lf 29139809902627) (lf 3219847) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969646010416) (lf 53332555817037) (lf 16040960209)))) (node (node (node (node (lf 1335429) (lf 15168323762) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 10200743941) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412128323) (lf 121510733455565)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 10201735192) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125705) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3408169) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447603) (lf 128654940913716) (lf 103916265447603) (lf 103916265447603)) (lf 53331750395977) (lf 1071984270166999206)) (node (node (lf 2214846487) (lf 3539287) (lf 2214846487) (lf 2214846487)) (node (lf 4094124085) (lf 136355146301546) (lf 4094124085) (lf 4094124085)) (lf 119311441764553) (lf 16980484331))) (node (node (node (lf 1351813) (lf 1153058409375531192) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 15033171973) (lf 11745419427) (lf 11745419427)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 15033573472) (lf 11879686309) (lf 11879686309)) (lf 120410282221763) (lf 15772459235)) (node (node (lf 119309428007063) (lf 3277117) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819259559) (lf 117661166649416) (lf 12819259559) (lf 12819259559)) (lf 14430134419) (lf 15638257893)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 123709622395033) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 1711436585126035516) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 1187975) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 98531217785703672605851654) (lf 69825364418591)) (node (node (lf 83417800140907063963435012) (lf 3244303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 109961363914776) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 1603340847750348836)) (node (node (lf 120407194837147) (lf 3227973) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825541145) (lf 138552693194836) (lf 3825541145) (lf 3825541145)) (lf 121510599237829) (lf 16712016073)) (node (node (lf 1306066984232058915) (lf 3309935) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12819325103) (lf 121510733373595) (lf 17114718415))) (node (node (node (lf 1679517) (lf 141304358887647) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 14630838362) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453701) (lf 140202699579551)) (node (node (lf 7822230220957683957892) (lf 3473689) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 797232803100295312) (lf 119858042454056) (lf 797232803100295312) (lf 797232803100295312)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559987) (lf 139652607492186) (lf 105016045559987) (lf 105016045559987)) (lf 1540282755446259734) (lf 131407411765419)) (node (node (lf 55528357437477) (lf 3441021) (lf 55528357437477) (lf 55528357437477)) (lf 1441184869865881632) (lf 68725718605909) (lf 17248936145)))) (node (node (node (node (lf 1597575) (lf 25233924152) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 12080021509) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 139103053766813)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 12080783412) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 18143619768329) (lf 3522857) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996881045) (lf 109963645616186) (lf 103915996881045) (lf 103915996881045)) (lf 14027448521) (lf 1908841)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504349) (lf 139654620758136) (lf 33539064504349) (lf 33539064504349)) (lf 136904298930391) (lf 130307900350669))) (node (node (node (lf 188423) (lf 1024091) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 15435874309) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412670170696942895236) (lf 53332690034767)) (node (node (lf 12013756563) (lf 3211529) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 15436226662) (lf 15906218149) (lf 15906218149)) (lf 129206509461699) (lf 15504007363)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (node (lf 104465954128038) (lf 126457259802696) (lf 104465954128038) (lf 104465954128038)) (lf 1744981) (lf 16712016103)) (node (node (lf 2214830105) (lf 3408231) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 8265118743802991411352) (lf 69826438324303))) (node (node (node (lf 237585) (lf 139104127525053) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 11275395112) (lf 101716705222823) (lf 101716705222823)) (lf 127007486189767) (lf 123710025195679)) (node (node (lf 99516071190675) (lf 3522835) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 128108474425509)) (node (node (lf 102815008776339) (lf 3162439) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 125358687682646) (lf 12416622761) (lf 12416622761)) (lf 990910679573217476) (lf 9150634525732254580904)) (node (node (lf 15235063971) (lf 3375481) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 120410684874907) (lf 131407411994799))) (node (node (node (lf 385041) (lf 140754603065566) (lf 385041) (lf 385041)) (node (lf 25841543503907) (lf 15301927012) (lf 25841543503907) (lf 25841543503907)) (lf 44535120437257) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 3490077) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 128654135607336) (lf 12148170899) (lf 12148170899)) (lf 14027448519) (lf 1612345848116068390)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (node (lf 103916399648923) (lf 136354475212896) (lf 103916399648923) (lf 103916399648923)) (lf 119311441748119) (lf 1071986469458493610)) (node (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 68725987057749) (lf 17248919729)))) (node (node (node (node (lf 873787397950718084) (lf 141303956185305) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144907794660253702) (lf 13422362629) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 97926681079912863791333380) (lf 139103322218701)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 13422960712) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 141302345441441)) (node (node (lf 10330428900450345598996) (lf 3211569) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 828761849185206420) (lf 123157785346106) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101206729) (lf 66527500755017)) (node (node (lf 12819112095) (lf 3440993) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 136903762043033) (lf 16980484325))) (node (node (node (lf 1237127) (lf 1040443) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 16643981317) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 69825498701911)) (node (node (lf 29138736029715) (lf 3178765) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 16644186232) (lf 3288719399) (lf 3288719399)) (lf 1053955576194228418) (lf 8634112179769926238370)) (node (node (lf 7969714099905612644488) (lf 3473729) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465551376534) (lf 139651399532616) (lf 104465551376534) (lf 104465551376534)) (lf 186922681532436) (lf 136904835915945)) (node (node (lf 88521357631641) (lf 3539303) (lf 88521357631641) (lf 88521357631641)) (lf 1135011022027194524) (lf 9150593986187708924056) (lf 13503584176538449985582))) (node (node (node (lf 9887797121271134814212) (lf 139104060407996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 12483354682) (lf 101716705222821) (lf 101716705222821)) (lf 127008023044291) (lf 140202833862863)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 136349643374616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 3342663) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 138552827412566) (lf 16711622825) (lf 16711622825)) (lf 990909030104334484) (lf 131407546245347)) (node (node (lf 12013887651) (lf 3473785) (lf 12013887651) (lf 12013887651)) (lf 4228358177) (lf 990912328639266970) (lf 140203773452463))) (node (node (node (lf 1433745) (lf 140203706269886) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 15704580202) (lf 129204361732267) (lf 129204361732267)) (lf 12101532530700077006856) (lf 53332555735073)) (node (node (lf 10268893331) (lf 3195173) (lf 10268893331) (lf 10268893331)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (lf 14966972619) (lf 128108608643239)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (node (lf 105015911211163) (lf 128658162139236) (lf 105015911211163) (lf 105015911211163)) (lf 118211661586583) (lf 68726792478821)) (node (node (lf 125905692565667) (lf 57349) (lf 125905692565667) (lf 125905692565667)) (lf 13624729795) (lf 68725718556749) (lf 1153052362330144944))))) (node (node (node (node (node (lf 548899) (lf 1859795) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1187845) (lf 125906229502117) (lf 125906229502117)) (lf 8338874188302428700867) (lf 123709890977997)) (node (node (lf 1433759) (lf 141304358969569) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 17046683655) (lf 129204361715875) (lf 129204361715875)) (lf 128107132035271) (lf 1585320401323032608)) (node (node (lf 10671546515) (lf 3309863) (lf 10671546515) (lf 10671546515)) (node (lf 1387141674337476628) (lf 123157382692916) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8781650092566125297862) (lf 131407143526567)) (node (node (lf 14832607389) (lf 3424599) (lf 14832607389) (lf 14832607389)) (node (lf 846779546229620890) (lf 136354877866086) (lf 846779546229620890) (lf 846779546229620890)) (lf 999917878962077846) (lf 13429720636300764741676))) (node (node (node (lf 565253) (lf 140754200363192) (lf 565253) (lf 565253)) (node (lf 11745435815) (lf 14362386518) (lf 11745435815) (lf 11745435815)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 14630469649) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 9445746397715736690848)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416606359) (lf 138550948364346) (lf 12416606359) (lf 12416606359)) (lf 14295916691) (lf 57731139051561)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 119311307448473) (lf 139104127590605))) (node (node (node (lf 79790579942186610048679940) (lf 8389501021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582308) (lf 17046741118) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687883331) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 92369177608216) (lf 7449600047) (lf 7449600047)) (lf 7315529805) (lf 1603340847951945796)) (node (node (lf 10404369013426501156891) (lf 3490115) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 31339638497305) (lf 126458065109076) (lf 31339638497305) (lf 31339638497305)) (lf 121510330785989) (lf 136904835899593)) (node (node (lf 1008894837687255184) (lf 3342701) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8523341871) (lf 122610379350171) (lf 17114718439))) (node (node (node (lf 1417349) (lf 8523604031) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 14362001415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489772093574) (lf 140202699612367)) (node (node (lf 6641530511650192507012) (lf 3375385) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 109962437656616) (lf 11879702701) (lf 11879702701)) (lf 5436465223) (lf 1062975421309026468)) (node (node (lf 1286173) (lf 3490121) (lf 1286173) (lf 1286173)) (node (lf 136901614182553) (lf 128657491050586) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755446259734) (lf 130307900137643)) (node (node (lf 55528088969251) (lf 3375485) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969646010400) (lf 68725987057755) (lf 17248936169)))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 10201636888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505150531) (lf 139103053766869)) (node (node (lf 1187857) (lf 17249050849) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 11274616849) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147913) (lf 141302345490649)) (node (node (lf 1253401) (lf 3424553) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 136351522422836) (lf 103915996995749) (lf 103915996995749)) (lf 12396576851988690042896) (lf 1044962122311188646)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (node (lf 4094124061) (lf 138554169589866) (lf 4094124061) (lf 4094124061)) (lf 136903762043093) (lf 15906726093))) (node (node (node (lf 1613957) (lf 1153058409375531192) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 15033475168) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 9298167940976408625308)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 15301640209) (lf 12685025453) (lf 12685025453)) (lf 129206375243971) (lf 15369789635)) (node (node (lf 88520954912905) (lf 3244351) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819259543) (lf 119860189937736) (lf 12819259543) (lf 12819259543)) (lf 14698569923) (lf 136904835916005)) (node (node (lf 2214846489) (lf 3506533) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 136904298930329) (lf 69826438324327))) (node (node (node (lf 6198790635083801870468) (lf 141304224653533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824421) (lf 10200743943) (lf 97318121824421) (lf 97318121824421)) (lf 118210990497987) (lf 123710025195735)) (node (node (lf 83418980732527781374738436) (lf 3260687) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 116558433779736) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 13134568226422339960868)) (node (node (lf 102814874558611) (lf 3260741) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639529) (lf 139652204838996) (lf 8120639529) (lf 8120639529)) (lf 121510599237781) (lf 16712016041)) (node (node (lf 11208532131) (lf 3342703) (lf 11208532131) (lf 11208532131)) (lf 12819325087) (lf 122610245066955) (lf 17114718383))) (node (node (node (lf 1679533) (lf 141304358887615) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 15033171975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 40136939708425) (lf 8265145767599913156766)) (node (node (lf 7822230220957885309060) (lf 3490073) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482931) (lf 123156577386536) (lf 1482931) (lf 1482931)) (lf 7449731143) (lf 1612349146718330950)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 1540282755446259734) (lf 129207851638955)) (node (node (lf 55528894308389) (lf 3473789) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 51133398294557) (lf 17248919785)))) (node (node (node (node (lf 1335443) (lf 206716307046456) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 123709890928845)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 12482723857) (lf 1417261) (lf 1417261)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 18143619751945) (lf 3162411) (lf 18143619751945) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 116560715481146) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101206735) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (lf 123709622509721) (lf 130307900350637))) (node (node (node (lf 319495) (lf 1024059) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (lf 8412670172895966150788) (lf 69825498701915)) (node (node (lf 14161240211) (lf 3227913) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 15704342545) (lf 15906349229) (lf 15906349229)) (lf 129207314800843) (lf 15504007331)) (node (node (lf 119309428007061) (lf 3375425) (lf 119309428007061) (lf 119309428007061)) (node (lf 104465954128022) (lf 128656283091016) (lf 104465954128022) (lf 104465954128022)) (lf 51132995510293) (lf 15638257865)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913260) (lf 9150593986187843240088) (lf 69826438324271))) (node (node (node (lf 368657) (lf 140754468831452) (lf 368657) (lf 368657)) (node (lf 128104984289447) (lf 12080021511) (lf 128104984289447) (lf 128104984289447)) (lf 127008023060679) (lf 123710025162959)) (node (node (lf 117108257235091) (lf 3178773) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 130307497681093)) (node (node (lf 120407194820755) (lf 3211591) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 126458199326806) (lf 12416622745) (lf 12416622745)) (lf 8117540287063797563540) (lf 1925227)) (node (node (lf 11476983971) (lf 3408249) (lf 11476983971) (lf 11476983971)) (lf 17114325167) (lf 999920078253867210) (lf 140203773485263))) (node (node (node (lf 647185) (lf 140754603065534) (lf 647185) (lf 647185)) (node (lf 10994736881380318609451) (lf 15435874311) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101532530700077023300) (lf 1843297)) (node (node (lf 47830836371475) (lf 3359011) (lf 47830836371475) (lf 47830836371475)) (node (lf 1532083) (lf 136350717116456) (lf 1532083) (lf 1532083)) (lf 14966989007) (lf 13208364209916567142438)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (lf 122610110881991) (lf 1062978719843958954)) (node (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 53332555767837) (lf 17248886993)))) (node (node (node (node (lf 1089541) (lf 141303956185273) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 13422862408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 14227767313) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 9445746397716005191888)) (node (node (lf 10330428896601853558792) (lf 3309873) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 846776247694688404) (lf 125356808634426) (lf 846776247694688404) (lf 846776247694688404)) (lf 8265082710607389065360) (lf 66527500754985)) (node (node (lf 14966595743) (lf 3473761) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 123709622493385) (lf 15906676941))) (node (node (node (lf 1368199) (lf 876635) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 16644087928) (lf 26940786647049) (lf 26940786647049)) (lf 56629748359235) (lf 53332690001951)) (node (node (lf 46730922074131) (lf 3195149) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 16912449553) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3506497) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (lf 1531274456545656852) (lf 128108608430249)) (node (node (lf 123705863954585) (lf 3309929) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 1794139) (lf 16040943847))) (node (node (node (lf 1286289) (lf 1153060608667254972) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 13422362631) (lf 128105521160357) (lf 128105521160357)) (lf 127008023109831) (lf 140202833862815)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3375433) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 139652339056726) (lf 16711622809) (lf 16711622809)) (lf 990910679573102740) (lf 131407546245323)) (node (node (lf 15235113123) (lf 3506553) (lf 15235113123) (lf 15235113123)) (lf 4228259873) (lf 999919527894007962) (lf 9372022478413690945710))) (node (node (node (lf 1695889) (lf 141304359002361) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 16643981319) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614661) (lf 1585320401457348688)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 109963242962996) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 102816351084699) (lf 136354743648356) (lf 102816351084699) (lf 102816351084699)) (lf 122609976533143) (lf 59930565189709)) (node (node (lf 125906229436579) (lf 1105925) (lf 125906229436579) (lf 125906229436579)) (lf 14161600707) (lf 68725718556701) (lf 1071986469257216176))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de260dc2250e7a1c3a60cc7bf0ef1305e4bc89a90a7a1b2c05d81e3063d305616d808c9823221443a4c078d6e00725ffc4d5055601c25e3cbc716e620cc41c8b7716f22ffc5dc8c11180e2ffc5e38b7310722de44198b77107e2d845568a71145e0ebc1d68071182a176c2548c0910f930565e38b7310662ddc6088c0710722de41b8888110f5304e142838898232f1c5b9883316ee20e45bc8aad107e2d846038a7117d60f4c5f94c07978e2dcc41c8b79180e29c4556883f16c21f3c5f54c0797fe2f1c5b9883916f220cc5bb883f16c22ab45388c0710de302427f85db06e2216a607c4d510ad303640583750bb1301e5e38b7310722de44198c0516ed2ffe5e38b7310722de44198b77107e2d845568a71145e184c30a8071075a2ffc6048c0d180e21e2606cbeb0b8e302e13d838498130f541e9808c980f2f1c5b9883316ee20e44408b7897ff2ffc17f8a71145e0bf400e880b178e2dcc41f8b6110662ddc41c8b790cce12cc2ef837b180b220443c4bff978e2dcc4198b77107e2d843098aad145e185403883ad10722de45ff838105562f52601c539087610242034bff978e2dcc41f8b61155a20e45bc8a7107aa0f4c0468beb17fd3006358880c97ff20cc5bb883916f22ff64408bfb8f9a21d25fcc9a917eb27ac4eb4bef93a226e25d7cbaf00112f3605d853a9797078c3734bc7978e2fd45bc4bc987aa19b443e4bc797de2ddc5e48bc705120a2c1418aad14e228bc41d8bcd16c212e425b84b117960074046807102b60bfc30a8bf097eb2fbc5bb8bc717921db41448aad14e22fd41ea808d09fa2fde440887497eb2f1c5e48bef16ee1db45f9c88110ed2fbe5e48bc705120a2c1418aad14e228bc418883516f22d8425c84b709622f2c00e808d00e22fbc0ad82ff07aa061c1c14bf1870606ac2ec4bef97922f1c144828b155a29c45178831106a2de45b084b917d600745ebc15b0bb12f265e3828b14e228bc5e4880717962d8441a8b7717ae2fba5f6c8ab13592fa620b853897c315a429d8bd997c2260a5ebca2f14e22f1c1458bc917962fa25e4cbc705120a0c5568a71145e2f5c5e48b79106220ec5bb8b6102b2056c0a9808d17822edc03887710c2614142eb4bc997ae2f1c1448283155a29c45178bd916ee20d45b0815902b6054c5f58bc9178201c42eb8be589c21dc25eccbd7178e0df45f24bd797ae177c5b0883516ee1e345ec8bd70bbe2d8441d8b79106a2f545bb4be996c220ec3e08b7897af2f645e3828905160a0c5eb8b61107620d45bc8b7717d22fb45f7c78d0ee12fb63b0886d10b12fa6404876510b221c41c14bd7955a29c451785dd17d62de44188b7717ae18540384bd9978e0a241458aad14e228bc1bb8bd916f22fa45bb883516c22f2c2ef8beb8cd2199c0464be997b22de45e3836f17c92f9e359880c97cb22043e0887697c714e45f0c8b112ed2ef600481f117792f665e3837705160a0c5568a71145e20c441d8b7716c20ebc0388bd78c2617745e5c5310a5e00725e3caad145e2f1c5e5880710120e1c5eb8bd916f220c441d8b7716c20ebc1d685dd17b7184c0384bd997ae2f1c5e58809070e0e244038aad14e228bc1ea83d3179202343ba8bdf16ee20d45b086670bbd2f5e5e38bcb10120e1c1c48aad14e228bc5e68b7907aa0f4c04684ab096e2f5a5e5cbc7155a29c45178bcb16f22f845e4877917b20e1c1c282fd05fe2f6c00e4bd994e22ab45e58b7917c22f243bc8773178e28bc5ef8bd916ee20d45b084b7011a0f4c5e7838897c32f2c5bc8bc7155a29c451783d5070a0e2440582fd05fe00745ec877717be2ddc41a8b610cd2177a5efc3af176d2f665568a2f097212bc5ebcb61106a2ddc1d783ad00e12f2e5e38aad14e228bc418883b16ee2d845e584b9179a0e1c5e7c2fd05fe00725e6c83116ee0ebc5e74bcb8eee2edc1d78615070e202c2ee4bc7955a29c45178bcb02f22f1c0ac815b17822f4c5e48b7910622f3c5bb8bb717992f4e3b98779056e13540384bc7979605e45568a2f16c22f4c41a8bc697972ab45178bcb02b6053c5b0883b106a2de45bb8bb717ab220442c4bcb955a29c45178bc117aa05640a98bcb003a0bf41c08bd70ee61de45db84b716ee02344188bd897ab2f540af817b16c220d45bb8bdd8f1a21725eacb61106a2ddc41d8b79145e29c45e08aad02962edc5ea4bcb955a29c4517815902a62f0c25c8bb70ef22ddc4188bca97b72ab453884b9096a2d84046883b17b30f4c5bc4bd783462ab45388a2f05b602343eb84ff16f22f34418883b16ee2d840a98bb697a72d8441a8b77179a2ab45178179075a01c42698bd297ab1f043b94bd396c220d45bb883b16f22f464408856979f2ab4517883110762ddc5b083ad096201c25e6caad14e228bc3bb87750d721aec00e815b02aa2d8441d8bcb96f22f263ec87d70119232e465889b80ba226c45f4bc7976e2dda5e2c89500112f0e35c84b90eed2f0635c86bb00392efe0048bbd80ba22544f188bc977723244f189709773220442d4bb78f361e640384bb5896e199c2eb4bb390122e825d8c4570b012ebe03c889913ca232a5d6c8cb00f12eae1fd83f70ee12ea6295852d00392e9e112870e974b04142c24ba388ae2e86115870e973f038c2ad4b9d81c60c725cdc15d001601c25ccc02b015205dc0ae807b00e1) (ReplayFast.packedGroup 6 0x1d04516421f843e28f41a88a1c945b34ec5184a1d843e28f407880250046326440a8cad148a043c50389ff004600844eb89df114e22b44bc88ef197a048c51081bb145a287467583d907a20f5c520808d1432220c32e884110ea1f5c51c4cad804a008c41e8831107620e450c8a41145228e464c8027004a0eac40a89d7114e25e44d48cbd1442183c42e877b0f261b345184931919e272c4984c6984261bda632c2050e8a1b8a631c7a50762216262bc4450ddd28761778a0713fe007c19b833d06aa084c508804f195a1ca43928715143a28c42cf851d18b530ce291880c97531ab44064911840a1d14356878b0dc5234e5d4880c914b01e445288d2843f03c463180f5122228541a18911142a30cc012802300420c2410f89231252229c45688e912fe048c65e8a210b4232e2488cc3318ae30ec1098023004233845168911115623b46a949119222259466f4c33804a008c0108c65142a0d0c1848923114e23a409181bb18d1259e4d989f712bd087e10f81bb145a06b468e8a15004e0094011802110522094680835d0e2a28745088c33049a243448988a7115a248c4bc8967061611f41ce850914821aa42f086190a7e2882619c715004a008c1f0830b124e1d044558a31135a34ea10fc0210046048c47688ab12ca2444013802510522094680835d0e2a28745088c3308f2092412682e1088a087a67bc8090ee5318e0788a2519ee348467b89ff003e0d0c1a68a151422221466b8c3b05de2914111883d107620e45d48a19145228e44068c631782198425b8d4d82b6177a67bcd5119ee28b42ca8d4d148a20ec5148d158a5234526a9c1bb0245354667b8c6998d228b267bc9ff004e00940118021003e06ec09188e911d6229c454892312f226a44ce83090a7a285451085210b1e30942c286310a021a042f085550ab20fd406e801d05e6203435b86b1146a118c5188d3b19ee1c6c5084d4f92f227ac4cd4d4d940e27fc32c8587104a21e443a8c150dfe06742434d4b87ea118a6a4c3591055351e1d5885c9a8b056c1c44d438f3e01c26a0c9e10492245645789149a7f1e2c3ff490f93b6243a633c1ab05ae0f6a632ccd718ce29141e8887f18c934f65228c679116319a69dc027004a1b2a69cc42d0dc134de38f881a9a1b1e8c6864c57867e009c0108343069a28545088c3b0456209c51a87150ea6287469b844518ae26ea69bc715042608ac3a98a35143a34d622286f499c708ac3864cdf804e00940108c3b06b2084c413871519c6092466f8a1c9a670bdc1e883829a63343c4864d2f8cd634b63ed88749a57115c3854d298246349e47788ad13be2052692cd1911d1327643b8c9d10f1348e16b808c9a430cfc1a68d131421347e454899c9a3b0d644144d1b9a3224e2671c02500421c543a98ce29a3327ac4914d178e3a205a68ac64f0b05344e3a788269a232584687c9eb135134363d280709a17048c684c9df1a0f268c4774d05985a2662681ccf9102534063a6882499ff1ebc37c4cfd8852155267dc8a913b123ce4f188f299f327644ed893a99ef1d4c63f4cf58bc20e2c42d4cf38a52198c2ec4cf18cb221e2677c2f1070533b639a823499d720dc4188a1907a22912674c3ab0705339e17b833699cb0c543734ce384922842670c027004a008c0108c3b06b220a441385a10b561c545108a1d0a7a25e4453890d12c2092466fc479142211141158a3499bb19745fe4cdb93ba2fbc3784cd98a7a288266bc2ef06b20cda66ac8ab1221334e33084b70bbd334617b8382999f108c2aa4ccd8f5201c2665c7c710ed332622e8588998f275c662c9eb13d1330e2c7882a9983163c4144cbf86b232ea243c595110e196435385830b0e14ac27a8825090e118a65ec027004614f265dc891105132e60dd8a2c996f1cd44124cb58b1e32ce2908584996316644124caf8a42162c32c8582995b00940108cab988a0922635cc6b122132962918ca49953325c1824ca78972177a652c6050bb1328e457892a9943165461a4c9f8f8e21d264ec66d0f9e023264dc79d1009326650a8309192f248c4538c9593ae2052649c9d7192327ac4918308991f0bbc1aa8338991b22b44bf4c8b8a7a32264d689d112f9321e1848c8592fe320e4d18928990327ac4bc4c7f86c620aa63ecbed124d31ee270862a98f327dc4fa4c778dde31d661689d498e7009c01286cb18e32fe440b4c6f8cc61622636c96518d727444ee4c69910e22345228c6790622902632ca19106e2902502c9d5102927f617d82f90039087e502800113fa01e410f88cd120b274c4824c63940e27fc1e783cd0119318639b87c70e21317e01280230611317622b8c48988b31144884c5b885a128a62cc72f1049315e23c8c55915a259a629c79310b131462d28824989f11242b284f10ddd313622b870e92b3274c4ac46458c8a11242b24c4b88761bba624c5210b1a1612623c965188b22ac4ee8816988722c44ea881698831f1c4014c3f902e30f65fa89229867009c0108c3298770bbc1ac83389873165461bc735186b22444124c3388f2139c23e4c3188ae1cec2cc870f100e1612617c397060930b64fb89b2985713740384c29882e1b2a613c8870b5e20a2607c4d3181d3096290858f0b05308e37286e309be1e840384c218dca1b8c26f8430982b140c60a4c1f8fba140c0464c1d8516)) (q (ReplayFast.packedGroup 6 0x196418683ab0eaa0f6c380833c9bcb2ae44d48e1b157a11b4548872503c607bc0f68aa51c52227c5508e39151a0cfc54a8a49140e023c6f289d913be22a4456893b11de39141c58e37075602fc0638a99037601741f383ed117a0f0c11f88970242237c07d4e4585de0c7a44fca8d154a2a4455e87250a6a16342c58a9d155a37944ec89df115222b449d899d11de227a471c4090ab9227e022833f152a2924503808f05de06ec09181210176028c18f838b07ce0fb40c982e101f6237c4718897113e235c46680d100f205bc28586869c8317d45564e2992f238a4546859b0b222a7455084171c82390e05d853c9c83026c04c8105027538a62368a911c362af439281ef152a26a44bc81e3157238a42c58aad1c7a38dc71fc0bb1ad138f617783189c6f0e2c7194e29821e1c940f78a9503ce07b40f18aa11c520e2c71c8e37149a282c05d8e23063a0fbc71dc2f305ea007271cc77f08321b1a71bc7251c662ab42c98a9d1c6b105c29e4e3386a606ec40d89d913be22a4456893b11de38c61f6823f024538a602f8a0b06320c8417a80e89c3711b454881ef152a26a44bc81e31c360d647144e2f8bc214e2714cab91c4e2a842d28a9d0e4e38a2716c7351116209a715c9f711cd38a655c86c70ef61df45608e190a9e385c18e4e279c2e14f405d831c9b93027c04e8dc89c4b381c55a4e1b88da2a440f78a9503ce07b44bc81e315722924503808f00be282c70d8a9d0b4a16ac2d88aa1155a2a3420c84111c4614ec2fb805d117a225c44a8009014203a470b83590639388e5248a07011e02fc0638bbe9c37383c2368a9103de2a540f1841715420d6470d4e21897a10144064e1b8d7e16a455c807d00f6293403180611c36385c3d5831d1116151406e810d0672209c40687351c3f076c11a4e1d8e6a381a70dcab91c2e0c742a78b9d1c33222c42b4e1785e237e270ac07d00f60eac1ed887f10ad384e41c8841158a38461e88a989c1f16642c78a9d082e2a82706c1b5018a0472705c3bf067922664f288989c1306ec1f64dff8372232e465807888db078c2368ab5013a02646ff4e07813e027403180610f8e3104702c7ab0ffd380e14f829907d937fe39c822b04d511b655c846d1bfe380641c8ac49bff22045cec83315811b0e1b1827088db25e455c86c308da1dec3be86c51582215c4bc8b9d0c1e20fc5544dfd818a0c1a5cec5e10a722a82361c1e3013a026438a87170e321b0c1388abd153a0d8c2d285b1152a2a8454686f3819214f2236c9a903c6027404c86c708121bcc54e8417154237dc55e846d067e099c1098b9d0de226cc6fdc8b113aa20425cecab90f5a1ebc562833f10ee0cb41a28351152a2e74546446d9572078c20486f3153a105c5508df7157a205c4ef88ad11de2764454899d13aa22c44d9846d0f5e2b143d6887707a237e64208a9888db1bbc21d844508da11bc55285210b1616445568a8d03761a14090863101e216226fbc09d01321d3c6fac35d04e11bce04f809d01321d44401826b093a09c43d6821308760cfc37989b31162275440b835d157937ce1358df18f5a084c3784def868a0e341824ded8ea212726f5c5691549310604f809d110231026f4c73904d5379e45e805c9bcb0cfc40b4de38cc62a926f0c09f013a1dec40287c70e2a377e3778ab49b9f18c431b8dce9bbb0d2c40a4ddb8b622a346ecc0c90a75375e39f83531521375639184170d8d374e6bb86c69ba322245624dcf8bae2aa26e6c3bf07012f1644b8bc49b9711142b24dc79b8e277a6e4c77b1009371e646853a9b8b22a44ec88149b8703241834dc1893a2a726dfc4170d8e36f6644853899a714a46694dbb8b12160c2c984629b7331f4364496b93c625aa1dcc3f709a210da1dbc3b900d60eda6dbc5230bb136d642d88591b67188c6864db1845609ba6d7c4db09ae1b826d6c7cb045e1c326d5cc0f0975358e22f8d629b531384038861f0f55369e26e84309b4b14ac22e870b0b121f2c3e4810b0119368e6d18b310b2a2cb26d1c5990b562d4a6d0c4dd086d367e3e588029b3b026c04f8aa5155a16543534d9b8f8e2ad26ccc03d008216245344d9780c2018c04f87ab1009365659e87271705364e3ce8ab09b231c54016802f143e1c843938a371466363e35586e49b1b0d1c02281229b172d7c2c78b4e9b13361c59a872715e5361e38c871b15cd361629485df0bae1624057861502b9360e2c184850b112f6e30a8bda9b0313fc27988029aff11543854d7d900e156a659c59119652fd65fa88169af71cdc3864d5b9ab6205a6bcc345102935de5fc88109aeb14742504d73877e0cda6b8c9d7102135be11183389adb27e467d88109ad727444b24d6985de0c726b3c9dd1021359632b84530b0d358e3e4870a9ac30bc45f34d5f84620ce26aec6330d01356e65e8d599902275a69ec8ad13bd28761598070942b087c5068a3d142a0cfc69e8827143a20a250aca3d043e283469e8a15143a355e1af882899b30d944144a15804e00940118d57142a0c2449488ad104a25fc66c4d5786ca209a66cc5a919b134f651e88851a793556640853e9aa3084c19c4a1d8b5228745104d21916233ae4c1856499c316744154cdf945a1bd265cc7c11821261e4ed8986995b2f642b24c9993ee260a50eccbd12fa22ac4d68a1c945b30b44d34a1d8e2a) (ReplayFast.packedGroup 6 0x3784562874d1d262a743648a2d1ca539e632986a49cab1d3473c8a9c9bc3045472a874d153a30a46f08aa09cab269c458874d0e6a2a7474a8ab49b933a243a68e671b9221fc6fc4dc99cce395474485a51542045435f809f013a02646e486c9134e26b445888ab136625f429e8409093a10ec7038803156a3a663d686ee9cab1c5473386bf110a381c4138ab50e36395274bc43b09393a4638a87190e4e2ad45488e8f86ba3a3a744ca9d157204547448aa11d22378655c8de11c013a4e55c809f013a01fc03e877b1d0e207439a87df100137862d08aad1d26045455c809f013a22144138735156a111474a88b1134e1b243bd877d10022b043d68bd11bc2183c4dc8aa9115618cc4c485649d2b111444289831366159437786310f5a21d2749c6bf022a2ae404f809d1042208c6e488030d921eb44d388b1136620e45628e071ced3a4655c86bf0e2a1c6455a8e071c013a3e04e80991b613a361ae83389d0f1df47434e89882e14f44be88ab135a1b34614877d0e2a3a1e7468ac09283045455c80bb12822a344198ac11d0e2a8474485b1153a105c29e897d115626b43668c290e2a3a364458dc89d171c8c6bb8c289d132af455c811512822a3474380bb10662b0409b809d01323a2438a87250e2e2a446d88ab49d132a8440889d7114e25e44d4853b0d9217847424e8790662b042d485a70a9e2af454e87231022275c45389a90d923a163bd8e8397a23802740c30b1cff0e2c42e4941928237e273ec363104d39ee0d886849cf3018c03086bf0f56027c04e8d9710021cd43d68e7798ae2ad273ac833157139ce04e8099067e36c2712c6bf1ce21c5438b8e249ce335dc36449419cce22044a04e1d97f21b224a0c6bf021e25047338e1d00be282c42d854f01de03a400b8019015a0bd440686bd1c0e1f1c39b88750d1216f270ec05f141621fc42d854f01de03a400b8019015a0bd44068e1d0d79394e38a87351ca62ad2737c2310e2539b6118870e9b83027c04c87150e4e3702735cc890a7d39a6304885a9ccf2b14732c8391571398e1a888149cc312f42ef4e5f992e0c2a72ec351102d25060878e5d1bf122be45789409cbb2ae403f806300be282c420883f15322aa41d580ef01ce153c2a28019015212f42ee4e598fbe200a72bc7351569394e2228e158f5e1bba676c38b01760cfc189830b1529045655c81e3022a229c4748939136a386c55e8e571ca62a440f78a9519da0bc418c83ab173933b60f18e53152207bc54a809f013a018402f8e5d017633b454685a90b6204a45508a9d082e1c9c29e897d115626b470b86c706321dec61d83370776385410988531002209c3d68701113d33b65488e5d0176078c03e807b149a018402f8a0b021e0d3472c82ef01e20c641c583bb18760cdc1df83db10fe209c72f81bb155a1684074801719d9397e1a68123047e0f8a72ec1e31ad1395e70d8abd1cae396e1ac8a949cb3047c08e804503762a742d58aac9caf07bc72ac35d1521394e04e80990e9e09c271ec3591c7937d604e80991be9386e08a88a713ae386a728cab51c9f1c5c4084e4d813a026411582669c971c544084e298f5e1bc270dc1e3013a026460b8a9110221c541388de5867e205260bc725102111b62f0855c822b2ae42368a911bca045244fc6f1156904562368a911c5207bc54a811506ae2a3208ac46d152207bc54a81e31c8a386c55e889f08da2a443928e29067e205c4ef88ad11de27744558965182e079c0f689a915722924503808f0176392c0798115024606ec0da8aad0b3e2a744508009112a225c45e805d0efe38ce20a86c69143102c21e8478822b11b454881ef1c52227c55c8e1b157a305c392833f102e277c45688ef0176392c4ec88a9133a24ec0f68045047e045454e859f155a38cc1f58b9d077e2ae4503808f108a3934340868502e2131402e88c3114224b442083a49c9b18c431e8c051589392e19f811f023a011454e859f03762ab2714c46d152207bc54a81e31c9638f2713c0e31ad137e65ce8ab8982f386c55e889f08da2a4439281ef152a26a44bc81e31572017c5058aa11c72385c6fc8aad182e389c18e8319082e02ec1c58a9d0a7616b454680e906a6028440b89d913be22a4456893b11de38a260bcab912f211b454881ed03ce07bc54a8e1b13522af43928aa11c72385c0f18a49140e023c03f806300be282c1ab8a8d1c9a1784725831f182e03a42088019014202b40548009097a225444b88bd00ba17bc2ee8aa89c9b38e429c853b0822388a725cab908da2a446f2c1ef152a20cc6f28ac09c8f1dec718c88f10ad38a60f381ed1492281c04784110a6e002444a8897117a01740da8e309bf32a8470b856103c619dc2db8df90a7602ec1ab831c9bf3385c2fa8ac106ae0c646f2c3ab1bf1227e2368a9103de2a545528e2906ae2ae45ce81e3135211b454881ef03da079c70d8aa51c52227c5508abd0e4a2a544bc8ab900be282c6f280bb062603a40508e47155a164c54e8dd5082e1dec29c85e1111e217a723ce391492281c0478e470822002444a8897117a0174724c5f70a75391e36385390ef638de2f0885c9bcb26a470d846d1522078c0f78aa51c52227c5508a9512f238dc6f28aac9c6f2af435f809f013a026c03e807b0b262a746ea84170ef614e42f0888f0d4a39146e488010af2))) (q (q (ReplayFast.packedGroup 6 0x3afe5468e9d820a050269ec05f1416041408480e88ceb04b4031805f0c5e193c316412d80fe01ec0968ac50ce619d4601c609115720c4560412d80c6017c096862f0ca618b2096c07b00fe22ac33785c515422a9474e8d3d0c6204b475f82f905de2af440486310bc229345058a9505f600746bc89d513ae22c4453898312f2300c2b24ebf954217846ed82f910fe209c4048aa50bc2293450587411562378475f87d1156a3ab454e848b092a101c17d801c9d7f202403e806110ee1de41bc828c9bb70d7c6ed4eb780c2282c0e982089bb72a8454685b51bb6386e1778a949bb70cfc6ed80c912fe22b4494830705ee3ada096cd3d00f601fc455866f0b8e3a7431885e10259225e00b80190d7904b64068aa51542225c55e887f1c362f9c3558be1156225046e480b91bc2209c0968a8d0192396a6f0c7151bc1386e5508aa500fe29345058ab51c361abc3588469003a3afc54e85b5088a15944c188b112ee14ec05d8ec181fa02e275fc09f013a02643a3849d0dae201270dcab515422a945588ead153a1d3470d4ead888a105c2b28bd90a71386e04f8099180e10041fd849c980f027c04c807f149a018c5058469086e127245ec87f0e2a1c6c4138a911d260d9c1b18dc9151a032454a489795422a94556809d0132203c2d985b7112e35e440a8811152a0cfc1a78715152209c4137820504563ab244bc09f0136026403e8a4d00c2017c50589d513ae276445888a71152260c4bc89a9133a15a42b2853b0a7219fc34080f1014610ec05d840907e2130c0dc80b9093a04ec5e08715112e0a3c00e86af1562386c364877b17aa0d5c1da83d10711225e55c8a49140e023c0e486b100122ac444a8e1b112e1b2445e878100b92f865268a0b0d6a301a455cd3d15422a9431885e1013e026c04c868917c222ac55e8eb9102a27544eb88b1114e260c4bc85650a7614e421d80bb081204f424d8a8d153a03242228417152a2ad45588ebd85de3aee355880c9d73026c04c833f06a205045464eb1900620143e3879d1d5b2ad4755c71715613a7655088ab157a2f8431885e1155a026c04c8dd7151a050409e833f0176395e6e388149baf0d440dd88150d02347e68f89d8915701fc03d806300be22ac345867310fe18ba455c829154a2a8431885e11bae1a2c4558e9c995b32b429d48ab9a3a2a54064853b12ee25f445888ab130626b41ae8a91104a159472b87150876027c04c8445153a1d1c24d8ab108123a8e0f786ca9baf178403f807b00c6017c55686730c5e21fc6eb8d1d1529375e4128aa11bae3a761af8a8c9baf032429d8979114e23a41ae8a91037636343a68a9c97c32a8431885e100fe01ec031805f01e23aac55686730c5e2f8455e887f1d3a20a454a8ea3067e2a34064853b12f206ec45388e902392f8655280f117c215a405d89831bae22c454a89d51af13aae0788aa1154a18c42f0809b01321a2c74e8a951d562af42b48be1130602ec06488b1151a27546f281429d572a842f086310d163a7454a80f1154a3a8c54680c917c13a8e04d809900be282c07e835f01da050a74ece9d1bae347455e4dd781e22a942b48983116225dc4ea853908123a8c17a801901fa2a347558dd7153a105c558831d040a2a441a98eb29baf027c04c807f149a128c24d871508d2375c40b4eab813e026419f8355102e2a4438a87291d53128c54e4ea38136026403d8a4d1d5a043274ec0f11d722a9269ecaa1154a18c42f0809f0136026403f807b149a018c02f8a0b0b8618b433a86271d3a220c3448eb11a7a3aac07880b31d5200741ff83f909362a74751835702863ae605d8be09d47026c04c8ea302860cfc1ad835f15222af439488171d6b15a4757cc9913a93aae550880b1d560cfc04f809b013229345058eaf151a04f405d80ad1d4614ec00e8cd906c225e41ff83f9157a2a44453849b13ae2a74759c729102d3abe550880b1d562164757853b0176032454a831f00c2282c1aa879d04153abe550880b1d563acc43b838315323ad454a838d1d5d3ace4bb88b1130618c44398eb29d6f0e3454c4eb3900e027c04c80631416159421d83290e262ad42228a9d0936128436d83f9086d3aae04f809d013602644148141157a2a341a88eab0a7625e445389d7066e205c439871510053aae05d80c906362a5269ec5c300c6017c31386890c5a01ec03f867511063a744058aa10c62178442a8eab1a7a2a34754833710ee0e2c03e8a4d1d5e3acc54a4eb580fa2934759c33d06aa1f1c11a4eaf819214ec6428eae9d6301ec02f80b702bd3abe19f83069d5301ec52680b3021934f64038aa1154a027c04d8099149a01845058ea91d4604f40a180f101660cfc00e835b06be0ffc1fc8209157a126c3738a9d156215a4391898b1a7a205a754caa5013602647548ead86ae050a754c09b013202ec7544eab813e027443988009d5314ec189897702823a7e45880f11d3d3a9e04d80991d4b04f419581429d47017c50580ad01d93a864588e9f930615a274ec01b002e170c031805f0c4e19642994e9b880a12ea749c09f013a1f043c688009d132ae408a8de11d0e1b244d388b11366399c6e486bf013e027404c8063141622147038803156a1eb4377843b088a2a742d285b1093a2a84546843707f203241fd8a951c2e2032729c3bf01e2335a6f0c1151572) (ReplayFast.packedGroup 6 0x26454685b90222127443a8879077e0f9c1c587e110b13c4e5548f11906a2b02238caa9025a017c0318aad0c4e18ac23885910b4e2a9454e863310762b144408ece993701e446789cb11ca03e2238caad08e204b464d8abd0b1e2a943198ec30b1e2a942d28a9d10fe3b3e43a87ad013e02743e38ab5088a15944c489d113721bbc38a87191d9d3ac63ce8bd49bbf027c04e87151d61326e41d8ac5151a1504556812d0bc2220464d89dd13a226e47828aa50b1a2a742c48875133210ec3d687c71bbd3c164ec89db133a18cc76c4c9b9102027c04e8f111e0a1f1c55a8e4f15621d0c64d4f11901e2a742dd89991e1311bc40d4f059c963b9a238c4711d8539ce177880c90331e7440044718a8204b42f088190b1a16442c78a9d157a11bc4408879065e20342388ab502122f82238c999151a03c443a87ad0376206c4ee89d913be27444ed89a31372267447786ef0d0e11c40904e5183761a0468f881a9c4f0d4c7398a9093331c5438e8c41156920665528633154a03c42b4898313ee26644ea8e27110221e4197880d1ca2169c2d480fd153a2af45f088190e3a2ad2713c9991c4e394676c8a8c9c4f0cfc4ea85a9157a35e41a78a9515222204713820510ea2ac43e38e509343268c4d04ea78bc215242908ea7154a2a343198dd69dff14845d848a987a222a277ec01902b63982682c49b153922a6454812d00c6017c44088890c5618bc2918d051ddf1f0443e4d059dd601f4030828f03be077440648b1901612e45e1837f0bbd1bfe21386e10dfe101a454c853158204b4787887c914f026c04c83650b523bf2186cf090d0104b63188eff1dde229c4428abd0bc21a2c556830d1bae2a3403d807f0cde171c096852310da21c44548ac100c2017c1ab8f0491532b045528dd7151a018402f88a913aa22c44c18d051e0b0ef46998e55906e2a62682c2ef066e279e07885689153027c04e8a4d00c601845058e4b102a35e43ff834f152a2a441778e27066e203410280fd17821eaa453ceff15823bbc1868aa5025a18c42f0809f013a018402f88a7157a341438a87410e9e2ac45488f111e0a279c4f688b1115226cc4d58e550f8221dc40083d10ef60eec4fa86c9152a078c71e4f11825a3bfc560838b073a2a541ac8d1d05de153c18d4d05813e02744128827100616a42d285a106ba1eb43e38a8d153a2ab45488ab50376111439086811a0a1bba453cac1114e3c3e3e08e749e1b1c7440849e986a22a32453c09f013a200c72589d7114e27a4782839115323c2e1e888769e1332644cc4f078ea22a42782c09f013a2134419877b1e072ae43e088009e031c5440b4eff861a04b403f807b0c1e18643374efd81c6050a77dc81515793be65608ef790622b12754c09f01321c543918ea89deb0e4454c430d861a3bbe5628eef11553bce04d8099020a3bc61af81409ddf04b403f807b0c1e18643384eeb85ee0e0275fc3bf10ed3a6621d8e989c4b02ec7764ced921e26724d4c0dd063d11be04d8099067e0d4454681050b220502186c05f00c61964331862b025a2ab431885e1013e02744408e9308de2f5440288010f5a21cc3e3830d156922b60828cb2861b1c54290807d00f6018402f88ad157a163c3a0874d0e9e20a4558830d152122b62908dd7151a16446eb8a8d0e2a20444ea88b113661bbc21d8ba48ceb038c546446f80be018c32c86630c562204749877b0f3a2ac46768abd0cea2ab431885e1013602642378dd71d7d19d608a8e2488df0cfc02f80630cb2198c315879d156233b455e88810ef604b45568521013e026433a8ee718821eb455a8717102627544eb89df1162229c45689b3135223bc37786c70876102425085850ab62a740788127017611bc08f8a8c8ceb0cfc55e877b0a421c543f0881310ee27544eb89d91162229c45489b3135224ec36483bf0e2a0cfc19583230b0a203421d86fb156a19d437a8751152207bc11c8a9507d60d5c0dd8a8c99db017c03186590cc618ac440812d0a42163c41287e11dd50c361868a95076a07bc67688b113661bbc21d858505ee0424406815f0712077c1474ced9242269c3658ced1ddb10242ad430d80c6282c1868313101a156c1fd84329dd7209439a874d105219d443b4ec7912e20324fac1ef0d9119d603f8a4d06560c8c2c2880d0802118a096c06300be04b433a86590cc6189a33ac675025a2a84318806300be2b147638aad0c4e14a42e285c71cce3bac04e809f0f1a20043d68ee90bc23bb445889f510d60efc1e28a9905ee20343b583889ddb1c544cc89a713aa204455e874d0e9e1d0454e8a911562105c34086cb037607bc5468a9519b3167466c4eeb9dd21c543c685e1149a282c3f3888b0ee22af44048bc11022375c4eb8a8d114e03fc4bc8bcd01713ba63c6809f013a026477387ad0f7e201455a885311162af477489f51162275440888151c9e1c7c19f834515622a4454a820504e13ba6435883d077e334454c4ee7813e0274401884f0ffd3b9604f809d11163b8e39a88029dc336c45484e1b9c36203276fc77b0d8d3b7604f809908ae1cec2cc84a09db716644154ed983761a0276bc0c906113b563a78a90936f276c4db4ed383de0c1463e8c289da31e343ef4ecf99362ac2766c0c91b8f371c40b4ecb90762aa2764c6b30ee13b1e096864f1d8b2aa4761c83b1589)) (q (ReplayFast.packedGroup 6 0x2a34550807b00be282c03f80631e9612f40748d851e9a2ac4755ce0f0e32045436589ad13a225f429f80c9152a0d641d5831a9c5701fc0318be10d663d2a477caa50c5a2af44d985991a7a293403f8e2b080223ba715c111154a14a40968e21101923be4778462936718b455e8d3d02222a94294812d0b0626cc43f8879065620a24d9c111154a14a4096862d157a160421d858301e234f43078aa10c122ab45058a4d158a3bcc0848a8d1c4220345e08ab917c23aac55a8829104a34743d7833f0e2a2a5437780c9136606ec715811c9d5718b455e888b1a7923ae4ed88ea9c433c4c4fe83fd0bbd36763b785de9a7b18b455e812d1a7a19dc4488d9c9a7b2b04552862d157a0444294812d00be282c52680630c5e163c61285811de604244558ac51a7a039c2ad83f513fa20345e08e749a7b04445528529025a18b455e858100f6017c5058a4d00fe018c68e82ef115220340ae8bc1080239825e7c71b1d45258e4ed89628c5b2a943168bce98ef163477f4bcf9c423be2477c1110a5204b403e80611416293403f806308ba31dc4068bcf1e76177c25e878d0f7e1dcc0ee828c8c5b04445528529025a18b42c4858311de11744fe880d18ef1bec3828ee691df0444294812d149a01fc477859b08c610041fe880d1e26177a477cab50876388408886090c1e203c294807d00fe2a342de8e63089e122c4ee89fd1dce274440687ad0fbe26e43568eab0ddd18b60888609155a183c5508aa51c4214a45058a4d01e2042469e8105151a3d2421d8f5118ee214c73183510376277c4d188ef023a032454a82ef0c5931de55a8ac51d860d4476888150e2a31da7a8c1110a522f8422e89fd10193d265528e211cce0444294812d021201ec5058a4d17823b144064e21822214a4096807b00fe018c7a488811d26377c40c887910ea2ad43d6881113ba27444dc86ef087616241e8832f1c4236127a7cf0f10e93d265608f0f1e913d365058a4d003a27f46004f4b803202bc7304f49825a2b047a3c8751e8b20dc4548a989e871c5c38e8ab1153a16347944f4190fa0cb43864f3f8ede0e1a79ec76f07113cee03d805f1d9527f65058a4d13f93c4e03d805f05ee3b2e17d815c9d8b14a42c4810905ee0be46c284b9003938ee5058a4d1c76203270bc0af070518b6406831f0802075400e446f83761a1a088c12d013e026c02f8063022211bc3138e170c59234e0828a8c88df3c4c096846f1d8a20664408c9e88df3b2c55e8f130c322ab440c8ab102222aa455a871711a63b9c3d6846f154a18cc7538a9d1e73111479ac5650dde3c165f789889d4f027c04c8a4d00fe1284251841f08d111be78988d31dce1eb47658abd156a20645588717022204b4290846f0b0210ec3778c43988626ca469cea71e26234c5544ea7956a2aa40968ea710762b1443a87ad1d962af440c8ab10e2e3c4c30c8aad02222aa4096809f013602642f0881113ba27444dc86ef087611c455284451e0a2a74546849b0aa6050a761c09f013a3cd2753caa91d4e3b0a79ac7ad0f5e20043c68ab89d4f0cfc7658abd10322ac438b8f130c322ab40888aa9025a018402f85e110f221d41e8832b0fc2216475383b51026160c1ab8aa51e0a2a32765cf13022204b4030805f1e6a3b2c5628879104a21d43f088591a3a3cde1e883b49da3027c04e807d00fe3b9c76888049e6b222c7894f33827a2a3240cc8191e253ca638a871d1e5125964ee804513a2259423c4f3191221a9a797c2f117513cb6397870c9e571d1c62d4f2998b62a7240ccaa91032234e4408ec29033234c40c4c5b813e026462d4819813e027440c4f2782862a32792c8111e47356429c4f2180fe018c00d81d109761dda469caa911a61f047614f1b8e8634e270bc88f0d4d38463ce809f013a222c6ddc7411009234e78c8aa888e314842c04111955204b404f809d00be293403f80630bc211c433b869702222a946ce858b0b26165c55e8aa10c5a2a7454683511c222ac478d8ec3133221e474987c70f3a201455c88171d9a275c54a89eb12f214e429d8e17081202ec46988070d5e1b546dd832b0639320e35582050e661b924bfc97f19060c1a78dcf1b0e2a3b9a78dca8d157a17841a8881713ae27ac4bc853908123b3454a812d1416293403f8f1b100e1aac35786b11b76042400e4f1b8f3a234e5058a4d10b21b9c18781ff11a53846391841717eb14e45fa8978822311c434b8aa9025a017c03185e102222af42d085ab154218b454e8e111562105c29c897713ee26cc76188750f5a1f1c55a8445117a1bba708caa91d8611c434b8111157a168409688790b5e2a345508f1b1c213c7e00b801b0a653c6e2f08f1b0a7625fc4d189291e222a541a18f1d871a0c1a78dc0c9152a3c461ac8741104d044655484710d2e017c03181110c8e2b147888f1b0c59233646680789e373a4c78cc83f15713c4655484710c323c4273bc7ad0f8e39da78bcc7710213c56663881082232aa40888ec293d31cb4370411188e2017c03181111e2a18b42d189e89e2b0cfc04d80990bc218645508351151a16b454e89991022275c4ea89eb13ee25e44c1853b0ad202ec767c0f1027504462388697025a178440a89d713d625e47898619154214ec29c8409022216b47678a9c822327544fb89830ad2159421d89d913b624ec4078561013e) (q (ReplayFast.packedGroup 6 0x3b94401874f076a01f45268d1d104615e42b882ef0672387c40646cd8ef622143f08827104a0cfc70781150d9a26b44e88927060a396a6d1c8850ac20cc442d838b17a21dec7088ab11d260eac54a8da30fc2209c412833f0b1e1674707811515422a3436680c91362328c1834da3910a3c2a604c08d181219b443c4beb91022f443f08827067e20943bd838b12561c6420b8ed30d8e26b44e88927060e03241ae8ac692572f443d1838b0f9e1f343e08a1f1b4629845668d0d019205e41838beb12562cbc4a185e3130214ea148ce130f9e1f343e382911e8e2f443f08ee71e9a20942c78b570f8e1f343e78e1305223b447a38bd11dce3d343f088250b1e16945968827067e1dec1c587191ea60d745754f5383de3cac4fa4f4d95022d6c04685210ab23d342ae4f51950202327a6c0810b1a19b46a588791e93069c2c44f478f9e1f3459f8a65011a19b4798c3d910f10a463e08ed105222d245118bd11a1a0ebc4208b1697d72fac774c5d90bb6100c25e42918f821f341488bd11dce1e8c291855d005e3c4c6868e9582f21772148c7ad0f8e1f045e88ee70fc20adc3bd8e130f9e3ba42ae855f100e202c29285271d2a2e1c53c8a37104e16a42d2801d1a1a0cfc56c8b35075e0a441ae8d89146e0c041088af303c207bc02282130d9234c41244e959e9216942d08f31143e28bc74a8a2a9e6316842d28d0d075e3cc45b3884116353cc67a384450e323cd4319883f16e53ba63d687c70f822f443f0877b0716384c2048f31145a3ba44128f49971a20fc5b448c993c62322774cf491dd13d2e1ae88269e933d1c2d2883f17193d1e41f8b369e6310245c38825104e169419f835d15e636240f786c71e5731f41824a2d888a1c645164f1387ee12f2774cb690b4a2cba516c6ef145a1b1a773c02b03063432768c7c114662df45e88d0d075e210458f4e95888a1c643198f349c2722044428b9293b300ac017855c93732ad445f8ac5112a2b0409687c71e8d22fe4558895956204b444a8ab5117e1c5440c8ee7158a260e3df8e64917f0dfc55e81110c122ad4198860f1542158404f80990bc23c9445f8409082e16dc54e89798e6e128a491c819158922fe55a83310222183c550837f0c122ab455e85e110223c944eb89d913aa102420c8417082227ac4ed89f712f2248c4ce89830a7622fc31e89b9158922fe05d8a9d021e2ad4524809f013602640478a070aca15a433f8681087603c405184e702d2127409d844d0e7e0cfc4ab8a9113ca22fc46c805d019a37ee0f58be387320c124dcc12d1031225619881110c1e2a842b0837f0c122ab455e8ab1025a292404785e10e2e2f8c2db810f112a393c4eb89dd13aa27ac4e889f712f226e44c1853b0dde313c37a856b0aca0b14051863f193522561bf8abd15621c5c44a88f99bf6260a44ac33108760444307837f0ac218242f0812d157a2ab45f185b30b6e2ac438b8aa1013e02647278f2513ae102420c89eb093a25e429d8895158a22047498ab91c2621e244acabd1562393c4ec89db133a275c4f588f9088e1124087863d0ad219fc34080a3036606e42358a49011e281c3a8850f152225c44b989e313ca225446488bf11b2002403c805d019a08540f482750399388629c8c890d952f8e5588aa117c62b1438b86eb0ac2027c04c807b00be293403f8e4f1e4a27744ea8409082e27444fb8d05153a26e44c1849b0dea15ac234821301e2006429783fd0bbe38840ae8ceb87a20cf25f1c7170c7a393c79289d5081227dc6828cea936721fc43a437f82223ba43078aa106fe2ad41988e1111162ac45f18e93136622f645e8e8897c70444774860f15423844558888b06621824556837f156a17845628ed10c7a1d347568a9c93670444774860f15423844558833106fe2ad42f089b30e2a1d3454e841717c63a52787c88510493ba60968ee915813bfe3a68ea69dd320c45628f0f18213aae10986f49a0b027c04c843b088a34126f0c2ef0635376e2e4880c8c5b0bdc19e437f8c5a04b41bf8ddb10fe37826edc62d02220dfc6ed85cb1d562ab41988735158a18f47744ddb82220dfc3078eab0e6a18b435983310ac204b42f0880d13fa12e42ef8f3b1162213c4128ddb104d0dfe755862d0d660444096805f00c618bc291880d13fa1acc25c85df1e760dfc60c4d3f813e02743df8d3e9d8b16947954eab825a027c04d8eab153a16ac7984eab866204b431681110e6a158403e8061149a01fc23587bf1d5525ee4ed897a9d571acc3858461003614bc25c87790bbe0a34715c37f101937863e888748c5b1cd43168ab913662e726c2ca991a7b0bdc40649b391162092316cab90c5a2e724d5c9db135518b6198862d1c2223be7038e668c5b1cbc6f08ab0866304440968aa50a5218b455e88ef0b123614406833113662ad439a870e9367044469e860f15422a943168abd1366167454685291b0a2034526812d11de01ec1778a950192282c76285e11d562ac408a8e2a9d5734f43168e6b9c222af2715c599153a383c38c8e6b0d953616552812d0c5a2af4088852911de16244d98599153a16745468d3d0c1e2a8403d805f141601fc03185e1101238ac55a8f131e963bfc07486af080a2ac47558d849e2704b40888aa50a5223bc2c48bc1941629340848bc09dff14a42c48e2b156a20242cc8a9d0b3a) (ReplayFast.packedGroup 6 0x24d40044909926a242245dc935117501e64cb80789173265c45c48c39396230a451c9cb114525164e5895a9287272c4a7489d93a6227247fc9d311fd236e4e988da916f274c45b491993ca270a48bc9e5132124064f2896c91fb279448c48fb93ca23f246cc9e511b123de4f1891691eb278c48048df93c6237a1f9c9eb07e5231e4fb88c691e327dc4c741cd92860732052c943014923564a188f0919f268c4674173934605ca468c9a313150fce4a283f2919f251c1f941cd91f60732463c8f7039905ce47a8172814b2354052407991a201e2461c8cf00f10176463805c9183230402e48a391860172004c8a30011227644e8008983b1aec60e4ed38e4e3b4a37fc6b50dfd36fe38c8dbe9b4b00546d24f5d80823d7205bc0b5016d3b361a58ecc9dfb14c477e4fa98d5a3ea2790c1d51e413bfe2d28efe9c1b0d0c7064d97813a365a7c5c3671f153d6e0208f5a9ecb0be47b24ce985e233a27e6c71b13e93f2e4408dde9b5b1adc6d64c1f8082307a60cc6b318310b9604a82e4819f008c06740d1804603420f9c02503e503ee01a80fa81f300d407c421b806e086a10ec0370439112e01c844a889b00e4226441d804e107220dc0270835306e35b8c1a8093008402440478042011a288c0970a21143e04b850e8097008402540cd8046033276dc7471db53e261538f888d9b027c3664ef38b3a3bca69fc72d1a7d352e0208d4a9d2722047494da7805e369a747c73d1d1d36860178da088d30104234446180821182232c04108c9119e020846688c701042314435805e10d2029c03b00a5147e04f851e81cf00ac07340eb805603aa074c02b01d103b601580ec85db027417641c1813607020e2c09b0389013e01d804e838f026c0e340518076014260ac0411829043601e810c886300bc21840ef805603ba108c02d0421070e04d81c2846b00fc11a4437805e10da219c02f086510e60178438841f00b4107420b805a082a106c02d0419082601682089e27134478943b9805e0ee27e4c74910553f1e0dd834307cd3f160c3862f1f8701bc1de4fc1896e175a7dfc4b70eed3ef622f87129f771e3442c4fb9896e1dc27dbc7fd09f220127dac4b70d661f4c3b84fb3809a12827d8c4b70a0d3ebe02681429f5b1d9c2ee49db860a24964ed89249f5710ac3744fa98f2a1dc426886e09f4f06941c14fa58f1e1e440384fa385060e02464c8c900f13e86155828e9f3f13743734f9d8c623e6e28486849f3306b43434f97818a0e8c18348c580ba265c4624f958c8e15927c9c80b07053e462f38b40926324c403c4899913200224a8c99712a133de67b83809f1f017420d88c1129b274c4a64f8d871602ec183494b92e627944a54f8b8ea616c44174f8983a2083a0ecc1d903ae0e027c3c5e10d013e1615383809f071eb443e4f819d6a20427bfc2d1071120b63a9859910593df62878bbb977601e27bdc28b07013de617883809eef1d4c4154f7583c609a270bc2ff1c2d3dce331887c9ee314a44064f6f8876142424d4f6d8e92209a7b5c42b0dc13da61c4838102f22f4a763c7930ee5350e3d08d42816f02dc763495593c625527b3c22b06693d96118833c9ec7148c307885b1b6e3d862eb82b702f2303c0384f5f8e3a11144088eaf0ad939b635b8e6c9ebb118427a85030ffd3d6e1e78c149eb30b541474f578c4618840384f558c3a187c0384f4d8c761a1427385649e9701b403783b49e8f06ac1ed4ed18e2e204c72dcc750de933ce18e8319030603a2610cc21193b00bc37246cd89b6147a148c2910d9a00f401f8c3b14b130263a78e7c8d9b33cc3668885193a0f5c6044d99882e2cba604c6cd19e63022692c1f90dc534466888478852333cc44286cd0ac20a44331852910f221d46cc87cf18130f64046429198120a42691c03f1a4530263c687c11a4a2f52148ccf3110a1b341488c091c3f1f3c65ac3d310ed302665a8c089b0f1d3c7a54cf38cd62ff2148c885090e0a445ea878d0d9a384c6c3887917fa0f646794e138f9e383e1eb88769b0f19b43358cf3811a32d6536883f14f924ae015802f0ab5121e2cc8d00852334943e787cd0f821b3444285610522121c33185290c2621e46cc808d0346069c2ef858907fa12f2243c29110aa061c49588850d9a34943e687cf0f8e0e2c679806f00ce0acc243801514f232d453a8741135a20942a68da6996b361c65a4487811a19b443c819d034e121c6128626996b00f40208cb514c133ce148818706020ed25f5c1ef082e38824d6c7410dd10a4644286cd1a4a15845e882b70f3a1e8c3f08827104a0cfc2ce85950522198c29488790bb2068c0bc8b9a925722143668d250f9a0c042b0874f104e209419f83670b3216544d68e0f056e21543ce83b502f233cc148c80f108a0a443e0892b17d62d8c41f8b7c97d71f1c1c5841717d62d945b88ad90bc603244bf85389c1f215c40281871b470abc1da49ad8fca26b2692c38b0d9a221443a88770cb219ac3368da3104e20942c7859d0b320d7419f83d7011a29845388a5514ca294402281bb0192048c69283069b472214366887710ea19ac336838b0e2a1d043a6874f07ae023401e804114c229d465aca5506823b4c65a8a6493a314842c78558935b147c26c88568d9b22142b0805f00c2027404f83311c223a4c5e8885b15620e2c6d186cd10ea))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac2d8905d171644245c181ef14e21c6c525892712521dec5f68cd5191a215c36585e117b6106420882970a76442e06580c31bce23045e288b7042a0124124510998a61e4c356874710ae1b8c1598bdaa20f291c5628535167a3b4c5c18c530f261ab47a5885717b60aa41598bc308621b9a882c83d10822e4457d8349102a275c68c8a711bde2e0c0f187930d5a1b8c42b86e70e2a17842048f24a207271c3c45101871a436a87fc741170543f611d86f4a1f73aac19e50f985f20bec4e950f7820a43ca87ac52921e208c42c48661219943ce2cd84570b0943c6118845f219943be0488095049943b616082c5048d43ae40a89d7190223244668bad1bce42ec206889d21d3030c72b440d881a14e2873ca8d1de62a9274fce9f027543962cc905ca1c7105c29f50e18b3a283a86fc79d146543762cc84a2a1b703247e38d1b060d436635d82810ee5435e1c690d583660f9a84dc5f72135434e1ca90d181960c1a867d05106d620f44208ac515f62e5c5a78b910c1e3a5442d8857172a0e2c3c9834121862e0a866c015002200fa862c6ab0f164312865c78b0dcd432635687970dcd431e35590c58e5a1b8a861c1ef0e4a30fe61f83049ec3216c42b8f610bb13d8e5db88589d2b183c42d8857056e148c4ec8f631d2a1e4c3d3807102f2060c2ee855d218313f47894e958c1e216c42b82b70a4627647b18e95030601c460785dd01523ff274ac2b70a46183c4ec85590aba169426f843300e20fdc74a50bf92e2143a822c5eb208942f63df870aa17717dc2f9889aa17335ac47650b78192321c6ec50b58be6423a859c59d1aad42c63c4805d138d42be2c78cb6a15b163c41250ab956629dc46550a983de3892853c729166542960dd8120a1471d3459e4e259a1e34643658e250611412e409904b13ad42862908591213f04142c1509d842e08545d7509b83721a0284cc5091001425e4648948a12b16442aa50938bca423a848d0411029423e286867ea11b1b9437082b50411422e3ce87fa9b5f36bc28f5089820a0cda1c9c39303d60c1283bc58f20ed421e183838b10bd421669089d4a107061c3135081904e0d7c2da507f819241f62f1853aa0f7142c46550798e821b8a83bc741104941d62818460a0e71aac397870aa0e31e74371506f90120cda836c349102941ae2f09058a0d31c5436450678b52355a832c0f1066d418e46d88c0a0c31cd4413505f8b4a417639d8824a0b7025c0498684a0b31e3442b50578e6a1c2a554caa9002a0044009895aa0ab16c46ab505386be209a828c83d10862db2827c2f9046941363bd8856a097346453850498bc2215a823c5f3208b106429c5043960a18cc5815041869e40fe1a28ae294e30e34538503d907a20ec58d503ba07640f45b0864716a540f631b863d16a140ee5bc8b5f0c662db281cc27d0ee940de335866d002940d627b8501094140ce80384010b0940c61458f68a05f124424a87fea05b06940af502b86a60114126502996f2179c5b6502780fe01ec338502597061c9457d50239a8601c4810c42f0dcd407e16a82d903c140761178712a0370a2c7d28772a0333e943b850178e861b8280ac08b09fa404e3bc8a5d0519404639b870aa01f20dc4198b22a01b1c94728500b8a0213f42035009810202143375007808200f42c2500583761a0a801c50108d1400641a883316cd3fee7fd8fff97221df45c14ffd834a05727fdc6c717053fe64a08ab09fef1df43634ff58d8e263a64ec02d19393fce04386729fe300b4015831c9fdf1aec179880c9fdb021404086729fd71f9c3f787709fd320dc4188b289fcf14947f2c6b910193f8e0d4810c9fc31ad43854fdf85e620340ea83189fbb0c6c19082f30415014e04c80529fb7148c2ac855501ca3c4c0ae85dc9fb3156c0c285549faf0bd47eac52710193f4e03f807b0cdd2a16096860d15093f4608483369f9f20d441b8b1a9f13256c2f389e49503005c17a8a809ea701b40ae4e19808200fc3894da593c6075c19a4c738dce29560e88a54951307bc6174a858b8a184452e80709503037453ec31d06360acc1054a798b4a29d639d882a94e30d04536c1ef060929a625c840694cb1694530c747105529763b882ab0ef129660dd834d07d92956153820894a312ec3b84a4d83da1b22525c71b1ea5290e35a8da494570dfc70c4a038e2e31ca00eca27003927de51189f693d7290c4f549e5945e27924f1ca3f13c5274e52389d2939728ec4e549c3943e270a4d1ca171345265e5078996932328dc4c8498f9466263a4c5ca13131525b650d896c92b728ac4ad408d941602324a7ca0b129d251e5048946807700a401d4031940200c249ac01f126927fe0168f8880a700a4029404f8052013a028c02900a101260488048808f0244023404b8122012a024c0330091011e0198046809700cc025408d9406023200ac0150119004e009808c80230044046401d94d200724fbca65003927ae542801c93cb29c400e49e3950200724e9ca890039272e53e801c9387298400e49a394b200724cbca510039264653c801c931f29d400e498b94aa00724b6ca5d0039256e536801c929f293400e494794960072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c926b27fc00e4085810a007201ec03d0039017649a805c8013) (ReplayFast.packedGroup 6 0x47023cbc1f10d911e563cb879500e148d6071831aa46701b403587aa87c70b8416390ed07c6078c918c38b063d48be2b5922d9e0a1bd24b3c4450e42011437a896708f548ae3a684a2a4530ffc27a8468a44f111c2248baea44b0ec41d980709857216442b83b1076630aa50ec85910ae1b8c0c38a1ca4470eb41d78f5700e2137c42b52219d2a183c42d8857075a0ebc26f8070a43f054c2ee521d819225fc29e521b87ea11a290cc51d0d51485e0bd8386a42b0e0c1548388a42733bc1c382d31f41484610286e2a41f067c0e0520d87a20e02905c2050f2e1e5418c831d030601c2904c837240f2f1c58e5205955a004c00889e4977b07a45de50bd8d6642f2901c359066948061cb85ed190b0c1c642853aa3ff1ad435b89caa3fb13b48fdc197175947e621e856aa3ef08ac1ae826c817b02f418349db873a0d0c4ed50139012404a8fac725102547ce21491a2a3e3004c00a803ca3df0d2486151ed8f7e1c328f5c02b005e157a6a5c5850a02352a8f4c4090aa9479e21789e8a3cb025c048847d1535478e3bd86c8a3c3223c42d51df819237748eecc3d060d476e2b48eaf102944a6064811e942b030c44e40218046008450a8c5f225228328ecc12123af23544c64dc38686370a8eac48307ea10ca8e9c5230c0a156271ac0c91c69474632d86572199390e2048e42a39f00cc01b8a7303de09228e6c09b013e0cc43524ccd8f4e33328e5d0ef03de2aba8e4c41308ed47163568793005a00bc37351bfa38a46fa8e3c02b005e288c30c855ea38b026c04f812d0d51470e30c91c18a4215628dfc09b013e1a9a8dec039237700d42b551b980ba25d28aec6ab22b92ec62c98bb0a36f1cd4415516385f2458a8dac5e11cfd46ce1a691b183760faa1c9c393223d46be10a86f0a35b15548d5c3f722bf13442195145a2c2157289dc3c5229141763989144872744ec1c94d7d8b4a1d1c2168d7d0dc90e4e41e905d172e222c1c95071888a11da1c9c83d15f62e5483689d71a320e4c5388b82872720f45cb839322bd3e7e3568f9f20e1457e41e8afb172a41b44eb8d1920ba1e746f781e322be21048288b910c2641c28afcdef03c61e741b5884110ba2e447a590718d5a1b9c37187e70e862eac2184393907a2bec5ca8349172e41741c690c3170620544eb89df13c2346468388af072618c48af8ae12142464c318838d0692346418380bb1bde078c3ce8ac5148e40ec30785d70bb2157442e84d102f201c41549071235321045c85071958a291c3568bd30fce41c28afc38d15f62e541a48307017637bc0f28a87148a2de41b5810f03763f1c52c80bd06d20efc1e1823f024203c48af856101f60cdc47090f907de22628afd1930c6240ec307915f0aba10b42dd4393907a2de457d8b95172e0e4c8288ae106920e348d48591233e02ec1838c3d20d946a61c683491b8a26745708535150e29145bc8b5f1af2275c4ea8d19193237bc18381e5017644cc8cf85a7167a469406788d7178a469e21e8564a34b06e40b7868087270d241c68ac3150e29146ee8dd70376275c4ea89df13c2346464c8d07134222bc6f783070d0a0f9c52c80bd098a0f041e1823f072604844708bad1e9a03ea8d1c5210b1a15528d0c5910ab1467e291860f0ab146762d88a60a33713442ee51998dc61b9c3a38430a32f1d344155195868e370a8c9c5210a4640ea8c8c72f1055463e3c2889aa2030d0c880518d827e05040be81c2a3170d7c67051898e7634aa53ac5b114e93bc6082859d1de10e4e1a383950726226a8c3cffd0bb946162d29126a2d345a42eb51838f161b828c0c6e722ff29543bb517d8a6245ee17d880ca2f31cb43559070a2ef0f148bac38d1f8d45ce17c91718d7620328b7c2f9180145b60228478a2d7069405c5169834a17728b3c685098a1a028b2c2330e25458e1168334a2c305dc05480e6a2b7456c40a515f8a46183c4ec85550ab236dc2eb80bb02ee02a40ae83f709a20c1c044807b071612f45db885ca2bb1cc4695515b93be268482d51598f2621728abc43b08f53c761a58ddd0192275c68c8f1c9bfb1e4c3734395872a37f282ec36b1fd241728aac50b088211ea8a9c785149945461e2914aa29f036c0c4514d899e147a8a5c391229306ec1f35147952a004400a801313453e462fa8f90a28b1aac69c51438a42156a8a0c1810285063e0c9818f024144fe0cb863b175944f638d86caa2770dac7f44c97992e0c1a89cc015002244de009898aa26b004c4f15063a0c6033a847c5f9211d44ce0518568a263142c342512f8046008410f811ea25b10b4374512b820a04fa894c9291a0e047a893c42d0aa944960f28bbea247030c29d512189de159282ed05d223f20f4589511d8832232a88dc85b10b21ea45ed40c191922eb485d8e570a7210642088de70182226288cc41708f1445e39b8d2aa22b07b44648bad2176395c889c0c7017e379c2068898a22318f42b4510f8d561ab45b8910d8f5e2dca82ed05d221320f45cb5107a176376233ec9291a0e32344938d6b0192011420b8be91b1a19f423e51058d5a1b8a867c1d7051941ae294859d213d41768679051107a210457d8b9120ba2b841a380c9220a24a4646906b1bb144161838309071607bc6298b82a0bb20f44208b9115f644145ca8341148e2b141c6810f15862a1c522836b220e)) (q (ReplayFast.packedGroup 6 0x163423152758cd2175a939c04b023d48060649200a4e318c443e50d78786435a870c0f1020a4382937c88310e949b626184c50a7149ae93583e702d605a429d526b82e249a60b6853aa4cf0dcc14652638276283a930c65310f1496e3ee808ca4af226c0ca8baca48f07c45f146918d22491a922c3c524b548fe14487728e03003c006800b0bc217d44ec89f68d231a44005800d001e220492b46918d221c04922923f148d437e41c8a3a8e03003c006800b21be1c0452350df8d221f3c3e687c1011a28ec86f800f001a002c334883f12b548fe1918876a22f1efc88b4e9f902a278a348c691248d1c0641e925a8d2348fc1ec926105de00bc015880b0016003c006869113ee15742f0892b0e02278c4d1806500521f3443a86310d1219ac5179237144e35e46eb89d51d3e283a91fc02f0056202c005800f001a1a444fb855d0bc21c044f1802910ee21e491f87cf0f9a18c4517808d033e06a409d8dd7132d490628e84a28d23003c006800b05de268c9208690a4bb1c9470ec1ef1c3a204a928c1ab034a0e1291fc87710f21f3c3e692398cbe0232348c00d0016003c17789a30e02278c1a2869123be265a348c00d0016003c17789a3248a291c38089e3068a01940158029247e1a4400e859724a204ec91b9239038549462bc8103193a21d2348d23f001e0034005870113c601940158029102a27544f08c99115e1a4409d80f10ad218c419788788d2306b41f383bf10f21a4491b523f801e0034005870113c600ac014813f01e244ac5138815065e275443c8c990c6215a291dc1ad027543862b48a26997706ec1f3893b19f6398a64ec7cf0f9a0232380c70124b919f60f7867d06111c06007800d001649444f5888b00160034007925113d61c0491d8a231012438464e8825104e28cc2cc859d067e287c4cb8417019248fc65d835d14252f3e007800d00161cd43a78991179e262a870c7012476288c005800d001e43849259241871a496a870c701067e0d0c8708828a47f26bc4d88c8d19460c1c67a853ea25700ac014912aa32b1d3c5094cbb943e105c0f78d910d952e6e1ce8a6c8e03003c006800b144e1c045cd89eb197648fc51182ef134649044cb91951466224493188250b56287c20b839d2439498e064800f001a002c39a874d0e9e264450f898b03de498c1845195801a002c00782ef13461c0491f8a232482265c5138b9b13d62024017802d0dca1d1c3978749143e26444c59263232a0e5c92d5263888a011438a80c9124e24844948d6b19323234683847b1b9614ec6c685090c6217840d6924d8d4a20743505241801a002c00782ef13461c0491f8a2319762e6c4f585af073a4904412924b8e82492c519524191221c0291fc80b0b4224aa65dd25d067e1c041a18a0f0b5e32ea5cdc70100ce01944468b9b247d31a63238a4697371c04446800f001a002c5cd89c30b5634025cdc7010c32288c513888d0016003c006860912b62e6c9268a330bc2105c29c8977193231a4412868924c6191c52390df864621e2634ca270e021864511924d14661784634863121bd31a65cd88230e2a178451387010c32288c446800b001e0034304895b249a28cc6348cb7146d31a620b853912ee30b42228ead0dde191c3d68875148d2e6e38086191446002c007800d0c12256c446880900d200b441485af0b56265c50f8b9b146646643c9883f14752e6e007800d0016105c17b8a1b05de268c1a1838d2439282e0a1813f0336070a380ca0b144e28bc005800d001e49444f592410bc21c045118b9b1012222c4138c690e9a28cc86f8a1e8e031c04523800b001a003c92889eb24ce4902505ca270e02291c005800d001e49444f592411416499e30792659076256a931cdcb0aca28dc21d92629417222c50550b7837637646a786809417288c19f85e11012003c006800b06be265c5058823193a28cc17789a3216e0d740f7898aa4bb0bbc50b4a0b945e288c5cd8809001e0034005882518d228cc50590df9d5a494a634c00f00d200b435f90df2331282e3a689c28e030bdc920800b001a003c92889eb141621fc405806500d2497443b850518d21f7404686690352189c49585a508c2498c41387010675498e404832510461c3a634c00b001a003c92889eb10fe497443b87ad144e49045058a2f1736202c03280691322498c33481a90c4e24ac2d28a1f1b9626245f7844524ca209c19d871518d1499650f8445001e0034005835d1316364479a5263801e002c006925113d6282c43f925d10ee14143e7808ca4bb002c006800f24a227ac50581ab24ba49861eb808ca4bb286c007800d0016199c92e525f865a1c4a505c2f71436003c006800b14164976421895a9737202c007800d001618c431e8633148e256c43f89b310f20b6c50583d506f649740464a0b936621fc43c82db1016282c033806500d20f640468b9b24bb13fc2ef525b85ee25b292cc1a30bbd4906007800d0016490492bd25113d549563188878a4a71cd451b525185ee493e41b8a1aa49b2024017802d0e821b92925c00f001a002c3a7874d13163b4c50f524988222efa920d241248f291c922c2f7107a286a921c4fd0bb94906033806510fe48fe42d82ef05ee0ed291ec7e110ed48ee405858f1255071e0e381c10d2248e60ce8878a46f067c0e1439f8f0a0e7c42651c18b16) (ReplayFast.packedGroup 6 0x4c420cdcd73001e002c00689e3033631a44f5883313964c6c98283d907ae023491c87d725614c6e00586911062291c19b8fe3259f222443c4c69801e003400589e31fe24bec513881513aa32646b9819b0d224a1c4ad92a3066e03c47f18569038e31a2951c00b001e0034943895b1076291c1ec81c707ae4b3a6b9c00f001600344f1819b132e3fc44d192fb0d2200bc0148a2f03764a8c98d8a27102a27544ef8c99134235cc4f5928712b618cc6eb85650d0a178421d850923d616ec19b849d077e33e41c5932390ba4c863f7885a9ae74bec348839d1ae633e298dc00d0016003c7f889a325f6432c5198691066e0ce41df931f13d60e747e3893b19f6206c7278725146e08ac50952a3945e003c005800d0336265c7f889a325f6432c5198029005a493c00e931b077e0ccc98f89eb073a3f1c49d8cfb10361c5439292a2a63f0efc29092fb219628cc007800d00164a1c49589d912b616342f08a1f0e46206c72889e10c6e22bc5239175263b0f444b6531b8016003c0068ff1033628bc927801d021614844cb81bb2632277c4d0931713d64a1c49589d912b615e42f086810c6e30145235317801a002c007806700ca21141de931726194c6697d90cb14661a4440d8e4f0e4a28dc7b38a12a62f1a44007800d001620cc4e5883712da0e04144808d25ea4c164188a46a49f03c4006800b001e4bec348806700ca158440a810d13aa069c0d08c99262a256c94389eb077a0e0c927419ba19628cc006800b001e3fc44d192fb0d2200ac0149305146e066c2d18591145e289c6bc89d519324c4c09d80f1262a256c94389eb073a4c647b39316a63335e44f088af219628cc97d8029001e0034005802d077e0ccc1f282df04ce4c5e861898aa62b18cc2b453138d22019409581c3033a0cda0cdc00d0016003c29a8065005600a40cd5305801a002c007853500ca00ac01493050337050c09f91eb0336070c94093118c0a4c3e4f5930d906a256a982d0cb1466393c4ea8c9925f600ac01485a30b4e164450f8a27088a3b4410993051d9d4c2e1ce92e2a60b019409581c3033a0cea34dc065005600a483385a9028604fc8f5819b0d36070a895c59d225548be8658a330e321a4419b833501e204141098a27088a48ba97dd2fb147e4c14523800d0016003c19f8ff113460d04509874f260d4c262fa8538a60b0034005800f067e3fc44d193050682262a982d2fb147e1d3c19f9304a60f22144134ff18d223fc2982c00f001a002c413930391164c0641889eaa5ff00a401691f78e7a47da97dc33f0d2200ac01692faa5fb4bd493c52fb868a48ee18e8a1687d300ac01483bf066648ec1f452f98bae4bde2828770a5eb1f5c333887ca5e721f43f38878a5df04142cb8d14a5d3070435352e785ae08d294ac00f001a002c94a8045138616ac2d28a2f14464b7e0dd80c902394a5608f8121019206ec93d8a2ea19700bc01690cb252915f63488713067a10ec2be80f10ad6289a8e2c2130679432e007800d001600bc01691c50dce432c96f52898716019c03283bf07a20f5c1ec83e7077602340dd8cdd145d471694486ad14761bac8e28a4725ce4ba497752f1873a27aa977c691001a21dc43c8c9d0f9e4bb60d492eb846a0cf2974c00f001a002c44092dca5cf0f444208a1aa5cb1a4419a833d020a0da28e2c00f001a002c41c8831139647144f54ecf9d9e15aa970c2c325c14b8e0e58304a5c30af41f24dfd8d5a37f2944c00f001a002c944878b25bf1e7451d92dd906627aa96dca170d2200ac0169230a5b306ec6eb92d78d0e13a428752d5888a143a865c02f005a432a969c691005600b4968c3ab063d4b3e32e808ca59b221443c52398cba48e2965c8570c12256a277ca091402007c37a86f109de2eb444d84190d8e4b262668538a58f222c65b525b8bda14ea3b0c00f001a002c43b88790f5a18c43b0925b1e7226423b0c69100ce01940068069010e19a40d286270712215c3b0828ea58b0e64182829985320f92052c0c301494b0e1c58382a5830e6c0dc8cf8a28716448a152bf8e721c3295ec399060d4aee1448388a573164493e525b8fb6496a95bc2d10ee54ad63488065001e0034005865d0cbe194c816808d12b620fc42189cb12da4ace14483d307114496147838683d707ac89250d187364342958c88910e933e640a8cf907cd4abe40b92ad9d5e372a955c73d10554aa62f089d8a54f00bc015858b0a42155a952c64f1a2a16242c9843b2232287a951c26d1425471e1ce91de838f14d403380650c32471c441885b10ea0ed40e388790d4a0f4c1ea84f9011932161ce80c90bea3212380ca2f001e00340058700a54318ec898529f9a0e24fa4bfc0c912fe376294ec00f001a002c1c5839d13d6223442d504da09a1b1a94dc9c30e9a4a2a33ec0c90cf94a66032802f005601a42ad91eb0a4618aa94bc1ef0e4e30a23dac7b511914a5651b8f898e5a363a380c7011f114a4e168828ea52310542628476a51f2054946ceaf0ad54a2e01780290a3a164c2515289805e00b43a286e8a50f00bc01592858c1e4a0e291855c925b228c49652818016003c00689f70b46471a93fc58f24fb1484495521d801e003400585af0b56265c50f8417243949ee007800d001627dc2d091c68e03003c006800b0bea1c0429189f6a4f30a2404652778b12))) (q (q (ReplayFast.packedGroup 6 0x291c1df8878a56f0e345254c7d8016003c006895b18fa3dfe1e8883b148d31f6005800f001a256c375806524a6057c9618c7d256e285a63ec00f001a002c4c590cb14663dfc63e8fcca587002c03286eb24a6057c007800d12b6432c519898b0e36066c97d877b2586268c7bf89291a3232344eb881b147e0d7c93f89971446032492d853b13d617842f18857111a28ba961c00b001e00344ad92b7a5a64a2e41a89ea9eff003c006800b1316066c97d90cb14661a4418081ef1efe0d7c93f899714460324961830a9eff1bac348800d25ca3dfc11a52538d220034043810b25d548be085833ca43b03d40799226a1c30e8c062830a9c6b38d411a4ff18b1a49f271ac2d9256d1a6e3c689ea881b432c7518a328817142416f87fe862f102c36543038a1212720cdc31714360034005800f1fe2268c1c6869b13c6432c519819b14464bec3488303138638d42069319066e0cd44eb8d1914e20c1c50980c9044e4874507440d94360034005800f1fe2268c1c6840d0d36278c8658a3325f600a401683bf102a47bc4f08a13115e09c416f83e49c6b1034007800d00161a6c4f192fb005e00a428a849d0876114c22a8a27132220547579252862f1034348802f005600a4007800d001600b471a83171346438400e830313864a2c517922f07d21454229849ca45f003c006800b0d36278c0cd8a2325f61a4498c833713be341c92543e9879e0f340464303881a003c006800b0d36278c0cd8a2325f6432c5198029005a1c8c20b881b13ae278468788af0ec2284c136822b04e2264416f8c2921c603241818a0f07d248ba870ce35001a002c007802d0d2200ac18b89a3081a1a6c4f190cb1466066c51192fb005220544eb89d51a1e32648708a1f0e461d84509826d045626442229252a1c3066c007800d00161a6c4f192fb102a275464c840d0d22438421d856b24a603c451b8337067208cc22a83cf011943862b0802f005600a424e849f0a3a14542db9313145e04ec078810121c244440468631148e4b2e3e783cd10f9494e97d90cb14661a442b58ed11aa303c46a8523b842609b2838d0cb1466142428e8a1f082e41c271ac38b0d2248ec71a8a4707a2220419b887710f206a464e4e35801a002c00792d31346494c8658a330336288c97d869b13c620544eb8d0f081a00bc014802d1c6a1dec6ea925d1386284c28e826d04561274109899108763b4271ac00d0016003c96989a324a6223c0cd8a2325f61a6c4f1881513c222bc4ea8c9913ae320420686911c6a0cdc1df83cf079a0f9404682df1f6d38d6447800f001a002c71a92caa5bf182442b4e3581e238d451392638c8e15a271ad0cb1466003c006800b2516041450f8e35132d494e0cd8a2325f6003c006800b0d36278c40a89e1115e277c68389d5193228bc92980f1249644445135253945e1a44032802b00520cdc1df83cf1f8e070c931524b801e003400580f1020a4b7c4cb523d8376047251dc77d147548ee348802b005a019c032831d07791036348802b005a103491d521d8202023267ac8471e49103697d800f001a002c34d89e30e2a206c4ee8d6b19aa275c68c8c811a1e432c519819b1446280400f8cf514261d4439c8a1f1322105c3638c29054207a487180c30192032c90e84c7099a103423e8bc51166011a90eca091402007c44d8de7116a46565e28047225710fc23c50e3990214f267ac715219628cc007800d001607bc3b089c30e6e264489e8419179f10448658a3303de2824500801f061237ec064910a8ec3432c51981ef18511a6e8658a330336288c007800d00163fc44d1869b145e1d844f5888d1052209c2d785ab132e287c06484170a7a25f45f68bce8ec34bec0cd8a230d3628bc982800d0016003c7f889a3073a432c5198887243a492c417469b801a002c007819b25f600ac014867719ea291c8718a0f22561a6c2d89313144e287c09d81010ec227ac41b896d110a3274785476194460034005800f1fe2268c43f88270e2a1d8450d838d24951d8643f83d10ec1438e67a8a470cee0034005800f1fe2268c0cd8a2325f61a440878d73066e32144f5887f21c620a443c85790b69438e41485991fc621e26b9c3bf07a2440450d4cf5801a002c0078ff11346066c5118691106227ac6b98829104e1c5491e899724a60cdc19c83bf19ea270c3a9873b25cd33d68658a330376032467a8d8d232933d606488e911d6320449d90e319ea3f1a929c1bb0192432c51992fb001e003400580f1023a23a44738d0f19023264888801d0b32287c20b90e3209b1784826523d801600340078d73104e20a433b8ff11346432c519819b144600ac014912b0b624c4c5138a1f0276105c0789111130a343c5e74d738016003400793028d37019401580291415066e007800d0016066c6b98a472606003c005800d0d36265c41488270b42169450f927f144e28bc31e81bb0e2a003c006800b0e6a2644222923d0d02494c4ce523d945e18f4007800d0016178438089eb1e6a215c3d7878d139535ce007800b001a066c34d899724fe289c97d8d73145e06ec91c89eb10fe4a1c414882712b616943198a1f24a624ec4ce86810bc2215c42d92892479494e4c38dcb24a548e6007800d001620dc419896d139622143e08f0a9ae71684443882883370034005800f1ae6066c9538c698c32) (ReplayFast.packedGroup 6 0x432c519871b136a261462781ef1412280400f90b71c42158c208909d0de911b608b8a2f18fa289c007800d0016066c017802b13ee11b41af89970aba24ac0dd85e10b4a287c222875b13d64a1c4ad8633061a15923add239260911b6005800f001a27dc08b8a2f18fa289c4c5819b25f6432c51989e31c9e27544ef89e119322684457846d12b64a1c4f5875b06ae268c0f7890d873a32a23adc00f001a002c4f1898b03364bec3488a09140200ac016899706d206ec9818687063e375c41b84e9071618f431f8a5907ce0b8449883ca88db003c006800b13c628bc017802b0c66372c4e1892b0b4e265c2368dd6822f003c006800b0eb6256c08b89f7001e0034005802f0056157430c928a822f432c519800f001a002c4c5871b03364bec2f58117135e26c45f68c8d1946277440d8a3f06b20d7c4d1899703de03246ec830b0bc24a722f5d0cb14661c6c0cd92fb001e0034005890d19aa277440d8a3f06b20d7c4d18997019249f208bd0cb146631f4513800f001a002c4c5871b03364bec3b08997122e07bc0f38a1706b2278c72789d713ba27544ef89e119022fbc64c8d07115e313c48085eb1da21bc408b925b13d64b4c9614117a19628cc38d8a091402007c05f922705c20b1c125811707d517ae8658a3303ce07b45048a01003e085c11d8bad1192494c06391130bd6226a48bc00f001600343b090cb146631f44c5871b0dd6066c61489c3122e28fc2d5851d1f39245e8658a33001e0034005898b227a104420c871b0d921dec3b0899718fa289c97d8a091402007c72789d713ba27546408bef1932313c48089d90de2487448b90ed0a762eb42f7889a93b331f451390cb1466393c4ea8c991202003c006800b13161c6c4ee8bef189e275c6408a091402007c84e80bf01e614ec92d92630bc24bac4f5490181ea240248bc0c70492091c089911d120319242b44761a19628cc007800d0016262c38d819b25f60d7c1ab89e31346393c92e81ef13ae44f46148d19179d1d6e8658a33001e0034005898b0e36066c97d89d9144613bc1af835713c6268c727925d03de275c4ee8d0f1a3233543b044ef98fa289c8658a330b7e19dc007800d0016262c38d819b25f6265c64e835913c6393c4eb89dd13aa343c6408cd51ad62fbc64c8c4f0982240437887ad09de03d448b875b03ce1b2412482470ef6044c16f911d0a7617fc8388801111e27aa48bc7ad0f76291c32992b089df432c51992fb001e0034005898b0e36066c64e835913c6393c4ee8cd50cee16fc4cb8901243a31f45138bef0de21eb426089d51932313c4f088af13be341c4eb8c811a1e15a43188917231e06d427787bb2562291a90ec2e303da091a8c7cc7d144e432c519800f001a002c4c5871b25f62824500801f023a048406380bf223a0fac12382c703ce489a88ed0cb14662824500801f05c60b8411f911d0d95245e318800f001a002c0d7864d032e291c1f3887d25b64c72480c4c118fa289c8658a33001e0034005898b0e36393c4ee8bef13aa326462789e1115e277c6838cd513ae320468792fb042e08543ad8569120206bc0cb8121047a0faa480c217042a1d6c8658a330e362824500801f175a489c48b80bf0a7614f4929811d083208ec0da8601231e1b223adca091402007c90e44c198fa289c8658a33001e0034005898b0e36393c4ee8bef13aa326462789d71a1e277c97d8a091402007c2b58ed10dde03d40798217213a2eb420888cf12021b1c260875b094d4a6e017802925c9494e8658a330a7a104438d8a091402007c08f812301ea03cc0da909d0492092c0f682e109dd3276007800b001a265c63e8a271316066c97d90cb1466268c1b480c924fa258492589c30b563272925c71b088a105c8b64c9da5f6003c006800b1316268c4cb80c924fa25840cd836918fa289c8658a330e3632727cec065005e00a400784a30936207c234900301124ba264ec02f005241c491549d98c0a276263ec00f001a002c0cd92fb18fa14a464e8a471f3a28bc32792ef24964a94929524b801e002c00689971316268c1b4927f0b2a288c2c180c901e249f4474811f008a4a6a7cecc9d148e494c63e8529001e0034005898b03364bec01780292626268c95c8a3f06be49fc4cb8a230376032493e88e91336492c6c689c30b32160c7ce922aa573432c519800f001a002c4c59253193a291c98989a303de1c6c0cd92fb101e393c92e836913ae277495c8d0f1a3233545118761a27a1d845e7c4cb179d4c4e007800d00164a92981c6770e014a969699300a4fb432c51981ef1921327663e92530dd60f443318c9ca4a7286c41e8a4725f6286c96d800f001a002c0cd898b18fa4c4c50b835913c60d5c4cb90cb1466393c4f088af24fa288c4ee8bef1ad614a438d86eb00ca198c9819253145e164c50f8045254a0cac085887902ba1a5c2ec525383760f9c1df8c9da4a6327443e531394364bec8658a330e3629c468c89d7103628fc007800b001a4b6c93f8a231da6270c2cc819b124e2fbc9819311907a291a981c5290cc616042c1843b06563e0c37752db871a4b6a975cbd1148d31f6007800d0016256c63e92c2a5cb147424d512b808a44aa93eca1b0d22019c032802f005600b493e52c39086286a93ec5210aba49f418f85e10b160eec51788531bae06ec89d863107ce)) (q (ReplayFast.packedGroup 6 0x32411c91df071a25b486891c7036a007472b90e30016003400789eb219628cc504801f0832105c44d88a3116a264c0258123037628bc300883b148e19641e8888310f106d68658a3325f60034005800f0336045c1aa89a306ba278c72789d71a320d6c4cb81c71446032411c89e1115e277c68389d5193227745f78c810e2e08dc5048a01003e313c29e8419082e104418481e908da0e6c9358e0d036a02f41f680f511320afc5d6446d9412280400f8de711362f1445a80f324e508e61cc81f10615071e8658a33001e0034005819b022e0d744f18e4f13aa32640e38a2f0472256c2368a1f09de289c324c4450bd718cc2b244ef8016003c006823912b6066c08b835b132e071c517835d13c6148427792a91bae18c431b8a47180a4a2a277c1c7145e432c519800f001a002c0cd811706ba278c72789e1115e0d544d1835b132e0efc98f92f11f8d11b6007800d001611b47f8801c88db002c007800d0472256c0cd811706b6265c0e38a2f0376432c519835d13c6393c4ef89a113aa326401780290c661594342843b0a1237b211cc1c7145e432c519800f001a002c0cd811706ba278c72789e1115e0d544d1835b132e4a1c4f5839d1f8e0efc11c846d144e493c007800b001a066c08b835b132e06ec8658a3306ba278c72789df134227745f7871725f61a440178029067a084c12c8ed10de210ec3d6849d0a121a14318863d10fa291a236c00d0016003c4d18a2f13c222bc94389eb073a3f1c1df8523262e1634207c10b0cca160a11cc00d0016003c0cd811706aa268c0e38a2f06b6265c8658a3306ba278c72789e1115e4a1c4f5839d1f8e0efc29186eb04724c5c044810b0cca0f8e23185888473066c08b81c706b60d742dd9298838f432c519800f001a002c0cd811706ba278c72789d5193227745f789d71a321c5c1aa89a306b6265c11b92fb1412280400f81af254e47ac513859f143e111476886ef058a071c4ad928713d60e7405e92e30436240c483889923f2313c6e5819500f1071e006800b001e268c5048a010c8a372c31886470c92291c46681c7120a27ac985821a835f003c006800b18d1045e007800d0016045c0d7823913ee148c4ad83e3145e49ec94543e38016003c0068117047227dc291895b035e31f4513802f005218cc1f185651b9610ec4e185a50e9a127a1f1c00b001e003408b823913ee148c4ad8c7d144e18cc0cd81af06be265c0dd83591346262c8658a33130a261c687899d1f9a1a043bd85e10bce47ac4f5882110ad08e6007800b001a066c0d7835f132e0d644d1811718fa289c8658a3313161c6c97d8535019214cc93e84ef11d225844c2899b136a28bc92581bb1386047448b85630c6218f43778a470f5a35cc43e41af822e31f451390cb1466003c006800b13c6393c4ea8c9907c628bc11c8997035e15946e5843b081d08e61f18a2f219628cc007800d0016278c72789dd19aa275c68781170ec227dc9408523261d06be1f18a2f001e003400589e3022e31f4513819b0d2200ac016810f06d20c7c1c5846d035e06d411c843b088a103e4e1929b0b3e288c27785328473432c519800f001a002c4c5871b18fa289c72789dd17de275464c8c4f13c222bc4eb8d0f25f61a445048a01003e3b442b58213042e03c40798bad067a42741df83e505c608e444d840f227911b6348802b005a066c0878369063e0e2c8658a33001e003400589e31c9e278445789d5193231f451392fb07ce0efc2368ed10ad6084c260c0f1067911b68658a33001e003400589e31c9e278445792fb0d2200ac016819b021e0da418f838b07ce065c1f683e3145e262c38d8c7d144e27745f789d51932313c4ef8d0719aa275c687843b088a158c4e18121253608f42cf86f1231e288a1f1c117219628cc007800d0016262c38d8c7d144e278c72789dd17de275464c8c4f13c222bc4ef8d0719aa275c687819b25f61a44015802d07c618cc31f895b0a46288c3b0899706d206ec260831f0ac60e2c08e812114b2031c88e43e3822e432c519800f001a002c4c5871b18fa289c4f18e4f13ba2fbc4ea8c99189e278445789df134233540cd92fb005e00ac01485651b9615a421d8447138603c423689f70a46256c1f18a0f0b4e47ac24d813d0bc214247cc43e3a19628cc007800d0016278c4c5871b0d222824500802b003e043c0dd8dd701ea03cc1b485e90bca4274378921d07c6232a236c00f001600348658a3313c6393c4ea8c9918fa289c6e589c30aca10ec33b89df1342277466a89d71a1e00bc01485350ec2265c2db81bb1f36126a08bcc7d144e003c006800b1316432c519802f0052045c517846d0a6a17ac3ad89e31c9e275c4ee89d513be343c6b58c9913421d844cb85b70376492c4e1892b0aca3dbc342492b801e002c00690cb1466262c63e8a2708da1d6c4f18e4f13ba35ac2f589d71a1e1d844cb924b138614d408b85b7145e00bc01486310c7a18cc52384c10876126c24f87f70fd221d23adcc7d144e11b408b8a2f001e0034005898b03364bec1ac835f1346265c06481bb24fa23a44c2899b1b1a270c3ad89170bea18f44f58a471ae621fc92a4917833600bc01485650d0a10ec284849b104612723adcc7d144e003c005800d03360d7c4cb846d06b2268c06492fb022e28bc0dd898b24fa23a408e80f301ea) (q (ReplayFast.packedGroup 6 0x268c1ad898b03de0d7c4f192fb0e4a206c4eb8d191bde25b408b8a370d6600bc19483e90fa61c4c27d802c805f002c007800d219628cc0cd801f141e0d5c4d1835b131607bc1af89e325f61c9440d89d71a3237bc4b68d0f022e28dc01780650ef63ed40d78069011906be35987d5247d01a600f8a0f001e002c00692fb03360d7c4f190cb14660d6c4c587251036275c68c8357134607bc6f7896d0d2205641c18067871632a2032d0cb14661c944fa402f8016003c00690cb1466066c00f8a0f06ae268c1ad898b03de0d7c4f192fb0e4a206c4eb8d191bde25b408b8a370d6600ac523869100ca01a4017838302be022425d87bf005900be005800f001a066c00f8a0f06be278c97d90cb14660d6c4c587251036275c68c8357134607bc1c58304805b1dc4418869a8057002c007800d219628cc0cd801f141e0d5c4d1835b131607bc1af89e325f61c9440d89d71a3237bc4b68d0f022e28dc348806700ca0f443e38ccb10fa22044f583bd241a34cc81681a5005628ec364402b87a24bf2014c7d110ed007e00f8a1700524b4c50d93110052007c50b8691005600b418f92fb001e0034005819b06b2278c8658a3306aa262c392881b13c222bc08b8a370f8e4a245f94029803e285c348802b005a48c4007800d001627ac0cd801f142e4bec1ac89e3219628cc1aa898b0e4a206c4eb8cc51066272c08b8a370f7e00a4007800d0016213441888372606291c4b68a2f07a24ad443e4029801e003400589eb219628cc01486c5035e00bc4fb41afa19628cc007800d0016066c00f8a1706b2278c1aa898b0e4a33d2017c117146e003c006800b1066272c3598691101a148c9864029822e28dc007800d001627ac0cd801f142e4bec1ac89e3219628cc1aa898b0e4a206c4eb883313961acc4ea8c9913ba3354687869100ce0194015802d0d921dec3df802905be00bc50f80450492084c18f83bb101a1dcc1b7857c805f4bec007800d0016066c00f8a1706b2278c8658a3306aa262c392881b13be268408b8a370e6e1ffc284851d145e06ec98186868053432c5198725001e0034005902b048e270c1098d7a803f045c51b800f001a002c0da801f005e24ec121839913d600a4007800d00164bfc93d898b145e0b8c52c418f874232a2017c925219628cc00f81f125f62f8a00fc00b001e00340da8117146e4bec12189eb005e26ac475890f12c633ec74f800b001e00344fb927b145e06ec8658a33001e003400592ff131607bc93f8a271412280400f92c70b4a4a5450f8d9101ea01146c6840d22aa092412680c5082a0af4465402f8016003c00681b513ee090c4f5928712b626740d7818f0ef600a493f927b1116289c51781bb0c6641243404029835e003c006800b005e0e2c1c6802912d906be49d800b001e00340da89f7021e090c4f583010d2206bc380875b067a0efc7e392a3145d1d6e005800d001e043c12189eb0602045c51b819b00ce08ac119836905da1e343df873511161ff2380c00b001e00340da89f70d22045c51b810f048627ac359880d0a424a1c034810d011212ec3c687bf0ee106be005800f001a06d44fb8691022e28dc087824313d61acc4068521133a4a1c4ad830103360e2c1c6896d035e0da41158f7f067a0e0c300c1a1021906be005800f001a27dc3488117146e1acc4068521144e4a1c4ad819b24f606ba0c7c99d0016003c00681b513ee090c4f5928712b6066c0c7838b071a25b4014927f24f6289c0d7ca2f0c6606ec34085e123d6208442d402980160034007810f036a27dc12189eb12760c040cd8369035e28bc0dd8117146e08ac97d869100ce00a4006802d0e7209ac16f82e907d60a3c6e641af835e47820c7c99d1276002c007800d036a27dc12189eb250e256c8658a33022e28dc97d8a091402007c01792ff24fe49ec963898b144e28bc2d281ef03763f1c52c8633143e364415f90930d02011495086c90bd226bc6f38d07031e2322017c93b0016003c00681b513ee043c12189eb0602045c51b819b25f61a44017802b005200b41b4822b0e7209ac16f83ed07ca06b40dd83bf145e0cf40d7888f0aba47044038fe30e1a215c3f286a48487003c006800b1066272c0338065060221141de8691001e00340058831106a20dc523895b12da0f44699920d25ea056493c41c78e72338a0dac0c9219628cc180810f022e28dc0cd92fb005e00a4007800d001606d41cc82391a3224e44eb81c713160da41718a5909de28bc4e185ab0e7649020dac0c9219628cc97d81b503de321c06482430a7913be20b8c8b252d090e97d80c9219628cc0da81ef192224e4474819b0602043c11b8369001e0034005841713860c244938bed1bb2178427785ab104228bc38081bb13d6048c42d885707161dec1f682430d9113be8658a3325f606d408b8a3703360c04087823706d2003c005800d082e270c39d802f0052128c28e8a2f190a4b1c4f5446d8b5620920dac117146e4bec50981c713ae277c68381b4838f003c006800b03360d744f192fb102906d650980c9219628cc504802f0052003c006801f0016346418490d103d2438c20c84170822226c4e1846d116a1cfc00e804b08ae048c24f81bb0b2628ba08bc00b001e00340cd811706aa268c1ae89e306b6265c0e38a23219628cc97d82371c9e275c4ef8d071a32) (ReplayFast.packedGroup 6 0x152c55a809f013602643988c5b0942128c550843b0812432c4c288d11902277c29e881501760cfc7138f26a197152c55a809f013602642b2856b0c6218f40788aad0d42178429c8c8113ae20545ccc33f0282389c546454b813e02645cc90cb13aa32642a588bf153a159421d8743094122fe64c8dca8a9722fc2a550cb8ac22044682c6eb013e026403f87150e3a424c54e4b998c7a2ab403d807d00fe191c554809b0c62027c60186a08a97432c556863d1562432c5568e4f13aa32644eb8c811a1e1584430807f00f619cc38b8b99151a446c86f809b013230ac6e585691a0a2a74078854b1335437e8f486cb21be1bac2b081ef152234842228a9d0ea23a9a865d0cb237d2e665588e4f13aa32644eb8c8110c2158403d807f155a19cc88d90f121ea47a40878e4f13ae343c38b807d00f601fc363877b10762aa4455806100c621746db8b990756458288dc07d00f601fc0318aa10aca34142048437077214e41fc91138bc6441e2eb8aa8a1eb1564878c07d00f601fc29190ed90762aa2871c63d1bad437e54a90cd81c61562865c88f1155424e250921b094541c62048d049b731c9c0f78db914e13de61d58f78a0932eac8af503386724b9c19b503185161dda80dc31d0632060c80d502d85e20c64815c3a7075201c2811c2f30d620c7418c86e30dca060c26f901b856e01c280cc28907020b6c3b9500986c60d940274fed8a423fb2803c6b10dcd3fc6298866502ae17627f6c58f0aa93ed6270818700e13e967cd861f17b628fc7cec3ad10b13e6e42d8857075e28fa7ccca270766216a7c6c51d0b3e1a7a7bfc73904521c32719c7831c65009e01380250d9d3dbe386870b08a208c402047879a3233146408345073a0e848918833195233d486882a1048e132c02e89c70f0d3da629192431b6d353e065909b1a9e14ea059c0b31fc53d8e5468013002a00444cb4f6190160cd419c81a702193d5e2519229093d03ae05680ea9e6f060c0734571892a369a2a2c06100be3cda201c779101a100c05685450b9e15c42994e9f863a02b45de4a0f813a0264135882304cd25264418a0e831f07c40c7444d881220544ef89a11a0e275464c89dd17de33544eb8d0f0ac206ec08785350cee203c524809f0132023c03e807b140e01fc2ae8555017616ec08e812308d603d40798e9f155218cc2b28f4d1bae3d5421d84c90bd2106c24e894912a61c544aa88bb089a045c0254e9f881215542ae8941037620544ef8d07017604740798561101e043c33b85bb08d6275464c89d71a3214d45248a071d3e18c46eb84c91eaa106c4a48bc5039200ac54a80dd05de3f9c4a74f5587e2159274fcdb70bae043c2ae85551282458405484b91fde253a615c07d00f601fc29185650c662aa2005c00b185539e600592209c33002c9114ded801648926e6c00b23a136d600591f0999b002c666479580161e526d9c00b1ec536a6005920a943b002c50e4d9180163d826c6c00b223535ce00590f09ab3002c8664d43801643d2686c00b204533ce005901a9967002c81840838016020a64ec00b201132460058fec9917002c80c4a8580162a12040c00b010100f6005803c810b002c042403f801600fa63ec00b200d0106005804098d3002c70c4c23801640ca5ffc00b1ead2f7e0058d4297b7002c7aa4bd380163da25e7c00b1f492ef60058cf2976f002c6da4a47801636a251fc00b1a1928ee0058bda946f002c5ff4a338016308a038c00b00e128be0058bd2944f002c5db4a2380162f7a50dc08f140e285e06481bb0472048c88388b50095284e7e58816941f027c04d8e7893eb2ee456047e5830e05ec1c246918016202c404803f008200ec4a787e50ef627d4507898f1426285c38789910d2216944f187171c9e275c6878a010aba127477387f310b51a464fa8a1b10b61a4444589e28d23002c4fa8a1b10b6202c3f28a0f143e157401f80411012285c3878991131e270c38c877b0076393c4eb8d0f0d92078c34880e513463f344c587f504d51a4600586910fc9286e4fa8a1a942f284c4fa87e51016253c50b885b14461254773855c944727d450b885b1437283c3f2894f1435287e26f84329437202c3d18ee70866157250bc7ef0fc9284e00587e5129e343400587e5101627d42aa84df141e10cc2ac80410076060c42d8a130fde1282509c7f30fc9283e3ce87e49413169c0734a0188121b1a4fac00b0fca253c6d9499b8b4e04f2495c4d10975233e15492668fcb002c040803d008202143f289e5119e215c42e8bd111160e2c4e989e3248a24ac4cd86731966265c4ecc3511975266e40585d9181a24c60bc815c925749944e948cf8c1e256c467800b0c1e256c4a78f57075a245e421896c919f2f5441d89d28fcb1864718476190e616223adc2a705191c060bd815e8d3713a48fd4691929e34322bec31b063e0d8c10544a78d661c4a206c64d079221aa1f4c63d0cfd0e861ce884c848f10642088bbc8487183c291885d1f1a15720dacc4f088e129c467411780ca00bc046811683371cdc24e402f8d9229340174117a13a2eb4123829d1135023610b90ed0de101a607a856903220472032c1ed005f079c5df402d83de0c22015c1e90611007e6ac853c801f0324277400d8e9e30d2005c02b148e437c0158a470016003c00690cb1466066c00f8a0f06ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11343bd8845100e01840318ab10f56457c8e086bb0d722e74550894f1bee15542ae8a0f81ae16ea477c6b30d56381a226c8ef089a283c55a86b31ce9283e3838abd0e2a18c403e807b00fe20444ea8c99106a372c6f18aa8889b283c47787150e0e2af4403807d00f601fc54e87430e6e1d445588ab515223a1c6fb8e01154a2a842aa855d0b4e167c7fc8a8d155a204435d86b906a6275c4a78d0f01ba451c0f7844d22793a1e3838abd141e23bc54e8737156a1d44548874315621c543188807220e2ab47438aa10aaa169c6eb8a8ca20f01f403d807f0ca63cfe41a8aa89d0f1c1c55e8631011e01f403d8a0700fe20444eb89dd13aa277c6878c8117de32644d091530cfe1a0441a8aa90cc62a9429d926d189e39960b48e59a372143a720c9730a1d380603e807b00fe17d42f68aad0ca62aa26fbc07d00f601fc33186591552179c5564dc1899211ac3838abd100e023c03e807b140e01fc2fa85fb1542106c2ae85a701ba254c546914700ba0d2c0c74b9d8d721aec4a78809100e01f403d807f109a20d441b838b15522a640ad8f3f0bb9283e1fd84090e0e2af44038063141e2ac48e8843311de1c5439b8751092a2ad454885591c9e275c68786c70d961df40f78ab9152a1aec06e894e941f1b4c477c09f013a1ffc43688048ebb18c431991068e0f1c1c55886ad157238445ce47079cca0dfc40480630d7e23bc38391f11ff21aec35c894f014e283c3ae88230e9e40ca507c07f00fa01ec383806306fe399435f91f11ff21aec35c894f01ba451c05488ef156a169454e858f154a11142d08aad100e1d8c6fb85dd134e2aa464c85ea8ebb027c04e87ff100a1f048f4470791de1afc732809f0132018c55091d10e0e2a742cc874d24151c1e4778ab50e0e39943ae8ab91d122a942ca8aad141e28ac560877d2381283e55c86bf00c2018c3d582911c011d763ae874f1522399440e841711de2ad4383809f013a283c400877b0f1a1b1c56089af2382315455685950b5e2a949258a8c941f1d74732881d06fe1f043f08ac510ae22aa3aec8ef156a1c1c732809f013a283c5528e89088a37043d687c10eba3cd456288050c7a22445564dc1813e02743ff88030ef61e344488dbf1c822b02507c8ef156a399404f809d0b2a2ab45078dc10ffe1dec3c691c11581370604f809d0f821d745628ef91009283e7328595155a23bc55a809f013a01f403f8ab91d0e4704560888b05223962477c6bf0d661cd447747078d7e39940318a0f0b4a2a748af87190e0e2ad2507c7150d7e399404f809900c647443838ab50e322a742cc920a8e0f1c5435f8e65013a026435986b71c0a1c1c3828dc11522283c410826e9c0b027c04e806100c63b94702520b980e100424e51fb8ed2175a6fbcab50d76018418086bf041e1dec7e68df7152147e61c5830aa3e3201c2d2915f0ab947ae2d885a501dd47a65628ef9911622aa732ce651116221477c51d187f610da793c807013e026c03e807b00fe018c3188f270d422a9455685810b0618dc6e78401155212f42ec86bb015e253a8e6ce111581373e4038dcea38f056c2ee4e65a38e2b1445591c7158a0dfc42b878d1cc9471e8df8aad104a1c541bf880700c632dc3a0874d156a2ac454e915f0aaa2a8420b91c71582215c148877b0fc22a943638875134e18c445f51c79e0647062fa8dbe9e07027c04e877b0efa3c0a8c7c7c11571457e1fd8432a23b16842d58f3315422a74222911c917b437c55a8291154a384445e8ab0a23b105c2b286c721eb343c4c250f187f6287a86fc7c71dc9283e0308c09041e283a799caa50cb24732770c5d915513a0644491be98b710ec85e454b813a0264115835b04dd13162a58ab5087a1cb42624c0385ee3f9c4068527129d2e6604d809906ae0502262c54b087a1c5455888111372316c4eb8d0f17322a746018c81098a03c420b853d1dc202ec54a82ef106220f46148ac11532078c9684b998a962e6455a443d8a962ad421e8b998d66399221ecc5b153a152c55a8c0301e22e6440a89d5193227746b58cd513ae32046878e81156226e43918f27087a13165508ab100fa01ec03f8063107620c441e883915522b0454c8ab90a46155420484330d8e0fdc3bd85dd0eee0ddc42e443d81e2292404d8099011e281c20b85650a7214f421d843d017605bc899813d151a044c23e84c50e1e084c1158a9100ca0922740ce8111553ad620486e09d031e7462d854b156a300c0788b99102a277466a89d71a32320403e807b00fe1b84371840903c63ad48a38ee115423ccc05d85531d013cce03e807b00fe467c8764ee18136026429e80bb01923cca75ac6e303c61b8420480f117322a7404d809900c648440ff8a910e523ad455084310a7a0fd405d813d151a011412482130e1d3ad6213894f0a4e03742ac919f02212e6604d80991731300e62d8a9d0a962ad404e809921be3b8403e807b00fe3ad4323863d1e4e2aa46018aac9dc3204440a8729067e3b8269fcd3f1cc9437e2a58ab50e5a1c542a589b91e4e3e02713c2f11019316e2a58ab50e6e152c62d89b91e4e2ad404f809900c61284251843b07ea10dc7139085a10a2052865c77b0ffd3c9e04f809b0c6218f43508aac9c4f027404d809900fa01ec03f833f1c4e2a340a08143014e038c4a78231228e09bc1a48a9098b7) (ReplayFast.packedGroup 6 0x7345608895100e15742aa894111533a4c8134243839a2b042268895100e1574558855512821aec35c894f01ae2a343838abd00fe01f403d80dd228e0d2c3598ab51c9e275c68c80a90bba1d8c121476b8c1e0442226c6ab0d5a0734560844d013e027403e807f0f3a1ffc40288810fbd11363838abd0d562ad43568ab9039a2b0404f809d0e2a1b4440889dd17de1d0c54e844d066211143778e150f5a2b144408800889b1ab455c81cd1d062b020e6c1cd089a1bac35589b8889b0734088812d00fe018c55a844d15621ab435786b1129e3bf472a444d8e0e2af40e68111025a178440488311c9e2b144eb8cc518ea1134426883710660e2c54c8ab911521ae443a894f0ed617c60ad8386889b07347a28f02839b07342268707157a21144038063173a2a842aa85f11562457c4bc8717156a3a1c6e049798e0e2af46bb8063100e07345ce8aa10aaa11342f8915f15620fec204897900fa01ec03f86cb0d8e1df455c86b30d76253c05380dd0b06451c75381ef1e0d17c6403855507f61c1c55e807f0d56449c55a84631e5211c44088aa513ba2fbc2f84b9d92f202ec0e6844d0e0e2af4403807d00f601fc0318df30d561ab435786b1156a253c25e80a70bae160c5548d05173a496a6f9c44d0136027c0e686a1155a17d429a897901761c1c55e8063156247447548d718a762e766408d7092f31c1c55e8b9d151a0d444bc4de38efa1b224bccb9d151a113404d809f039a1a8455688070ab22a842fa8707157a205472b89d70192320454a853918ea381c0e68aa11bc610243838abd013e02645588ea9082e3b8454e89790d79378e204809f01321abc2008ab1093633d620b8a9c973b113404d809f039a1a8455688070ab22a842fa8099028604f419f80f101fa2f8455a8b9d154a1604200894f18eb1aec73a4b9d8e0e2af440a89d719024a3c838853891ef31d440a40cd91b60332477c09b01320cfc07e813a8be31c1c55e86ab156a10b454e871d088a1bbc3d68de2839b381c3838abd108a01f403d806100fe2ac44778e010d661aec35c8ab5129e393c05089d7198a073419f88f7228e083c6f991f115422e742f845ff900e166c07f83e28be31c1c55e8e4f13ae063c68c8c810bfe03242f84b9d8bfa1e0c5ce45f18e0e2af472789d7190234640c785ff0196277466a8a49011e281c67a84170822091c2f8910b152133d66878707157a33d436345ff9492023c503802b0a7614f42ff85fd2491482e09b80eea3e301fc03e807b11ee451c0308e010d76083c6f986b9129e1134403855d015236dc79f51e98d721acc40392769e2b201c524808f140e1bbc378843b0b122a942228645088e2a740348751213a2a426f9cab10e0e2af470086b3156a393c4ee8bef13ae343c42288ef013e027404c80630812457c36386cb092a1dec0f78a911be61ffa47bcab10e0e2af470086b3156a393c4eb8c811a1e1ae435d894f108a23bc403809f013a018c47b8ee10aba10248af86c7092a1dec3ff87c11ded3b8635c86bb129e2ac43838abd0d662ad472789d7190223dc2268845101201f403d806100be01fc0318aa123a23c541058ee09e2b1c1c55e8e4f13ae320447b844d108a202403e807b00c2017c03f85f103c63b8618f83bb1e7e201c5eb45f18e0e2af472789dd17de275c687809f013a02647388c290ef63b820e6cab10e0e2af43598ab51c9e27745f789d71902343c35c86bb129e2024403809f013a02640e685f111ee0c740f18e710d961dec204855d154230a4770ca9d0ea2127474c87fe91ef1134403807d00f601fc05d80a901ba1764550925b155117c62268809100e01f403d807f150229f455080bb0152496c77041cd95621c1c55e86b3156a393c4ee8bef19aa275c68c8d0f13c21ae435d894f01421d5c2268809100e01f403d806100fe451c10785f10f061e1478a8a91046a0d2454481ef0d96023420483a3039a1044550855d014e0ce20e6ca07011e230452481cd042a22721d1c3a319510736524808f140e23046f3889d11ee09dc0e64f15956a253c403809d013201fc13882670ea2084c54e84630dea11145528e81821216222f8c707157a1acc55a8e4f13ba2fbc4eb8cc51a1e1ae435d894f014211344038a49013a0264047807d00f6281c03f8b9d1ce21b1c7e681f103d210242648a9104ce084c37a83f1178a379c2ff85f115422aa42ae80a90bb1380642288ef15621c1c55e8ab9022a1df473848ef95621c1c55e809f013a026403187150e461c5c54e8ab50d6623bc7438d970ffe1c1424e91d10b3e224a226c44d1ded378e04f809d00c6457c36986d70ffd37063838abd013e027404c87150e2e1ffc2508705156911363838abd108a0184031844d0ef63a1c55a8de3153a47a455887ab0e2e1aec35c8763129e37047408e011bee3c545ce4e01900e027c04c807b00fe018c234866f093617748e880a90ab13706226884500c601847438ab51bc62a748f487ab0d721aec4a78707157a2ac438b877b0c6220444eb89d51a1e331464c86c7173a10246fb8e01154a2a847aa859f1b822ab28f4c09f01321abc3a186d7093a128c2bb90029d0f018403186b30d561eaa6f1ce870c621c1c55e871d1c0e378c79991b9a55a2042743c44d0fde22244778ab51bc6381e3568e749bc71c1c55e871d155a20444eb8cc508d6)) (q (ReplayFast.packedGroup 6 0x2454e8c291baa1dec2ff8581023606422ffc40108c5064612186eb00d21134558870700fe04542de86bb0d7217fc4a7411b839a2b0422688951c6100262268ab10e0e2af438b8069154220444ee8bef13ae343c3188243100e11ac004811b0d8e10444b58bc1022a064435d86b90396253c37a843b1d012f063d6844d0c62073456088951e4e2fdc562419193ba2fbc235896b09e227844578631048615842268ab10e0e2af438b81cd158222544038a49011e01f403d8a0700fe166c2c98115151a2ab435d86b9129e028444c889d12ae112c37a82c5119a18e40c88aa90ec6175a4b5c631048615842268ab10e0e2af438b88071492281c37786f1087613b422581cb0b02255c08a88990d761ae44aec0a1129d046e004844d15621c1c55e8717102227745f786310486201c08d86ef087616242c08bc10229046e2268ab10e0e2af438b881113c222bc7038242801311345588707157a1c5c40889e1115e27745f786310486201c73880090dea1bc421d8e010b0100262268707157a2ac438b8e710ef601a45508b9d082211ac4b5881113c222bc4ef8d0713ba2fbc31882430ac2201c524808f140e381c377843b09da112c2c0895d12b2166c2c988bb151a2ab40c888cd0432085c004804b017e06ec08d4191839a2b04226889510ba0e2c3838abd032e06441a883e69cab1dec5e84e07839a2b0422688950ef638047938bd1158938060e68ac1089a22543bd885d07161c1c55e859b0b262a345568bd1158a21a41a8914892d711345588707157a1c5c40889dd17de275c640863104861bac403809f013a01fc07881950b06162421d840108c6122c37786f50b36164c3d684f1058a2a34556896b219639c24b5c21300d22a843838abd089a2ac4524809d0132023c50381e3039609ac54883532229090e2268ab10e0e2af438b8069154229240478a07154a20444eb89dd13aa343c6408d6b17de32646278243153a30a46ea8417088a372c15085390a7a1bbc37a856b252205bc1629256848701fc3758675089a2ac43838abd0e2e01a4552881113aa326403191d1013e026424e849b048603c42b4844d15621c1c55e87171022275c68781cd158222544b588570ef6374e3c689c7822a1b224b5c881111e2b1431e8aac8ceb100423442438dd62024121833f06720cdc0ed875125cd090e2268ab10e0e2af438b806915422a9440889e1115e275c64081cd158222540478a07048619d43bd885d071625ac54a8dd324d60f9414e89c70a722e7426681151be701743ab9102938f19d40e68ac1089a22543bd885d07162ac43838abd0e2e01a4550881113c222bc6e983e5053a275c640926b138d374e4048e0a938f01a4550844d156210640e68ac1112a1dec42e83ab1532023c503805d138e21043c44dc181aa04ea4b5c1cd1582113444a877b10ba0e2c3838abd12d632a2682c29d07c925ae2268ab10e0e2af438b8069154220444ea8c9913ba2fbc4eb8c8113be29240478a07022a1b1415081e90eae14e429e84cd0192032c0618a8d1182379c2d6889d12d62ab42f181b48ceb11345588707157a1c5c40889e1115e275c6408d0f10121b1c364833d089a2ac408a86bb0d72253c05081e300d22a8420884191492023c50383bf0cea2a546828a9124d60192682c09d01320d541334675877e01a4550844d156229240478a0724d6091a121c6eb00fa076c3a8823480d31c1c55e844d156207345608895100e01f403d807f00d210241fd82430ab202ec33a86b30d762ad44a7871701ae037454691470696204c4eb8d0f1a321b1c3bd885d07160c1a63ac33d04b20cda33acab918ea2a9433a844d15621c1c55e806300d2457c121809f0132128422b8ab50e2e10ec6828bef13ba3c22682c44d15621c1c55e8717039a2b0404f809d1c2a1bbc56287ad1102200a33acc75154a201c0e68ac1089a2254121855900c601a48af8707157a1c542418c490b02029c3a88a911a0a2fb44ee881306920d4c33a8a949a0b090c0348409089a2ac40e68ac1112a01ec03f86c70d961dec0f7885710ba2f4454a888f0ce20eac7ed4c75848601a42048707157a113455881cd158222542628ac51f962f443bd8dd28487113403484090e0e2af455881cd1582090c55c8115173a20e47e58ac4973b20445fc86ca84871c1c55e8063089a01a48af858d0b3e12542048ab1039a2b0444a8807013e027403e807b00fe1acc55a8e4f0e2e275c68786c70ef6090c562867310762aa48fd87fe848707347498ac080d30734560844d112a2ac4403809f013201fc2ae855512821acc35c806904861274454d1a308d1090e5ce8243039a2b042268895100e1574558855512821aec35c894f01ae1c1c03f80a70b7622a48f44b9d80d211345588707157a201c0e68ac1112a15542ae89410d662ad472789dd17de018435d86b9129e037410780d7014e1c5c404809d0132167c2c58a9d154a111437a821304d60da419c4069889a2ac40e68ac1112a201c2ae8555128201a44bcc78d1c6101a603d807d00fe090c55481cd1582113444a88070aba2ac42aa89410d761ae44a780dd228e035c5468707157a0d2c05d86b3156a393c4eb8d190056277c68389d5193227745f780a701421c5c524808f140e2ab44bc91e9154a01a43198565244e3a4c78a87bb158925e6121844d1562) (ReplayFast.packedGroup 6 0x364c56286cf02d62b047a78d93158a05ac8838ac09b2705ac4554bf7a4961114690895e97c3075c1c44bd78a5e20325d0c3d1066d271e1f283d11de9252607a864d0ad1248e278912091a714c45eb48998a6214bc074894f03fe0c7a367c16b158220c46e8444d8012176440682f11e75100e5488811040a1c54138432d816a3cec17e894e839b0bc418f416b911e05aa0cdc4b90bad05ae0cd809f013602648df86a50c6207343bd844d157a05ac19f8351151a165c2d685a3154a2a74550879d0f1a2ac408a8ff9082e1c8c09d86cf01e23a844d3416b889a2af40e6877b237e248c558816b154a162c2c98aa1153a105c391881713ae343c201416b83360cb442d8ac502d62a54299c3ab107a2a620b5c44d157a2ac40e6877b237e28140b58aa10b3e2a74391881713ae343c6e9416b889a2af440a844d157a027c04d819b0d4a18c48df8c990ad2216c1c581cd0ef6275c687816b082e1c8c201c6cf0f1a04520b5c9df1a0e275c68c8c811492023c5038a9d0b5a2a3407980c91bb214f4185802b0822091c0f7889902d622d40258122865b066c42d8f330336252404f809b0d4a19642268abd039a1dec8df800911a6248c196833f06a20d145468a950b460d3c1778a91101a08ac7b38c8f10e603f438983ff0a650cb65588fcb0c62205c4eb89d51a1e32642b2843b138e002403e806100521f44253854507a208c4194832d0456433c10584030639248e3ce81cc91df1ccc5d048d3839a364c2268abd156a377c799819b013e026c3528631237e234c2d1859f151a2a741a892ae91a72ad4799819b089a2af40e6877b013e026c3528631237e2a8446985ad153a372c87a8dd491a7113455e8ddf039a1dec8df8a8d06a2205c4eb8d0f0d923a4c08a444d839a1dec04f809b03361a9431891bf0b562a7422690df156a3844558871922391c1e1fc880c889b07343c68e6684870f6c66b41cd90ae066e30481108323338c548411b83de451a034ceb906a2234a004c069154211345588191153a105c3838abd00c6474408d8ea900122ad43598ab9039a2b0444a819b1036275c6878e850d8d066e08d8009156a2f843838abd1d720d4407e8a8c8323046c0048ab500c6113403491d1013e026425186fb0935046e031807f00122ad435986b5097a0734560844d112a0644556811b0c62373c491419180122ad4359844d15620454031806923a22a843838abd039a2b0404f809d01323a2c54e81911ce21c5424e8705111e200a0c8c1cd1582113444a8e468237046c546844d00122ad43598ff90322066c558811500d22a843838abd100e20544eb8d0f048643cc54e87231851090e3838abd089a002455a86b31ff2046c5468191102a275464c806300d2474404f8099154a16cc39b8e970ac9066e0048ab517c21c1c55e80f101fe476c552419180122ad44778be08237002455a8063089a01a48e88707013e026408785b70b7a115c0cd4009839a2b04226889517ee2b1472a8191155a11345588707157a1c5c0348aa1023620444f088af13be268468389d71a1e00241218a49011e281c3638dd50d9210642088a9d022a166c35d86b9151a253c050909b03760d446eb802f1c0614dc4608123116e012a5fbc44d15621c1c55e871700d22a8408d88110012064455689e1115e277c4d08d0713ae343c1218a49011e281c84d8bf7153a166c54681bb06a2375c2f98df30d8e1b242088537022a380c09186bb0d7223044a788b7014200bc0254df38e0e2af408d8243039a2b04226889515621c5c0348aa1102200240c88aad13be268484d8bf7153a166c546835100fa01ec03f877b10ba0e2c41e8a990756477c8a34bf783222ab42268ab10e0e2af438b80691542046c40889df1342275c6878009039a023c5038c291baa42d408a82a11be506462268ab10e0e2af438b80691542046c40889d71a1e090c0e68ac1112a164c54e8e471ba9046e0e68ac102362ab444791be8237046c121844d15621c1c55e87170dd601a455081cd15822254403807f1022275c6878191153a17fc6148dd50b0a078c3bd885d020a0e2c3838abd00d22a842268ab10e2e20444f088af0012090c0e68ac1101201f403d807f151a25ac54a83ab17822a6419f913b1bae2b142f1866315512f0618e80a7177925ae1a591de83231c1c55e8069089a2ac438b881113c222bc4ee8bef13ae346408d824300c647440e68ac1112a202404f8099093610ec2bf86f50426064442e896b06722a341c58809067e06ec70583e692d70e2c04d809900fa01ec03f8141027a0cfc05d8313060e451a0c8c44d15621c1c55e871700d220444ee8bef00c6474404f8099093610ec37a86ef0236090c2bf840109461bac0e68ac1013625ac5468141027a064403481cd1582113444a805f002e03b4189932092d711345588707157a01a455087171022275c687877b0d92072c363841108323204121807d00f601fc4b586bb15721ebc3a88ac51522198c0f68aa91c4641f24b5c44d0dd6073456081918f1a1af208dc243089a07345608895100e027c04d86a10b02160c55684010236090c403909e8237046c54681cd1582113444a80090e0e2af40348aa1100e01f403d807f00c6253c35d84bd2226375a08dc109048500263188243089a2ac43838abd0e2e1bac0348aa1100e01fc40889d71a1e))) (q (q (ReplayFast.packedGroup 6 0x23544cf812302423b0c06480f11c8e090c54a46ed8a9601a43d686ed151a301c54e8cdf1522300c550894902d62ab431e8bf699bf301c54e80690a961eb404f809d01323a3c1ae8ab50e3211143a78df50ffe09bc0f1877b0426337c3644c0380d2301c54e816b155a1bb454681bb0c7a15842a5837f0f5a218435f8a911dc60d34022872718062ad43d78ea9088a2ae45608d21126e239c4af9151024611e454c80bb0812381c2ae4c0386fe002404f809d00fa01ec03f873510063814385870d08c20fd411880190a4a300c086855507b6208419b4c078ac201a42a587ad10c2301c77f8e8f1dc6002439d8fd51edd301e0b58aad0dda2a3431e854b00d21eb4430800900fa01ec03f8aa11d0a3b8c6038359228e42dc2fa85e315822aa47548ab5101a1cec2988f6e9d0b3a3c55a8ea91155301e550816b155a1bb454681bb0ac2152c03487ad10c21afc7718e8500f61d346038019003604348194e8582d62ab431e800900fa01ec03f873b0e161c3421d82310aca261c4ce8e758d02178c7508aa88ddb152c03487ad0dda252655a8ee51155229e2d491b68ddb01a41af816b155a18f42b0854b013e026403f86eb1d522b043768aa10bea3ab454e85b10e9a48ac90d84a08ddb1bac2b0809b013201f403d807f0b52229c77f882b028605048a38a9d0e9e02ec078839d088a2a442b6834103de26140c8cd19061501a60b58aad157a064455a87171022277c4d089d51932277466a88610a961eb43d78ab91cea1eec3dc8a49011e01a4552863d098a3a1477a86850dda043c2dd846b0a1e25c44a488c88ddb05ac5568069154a18f455e8191156a1c5c40889df1342152c3dc87bb10c21eb43d78ab91cea277466a89d5193213147428ef50d0a1a040478a07151a15946e586ed153a143c2d3875112e62a845488edd21753be6524808f114a25d496a85649deb1c5c0b58aad1492023c50381b9036623246f385650dda111454e875115223b761a7921c9d0b1c5c40889df1342275464c816b155a459c0dd8a8d0aca111454e85a7154217cc4a0c4191e4901a60b58aad157a064455a87171022277c4d0806912822a3211cc4cd098e1a1a034c54b03222ad43d78abd020a3a1403482389d0b041455e8191156a1c5c2cd85911d0a2a7211cc7171022275c68c8d0f01360264047807d00f6281c03f813d02822e6405d835b228e08e454881ef24ba44f418584cb07360e74858419183223bd2748c29b05c93a1655084171022275c640853d082e026c04c807d00f601fc05d813b06ae0d6c8a38a911b9307bc5ce4a1b86ae0c624a0c1bb1e0e25024c1c6412261250641e8e471531064655e84c502d615842a587ad032221844a087390e6e3b8c50d85b292832af404f809d0ffe39d43bd81151ce1064600487150e4a06422a5c16b155a1afc00489830e2a2e8c5528dc9157a1c9438b8723098a2a4455a89b9153a152c671822b151a16dc3df870f06a2250421d8481102a15744ea8c99185537264308e851d1e3b8c6e48a1b154137264c1871517462a947428e8f15221c9c54e807f00fa01ec74891471dba0d7c546816b155a18f485b80c90bea2b0477292c70f7e372276ec16b155a18f453c8aa1104e29d44458a8d158217d485b4e9186b23be44134e8593061c5435f8061156a1c6c548835d1bea3a141078ef918112e8e38a86bf00c23a445d18abd1dba2ad438d8a9106ba37d4793ce85041d3b765d18abd1d1e3b74548872715392e8e38a80090e4a1c5c3918a91156a2e8c54e4e918e2a027404c8e91157a1c9438b8a91156a0d546d84e918e2a0d6441585991d222a7278acef302d62ab403e807b00be01fc17b82fb05de2a648a380e7078a44044e88aa09307260c1e28a99077e0bdc0048f1510193bd677a8aa49e2b0bdc004807d00f601fc4188ac1107620e45548ab91d0e0a2c1c485d50f1a1dda761c16b155a2a9487381bb1e0d32161a18c849437002403e807b00fe20ec40689fb8a462aa24c1c16b155a260c55a8ec3157a3bd4552863d10d627e44fd89ab12f623ac4878925130e26dc4d08c570dde1bc4224844704262a740b5886100fe01ec3398aa5156a286c77f8aa094372a740b58aad0c7a0dfc35f8a49011e01f403d8a0700fe14d488880f12136446c61d85b1228e2a3485b8343129203cc2f9811714353c2617792029e0f05ac556807d00f601fc294852115522a8431b85e30d013bd6004807d00f601fc41e883b15323ae45544ec382d62ab4004807d00f601fc761498382d62ab4004807d00f601fc4c18a911d1e2af4761c81113aa31e47614983930622aa770c1cf0415260e77089f919f6305c4c18abc9dc705ac17b82ef07262a62770c16b155a002403e807b00fe3b0e435883d107618f454c8aa9154a3ae617b8f709307260c7724ea991163b0a750ce8710193a5e1c583911ef62a62743c5310a5e253a742c09d013209c40e7826e9d0701ec02f8e83002e0a2c0ae4e8380fa01844a7815b05193a061fe84629ceb05ac04f809d10061ffc3c688929ccf0efc3164e47801234f2705c6471b95381e03f80630a46149c29284bb183a253a700c09b0132017c0a18141014e03b26f9c35f1055377e2a58a90938f0efc4e34dd3866e413c19d4ce787a2339a6e8c4171e49373e1a788169b27027c04e87c71dc51b3e397882682d7) (ReplayFast.packedGroup 6 0x2a82196c21d156a01a4562800900fa018445e88a915820cb43608885157a1c5c738877b0efa2ae43e08c470ee6247454a8a2b1fde0a32515c8bd00d22b144548ac1065a087455a86c1110a2af438b8e710efa2ae4004891d152a311c713491d86a2243456046c1958201a45628f0320d231c2196c069158a087445e88a9158228ac623816b155a06ec004808f00fa01ec503807f0d822034177914703de07c40f48343073a337c64e85e10bf217ec44d891d05ca24ec4928a5107de0cb42ec8df70c62261c5528dc5157a469c77f8a9c993b0e740b58aad0f8232741d04cdf80fa01ec03f8f3e993b27c44f989a1115e0f9c1df92710d01311e0b58aad00fa01ec03f85210a462a947e98aa90c6632e42f38dd715791b060348ac514561f0445e800900fa018403f80630ef61dcc3b886c1152a311c25d801b1fce0bc41464c478012148c25c8e3a8d8301a456288a915823c0c4428abd02d62ab4360881113c222bc4eb8d1906a21e0c3c281bb011e281c0f7839d1f2e30aa172c3e707da0afc1724c2b87ce0fb444d82bf123a0b92515cdf9115322f410e8ab500d22b1435f816b155a01f403d807f112a3a4c44088570ef622a454e87190d8e10245fb85210a462a94554866f0c6621d43d68f38915301a456288810d7e225442b877b1d262ad445481150b4a2af438b86c8915322a40348ac511021afc44a88570ef62ad404f80991e1e128c7538abd08123d0c36348a98d7e22540348ac51d26311c44088570ef6027c04c807f0e2a1b243638115081222a424d48bd8d7e30ac44a816b155a2a840348ac51856087455a88bd157a0d4438b881713be341c4ee8bef1d262ae471c809f013228ac54e8c9d0d921b1c08a84090822128c24d875108762a4437a8a4d03ce08ec7118d52993b01a472a8ac494572a840348ac5185622f455e8e551ba922f60348ac51d2628ac45e877b193a3c3a615caa100d22b145608c2b110a3c0c6388c9d8e2a1d3467a86c698e301a456286bf013e027440187c11b2d30ae550816b155a17d410e8ab5011e281c55e8e4f13ae277c64089a118561e143c18c71113625cc5f492d898e30d440638e56985705ac556821d156a393c4ef89a113ae331464087170bea023c50391c10d921b1c4268419053e14ec063889b12e64b62528ca49011e281c1a1839d017a3e5c5df49b990fe0cfc413834d1da91d7621d816b155a01f403d807f154a11a42b283ff07fa1d7210ec21d153a1cdc4dc49fd8a5a14ac4a749b9985626e410e8a9d00d22b1408786bf0f8e05ac004809f0132018c3858d2b08a216dc21b84a29373087454e86bf0dd626e403e807b00fe30ac55e89fd14a20d44118822b15221c9464e914718e207bc0348ac5013e0274364877b0f8e1cdc3ff4c9d8d7e00246238fd7129d311e292841f17ed27f610e8a9d0d7e1bac4dc810f00be27f400c8525083e3f9c2ae82ef01cd27f60348ac50fa2087454e800900fe018c4fe8be70a46149c25d894f0ef2075c5284c2b80d22e8c5624bf78aaa3fe42ae421d80d22b1400487c7043a071c548421d97ee30ac0348ac517462af41a8881b13ba33544eb8c8111022b043e3821d008a09240f78a95188e2a8441b883315322ae41788e0717cd311e0b58aad0bea2fa2615c069158a2e8c55e87c717ee002404f809d10061ce4548835318561c4c6388c46980701a4562816b00f601fc60185210a4619bc43a4c47813a027c0348ac50f8e200c39c8a9110021dec5d18abd17ee05ac11886c90d8e37540f7840915422a541778c030a42148c2938525193a21d2615c04506a62fdc10e843b1856311c23c4c2b88762fdc20b8c2b1541300e35f86eb1372300c2aa4c2b8012205c4ee89d519aa326412489f503de386a601cbe702292fde0348ac50e462af45d1c8851b2527d60b58aad0a4230ac552492f83961b22482c857158108760348ac50f8e087455e821300121cd4386421d97462a7410e804500d22b141a8872302d62ab410986bf0dd626e40dd881b13ae277c4f08d191a0e22bc09080f1120a0cf41df83d107ce2a641c5839113e9241603e807b00fe0bbc17b914714e22a6210ec2130d7e027404c80611522087417782f9041e37a210ec07f00fa01ec5488bf7228e01a4562835117462a74391816b155a084c37581bb1036275c4ef89e11a1e346468389a1115e300c19e80f10242383466f82c3043a23d4482891b125e35ec0cb83cb071a37bc1f68e0305c935ee391816b155a023c503868522ce11d446081f10d95337e0348ac5180605ac55681bb021e01ec02f917507ce2a641c583831c2e057c0868c078a52391a601c16b155a0efc1e8917515312fde109809d01320d5439c826e974700240348ac50426267a528c00900d22b144cfc7c71af51bb62918e728a97078c73842438032039a034c54b00d23a1403486ed154a3bcc1bf800900be2a44121852113a2267c73980e6933f1484004917a84871bb455280690d7e027c04c80631542090c54e85990e9a48ac25083f5086d090e0b58aad00d2152c1218ab51d522b042fa87af15721bb4873837f154a3c543d6800900fe018c6df877b129214a42958a5092930024406424380d21bb4873834d154a2e8c2a587ad0012462454e8045082e090c23c843b20ad090e0b58aad00d21bb487381bb10c201f403d89691ad6)) (q (ReplayFast.packedGroup 6 0x23e560805f880622644f68cfb1df622644f988af13e226844f6897b080605ac5568b9914a2045455085f5000a2ac4004807d00f601fc02f81ff101a3a1c79f405f8d862a44550816b155a29240478a0700be0e2c056831d06ca2a340dd8a590a7614e4343868107ce0b8417180c70986226c34d40ad979a2a8202fc00900be0c6418f836501d202b44064899880605ac5568b9914a2045455085f500be0014558800900fa01ec03f8835109a2aa41c58bf717462af41b2889910192e8e1c5816b155a17d40028ab10012395c05d8ba3063d2fde0028ab100122fda201c16b155a2e645288115154217d442280051562002403e807b00fe0cfc2018835109a2aa41c58bf786322e8e0ff8ea088070cfc0028ab1013a02644f68cfb17462af41a78402974727b44c3897b067e0014558816b155a026c04c807d00c2017c3618a91069a2a34873853b017604ec18e831b01e207fc1dd9111158a0f4419a8ba304692e6608a8aa102d62ab42fa809b013201f403d807f228e2e6419f8bf706820e841a18a9113da2a348738e8f12f6261c70085b10a762ad454e80bb088a3b3a5fbc07f00fa01ec8a3834515792e665cc807f00fa01ec8a38115154205ac55685f512f62fda5ccc07f00fa01ec8a38115154205ac55685f517322fde4f683a0973320dc54c8b99157a01fc03e807b228e294408a8aa102d62ab42fa8009130e2fdc6ec853b0a722a3405d840918062034552884502d62ab404d809900c2017c743835f027603c48888ac507a20ef40ec833498072a940028ab102d62ab4004809b013201f403d807f15524c54078813b027a0d9c411908d1e3e20325fbc07f00fa01ec8a38115154205ac55685f51bb215845cc90e715792e6603f807d00f6451c0b58aad022a2a842fa88151573275c66283a094a320dc17b8a98923b1d2448e46c3800a2ac43a4809d01321b0a515c4770cf2372a4fdc0e313eb0d8418e492d86aa0c62361c2050d8524762d4890586ce20aa10ec2ff101904560028ab100fa01ec03f8833106a20dc55c8aa91532148c034c2f7175100160348ac5000a22140348ac5000a2e8c55a890518e21d3454e8ac1022a05ac556821d23822a8210ec005043a419c5464905800a01a45628291154a2e8c55a8e93043a2a344828a910e363a246ab4905800a087454686c186ce344a08ac00506fe1dec08a891d120904560028069110a2b12002c069158a001444081148a97074410543a5925a0e9208ac21d151a1b040028ac10a961f9c08a877d157200243f787731fd601f403d807f106a20dc5548a9909720a2c1788e83129e3a1c06a8ec092bb169c2ac48bd81c61572360c0051582152c3f38069158a04543be8ab900121fbc3b98feb00fa01ec030805f00fe0ef441a883715522a6425c8e831a6504560028abd022a20444eb8cc5106e2a6468c854b0fce1fbc10e816b155a0024047807d00f6281c03f86c1228e0d141ce818f074220cc41a85f50bf217ec55c83071552228c7f5877311ba12e4145895d019d1b060028abd022a204441b8a9913aa32642a587e70d81227e14587728d830bc40348ac5043a2a341e8835710fa0cdc31880f1020a37aa2a5c54b00d22b1404f809d0ef61df48c787fe8a972af408a8069158a20444ea8c9913ae331410e8a8d00fa20dc54c82f707a2152c548834f1c3a2a541ab86c1066e0cd4419884d01e2041455c8e97154a08d462d856a8a97087454686bf013a0264030854b06b63c9c138454b9a1e045410e8a8d013a02641b0827103c61b2208acabd043a2a3438a87170e4a377c55a4005957a01a456280050e2a3f2c6384005957a045456080050a962a441a7881b043a2a341ab889e8d830024360880c915314a4637489f906e2a6417889dd17de20cc55c8069158a0f4419a88770052084c3d6889e8a97247410e8a8d06c220444ee8bef106e2a642a58099013a099c1098069158a39341e88ab510ee1eb4378400582d62ab4560891d043a2a34047807d00f6281c03f9147068a0e7470e8a911022275c4ea8d0f198a346464c86c90742078c0f885e10bea17e42fd86c100ba228c36383071542254c46e84090176033c2ab80050146164420d8aa50ad6111455a835b1c99045608a8abc912b320429c484984460cd23aec3610b4e038c7d741158eba2ad40348ac518821cdc54e809d013e1f1c400877b0e722a4474986bf112a373c4eb8d0f0d8e37543648409154204542aa880b18051d763758069158a3a4c35f8895043a2a3404f80991022275c4ea8d0f1932212454e88570ef61b1c3648409022a126c251875d0ea22a447e68a95020a2e62424c069158a3a4c40889d51932275c68786bf112a215c3bd86c71baa10245508bf713ea14842228aa4843b0874454432d801239ca10ec8bd158201a4562816b155a087455a832d17da27747278abd135e26844198849157206ec34089ef8c6232e2454c8a9117a2b0448e832d17da27bc004884d0d8226e641b8d84923b01a47818ac4917b0cb45f689dd043a2ad445e8abd0e2e397245ec069158a1afc44a88a910b626e445e807f00fa01ec8a3838b11520cb44d88ca31b0e29b454848bd80d22b141488aa51d2622a410e8ab518122a4438d8e891a3922a61968bed13ba087455a8069158a393c4428abc8d8305ac556807d00f601fc2fa85e713f6) (q (ReplayFast.packedGroup 6 0x34fe0d380b884c70014131804e9a570e4c57e4d23854a0bb2689c5950b0133d6119870c99bf0acc1c04c9d89721182516c417145931c626984bc98df18cc33f4c5b963e07bc5724c478bbe175c0bd815c988301ac3174c23815e0572603c005002236d2601c2d30ef12fde7c88b430bda2d825d1c3b90bbe175c0bd84dd0c5d2e661138334958b03241a1923c9583070c0e2817d009a04fa55ec18307792ad61ae838903ae08d2556c3d715592ac63eb8874955b1f6443b4aa5800a004c00a801113d52a8624f84a109ae10da54ec1a718292a6616c805e952b042c2c1405f800a017a548c0050cda40dc0098011151b00fc01e833c8cfb0d1c33e4a51869e40323cbc7810f2d292617d8fd08c5300140bb80708c4b189403686288cfb1c9c33e4065804a0192123c025048d284e01c9226940f1e2c7cf49f3806e42724e3c71d1e7126e61a4925c933328d4855494f86a23942486c341256d233e1a08dfa91571e7c8f348998e3629323b5c50520291d6e4038c228dff149437f46d78e36454a361c7cb1efd180601c91fc8a671adc80e44c58d7640c221ec7d1094d0dfe2c591c286630bdc90642e185a2433a0b5c4fb1d0104b636b90f0813f0774467409d83a21d6a04cc6b323fd023e0028013002200544c8407f9afe01ea03ec0af0c0101ee0028011002a004c6344061800a348a02fc0131ab100262fa8bf4800b018454e800515621d0c03f807d00f602648a38009068a0d0c55e812d1519002602f8ac1000a2ac4735809d05c2017c56080051562002404786e1081220544eb8c811a3238bc03f807d00f602648a380051562078c36f8a12813723544c0405f80be1dec04d8aa10012001455886e303c6027c546807f00fa01ec04c9147025a15cc55e412d80c22a740028ab102230d7c8ce409f80fe01f403d8099228e05ac6428aac813b2a84047809b80c22a740028ab1001234e204cc005156202640ff811105c1026604c8061153a0014558894f084204b204cc37f157a027c04e8a9106a62a3419f809b013203f46e042e1800a2264558409d813e0cfc0308a9d000a2ac404e8099040a1d2c138409f813e00145588061153a10b4096c08f000a2ac40308a9d0012405a04fc09f15822a841bf8abd102a275c64081110989027e0028ab100c22a743a1809e8223001455880610e862a7204fc37f157a2a840b58aad05de0014558800900fa01ec03f809f154a3dc455485e3102a275c640853908120b8204fc37f157a05ac2b082ef00c22a7404f809900fe04441ab85b7087a128c2508ac51882486a088caa1157a20544eb8c810222275464c8061153a0014558809f01360264198853303fe04b42b28569087603c424e8e43027514ce0028ab100121b94721831c8223001455880090bc2044429c8409101a1b940ff8e8686632af4550816b155a20544ef89a10ac2018454e80051562027c04c8a8d0b6e100c0dd843d09460cc456284090d850dfe17780051562018454e816b155a0dfc762874706b22a8476d919d154a2a340dd8403066226744bd91cd098b0014558816b155a002402f85f50ef63ad429c4403802e07fc5de433182d62ab4004807d00f601fc0968e7480c723ac48781211aa20922030c061157a023c4868885158a0cc4455406188062a941988ac10012018c2358061149226e2201c33115823bdc04780051562027c04e8403102227745f78e770ffe1cb455a84450dea05ac556840306622b0440889dd17de275464c89e1115e0014558809d011e027c73b87ff0e8a2a443968ab5069e35ac0308409088a11dc62b84790a16017c26382c5047a271c9388f5f1df206cc0c983ea8807023c04f809d0e2a1c746cd87fe8663023c0308409000a2ac47088abd06622b145e889990bc21dac7928aa0866300145588e11011e11ac20183310a662172198cabd02d60cc43b5856113e5100e0028ab11c222af4503886102d60184235800900fa01ec03f8063228e0d1426287450e5a0e4c55a8a9908062a9469e8a4987f2148421844c5800a2ac47088abd140e20444eb8d19011e002403e807b00fe1b8c0f18def10762a6455484c5180e2a92262c0051562384455e8345140e20444eb8d1902d6023c030846b0ac213142d9854d142739fc1824a07800a2ac47088abd0e3a34fc55a49fd85fa20324f9c5b3098925260d98dfe921b0014558809f013a36ea44cc009011e1b8a361c5e10ed6284c7918aa08d373c4c2eb4573868a24322a2c57310491136022834d04990186030800515620024170c08f0dc101860028ab100c21d0455e412d82d62ab403e807b00fe18c43198aa91d0e1132030c00515621cb4030406785ee0f4419a4061811e0014558874500c22a9455a8715001201f403d807f05c2100c562869b228e205c4eb8d190dce078c75b8a5500ce2b044408bd117aa04b42a2887880cf30bc54c806724191a6e0308aa5156a05ac556800515621d1404782e1001201f403d807f0dce07fc34d8aa90c6622fc502469b80123a1c739440382d62ab431e92ae85c30d3c548406180c20b8454a432d85de04141ab833885c300145588009011e1b9c0ff89fd06590186047800515621d1418080051562002403e807b00c201fc3738eb7041225242948aa91e423c6208ac01701cd023e0028ab10ef61e7404740ad85de2ef45e080172065) (ReplayFast.packedGroup 6 0x44ec3b0524f87b2040419d524b8f8e4afa924c4b90ee1491622e8040a277042c89d522fa45e0cf46e0913b236e48a401e522f87b248ba921c39d07cd49060dd8b78a447486c911523d95321c3a477c6ab11dd48e671289d6a45311743895227821246da912c2cd1001478642b902123c1488e0d5850505b64886008801513a5486e28281ab05b6004a907c1090a5a1622906c7d50fa6301a901c7c90f96301a8ffc8030ff60ac417648ff91fe23028fec66d02160f640438f650e123c9c2c4852d010147ee25c8e04a3e30bbc1aa8f66a3d3117422f80110081479e11886b700261f6c7de51df802a0044009801ca39b0bbc1aa910a8df73bfc03d86fb100e16228e4c2331ae616228e1c7cf0f9a36d28e0c2ef06aa2e628dfcb3b10662cda8dbc6b70d6a00f28c7cbbd01d201ac1054d0986a6011440d8d09023d462639f8710a2d713d4230515385da3d7230bc5a30c2e15628a8c1ff0639452611983d7066944ee3ed87dd180d44e60c3855c9e4f3c9c29585888d3b014c09f813b0d3a16ca89bc3d110f944d63e2913185d21ffa893c2f505e6274a890c7750ee2077c14647b58f6e1ed288ed26d2391271e3d789c6a2374a3440851139c3e21dc3e68c0690ab215488951158756351c889c31b01be28fa885c22b0671441e3fc87ef0571440e2f18e56a1cf439c2ec50f18a4636dc873c5d702a612c403850df8a5e14c44c850cf9a360c12855c35f06ba013a84ec58f08e13e8e1d68fa299e3220c678507d8ea616941ae882aa0eb0d4456d50718d52483c34f5069908220fc58d50579ec2088c01f504f976e408481850378b4a1d34787503190b2215c3108deca05b0f5c6cb502b83f21b92813c1f70631408e42d885720431e8c6f6501d8e1a41d4387501b835206ac7b24287850e004a7d3c5210a462d447d388431631405e40581fb07620c7a7fcc7dd10ed3f2e7fc83b107663f2a7fcc80b063e3fe42a48ccd10b940563fb86a2a01b0e1c0d1815ea0130f340094ff99016039418f4f839f061bc27edc85d1fab0ebc7e9c3ad00e13f4642d8857075e3332763c8071d8d3f2e40380711f7733348104fa78a423e9c5af852310762d427d3c5211f4e2d747dac8811f4a2edc7d7c3ad17fd3e9e2908523106a2d427d2c8811e653cee1e8806710fa0cf41ad8fe29a0b223c79d429f8546341214cc29f05313e7e0af807103460eb413f83809f370df46fb4f998f861f140084f979f2e1ae435d898a9f2f1dc43bb82d50f8639aa7c8c5bf1f9d3dfe06b895c9eb73d44578871f16f53d4638b872515e53d3e5c0872515f100160028fb49e8b00148044f43800a406a79fc00520593cee0028fa49e6700147cd4f29800a408a005c005001539e60028e789c33001470c4ded800a37b26e6c0051b9936d60028db4999b00146664795800a1e526d9c0051b6536a60028da8943b001450e4d91800a36426c6c0051b193a560028e949ae700146b94d43800a350a686c0051a1933ce0028cf2996700146594c8b800a322a009c005002500460028010802b001400a4f27800a40da5ffc00517fd2f7e0028bde9e4300147ad4bdb800a2f6a5e9c00517a52f3e0028bce9dcf00147734a43800a290a5dbc005176d291e0028a46947f001451f4a3b800a28ea60fc005183d28de0028a3694670014519404f800a013a028c00500a130560028c1480e300140384a2f800a28ba513c005144d288e0028a228e030e1c1c081a30e013c7e18283090d9605b426588c09e331c5c0f886c905460c1278ac7370f923c1e22a87109e072dac41d8b969dff001402f8011002a004c02087109df71c5c3634e9d86b63a7277cc78d0ee93bde00286110c1a01c277ac80b0a4a149c18e81f700793bce071817f030248d440585589d1f0d5c0718e8e9dcb0e24771c17902bd3b761ad90889db70d0c05e4ed5911233c2767c6b70d6a278a762c0051bda2164761c2b5063d3ade002801522693ad600286670cd23d42754c8cf11353a9e43b8a9906793a86002820524221b9426f901a9d2f22442434e93800a40aa747d235063a3a261598e87830e0eea742c2b7056a0c8272cc67f234a3962741c00510ee21d469781ab07ae44e2740c005144e1dca73bc0050a5e01c451d84ad0bad39d600283af075a0dc40388a3b0962176a735c005002a44da72ec0051bda1e747b54a9d800a0ce43878a9d0e19395627f8e518a52177c45485d71c9b05ec6114e4783563e9a30dc4430a1611ea30bc0050c2e186c0384e438c1a177271dce1b0a6238be2978e2393d620c44e94e1b9c0e2e5c708c83516d9381e418883b16d537fe3c68dfe9c0b1ddc3b882d5051937fe0028dff10b20eac6f58df5207a2ca41d88ded09a6061c6fd4e01800a004c008801512d937fe0028deb1bea0dac8288fbb076237b40c3885509a637ea6fcc7711bf21dd246cc8d911c137ee00287c119161dd443b8df98d7637de169828c9beb001430986151bda36ca6f5c0051f32215a6f4c0050f3a3dac50e4ddf800a10b489386e10dca3f6427082b500e1373e4048807035245aa6e2c01b096a0a3a626c73f18993706084833c9b7f07e480f4dbb810e022c2308d9b803204326cbc7dd10f9308e0d08c229aff06ac6bf4d938e5a1c326c2c7310e1935fe0d185d89af7054c1c34d5988a616026a9c3d907ae451a6a8c2e71001))))) (q (q (q (ReplayFast.packedGroup 6 0x4db62ed815920114d7e98d9362a6af305c57d51878036005c9ab88070da610dc1dc806d230e175a9abccbb26ae1d0c9af536b9fd220f4593536985b60b4c3b9536785f207829afccbb26ae124c00d843707724d7403680170026057416d85db0ee24d7c2ee85290ce638c49b2cfe926c74d1c5cb5361a67a2e529afc01702ba176c00982cd05b621c44005357803610d421886b10dba01b4268935726bb06ac0d185daa6af005c009806102ba0b4c2ee880b03c143d61ec83d7002532ee65d90f526ae12540448523002e3da42ac935b82ee05729abd0f526ae148c8b7535987262c9a9abc089197643d400d8017086601b40ae8f689a6b2d7c5c58d3516794d3624a8558a1eb006c87a934d09524d2a00fc01f10214d5609f814102fa03b29a9cb7116422c2c8ba8ad8a6a314a42c0534d811232ec045934d07b54d3e6e58b58a69b43d465d80890036005c9a2815d00da4d2e3a18430a6074c0c5a250f59976006c87a53458cce176a87ac3b90116022499f83da99770bf465d8523180232ec00d8409268a1d34219806f09a2135c99f85230bae19842828631098a3da41b8885d05fa27f40ed87350e9e1d34045871505da200440f833901e24d1c87a53498d963fdc58681ef15e943d659e8b9716be2e2c2228ffb21ea15b29a2ccbb1ed20dc442e84090e2a0f449a284fd098a4cc29a3c83126814d1665d8f6906e20f4429187150bae12dc204885d26634d1498fcb95172e204497dcbf91ff54ba65be87af16f54b0e444869e9977006c65d874d0e8210d265dc2fd0036005c1df871525d21ac43a186dd0e8a10c4036806f09a2135c262933125861984328850525f6351c42e885701da0e2c1b781e106660ca434e8cbb266a4cf4988d041103532ee5ca8b7915c2410465d52fb81164cba975cb95172e2d3c9898b78a5874ba4998801b0e8610c426884c509ae01b439687450dba1ac417e8017077e102438a92fb2622176c975837d06e21eb43f381e126524b0c35281ad263e4d1698d934190722e3a999c811170d4c7e5ca8b97162641041ce8cf8a587084c961934117de4c7c9a152c3972a2e5c9618b4ea6631d0c33387cd26224baa974c08b0036102438a8437077210d4036806f09ae131424a84970ea24ccc403933f25d2194428293310422351c99753318a0a022c99882fd077e0e2c1b781e106660ca491b932f0282351c995933510224cf641c8b8ca66b27844578839178e2c347e38adaa6574cd458952e980360ee499f8715081210dc036806f09ae10d439b87512666201c26292fb0bb64ba41be83710f5a4cac0f1931b26794cae17e801726520784109932b26822fbc378934390622e229a0c9dd26362e4c6bc8b10a6574cac5cb533f8cce1f3497453338bba175c1b886510cce1414999533d97264cee5ce8b80a6732e745c1533790722df299acb9515f637245c1533381164cc642e932f85da4cb64498800a6572e5457d8b831ffe26e4589532986320c7c1ab80e8a64f0d8c18c5325972e2d7431e8b76a60b4c145aa532196e218f45ab531f9c521bdc59b844516b14c763d78f34a63720c498cc83317214c5e5bc9309169d4c4e2fa8f24a6231ac475c530f96b618f45ba530d8d6e2032985c22303c14c1631e8b6ea60717d45b752ff86320c7c1b080e8a5fb1adc4fe52fba5e212a47ed52f18bb60dc442e52eb8dba1ac417e801b0862134426b85db0a0e0df4232870303c14ba62eb8523086e10d426b84830a0d4b961d78070a5b7124496cc4d708614b5619f8338a5a701c42588c8aa5a30bc43b9878f179e35ee7498d7aa58f069c0d083889ea307bc1a0824898871c5c62186f099b7084c118822317162bec7a88cdb182d4b0e5898b790462088c5c58afb0e3e0d2400452bf85fe0e220cdc52f03354ae61a58d16836306c4340819502414ade10b92b58f661bc2910c01324414aa620b8894a54f0bc496852a58a463da478985dc992f157405d8c96a547183c2918d8d10ae1e4c666817903063da42ee8f130ab94a763e187c5180d4a6e40087fb05920a943a282eca5331f4443e529790120c7294acfa70b224332948c591251a038c2ac84dd17fe37b41008320926716042c1845f0206301a478c8f113a90f2e49983caa51b038c8a1528b8d561ccc386518988ae4622943c66d250d4a26440904ea50f19ac02f522f81fa0da2825c2fb05f21a42793c6ab0e62377a437c1a505ee0e2472382a9051d1c26384866d0cd621bc438886d1d062a44404807a9d0719b43358c9f04663a0c40482f9248a1c4a741c233067a48bc2bf8532993f0bec00882331b8121be384866b0cda21bc08482fb00220f5c753486f8e1219ac33687c710ee3a0c1e883d71aa649cc1a48e0123ce01ec77f86ab0e2a412c4c747098e1221bc64f4709802e483c38483d707b247a2384d20f05f621f43848dc090df21bc43e8d9722763d9492285891e4e202c940c03f067921be1eb83d910de479c8f49281010a1ad492a83330e254a066da86faa4ff0be4040527d82b2023a93dc38905a20cf25f9c7cf17e535662c68d58a4f3089c19e527387ae0f6400a52718ab63f640735267844e0cea932c55d0252155292ec73f08a22eca92dc35b249d495e39f8f06a4ab005422c8f26a4a70f64083833c9e0f1f6c78347618e7e08ac22b8c4d1cda2ecc3888807245e) (ReplayFast.packedGroup 6 0x641bc852f0bbd0dee333927286f305ec0d1815c86db32ec1b68f5320921b4c9b492f12446109c9bd837906f64eec71143798a460dec439877306f220321bdc5231b6e0dec5d452f1a2b20eb41d7836f00e213443bb522386da412436993691ea632ec9df92f103564eec91184211c45488e97881ab1ea60db482486d326d24efc9da9222a5e30db48248f5325e24ef28cdce93063d41267a993710a46412442e83ad075e0dc48cd8070a09341249b8937b1ea64f149e393bb06da32ec9db841f1c454ede9bd91ab24474f0428293c3244541269b8937b1ea64f149e393bb0a460db465d840910e221cc333865317564f049b791ab092a4edc4c783bf20914f1e1e68f52a78b4dc49bd8f5306da32ec0cd88d31b6e0dc442e93bf13a6020c04293c390622a929dfc3d11ea54dc67a9836d19760ee49ae91c7277a4efc9e088732446141400a930126e21ddc1b7885ca7831dc43ba880706fa17729dfc2db1756020a9dec5d70bb6201c1be87769ea73d4c9de937b06da1b4c9b483db277a4dec1b68f530da64da465d93bf0ed621c443986530ee64dbc14682a510014efe9b48db71f8205740358df70ee61f041ed53bd86da3d4c369936919764efc0d5876b002a4ef29b6c52926d94efe1b68f530da632ec0cd93bd8e8636f27e0c5311f8200429c7c1a3010214c42ec4dbda76a36f421852f18e864ed27a9d38f19760db4978937b07b632ec1b692f126f64e3c2918bb5002a00444c783bf08124ea443988710ca64dbc7a9849520924ede3a689e2a093005490280110e2a2e7440889e1115e20043a882df131607bc8a390cd2366265a7a9d0491ea610ca9d4c5230bae17648d5938726994e3e65d836d25e24dec291808b05b60b4c16693690d362eac82488090962020c24a848309263dfc2ac938701ba029c06d8db718920f5c339938f0ea60834838888d27514e3e29185591c62029c06e82cd05a60b5c19c93a904be0da2978c3b926ba1a6c717938b0bae1dac28291d11ea701bc6fc4e2f87723d4c00a85dd086e201c6dec06f1c091a6e16d90391bf10db665d869b1b7a38bc42b885d06e20eb41d7836d254a01c4268842b084a471c978803f007a18c44388339103e4eda717c69b1b7a1b4c7178523271e4a92717c69b0e8232ec34d8e2f1b794ee646993a50bad38be1e88e2f0e864ee29ddc01109fa471a9dcc6d305ee18c45eb93b78da63ae49da91c713c61cb44e352b985ee2f5a8e3c531238d271e4e9801d1396270c4e389909c5f234c9d28e2f0bad26a617a89a892cb2e5459e8afb16262e2c5af8ae1088a259495c516d966e2bd45c28b5922da2b6a9dac4d107ee10c29d4c0dd01b60edc15c8070a547440456f4dbd9b7a46a28b6c44522d946661778bc1067128368978a0c9b7b1a6c3698cbb2332148c6de887125464e128ccd1992752199c438885727670f5c9d8ce01106e2a929d7c6d31ce54eb62978531275727ac4fb89e52626278a9d4c0891e264d729d3c3931651466634d86dd0da632ec1ec8dbd101614bc298803f007600f49d283390bb64e1c0ae806d02f205d42189199063e12543a5813d06d136f640685d90bae02d49d2469b9b7a1a6c952837110ba0f449af53a59e260fdc042469b9b7a4dec291869b254a215c9c3919f092a46ac2eb887123514e8662d8afca6db198400a801118f91a6e6de937b26da0f6c16d82cd0d36022c9d093a3254a4e1c8e953a38d1a1a3c40053a1a6de19cc400889313a24e1c952469b9b7a148c045869aa73f0fd4230539d815e04329cdcb8f0f5e2e229bbd36f10022074449536d9b7a148c95281a3270e4db433383d7002a00449bb815ca7270d8418d536f8926135c28f536d9b7a4a940d193870a46175c26883f726d93fd63fc8751041a0edc15c4dbd9b7a0ee47fa92f110ae21c465d888f272614bc9b75399841a0ae29cbcc9910724e5659b934fa69e2e129c9c3b9086a12549c985290a6232429c9c5dd02b64e4663e8c90a6cb00f48194ff599764d947fa538f86f620327facff526bd4e264088bf91fed3fd61dc935d08121c549c6801500222a9421a89cb131e1df47fa8bed13ba20443a68eb6a6cb0f346dec3b926ba32ec9b28dbd07b60ee49ae938d1ea64e242ed4dbd87724d7438a83db07724e342048f531b794e3633385d7271714bc29880849b7b4d142ed801500222a9432989f7240a272c4c785f51b7a3fda7a9c01500223d4c21b537d926221729b2c087077232ec9c185dd26ca175c9c4937d092a0b3416d808b26f2461c9c551a9a35220f441c8b22a35346a4594538b9002223c3398585184605e442e538990e2215a9b2c3b919764e0c9b285d6a70f02a49ad5385a01e2c9c4208b8ea6cb0b3416d9379100221c49b253838a5e14c404153818b0a19ca9bfcb27162229c457c537d886a10e400c8f52a6f3124c26b8438a6cf01b403783baa30f120c1fa843499774d9c65d918726f640229b3ccbb230e4dec00982d300c24de435886dd26cd15de2bb8460a6f706ac0d18db6a6f34de435d9368a6f3021c8c385230036005c952815d26b64dde036936da69a10ca8c3ccbb0036461c9b686b10dba4ddc00981590356176c78984b126954dde17e82d726eb0a140f0537387a60f54009536da30e32ec1dc936d035640229b8c80726df21741b885dca5f72e5c5c192fb26ad)) (q (ReplayFast.packedGroup 6 0x1564a1484b70852124c9d48673286a50b4a1983b70d761dbca0e820d00e2441c15c86a920e20b9c09281311ba550d63e2936b244150ce3b9942d050e50bc13e9431a84a2a92a17c071051a036c041542d81ca037403890d926d6274aa15c585101a042435d803ca853175ca0585dca84f46ac3aa87bf1d91508621b83b900da01bc2eb85dd034a3ff47658c231f321dd48eac2e1067938be0048e2f09ba4754219849327ca0c8c6d08ef720925082a12c0111cd6380475b91472847263c1c891eea8431f047fa92f30cd2171481c9404a83f17649d486290152506e86c8080a8334e1c18f4e2fa8361d447fa8e2e9b6b00446da833c9feb0bbc17c82fb134627ac4c5898f12da0e448f789e29c5f0c8c00492f30cd21f0443b941b092a120c9f18751176a203435d941d1c5e10a42ac8071270e1774a0c876f1fe9506686680dd1fc64a02717c3b91c5e1dd42ee82d12831507603684370ab2038407280db06d25032a0dc32300121f048d584330ee21dd42ee806d00de2024170941998460cf2a0bcb15282b2c646e58b20a8272d74a08cb891b962cea004c0092351503e405833d066a0d5c059540d866e0cd401e822d180d502e0d29386a8131bf43aa83552792094c19d46fd901a1bf419e52fba5f62e52a03c233067950160088db500be0cf2a01cb9110662e5aa00c49509261a7a9ffcb2516fe2e3459c8af717262c3c3be8db8a7fb2c7c9d086caa7f70f1458f5371a35610cc26e85d682370f1459340098646102438a811b0a4614a49798da1086a194c5e88751277e4e0c4059163045a0cfc19e800901662e045c98af906ae4dc29fcc1ef16214fde3078da0a77f199c33493bea7eb00440ae53f18ca6222434f93038c0a368293ac5d727520224789411b86464fc497986690cce4fcc93a875108121c549818bf31d6a004c02f80111cd6301c4c7833d173a0bbc08d53f38d7a077c00981db0f9e21dc3fc82dca6e32c440f7933aa6071c54204880d25e20be417d89e3010602049de89ea801300249b88b7f168a4c0c7924009971a2d240048b72a6e33fdc5f689dd106e2044592527586464fc48d58433086a01b426e8e4324ea4dc29f8c7370f8e46ac219843510ee21f4036806f1c861fe4334866702ba3b2c00b801105260b7437e880c86db18c42ef432386464ae41b6437b8ca2141a1b6c37b06da13749e253ef8a4634f29f5c2f127dd4f163a093c4a7c30b4c16682b8a24b0f3417b91249ea73d4c5a253dd87a6199c00a533185061dda1bdc32306f64ae61fd92b8a2db3c949ed50e38a0e00521bdc36d09ba0dec824c7450ea210ca7dfcb590c7a2dca752c1ab2091259640682ff05fa31f224bc6d310190dee1b693e10c1e13741918553092e1b748cd872d085a1b4c302837b1dee18442b885e108121c5444993311d72014c1e781c31d4a25948b682831f7e1ddc3b984b71f32477c9028f6321c6278a8b6d361102227746b5883922d94cc604593dc892f0db426e84330e6e124c24b837b27c23bdc30785530c2218142b8832308121c54449922527d64cc29f7c2fd04194f4640486bb27a14cc61e782f703863a941b4933105063efc973833927db301c94e84b70ee94fae77b82f11d26466c0f182a703f60e1c0ad93e9931e2e744f153e78cc64f8c60a8874a7cb199c3eb8fb0a7c7198c9a8519b85e2466a9f0c36d27ab4f1c6d053af86fa177a9bdc1a7180d1dae51d83ad1b190dee1e8832386da0dec369937b26d20c8c00d92230ed606ac00a432386f60db41918523278d15c62a6857086470c8c9bd837b0da60db49e3855326d24f541ed4323a6f60dec369836d25aa1d0419152d58b8a21cc3b84323a6f60dec1b69223064618149e34bf5906e2c92191c36d26f6488c1bd86d317ea148c30885530a9a3bdc96a9369077e0f640e18fbf101a4bc417d83231aa63adc70092050076050c1c689d91ec54b561b6937b24462fd41bd8523275d488e297922297eb4dec1bd86d326d20db42f084090e2a369c3a593e1101614c42e487710fae0f6487a8a99180e3adc96a8bf513ed4f869b485e108120f6440692f105f20bec7358eb713ee0d3c5fa53df901a3fbc17a8080a447006425c9222a6f74dec8d453b78c1601c29bdd37b276e06ac32988710cce00549eed36f24494ede1b6937b003214bc9db53db969220e45a753d9969a3c945c953d79e4a2d329e7c185030e0c7a9e4c3551ad14dee1b6937b06f60db49e3c7431b4d4ece7928b1699770d5c6b4437b86f60db465d85c50d3606ac9e3860f03560f6c33393b2a78f13746d091d100361dac00a4cbb86f60db49e484931976154c20f93cf278d3efe14080130d763efa9e3c60f0c0a148c3a693c727ab45cc9e9c1a70346020417d80b8a7a302e404053cf86da0dec9e4849309ba47543e08bab086e183c7d893b2a79b20dc58f53b387b24eca9e5c8371c014f2626e93c908714f1e9e383daa44b0b6c91253c98a4646ac219801924454f1e16682db26594f163a68432a77f2a9475a93bd802a004c00889cb2712263a9dbc3f724450dee1bd836d26f7183c9c25371816e0572978c2f905f60212911c3790bbd412604481a31e26177a1bdc36d09ba0ee48c38da123a210e400c852f092a0de49c285df06f606ac29783db0c1206ac04586731ee20cbc2c24f539e4a2dfa65dc3b91b42) (q (ReplayFast.packedGroup 6 0x4e8e66b8359274650329bad3750025525e00483231ffa351c17893ad26be471ca4ac4c51c45521e0098285045a07824e3c9c713c54eb63a1843109ae4b0ca2b86d30012471c1918409101a4c4e38a93ad25e6199c2e88c1326254b0e32992c2a9071f049694ffd85e213441dc8e930dba0e04677919b02b618a4141827f2749002600487351ff94c0e9d1810c9ffb4c0c00494830a4650f4a43874d278a46ac036806f09ba524c2c785d70bba45a47fe8673002e02dc04587c329293fce0458ff2a92b0a343ba54938a4650a42ac549184660cd2981c009290616848e9943d2606148c3a691ab2851523ea1f9032a91b148ca1492a51e26522e0449386a90f00241919483287a521aa44cb7b15e629c458554878a461d349e2888525e646ac0368e4310ee19a433387cf27e9521617783591ad220340ea8a7ca9070024a1e94438e9a10d2a1ec74100114f1ea218b5ca4c350f45c450fd863e0c641b280e89b7b221c9304009801236f487e860f278d43f6004872d21fa51767f49109164d43f61918dbd00124f5c29186d321fa4bcc4068eb505f2517287ec3231b7a15c400493d7085a4f8c29186d308121c543a290fd101a0be417d89eaa1fb20444ee8bef1ad639cc41b8b1515ca2c8457e8b19088a15cc87e8478a7c74f8c7b9850308c54f5e204871527ae511e5fa8b92a7af17849d9883727ad50ce0808c069b7b511c6de91a894572d3c40889d5193227746b58b5f1e4a11145154dbd9b7a1cb4004504ba09620326dec009288e36f43a2885710ba1d0c36e86d306461c543f3888f1fd61dcc26893b5055237b42918d0d05c205e40c185d9233e50cc98889d519320e4c58a8b21290616442bc83690675520e3188dcb16315206294864f0bad51fe41e8b1ca8fb064c5d64127866a049c19e547b80be301c19d54798a02118aa3bc53128a951d6057803ca8b30e4c58e4dbd9b7a4e12a17cb27163a17d458b53a3835206842ed4dbd80121b4c6de852325f2511c36e945927464dbca3a889328e54e8e29192f928ea4dac29192f91c5e1dcc91089d3285e0b2413e8559274634340a88db6a8eb1f14a32545980121b4c6de852328b151ce94d8772a8d720f44188b269b7b00243a186d306464ed46de87710eee075c3e1828703ba3fd67fa946b067951c60c48070a8df03842ac52f9896e4be2a36c28703c151ae0d485daa5ef12dc97b5469963a18f458c5467868a2c4aa32ce01107a4882496c2ef1259518e3279350a8c312dc32885d6a88f2f44a23545f8bb217743338f12a8bb0bec041545b96e2315c598545590160cf402f9455007d511ea2b9446a8b349fc40654578cd20c8c9795449802205449ef8070a88f515c00486d30f8251242918bb51c5e511a754cea91759511ea23880ca8af0024a248523254a1b4c40680b505f25112a24c3232892194c97954498646102438a94490a624e1497a93130fb238bc9c153139d6e004c9028aa5262627daa2ac80b045a0cf2a29cb47167e372c595545197122d747af8b3aa89f01ac0a880830519512600486d328922032a26c0c9003d512e82d8aaaa8930be4a23c2fb288b27ac41b896ca8872d4c2fa8b3e91ff23fc0f9416f803e05bc792544180f614cc63451dda3ba204aa1fc0a7007950f62fa8b70a85f50ec2588e2f0ee609f4a17543b8ee20b543bb54358fb240e2a0fc22705b950765a68b110de62b7aa02c201279150060fa81e0a7bf1f6413e8772a7a3055c040527f85f649fa9ced405044e0cd419e835b27394ea643e84830bad4e061008318a6ef193c238527585e64c32765d275254a502c2ac448389fe3c4a098c2a9063d0026191800902624fdc976848320921d4403684d126e21774a14916910ba3ff40578ecb28123d2a976c8070a4641641dc8fea89070024a13873709061254191813127ee2f4482c885d0fce223c9c08429233e37b4a14941f03060ed425b90d905523a0440493770ce6021c9765381a7ee10dc1dc806d00de175c2ee916922423ff4057808b270104c600484090e2a04c4403880b0a4614c46d08437086a0ee403787370ea21dc43bb8feb1c0a1f043e181d1050e4ea432a9400a7534ea4036936726514dde2c280a718f938be35d82870ee504c6717800908121c5409884dd1b42154c77b930308664124249873726ee4f44a0e876927be4ea2a10c081020e02e2a0ed41b0102055c2ef81a928720bd405c541b8d760a043bb53d1a6ee224c91790d9100202041528773020e4f429bbc89326ee1f0ca1a5377a1b2200415282ad05ce0abc3b98775101212dc18f9430826338bc004813120921d44036806f09a210d49b885dd285245a47fe80171f321dd4146855901160ba49d19376a65f45a42588087245e36dc0d486550172506c997522f829a055ca0d80709feb06840ab833d03ae020266dc33d066a48bc01e41319c5e0024a138737090612541918715284210a42ac8ff5285250ac098941d0f5a1db43f3876928761954a1c80dd1922039466d8070a8773fd421487150bb2500431480a90102336ca1cc393286f3fa45934cdb83f6078466d9433964a50b641e8b9499b7084c40889dd17de336c3788b2099b720f466d8b82a83b102438a941f0caa50b49d4c393164a2c7c57293a1164241044098dd397f244f2098c009284e12542418e2f0e6e3fd4a1583232842) (ReplayFast.packedGroup 6 0x407e33482ff02b64acc9dd47eb81da175c268904925da095c70c800901da439c14185d902b2175c25b85b90646102438a901f070233dc9f587eaa03f234c60682b31ba61aec659901f0025374e4f189a3131e26444c5931103de374a976c0091c3203b487382830da61dcc36e92ed0fd71fac15c52ed9c3200240768c0d17513a8e17688009c3316e49d1933325da03b4004825706461c5499f8631218217748b493d51d461d4421a885d1c320ddc3f387f927f2004c33093f126c220449cb89d4a7e32e54a3393f0a7f3088416e53f19026275464c8b3d171618c49f4cdcb16bd3a8e9d192ed04ae1c54204932b267a4c444eb8d0f10722df45868ea315e94f8e57987af15e94f569d1935ea75b054c1de533fa746002499982fd25da03b419193710bae176499f849509260ee4241815902a609fc1c083ad055e200444986a1038220342ac93ab83b6049a9d1c00901da4ccc976825706461c549d18bd128be054c17e8409277e1f3c1428381077a0b9c16e81db10194e8e076832327514e265c6883317254cce0768009277243048e389cb2666002407692ed277243048e3808308121c545e893bea5db03b400486d313fa4bb299fc5d70bb213440a98070a5db03b400493b92182471c4e592ed266720e44e952ed9f4a4b72961c1590711461e39b8739284d3ff61d6885c9feb1acc69e45b981da16e4004873723561c5412b8739238e4bf47fa4ff7973a1b1c3be8d5a9feb10246e441e184fe07822dcc00901da13063698d3c81db148c07694430e8203b629885231016002412b832308121c540768437086a4de41dc918700de16e442b8bd125da1d443f382111b9213040ac838903ae3fd2260c4c1267a4caa260c529102227544058ff70a0e17441c481d709823ff27fbc80b100e521a6e4c9e31346263c6e4898a9f0b094c16e45b98a4603b41dc8009064616e47c284c51c753e16191800901da16e49af4d5ba7f22be22dcc523086a125421b806f00da4de4298880b100e102438a93f125e6520c9d585d118264efa076c72d01d904ae6ad8a2081db14c44058323151a002412b86dd01da125429192db276a14a42d98d0508ca5264218806f00da202c403832328ae14a429185b3293216e44058807077a07649ba837b0fce1a94095833c81db1cb40764b39807e336a076c6dd0a62202c191874301da2ce454680090a464ed421884d700de01b4294846504ae0c8c1de94991016201c1c181d90ba24dd434f87e706f52ce607685310a46102438a93ab0a4603b43a193b5001213149af80ed0a461d0c9da880b275903b60048d050a46095c2988743086201b407684090e2a2ce44f1803b13ee268c01e8081003e03240e1813d132d2ce629485230012215c12b85310e8610c403680ed09ae4ed436e880b06461c542628bd10e8a1f9c0298f850c62174491b838903ae3fdc09e80f11ffa2754988933316722d6c5ca8b8d0f5e3ce27fec631193215a45ac883916bd3fde1b483349f0b14a4232880b100e176c2838159290d34360dd8ad88dfb0a2c1c4425780120c8c1788ffd04ae13742a98ef71d263e148cd42579ffa148c00482f104ae1bf468684950aa2208c219831d101a01bc0ea874f041534367fe85230ab2037400482570dfa0bc4191874d23564dc468686612745343612b80091ffa148c37e90cd064615643a691ab01ba4c0c66b46fd85e2125a12bc0091ffa148c17883230812095c24a85510dfa46ac8e38d0d1fee00f4a044ff78a460bc49864ecf83ee27d2686c7150eaa34340f181f727d134369e487548dfb1b74217919a84af00246a38ffd0a460c8c20487150ab2039406e82571d7a34348d591690e72509c69e86b71d9e020c37e4d0d85e210242148e9300e20e04677827f050609ec0ac89e30dfb27ac04293bc84af1bf47fe85230ab2037407280091a8e0bc419184090e2a343496184d10852175c3aa825713c6263c4f589911c9e275c6878ff713964e44132c03f27c61f0479d425780123ff4291871508120c8c6a390cd0ab2039406e86fd1a1a4b0c26885d7085201443aa916909ae0bc40fb949d267e1984282930304ae0c64132932c84af1d54189932d04ae0cea961c2f11d2601c41c0827f0506278c9c4898e9a1b0bc436986dd085e343474993d48dfb3ff4291855901ba43340048d4705e20c8ca4b92c30e6e46aca4093030df94b0e2918559292e037486692c323561d54028937122d21944a4e808306aa51eaa4ec2f103ee004c142822105d20e041898266a587148c2ac80e505e2124c21492c31d2601c41c0828326bd525e06e80e505e210bc749807127ab0e04141827f13d64c4e41989ca9ffb4f5400482f106464c4c24a84350da63dc436e8ffd0b6616d4411831d0252335a7fed313092a10d436e800906463ff48e382f1292e208c2d78bbca92f0c8c0048ffd2626125421a86dd292d515e328868f28ad525ea4085b905e232ec1ab8129066d4c4ea4b84350e9a4c4aa4ac5f516914c4ea4b84350e6e00246a383231ffa471c2048715292a4eac262931326bd515e0099375203e0b2c4005313a92e0c8c0048ffd0e2a10246a391c7292a4eac26282f1267e515c98993f31c4d526ea06833d06ae4c0aa4ac00906463ff46a391c7292e4de4961949525864d7a9c4c9cb271227aaa4cc1590caa176aa4bc741292d)))) (q (q (ReplayFast.packedGroup 6 0x3b438a94870d5a20443738a551ba71dcc3d689dd17de20c46e9523f8f8a48fa9dbc607276d521e3a185290da5337e66f8208a90305ac2c443e3802a301c1f1545f896e1f0c3b8543d8c0a1552a1cc3cd00214fde2aa855d01c616ea369ceb90d5e1ac436993d7a41e4bda9ead2151ded4efe0f28215118d4d862598084a5f712cc00a4c4180de31024e3c6af0d62271c00e863d13c94be673985cb230d4a6e9e793289eb33d6494d52f7864616228e8c5df09a63a4c8c3ccef070e0b4c1474b398d5e1ac459c504985660ef2369c16b1a9a010224bc2b307090c8e35786b1007903b60048735092e0c8c97980ec898314bc00a81590bbd03b600484c101da461c8d440ed8da6148c00480ed09ba130439b8da1a2be34f2369c4c101da13740048737087113063968009892e0c8c979800909820ee407684dd086e1b4c6d08a3b23a246a45e182a9277d1b4e00480ed09ba4f1400484c101da137421b852f003210e424a93790772125c5d185df0c161b4c6d0815d033222243534da181da137400484c1086e14bc8e88d3c8da703b426e8009098210dc29784971746182c1dc85df003210e424a937923a217842048da102ba06643538feb0e2a1b4a6d0c00901da137426084390ea247441dc84370a5e125c5d1860b00e24cc42f084090e2a368497d44c181da137400493c5092e0c8c979800901da4124260943d0dba28ec8d48a0717860aa442c5049898203b400493d68da74f649b088372765130624b832325e61b74004849701da13743a193b5086214bc1fa85df02f6056403886d3075a36343fb87e70982441a369c0090da61d0c9da80ed09ba125c218852f0bbe05ec038933126bd0dee28b837a8013125c19192f3001203b426e87410e9a457c307852320924fda871d19b05e20a9c97c504980121d043a691ab01da13743a7915f0c0a183c77b854d26623fac68e94389ba72d7459d8c5717112eae3e08baa80130c8c004849725e5130613d90e284af010401e8586801303b43078ef700124d7c1fd83f726625172004c0ed0c1e130426e832308121c54004825720924d7c77b828325ee202435d921502b6374a260c523084e130400452f79dee1ddc2e692f6a78b1d043a68438a6df0aa43bb4497892e03b426e8323278a4dbc44293d4a6df03b424b874109ba1d3421c860f22be170c9b793f79a7a4e129b7c0ed092e1d0426e874d087218143078ef70aa61d3c9e285c317860a0ca4294389aa320dc58e4c0b85de3dc22b8c3ad1815125e24b80ed27ee28ec2b885c70646517a24bc0ed27ee182451d84970cce19a4440936f002a1f3c6a8545fa5ee46a29fbc0ed09ba4fdca2f862f030e15c42e3935f1a664e12a2fc5710ca64d7a9fbc57101da183c9c2832301da4d2e2e38ef725ef0bdc90a4571892e0fec00d80ed0b8a1374204871517864bdca1d9443002a15c49a58e0500d60aa431793bf9fd621629a5c6690bc20a0c51d92eb1b4320c49ec4571892e03b42e283fb28764bdc00a86690c1e2f0c77b828328b9125e07685c70b86178419184090e2a00246d0857127ee28ec307849728be0bfc4fb8f2513c515c626e8571269610da2b8c5c70ae2170c77b860528be485417f84090e2a13049df545f85fa09fc1c453bf81064efc9c84da181da0c8c00482f70b8e170c1c4849705063bdc6d05419a8322c42a2bc6610cca0052a21c6510caa0052a0fd3c70bea516aa0ccb3b169a2be45c08b770cfa2b7aa04d49516e54fae59b8af5161a2d240078adaa7ab199c33488770f9e00529d1c6671cf200529bec9312831405680a86a09c330da419b40ed81da0fdc29780191c324e8c2ee916926f94eae174941ea74703b470c83f707f616e49c2534f8fba459299fcb0103de2ba27e9c85d08463f4a95cd2b9220d4cbe4ea8c9928254be67498380a5734fac1c04e2b966e23e49a74e19a57203b23f5c4f70a0a20022dcc52f22d24be4a1d8014892708b416e40ed81da002412b83230b721fac24988d30bae4ee460684c126e20ee424a85591a7a4eac79b44938fd616e424980ed00120c8c86091c70bba0dd4715885710fe207440f888d101a38649c84e79910a387a715c5b90012095c07684930fd643042ee81531f864f1270cc1db06691fae2dc849301da002419187eb05fa0e040ef8d3c8fd71cd43a086bd1a7916e624980ed0b72175c26893c48b730c8c00492ed0fd6124c07680090e821d348d584350bba0ddc3ba87e71cf216e2546ce2b0eed1fae19180091ef621742dcc4930e8200243a691ab238e27ac0428083007a00fc0769169278a01bc03683232811124e19180091c321fac97680ed2746124c82484d1238e17741bb87750f821f9c4e988572601124e9d18323001238643f592ed267e16e407682570e2a1d542498a8ca5db13142e986fc951b4bb44048f3d238e2a3279ec8090ba63cf2976c40925da13441dc8fd527aa4bb42e982f707120a0c144876d00e2060c6e9932f27754e8e70c80ed00120c8c7bd93a3209201b403784d1238e45a442e803f007a020c4f5808528135024a13c80906795026a4193f1906248827bdc2fd1ef54e8e2dc933f0fd63864004825706461c5442e840927464f5680f8dd2a74710249d185d307060bfc6e953a3a38e388a99fce1901da01a40045333830602e2976c5dd06ee1dda37ec2fd0df9) (ReplayFast.packedGroup 6 0xd4456354c596421ebc5914c3d987a37baa61c0dd250552fea5f820714764562a60ca130ddd52fe15987930d5a07fc6f684b11c0952f61038a3b10b952ee41e8b168a0f20f457e4397811219547744195872e52c43ce81950a0e52ec35686e7040e07fc51d8e0522b212c46f654bb872e1e740ca91a88a0f0e5c3ce8195296246a43ce86ad0dce141c42b8d8d056628eaa5cc79d0c1238c2a5bc5a7173d36a610286ad1b521b9aa59c0fd007952ae17786e7063a1abc358948e973f148c5cf54518b1245162458582987f05ec2ef4c0ba5f23bdc8a24397a8a252c438a874329561ab43c594b317162e5459e83970dce081c0ff8e05096212e4038912713a614c40a880d9017203c46058b5f088a446a1cbcb9716521d143c586ad29622c4c1cb86e7172a2bec58983490e2a078c61f54b58d5a39caa52c52301ca5292a59d45126d51446452897508f211ec2618510a9631b6c00454aba8a24e12a54c0c9068e047aa50cb29293720dc5cb4767a1ce176c4058767070d521e1558380a8a30654a1cc78b26bd4e362fa8b78a5f33bdc6db4b39a5e6194c3a186630cd2199c3188b390daa1ac43578809100e1c549c693f728724be40ad85d3007e526aa1cc06b242a0e9c0ad9328a71b4bcc33186310e2a1dac2e383a725f30e2414782d1067a03c497c9388a6c320cc5c652f99c5620cca2849c7938e2cea59cc3d10e8a4bcc33386af10122ce40ad921507060ef40368187209312f48e34b3990122ce27acc4070105271e59585f51661144e0ca83d10a251b4e9dd88d28a2703b4373851303fe081c17886d3138e3a4c1888f590fee138c82494a1071141262ea8e729eb306548248389051e3d649c184cf0bb941260ad815925f2387ca3d49c785e252841c0451381da1b9c3698745032a29544e382090a26082452a83d105fa0e240a990488a270bf40768513070e1fdc0a9880d00e2175427152f9a6c24e32804c66717f51dae1c185c725e51b4e0ca80ed0dce1dac369820703fe402497c5293967611145ae500985e25282369c8890e8a295436982091dee0bf47e29009070d1b4e3a28a550da51dae07686e7032a1dac10381ff25263a4c26c8f5925f30f4417883890b9639ca949c2f125f140262e5880c8ed71d140ca8a550ed6271c1048ef71f8a144e17e83870702054c1e9937300e20bb43e685131001271e3a28a550da606523b5c74514aa4edc369c2b3066106560769487032a1ab437394af092e141e35687450fce29543b944978ed6215a1f7c3cf201109ce01e8338832b521c38a87450e8634141f7880710121abc35886d5092e2e5457d8b79069e06546a392a70bc2183c05d8e57169d065657d8b9117162e541a78b3d103627745f792b713aa32644e9815b16260654318827303560f34910866127d109ce90a9292832b32640ad8b3d069e2e2c5438a451586234c2ef86131476183c25e8297075a48545a784e50be20efc13986d3277e2d7c222856b2582372c0ca90ea892f4cf41f786d51012521c24b8d4707564a9c2f0860f063202ec19f8e5727b5125e1f786d50d621abc40494871a0a1d0c3a280ed0e2a125c28389c710ae21743fb83af075a01c427185d329564a4c1e79438a5270e249498cda938f28ec2e383ad242a391c9f080112955141e33094b0892f1ac43578809100e125c28388d310ba1764191803f06e20cf2283c5ff100e184c77e92f7138d125e042815b0bbe05ac988920f272d0fbea43874501da1b9ca578a55092e0fbc0fe81cf1476215c42e87f70fce1fe41d7807109c612a42838e1487df1c54a438d05172a1d1407686e7295e2c4c98889d5193227745f78743167a2de4a338afb1716295410482b310ba36342f885e10c1e1fdc3f389d3169e14bc87494a920160fbaa54d4a90a0f0f3c1e6922087df0fbc5228ac309ca12cc283843b08b21bd45af89f30c7e372a24bd33d0e8a03b4a4386e7295e295468287430e2a125c17e81fd039e28ec42b885d0fee1f9c3fc83af00e2138c2548e1506e252cc0d58f710ce552ce2ec852929634c449cbc9d51f7f4e5c41c8fbe9c2b0bf41c482dd02b2004a24bc745290e03b437394af14aa0824159885d0be23854a5592510b86171c8058015079a125a2f8c2ff0be152be6a382071475385607694870dce34143a187450e2a0824159885d1b1a1fdc3f38e15295720e44e54e15a62227544ee8bef04120acc52a8e15295252ac2e694ad85ee0e1aa55c3cd098152a610482b314aa3baa70ac4b30a0e10ec22c9397264238547df54a799f6392aa52cef70ab94746178815b23a2234aa51c52f0bb2175c0a984ad00e1528614793831019527e0ad88d3242a0e0c2ef8ef7276e061ca4ec4d30c5d525e2918ef70aba28242aa549581da1b9aa43c0ed0e8a4d7ca4386ad28be48fc91094970d5a517c91f922102b20f3c37e86e7092f295424b8208a90f521c9af86ad247e1d14076949d05e21b9c0ff8235292a06ac0d48e4706220ceaa4ec6ad247e517c63987770ba64f0c0d582f70711521e9af86ad247e517c3a280ed290e3adca4e949785e21b9c0ff9496a93b1ab4a2f923f1d6e1b9c0ac8a551786527410483cf0df9527615981fd070e0bfc4f14eb780223adaa43d35f0d5a03b4a4386e703fe0bc4a4a9497975214bc2988080a92b1ab491f945f2785521e9af87430e8a)) (q (ReplayFast.packedGroup 6 0x346418288cf227a0e6c26590b0a9fb1e346f681e705e237fc51d87e7050653f477c40c1a40e1e3440889df1342512c06052e58f72399627386ee9383178451d853b0d0219fc14b8e64818320444ee8bef29f253a44eb8c81208e343c69d89df1342335441e88450eae0d3c4e0909b228a0efc43283c925ca1bbc2f080c129ff139c33f54fd8b9a0e1aa7dc78d0962146430984e2a9e712c49a8c51909c54b960f38afd05ee0f7e93e8fa325c9079e6f6885c81832324459834f0bc228ec3408a51052e0f7c02480c103ce0932325c19522da192c9a854ef94822c446ad8fcd1e3228527b8c0a9063d192e325829d032a3c7c3aa8715182e275c4ef8d0f13424ca4a258f71182e27745f794f929d2275c6878d3b13be2684640834f0eae11ac418920713822c4484d9047228a0f24432864d0dde1e3c258851909c6178433f84e71ef945164ea8c79107a2784457886b29be1ee486a464b869e3c7c0ca87550a3a533c38a864b0caa19448a294ed90622afa8a2cf71102627745f794e913ae343c69d875726d620c44e08aa516220a2474982f1079a0e02325c1950e2a204c4f088af13ba335478f8755053a4514325529d9d260bc493ec3830702054ca7851458e2a53b48a2464b8c963dc64188b4c8c971c5440989dd17de53a44eb8d0f1a761474a6787571ee21b5c32594de9ee31c5440989d518f220f44ee8bef29f253a44eb8d0f1a7627844578c9919021474a67875710622704588864d10d61ee494e8b5d29ee15a493583a511360f9c0c68bac8c9719344e08b10853b065478f87550c623dc43258979053a4c842948e7f203320f45904e7f8f1a539414183ad178617c44c886bb05fa517c80c927d070d0a763188979053a2bbc31e8aeb0a5239fca75c83d15c939fe3c694e505060eb45e185f113161aec17e945f20320e1c0ac8e6a853b1c541a788130e2a25e414e8b430c7a2cfc4ee8bef0a521e34318883d10c62c5c37782f729ca0a0c21d83ad1f460e1c2c483cd03464fb211cc9df1342275c68781bb04721a1c2618efa853b278445789df134225e43c6829d012e024c4acc09515561a1c2f08e7f07d90a7638a89790f1a11ac4ac89d71a1e22644ee8bef29d234ec4f088af19aa3204422875713820a7c14e94eb160d25664bc871508d62564903c83d240d53ae1df83c5163a0bc46a38fa31475192e3259342a99f1e3c07694ee8c97192c9a8c83115f14a7628e85931a2a042c94e93510f221fbca67464b8e2a20443258f71032a1d541a794eaa9bb143c3434a698d7229a29a8c52926a2160c229844f021238bc12b495993ba2fbca7c94e913ae343c69d8c810c7a190432194dd12b22332a75c71513ba2fbca7c94e913ae343c69d89e1115e3354640846b10622afc5a68b770c820a7443194df235e5372325c715102206543aa851d1ee218c478f871513ae27744f08d0f17de22bc99494eb29de53cc41894f90c9a0d3c32554f9842e1eec378464d877e046c1788e9307023dec1c18283041618a418f464b93ba2fbca7489d71a1e34ec4f088af1902537ca7c8b5d0c961932a7cc6310b264d4421d88630ddd19365a68b5d29ee193493588caa9bf278445789d71a1e537aa7bcb4d08324f64a7ac4cd0d8d53ce1a794ed85de025404994ed07d553c61418070a9df1e3c258860709c553b604a8093077e0f141f68a9707160e047bd83830506056c9db819b128d53ae38a89dd17de53a44eb8d0f1a7633543ab914510622c444e08b4ca9d300e401b86f4a28b2a4c1a491ca9ee318c40ca8f1f0eaa45b44bc93050a52539c58f839305de3dc47f786b9131e04248a2920ea9cf1e34a728283075a2f0c2f8898f0d760bf47bd945f247e0e1c0d18012a9cb28ec87349798c1225e2a70c4b109c545b64188b8092b32564a6d4f1f832a1c5478f883929c245b49af860f209e1fbc41e8d47164550f6291859f28794ca638a84091dbe00228b6caf5170a2df451c8a7b156e0c045a4881113ae27544ef89e11a1e31e44d088af26be21148f08b73069e20f484d8b23265221ac3dc87bb22da537c86a516d883217cc8b650d591360e9486a8baca6530bc41d583bf1ef233a40a9815b2652538e153854aa9c320e457a8b85032a2df451c8a7b156e3c7c3aa846b0e2a20444ee89df13c233545f7935f17da323445791e116e618f43208643069e2d64a718b49053a218c37891af042e5382a71c60f209e468c3f78008a9c30304a6fc29f11310a761a786430c8221a41e391af29ba233444c81ed053a0a8c45b824d14b20122a6ec6430181536e003821508961bd28fcc4190f061b1a8f0c609111e478278fc1950e2a4d7c4228839156e29ec51c8b7d170a2c3457a89b903de0d243bd881301da275c68c91f913822d2250ac3490f122714a6c88c4938307bc1a4881313ae343c36589b9099627745f78cd5011a27844578d19142a1ee44e083c9053e1e244e290d1118927061a488c913823c643c44a1583de0d2440989d71a1e1b2c20889dd17de34644dc91af119e3c7c50a8308a3f3183c941885d017647e2a6cc0cb07360c2aa6bc19929ab05d40e054d380ba3d544a9841aa9a318147c654cfa76e1a7a6f1c1ef1bc553362c69350825f148c652851d0b3e18147c690150fde06640ba80ed0382126c0978556a997162c2aa54c98212113c02054c7869e) (q (ReplayFast.packedGroup 6 0x320468785290eae211469d81f5107a2c5458b8a97082e3a2c5f48dd502de13362668d6d854242c2326c09701261a1a0fac78d299a53941d682eb050607d487885f113ed00269af80090c99212617c8848994b32cc291914513c61e445e784b91dee487a004c19522da4dac38a8d6d1aee329406087510e2a20c45c4881113ae27744ea8d0f17de3264994932f2826002480a89eb19661bf43f08ff182b2544a004c0091062329438a881113aa326406087511aee2e244eb8d0f265227745f7932f2826277c4d083bf10d61eb4996937513d6234c7f894cb879a4eea9bac6bb0516307417e8cf30ee612dc035877b02e21b2433281e300c24dd2996cb770bc23bdc33f879105d64cb2997c52309723a640a986110bb900266bb8ca5032a03043a885230c0a0024a65871510624cbc40854cb8c0a148ca65551f812e0244551844508f5002600491ab243e2f3a6bbcd770c9910fe113805e87e710fc1f9551d907a2c7aa67c51b299d35de3ab819501821d4438a883114822afc5c08b3b169a35dc20b8e8b10220a844eb8c8117d205bc26690b0994b3294326532d8a124cb2341c7910d05546e14185f103ea278a652cca526bd54662918554aa2f0e9c10082f106314c06100892c9aef35dc98052ff84024bfaa8ac0850979544e35d945f2a26004a12fc185279e097c18d51fb80361ae48fd55138f8a38ba652cca526d5544606e93c89d331ae425c84071d32322aa87cc23290107d60fa82810571011e023847caa1b1f14009550b8d7212e452e5509906e2c82a83c837162d518641b8b149ee30bd47b84ca58c62065406087510e2a32943bd879102e220444eb8d0f10624c2e5c09301967637545a6476782a64edc3b3926182fe1a92652c195194a45b26f8c4b10989374e258818500e1329606087511ba63294318817105064c2c318817105d601bc29194cd2602056c17f949f0bbe12dc449851f10020f3c7cc4ca58a4618c4a668605194a5184469815929fa4c026e9c71501821d443188dd31022275c64089dd17de37c493090e70a5220c499254ad93ee17d44f252618c625334930828b051238eca56862f0962177c0ad9300a95b06140a985df096e4c0469fc2ff293e34fc00852618c6252b4930862ea95b054c0c394acaa0b35ec2588776a99b1ae425c945f247e1302a00c1530bbd498625887750eee1f0c3e29261100e177a930c159278535ee1788d7b00e137c6620819b11a637c459a8b4724c22fa26f8c28326021aec17e90d91be250026e9c63101821d4438a94cd276e439c4038529102238ec1458dd2a99b18c41418bc3299a234c980930b8d7607d417e930aa9fb1aec91f8012a99b178441894cca9f3201c2e49330a99b2cec6e88b4ca1e30ae42f881e303ea3a2c4e14683874e0bac14182010571030606090f10d061e3499e53af9bda216a878c0c121e24cf29add09b269b19fc44d84e712e604ba878c0c11cf606543aa80c10d0603b4a7d90f105ee0f7c0d583cd1d6e12dc3e18ef927820a0c51d50f181821a0c0ca875501da53ec17b83df21e20f341e7880728be3ada972c5371cb149260ac921525f1451665989e30d724922878c3cf079a3adc25b87c3275e1dd280ac52902b60bfca4f8cd307121994144801099671aec17e8cb29e3f0bfca4f4e7b907a2c92354c05d113625d43544d7f8f72112437746a9975a143c73d4683818219364188b92825f2eb428781b30d0503060ca8f1f025e03043c6916c818304bc0ca87551e3e03040ba864d0c1e25e40f39503142119360ca812f22d905c677b90f0825f06543aa8f1f018205d4291812f0c1e1e3482c80ed10ba079c2aa91a32506223c2d3916106d23cdc2ec8f69002e029c3398ff31afe08d419d412f832a1d5478f80c102ea1c54097864d0ef61e443f787f1179e3bdc3548c4b02e22bcc58583491c3905c60ca875518961c540b8931117f24ca27c6cafd13722b92625cef70a465294072934c8d53167c354817d23a519369a18f1f0182312c076812f032a1d540ba871502e31d5c418920714822afc57c8c1713ba2fbca7c81711622356ca80417195f2305c4f088af13be26841a78abf15062904180864d296e2b7c6eb81bb22ce0f9c0b89144989703b40ca943d0ea904be097934282eb1e3c258851908521834271412f832a1d5478f80c10c6204bc38a883110c62be460b89dd02ea2fbc625464b852e01c2151c093012a0faa14ecdb70336530c941922f26b505d631894cd264904be291859f0c0a32947c6901528c2066c3f787e702ea0664076812f038238bc2ab80d70081030678f8757032a1d5438a80c1156628d45798b7b168e4d0c422878d01da53ec4bc8b711022275c6408d19107a411c59094fd161607bc1a489b919520a8c50a40c1853a065478f875508d61c54325878d01da53ec0608a31155e2d144bc8b6f107a2c7c97295039faa2f72972c81113be26844ee8bef13ae32042f08f250cfe130c97289c094230e4c58f40c18f1a03b4a7d871512f203045748aef1022275c640883d208e2b94a7e8a1115c528860088e6a942320444ef89a113ae34646878a8f14a628443c688450eae426c1a28f19118a27143c48efb0d92091c06190e9236a0c1a060c9790f1a03b4a7d88450eae11ac38a883d01822a7c5108b1729fa2c0499f950193720d3c60b89d71a1e) (ReplayFast.packedGroup 6 0x20444eb8d0f1c7227844578c81052e0dac422830105e230340b98cef070e0efc1538f3f067e0f9c0dd835715c105ce0048b8b032a2e0c1b58b4f052e2e5438a881113ae32046878e3906023034178814502b605cc97f875482e70c0438a881113c222bc4ef89a113ba2fbc14b836b150e2914561846b0ea22bec1a792b71a9a3fc40dc817307ce02ec1df90e29fe3379c44d90d5119225cc0cb812e9a9b1ec437784ed26b530365228ac324d20e920f0c78d25da28ec8a287e710b10736004819517062e2c5cb921f13da07347f48b97071620cc5c88b95181a05c43c882b3055e0e9ca668b1328ce07844698db71fe2274a0f0cb950e2a204c4eb8d19172e20cc5c881710f22533403785230c0a224c8ee8305017607bc57d87511a9a177c25b851f10021eb43e287691886488469f821301020bf40f04d4d8b9a056ca0d89d2981b2e5c1c5883317222e545a78d4d181a1dec3f787f1056e2f3c4268767271930365cb88331722066c46989d305163034a898159079e0e226a6cb97071620cc5c885e1030e2f3ca66930f1d26134c2628e3b1a9a274a987c7151626519c40989d7190234645f48305167a07bc3a88afa839b00245cb8fe9032a00240e68b9726364bb6469819b13a60a2c17e8f7b070e068c0a99261979e544a0e6cb9717062e5438a9403106e0734594521f8012529c5ca41cd8bc22e5c5438a451586487c3bd8791179e05c40c28b4f1022275c3c38e711626078c0e6521fa43e5334976951324c2274c25b938b1a994bb60ac92ed25f20a0c2f8838705fa274a976c1590bc22e5c5438a4515862d3c40889d70f0e2c4c1788cef070e069c14589d30a6202e42ef818529394986a89922113a60a242f8521f8c164edc5e79145050653343e187c50be248844e9815922db0bf41c351458506533486c85f113a540e630488570fe2498451f50158c123cca773c2d3070532266448fcc9aab183c5db8d3ba0b2215c51f8ee702f24a9494149e3a2c24a0a0c8c19113ad087600a920483eb2f3c3e2903881cf35544eb400983ea002499e40c1912e0872004c19503ea002406080e7266e46a43a8871513c6148c3078f330fde03b46a3885d071620e42668b0c93c7204431889d506e6277c4d08c9913ae343c42288391a762adc5a493951d16375432782a113c5039e0fa8195266e07d407391a89cf720e45c249e396e642d43c492a9138a17dc46240e780121c540ca80c10ea207d473d88d313c6148c6db85d71b2234140a991ab0fde15549418d4701ce20442c8939693c71d4438a83731a0a204441c89d71a1e34ec4228ab716e62d247458dd50542278c2fb85f3216139ee2f0860f10224cdc4f1c9d719020dcc41c8be916910dce41c8b3683eb00240fa837313c639ea6bbc78d01da079c6f587f729c1278e3c680ed1d324c3c3c68e991fb50dce06081f5001239ec3c694cd243e28eca7288d3100e45144f141f59aee0024060819503ea0dcca8e878d01da3a64a81806d00de12c4a7091c7098a1fa44c786b925a53a6651d85c50b8e39fa1b9c7510e2a40541b98b35203228d4559878d01da1d5c42287151a8e45b45858b711022275c4ef8d0f1902268474c8b4710ba4a0c1c583450176477274cd0b51ad90dce38a8751202a1e3407683730a46217442b928307161fdc0c194e103ce01c41d68507099b0d1464b43738eae21143a8871506e620f450c8a97162a2c5c40884171d16275c0b78f251a1e13346ea43738e2a40543c680ed22da20444eb89dd13aa277c6878c8117de31e464c89a128964bb4a2985290cca544c74c83730f8a3e64a2b89f69d3301b42588e99238e27da1b9c37307be4f0425c89f727760a247ea85f0a5db45b490387151a761e343ab8845208e35b4996886b077e4bb49ba87e720b14dd63c6837307be3e8c03684b126ea4b4a996c7ad265a01b403784b125a630749bad1c70d72270a996c78d06e60f7c9e081ab0972544c9964d6d97d2375461485f71ad94cb60d594cb13854c3e25884e30fee215a1b9c8090ee60dcc42e516d8f1a223ca6790f19faa217a80ac78d0bc228ec30785c50b8e20444eb8c81261e39fe1d68283266220241c341f59aee00240608751032a1c540fa8b7b166620444ea8c991b9645b45aa41f5a1e21d4438a901503ea40643c68e7f100e437c8a2c85705161f9c3b941f58e2a1d4487890150eae21144bc881113ae27544ef8d0f1932268469d944b107a481c0fa8b15162e105c6ea8e8b216a45120fac75121e21e3442b885d0fce39d40cd81f511a632cc294801d2643372c4e150159022275c64085e1202a4c3e41e9305962a2fa458b4d77801235dc9828979261d4c166bb80090c621e3406087510a524c140cd85d90bae12c40b590590fce48bca8989e3015e1622982c631147639ec90fc2eb0f1a53341d6951a9aef065400480c11aee487c4bc9304a43f18c48b6c52929ce54726bbc6311aee43c63c680ed0a46183c6db85d710ba066c42b928309621f9c314922f075a4e1a6bbc7150ea21e340768d7721e225e499050f18e2a20444ee8bef1ad6275c6408d0f0eae21143a88d3b12f243c4a8f8863240e315c59f84171d163754823914582de35b2878cb2d0c7a2cc280aca3b0f1a53e40fa4d778c621e342948d770c1e36dc2eb8555250612c42c881e722c135de318881113ae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc400487c1279e520c31788070d7612c43ba8289046a415c97a92f30cd236d284bd05b14061b5c6278e58a0af21c47cd85dea02b00247d6c8891f1f1f04329887492bb03844ae41b5836a2f12123c0c3048d39fea1492829ccb289c30a8a2310b537d636482470d8d22ee45d89529aef2bf41a58aca9a77184c7ea8858981b056c0424a2b8b4e15524aec52312b928562588fd492ab289c42e44e9868a2c2a0cac529032911d60a98fad1af50fce29482ef213e0cb484486610cca018211fcdf51bd508f61008070844329740b841cd9d0a3bda0cac52f0a62415a0b9c17d02fe0c6a032cacb106e2b7a004c00908ea2e540ca85230c1e4c8c1c5823d0fde03b40328b1328ce325a032c475032a183c991823d0fde03b4941888f0ff2148c0328751039a00240b983152986079c9fb80e3062650a4330866500a2099c2569221044200fa11ec60f1a75065600480650ea22cf411b8475039a18c40ca8b8317162e545438a4515861c545a78417047a2de4745881113ae27744ef8d0f1ad626846ea909b216a0a846f388c1116e08fc58981e9003e030c0649194847f06540048b83171601943a88b3d172a2d3c38a81cd08ea08f45bc881113ae343c6ea88450c62277c4d090b51d160a845228ac3213623144e287890eae05cc8d4423d8c6247843279467255e2d7a032c009032a2e540e684750eaa28ac5bc846b15f618c45c18b8b150e2b0c38a834f1026275c4ee89d513be27846878bef1932341c4d088af2652019429a85230c1e157499191a30aaa02ec1c58b5f0b4e2b840dd89d914b2459c3428123023a064c15f823f047a1b2c3788f5509d6425c20d4065832a00245ca8475145625549d384e908ea06540048b8307e601924aac009032a2e5423a875514562de457d834f0e2a204c5a78b831716275c68793291a3221145228ac302e62c4c99581ef1372132c17b89550eae303450a83bf29bd25565ca8afb0e2a0d3c40989d71a3249a44aa4c0da9f60f7a0b9c475039a0eac6068a3b0b8a171c0b987a51cfd28ae57d8b830e2a47845898349102e275c8f08b13111e34645389015165111d60048b971fd21c540048195170607343188a2b0ea22cf46bb8b951022275c5cb8b8b1a1e3994449932913aa326423a8b1328ce4fa41ce88331722148c330866524420ba43e282891cee2f3c3088c969cef20048a6877488eb1c545c18751167a3994291847527ee3bdc341940288eb2e0c3188b3d172a2de440889df134239942918d0713ba2fbc9468ae106a2375c0dd85e10d0a4a0ca6180bb024611d498f932f1fde274a732cb4f082e4baa6bbca2b001207343a88b3d1716193c5af8b950c621c548dc4a2b801228aca5043a387463e3a515c1950eaa11ac0048afb172e07343188b8317162e545228ac30e2a487c9ab834f133a275c4ee8d0f1a322fbc99486d714562de46bb8d6d15c252dc5cd8b129adb375c0dd85f90bf635b43424d778c6229145618b4f23f217d484d867f1adb226c4b9850f09d63992515cb9517064d5c4eb8b97287a194432a92210e2a2d3c98d94cf1ada3a4c5154d6d9706346457d8b95069e2a1c5228ac316264cac8a2878694570bc4a678289070e35ec2e9815303e925e62d390cc912b10ec37a43778f1e37c20f0c20b03aa0744a8241cd801206545c181cd03c20ddc1f9838b172a1c5444a8b1328ce47bc40991dd15f6275c05d8d0f26524a0c38a94671026275c3a88b3d1902343c4228a4515862d3c8d4875712f22de451585f31ad922560f081cd001206545c1837707e613a66bb91a887e72e542f0860f0c2637b4515437783c20734004819517160fcc0e681e1075e0eb473b80091476234c4e98fd50f4603b41d581950a4636dca4b85d71b220ddc1b881590eaa12a43f387f927f248821f9cfd50f460ebc1d68e771476234c4e98df1172a0eaca3383f31a0a2de20f0c1cd1fe20784991806580122ca45bc819517062e2c5ca87150bc2183c51d8b4f052e20444eb8d0f1456019471c84e90e2a20444f088af13be26844ee8bef150e2914561846b0ea22bec1a792b71a9a3df40dc838f0d0e22541f34f7d9bce226c464897303665372515cb4f16522c4c1c6930e80cb2e5414b8b29108a2e2c03284e9a6021d52032cb790e2a2d3c40889e1115e277c4d089d7190217845c18a87148a2b0c235875115f60d3c032841904724ce429f8ae103c602ec65d40658bc2019484d81b9071e1a1c1f384e9078222561e18f7c80cb0bbc68785e1118a27143c488950d9210440f1806501424a6a0f0c1cd1fe200245bc8b95171606540f08173181a519c1f98bb70fde21721f9cb130e2a2e0c5c88b951026275c68787971a322a1c5228ac3169e38e44aa85f71bce49a43a88b3d082e3a2c51581e9003e14a406185d7178a12941f9526996262e0c57d932b228b07bc29b830892ab2e545c887151026275c6878b831c722c4c3cb89df134227745f78cd51a3232045438a4515864aa489189549fe3223c7344c0d9a8e1fbc799417380122e440ca8b8317162e545438a4515861c542f0860f0c2628ec30a8609169e0a5c5bc881113ae27744ef8d0f1a3233545f789a11c7205cc589946721d24aa44aacb3d0ea22bec99581ef256e10446a694d9025f379c44d811712aa2f144b9812f0c7e536a0b9c71500122d3c0ca8b83172a) (ReplayFast.packedGroup 6 0x16cc440900910ea21dc33486830b8a2f42341c69b228e00540088e011f2e29c44c745b380120a1c3e090d9041a0edc2d9900910ea21dc33493e10a9700542a545b380123eb46208287076e1f0486c820d220e09f423a86670cd22a9400a942488eb066c9799445271e3f02143c0090f820a0c3b9877507a208fe79e92f283c300243e081e10a4608fc3f78bcf0f221e3c308849b189611d409691ab08661de400d8dfa847f07840768287047e126e03594a4847f03b42918009047e01bc258860d04be39fa11fc07104021a0c3e090d9047e4c041548bc32a225112143c1e10eaa05d4143829d989601c2143c009047e07843aa80ed1c96277c4d089dd17de05d43e08715052e4364143829d093621dc43a900925aa19a42d9429da96e50f40ba846b0a4608fc3e0855d29860a74a1486310972512c4cb89eb126a27946b6899089371fdc00487c121b203b411f849b25ea4bcc3348a850b67171435c94350a970044a22449b8eaa148c004887125ce488ca2280dd0ab60bd492983d709164f94008428787a24a72130c011002a152a0f0c715001208fc80a87c103c21fbc760881113aa32644eb8cc51a1e1e3c3c88bcf0fe21dec24d87510b6635ec143930b109a0e2c130801b05e607dc35d846527ca21dc43a866900c251b2130cecf1d823e6c43b88751bee18c4334856901e209840e281890ba605443bc86b9288909861b08261027d3b3e06c8ecf0a5e5112767c0d9285212e4a2242878f222f3c3f787c1240a21dc43a90090cd217143bc82871bed098613083209af71d443e082f102a64a746bd92b3051627d61ea8ec110ea402431893dd0022152e8ef9321011d126e38a8009047e40543e081e10fde1e3c3c88bcf0fe21d544fa854b093621dc80490f4909b2134751c837285d126e7608ea3009e16dc7678437288a126c2988bb508d13a8e7518ecf8d7212e43bc8dfb9bee21da2a5c7c1229a37ec2a587790b8a21d2760c66310e93a8e06f94450a620bd40a88ec09bf708fc3e085e1030a061c1908357155a21dc43a900900ca49cc1ec8631216927d64fa8bce94d3478403842658a5e29a20f0c1e1001208fc3e0871504ca37ec03591fb1ee21dcc751881113aa3264767828d002e0bcc0fb835517790a36a2280d905193b3e03591fb047e037c14682f31d9d0a36035828d289e51149c182f50bb202e4318866301e215a47cdcf9b16b93a8e00487c11ee21dcca2f82651bf601ac8fd80ed202a3a8c7ee95130cd243d49794fdd809e1d540358df71fb93a8e6fd806b00121f047b887730a963a8a7cdc83716313dc61328dfb00d647ec0f080ed202a002411f87c1100e1aec5da8f710ea251140a885d90bba19a43b7801105d239dc43891c09ee300243aa8f71009e47ba7b8c06b04163a8e06f8cba9bf709940f080ed00123a8c03884b129c21fdc6fd4ea3801208fc751826503c21f0486c8f9b100e1ae490f8bb5288a3dc49798669238200427cdc7c121b208fc7cd521f8eaa013c00487c121b208fc80a826503c203b440386b9176a47be7ee8f719ee24656a2283d700213f7600492f310ee3dcc80187f71fb93dc6334938e9d4709940f08009047e3a8c7b8948300e20eec4038809096250a49c94f71847e1f0486c8201232a517c3b9877127be0aa47b8519586c21ae494b80d528893a8e00487c101da07843aa94f300e24364132823f1d463e6ea2f87730ee24f7c15482a71ee312e4a2285311ee2004433485d89d47002411f88090d72511406a835714f90996004826513eb0ea40a98d3284cb0784004825f05060e9c198425f81da1f0403884b129c24f043fb887683c300240f0823f910208fa0f0d0150012097c5a681e10eaa20dc58b82f11d4627d42de82649d470bc4036817b030e481493e92b328be36d61ea93731b6927d662087c1290627d435d86b91c3e21dc80489f707aa00420f0c25f169a405462080090ea220dc58b82f103c2465475193cf13e936d600a801113ed27d61788c410f82520c31788070d761ae425889f70eea415c06a815b293e02e414492f50cd2301a12fd015188200243e087151b6a1d5440889d7190227d42de8f9b23f647bc0c392050ee6487c179825ea4d3518459d521f830e0a3404182f504bd48160c3880904bd47be62087c1290618bc35d84b11bf21dd48e0828c9f370bc4132818704bd099662085e10f821c54a41862f100e1aec35c84b10eea0a2413283d51f36415c2ef90090c623d8c85ac94f24090996a4186b90d764bd49798669002209924facc4106c227d48fd90b5030a061c0c0832103ee09840a1813b0b66451607f803ca16b31048fd83610f82520c31783bb10121aec258831927261dd485a809c93eb0bc41b085e1228a2f344fa514584a6019a6dad015188200243e087511b6a46548a2914d28be1dcc3b885c525e643d46fb514598820024317914523c312c46fd51958ea2310400481e11d4645140bd81871a6545163fb8751009e310407680090f82520c31788070d761ae4258877520ae4bcc7b990031fbb16dc24d4db58ea240540048db5188245140c2818706ae3f728a6c8090d76082c9e75145988247ec3e094830c5e0eec40486bb0962082c3ba831f051a42d606a80829b6b002480a8751188207846da8ea385e24f3c62087c10c5e146470f8ea29b6b1d4480a8c4103c2)) (q (ReplayFast.packedGroup 6 0x21dc60e83d327ba37ea484c01d179e122c0a980090f821fbc76087910ef6078438a85230c2205c45da85dd0c6219a480f84b913ca451c0098909068a263c3a88e1d1cd5242640889d5193224224f2c3d31966020a484c08f23be004c990448b803a00243e087ef1d821e343bd81e10e2a402443a86310cd224243a88991106e122a4c8cf8d163d242640889d51932504c2abc837162a275464c941489172ab45524287802238048a394231cd5097e29185d9270e157200ec25f03c200243e0871509163b046aa8557050e1d4448485b910ea18c43348653203e544c40889c3128e268c4f289910062263c49a801d13d6275c4ea89df068a0e746878d191932268418291dd1e3238cc8d381e9234a44cc5df49098f82181477b860d0b660bac40045578012078412f848b1212312c2dc86692a26194c33384750f8203b46b687512862544c10683b70b72148c0418ddb0aae29a26edc3b70f824f8443b4d6d8eaa147c40082e92761312e33495130ca6199c23a87c10c1e3bdc76787511bb524260048a6d0917097c07681e100121f0444087f718960edc24587551212199c33488712a2635b42dc94e12762020c73f807101b64a0a73fc7f91ee209f47c24d6d8cd2199c77b85c5286a152a484cc4b0fee097c29180ed00121f04484819b0bb2538475149098e2a312c24581e1001222243aa823711021fdc12f80ed0f823bdc86c8fad1cfe20444f088af13ba2fbc29187c10eae21842a584e527ca12dca2f843b080201042ef901308ca4e1c05792f522860efc9a994e90dde1bd416287bd042627344e7833912120cfc10d81cb1ada2afc5938b1116ee435c03c4d6d906e35b27d6c0091f2f0f5c777448b801222040f08c4b076e222412f80ed0f821d4424586670cd2544c1068ecf0b7250c40ba852301063dc4038855782a2036c2ab81890b4e07127b8c27d220d3b3e33486671dee171454294350d7250c2245c25f02ea312c29180ed00121f04245819b0bb23a8e91793872505122e00492f304be3bdc004888103c2312c1db87510f824364106910704fa1fdc911944509160f64008448b8a4603b49f284b70916177c054855a98970024440825f0f821c541438751173618c4334866310e2544c40889d51932312c80f85b9138626446e5801c98973bdc2e382831af52e6e1e88eee850f097c29181e100121c549889041050e275c77b90e71a32407c2dc86692a26268c4c7898b173627aa2d9ca6d0cce147a23ac06d00de29a212fc5b30ea200243e0847504be312c8048bd11bef28ec3098ddb85d6367628f88009897182482c425f80121f0423a8ec104be16cc3a887151022275464c8f9b24d229b4318887a94db1f0443a447584be16cc3a880090e2a220440889d5193249a423a92f30c62198c7cd887b90f627d66e58b8890f7372ca8445b98d7212e42dc476baa0e2d3223ac00908ea0f64a894475801221c412f888111121dac1eb84748ed71f046208ddb244651146fc8df70a6212c42e6877300e220240c28c4a84bf16cc3a880090f82097c440876b10f63a645e8476b91021f0438a83d307aa544c40889d5193227d212fc5b30ea2078400487c10e2a097c40889d5193221dc3e083d307aa544c4fa425f8f821c54444881113ae27745f7876b1b3a32cc751825f02a635ec14492f30cce19a480f801514da2a92751c7c119661c542f08fc519ee0a2497986670cd200546fdc0111bf5367644483d307aa21c4a8994cd1b3a1b4c4f58a6da95a29b26cec5e11f8a37ec29882ff1b3a20326fdca6d13d53676403815b1b3a17c2536c947134627dc01889350f0d1dae3e0871521b20a0c5e187730eea12dc11f83d307aa451c0478011154a53a44a389f7126a52b43c345b383c2002438a931113ae34642d9876b14762f423b5c1e10e2a4c444eb8d190b661dac8fd80090f8229b4804887510ee19a4a89919494db1c5400481e10eaa1dac536931113ae34642d980ed29e601c48fd846b0f8222243fc8dfb288a544c3348e7f87b24bca6fdc53102a22ed42ee85d90c6219a443880111bf61dbc8bd4dfba0824c444eb82bb13be2684a258d191a1e1d5c16e82131bf650bca448ea317022d3457c94f729dd37ee820931113ae04ac4ef89a1289634646878dfb15062e245c08b4d16ee2be4a7b8b111da2233c9ad4dfb906e4e846b6c57315f929b60f0876b0e2a4c444eb8d190b6600243e08ddb14da37ec0bd81851ada21da6edc6bb0ee61dc40ee8dda9bf71c5400481e10ed64c444eb8d190b6647ec3e0944514da05ec0c28d6d25ea4bcc33485c500223fac3ba82d11012336a6b6d1fb288a14c43e08df70ee62024625c0b9034e0f5c9f64a6d83c21c5498889d71a3216cc3b591fb00121f04a418071101212c46fc877505c2336a3b5c1e10e2a4c444eb8d190b661d5407680090ed62204a7d8a3b21e11dae0f087152622275c68c85b300121f043b5825f02a63c2c0048d6d109a407c334866720821f046258871071635ec1448015228e39ac536898e9af71dcc40483889adb544c1ea86fc989700243e0884d0cce19a480f887119ee0a2400a8aa5228e39ac4c781ef0ae51dae00487c1276e3f1478580090f82312c03684b11be2520c3ba88071012415c3b54c4b8012213443885c524fa20247f5484d80121a0e1e892f28b6700243e090d9050e) (ReplayFast.packedGroup 6 0x5be1ec83d720123ada0b4c5bb0ab500b617b802c825f2acc095d51f1535045e4198b5c803b00240b787f1003a0bc43bf86670cd200b61e891131d4d0076004816f03c21fc400e8715053a1dfc31886531022275c4ee89d513be34645f78c991342512c097846b0ea21e1c016811716f62bc45b78b5516124adc2b48c4f025605a2208c013002a263a0b4cb45213629cc5188f530d0219fc0c684c31d51045e32986310f0e00b43348667022e04ae2f08fa4822f410440889df1342512c4ea8c9913ba2fbc4eb8d0f121204ac08b8a7716162d1c5b8808f0f2e38e415d935b0ac9045e820812b1022277c4d0944b13aa32644ee8bef19aa275c6408d0f29d2264471c85690a763c94627913308222f1c340867f02d20634287811712e62b8c3cb889a93232d0c580933f15d21a0433f8797227a06e426194d292132d5c59f8b53144a299c5758e3921364adc44c8d4d1ef91e1e40889df1342512c4eb8b7d170a2c3451c8af50f0e07bc4229500825f1c54004816f053a1dfc329881113ba2fbc33486670c6207843f8801d0eaa26447308df71f4900b64198b812622277c4d089d5193227745f78cd513ae3464687904110663fdc5208a83157e2e245a68b7716222d7457c94f708221e5c95b802d189e030c29b80cb025d0e8e7d28a3b0f4a0eb45ea41e18cc639ac0f0429d80121dfc334866702de35543f8829d1c3e2a9214ec715003a00240b78d55053a1d4448485352622275c4ea8c9908d61dfc318883307451dfe00486830fe10a763aa800902de24246aa87f1003a1c5440889dd17de0a7433386691cc20f44767429d8e2a00240b78d55121220444ee8bef0fe200743bf883317122cec14e8b5c8eff20444ee8bef170a2cdc5ac829d98ae1eb489b416f8fe20dac00e80090e2a22044448ec10c62198c3bf8301053a20444eb89dd13aa277c4f08d0f17de32644d088af289605bc2358751177e20cc5208a8317122e045a68b7716ba53dc57c909b0ad20d3c95b8c4f1132226ca3e90d491331e0444c4bbf9022277c4d089d5193227745f789d71902343c5be8b85171e2dcc5a48af516b2312c8fc834f212e14ea0b7c7151022275464c89dd17de275c6878e2b0fee2efc419816f278d1fde7518b32853b0bc400488710cc619a433387ef01da1fdc4448523101a4fcc202801513ea4fdc2718751053a3a4c13d92b893eb171c9ea477f80123b0433186311102222400e87150efe20444eb89dd13aa277c6878d1917de32644d0944b132211ac3a890410f0e20cc5208b8917022d345bb8b1116ba53dc57c8ff7005a1e5c62792e48f0f2e3c5868a7b14722d246258786932320444ea8c9913ae38ac4c889c7278e20cc4fa477f80123b0443886630cd2199c31888810fce22243f8801d0e2a14d472589d713aa277c6878d19193226847b8846b0ea20e8c23585350efe20cc5c0477fa082198c318883314822afc5bb8b1116ba2be46ad879713724cec3bf8f550836254c02e839b234a0c2a1d1d0411a1e2df45c28b8f161a2adc51c8af516b24d2436b8e1d03de3d543c183a29ee300243aa8ecf8a460bdc9ce8c75242a0e0c1c48c071dee0ef416885dd00da3cec00c84bc9d8300243f391370fe139fe9418a7d063a07ec77b416f82de2dda625d409171d2efe4198b4d1676105c9ec4991977e26445c78b0d156e29ec51c878716912efe5188aaf14e62e045a28787161126464198b4d25522cea3f8c0090fe22efc4c886530c1235b24c8c0090fe22efc00e8c4b08d61d4476086310cc61c5440889d71a3235547678e7f1ee2410440889df1342512c4ea8c9913ba2fbc4eb8d191a1e2c7c50c8a5b16422c8c58e8b19162e26445728afd27fa426c71c8c4f0f024adc01685371ef93b3e40889d71a3235542f08a3b052e318c7678f719ee221045be4f7190823dc27c2c3d717e53dc65868af503de37ba767d0411022277c4d0944b13aa32644ee8bef19aa275c6408d0f163e286452d8b2116462c7458c93b3162e2b9457e909b083210448918c4f256e04ba760c0090fe22efc5fe8c4b1cd600746b68a3b18c60a5c3a88d550e2a20444eb8d1910ea4bcc3d687cf077e3b044208b0d15ea29c45be4ec1a08220444f088af13aa32644ee8bef13ae320450c8a5b16422a5c5918b1d1632380458b8ae515fa49ac0c58c4f256e46bc8754e6b8a523b04a28900925e61f3c9bd4c4b80121fc438a881113aa326400e81e1189618c473593949d472dec6e58b549cff2f4481093229cd72104a0b4df794761e946fb4e618f5a1f3c0478013002200548ef8e3398ae270a625c0090fe22efc6aa87151022275c640801d1ada17846254dfb87b2376e9fa80151cc135b643a87e117a1312e625884116fa2d245f48b3698974c1458f41e18a52198c760900925e61f3c0f083e2977f00749c24a698f9e0f6455249098a46198c760900925e61f3c0f093e70b1a0f8a0f0c663034e068c0f085de8fe300740048881270905be5c48b4d189e2e0471c8abf1506290459d930b2826111462b84170f0218fc37a82c502de232a266cb271622122e1c684cc83c35144a40401d803a1e445e787f10fde002424581e10ca61d9a0f0c009003a1fbc2458e1f0f821e343bd81e10e2a242440889d7198a21d4333866914d2407c00a8aa5228e004ca5683a094d319a433385e10b8a))) (q (q (ReplayFast.packedGroup 6 0x361c8298db684c740e48f7888b04c6182473488571e96345451f4263a072222c33e882525b6098c29484872546364296dc88b1b1a1e7497488570d5e28ec15982af135a4b6c4024263936640e4445867d104e0cfc8298d8723de098c2f08615147e21641c58393162e2bf44bf8acaa547184c30a8a3b147e21646c0c2af086f20147db851e84c7222c42b8d9110b628fc3d1852f02f2209c41284370bb63ba42da8d8109f613cc131849c936740e44d9887f10f20b6c3f8900925454a7694e8e00a5d33e343ce8a1c9ec31c8457c425790ea21e480487cf1ec102c629485830d5a1e2c40686e30162074c12b52e5969e2c4c5cb8b7925ab321457052b990722d22496c20512593ca60ff8f28a55f224490f482f8b5e20ba6f9c5af1be54aa635294d50bb545fe356878b0dc21b8c9da917e905f0d9c417446d912211b2951c3d921ea49cc7008011253b21044e550819e1e2214840529b83fe308293ed3b524b350ec04e8776a477054405c519d86ce467290fc359104d482621d850909312bce5858af315b2003c59a5205936e276c37a90b583c648ea81cd45d19724e127b0c5290b320f8c0d181a72902177a72ac0e906360c749b38e54977b0bbc298852f1ec2407c5de40e9815205dc0745015a4122dda7f8c59d12093a56a1b8e951fd2046e5cb811b25453f7699290b715bd3a567f48b4c9b6f0e4c9d38d2b16322c5c58e8acb0c7a42da6b6c4e109b220124c5c72115e1207699294128cfb007480a867d0a463a54307881d0ab236dc2aa817701da289ca46467d803a1d0433e874f00391f864bf8ad48cfb481480a801d0cfa26cc43f887905b61d343f887e117fa35b45ea86130c2a0e2c4c54ed3803214c476085de9317354c1ec927321ea376c603801113ee202c819898f1386262c19f8ed29a2b05e40bf8ee90bb613cc352467d803a1d0433e4a11821240ca33ec01d0e9e481400e867d16422d1c5bd8af316161d3459a838d216919f600e8fdd0e9a007483592051a2a28441c98d2b162e2b9458a8b1d0cfa2b2a7eec01d0e9a405400e888b1fba40e47f84fdd803a405444592050e2a28449d38fdd0726178458c8b15163a4164222863d298a3cd25f5cb13167a2fac57d4fdda74e0e4c58c8b17162a3f7458e5205803a47bc80a51fb96b244445b951ef9116318c51d9022a043408442d46d18e920d643688e72a3c31624907803ca203046c880423f847e2b7a36ac081010a020c6ed46d18daa1b44a5551958a4618142d0855488070bcc201517b807a30ea8a6d43f14f9450e20b8b3ca20f0ab4157831ea1e30f6454c8c071875104600884109c7f078c71f5015803a4e1465c9015294143565758b03216b0d047694d578b5e355a84bcd1d06b23fdc2d785310a5e02b47b0901f839e00fa7fbc3591fed405600e938519724daa7fbcfef05de521440690330d7250fa7eec63d1d593f065908837171134562ca85291a2a16040b58e4c9f734ba45c14fad96921ebc5a74f8d8f4e184c42b4e4d8bae39342ef4937985a24da7b8c0cb048d3d4e3d481fd0dcd3c7e4208af49d9f2c7458b8afd158a2b2a760c4ff09793396672885c9d532dcc0dd8ada9d4f08149e44ea387624c02747c3d710f939ae1ec887c8967022400c84b302ba177a72ac2b302f201c2725c10b180d38ce26494f49c571f5c7dc4d9d829a176a5f2c5031ca92ce67179449010529a63088ef70f2a4324153877294bb12dc52e468394d221e2289ca2f05520eea24bc19d034e0502130c4b117c908fe5a68dd916210076004801d04c2144c24b8b930d063ad411f93608d070024341851384c200743a180090a26199c3298eb50f9e2ce43ce888117a22f5451d8613055e367270ec16f10ed37de37a89bb11a2372a289c26100122ce45fe851296730984a23484d91023552289c28d25e60f6475b428d87ae4bca130c01d00121c54146884d0c62199c33486631022275464c82610a2600b2130c7430f1608fca7e82608a27002424b94b10fde21c459c8512892f1e7424b484d909a0a326a6c3d5010231ce2988f1e892f220424b4bbf8d5a517a146c01d0e86002438a8bbf0cce19a43318653051a1e744408bd117aa28ec30982af0a3e204440089dd0b672fbc730428d80122efc329801d0e860a349c284758d5a1f043c584750b6651ca146c009177e007438a94b10e8a1fbc3f393850cd2199c35687730ee238bc25c85c5102251144ea8011193209f4a41828d18e52efe00e8743296200245df879d297222043f88bd117aa2ff451d86130c2a0abc159851f0dce200440386af0f9e4bcc6ed84bd24b12efe0048bbf25e530fe1038ef727ed2efe004801d177e1c540f08743102227745f783d907ae30fa652c4d30bbd30fe804887523be00440478013002a1eb4719477f8f821e2c3bf4bbf8fce1fbc00e94b10efe4e125abc2ef1d1d2b8e6db928303464e1a3bfc6ad26d21dcc04e86e6803b00243bf83a30039264651d87a51f39007600e80090efe264475a9389047f08fc3f78e1e847f0a243e783d3247e08fc3ba4a6d9d6a1f3c1e98ca5203e289617f89f493230024341877e921312dc3c38c3f1769088625b82208eff0074004877f12124bcc5f98eb49213007400489090efd25ce1698ef90b8a4162484c88102dd1fc64408a6c8f0f2f3ca2f477f803a511a14ec7cf10ed) (ReplayFast.packedGroup 6 0x17d46428ae106be3b7c59e8445082e1c645f48e2117d625dc4be81e30e9e30b46b58d3508f2084c021826c9dbf16c48cb4e77901e05bc73c8885201239dc31886692746451c5528011011e186c00991df131e52b47568edf159e270a73bc8851cf221e41ea8e771549435625b94010f0d34fe04381590bb2177c2698fc5188218bc1c381851a7e3c4425e801b051d3c4625c828b010139de4428e7910f232e49b983d50022005498945b38b662bf4131865323de50da2d9c5b31e2239da82ac5ab14c13c464488f109cef16cc82a888d0c12216c6f68c0f1bd6098c32a83591aae2ef473b5055a0aa098a2d9c2630ca6447a0b7c5b3164a05bca16504d8f3a1b8c72e94bc82df16cc0b78b0f209a40845c94fe5a3820bbc19b9163229a4e0c7f250219102318c51d902117a141362d98bf49e3f1ab48c14e1d89ce008a2d9c26302de16cc57e91ef261e2c9a2d9c16f1c3a41348f785b29c3b098c33486671c3a3afc603805f187538768a38d53053925ce8e08ff682df0084592816f285a20dc5c98eb50f9e220470e46c192e62fca010c16f0042194c3608f1f16411b060b780210ca61b0458c8b29060251ac304888d10ae216c15b83b502fe435458a877b162e39843c68b1f298a28b286ac88d22111b060b780210ca6435444686090d8144262d59218a1ab05bc01090558ca6413641b91089f3f370c56b46cd90061b343fe4edf843a3d8c6428aa4804305bc0108b211dbe3c7e41e8b8a9dbf19a4333808f1d7f0f5c14e4e778bba02dc4984a4b9bb22b8230dc011002a186a14ec8850539270e00880150026270a3fbcf63155a2b6a3f0c3671ed9186e00989f6804305bc98f863100422c645938b171116398458f861b0fc22b2c82a9417162a261420b87191d5a343c82647e1963a2c5c44590b70bc21b0682c91a88c372c9c33386691f0a380208dc6ad0f164da2010c16f14964c7c180802107261d3c08d91091116414a08dc301023616ce1c9823b9116361a08dc11b16ed00860b78a4b263e199c334888500421d04730882706be3afa010c16f263e22143348667149618c41808021159e1f84360823b16aa2cb41c690d4847718c498f8a4b0cce19a444287e1071a16cc5398b6f0fee2ccc5188aaf15e2353c4c28989131a11143908341190234646b58bef115e0c14467911d0dea435c6f392e10476186c46445b3910a362478f85e10c26185451d8ead0a3e28fc5738bd514e20abc49385b310011f865ae8aa517022cec3e784170e32372c43b8985059a0b4c9c28d0f1dbe39da010c8850cd2199c3188ebf110a0e347cf92db0b6a3c3c414874f067e00843f087f715ae261468c8dc28fc342643f088bf12413e7e5a991df15a22fcc1df8f9ea5b722143a68827067e00842358f870fc22dbc56b90b70bc2210482c8b7c8fc30e3484c89211252326464689a10aca512c2248f1f0bc21f8482389c09e3f215c82c877b121a3c7a84cc38d1b8629c45634f87910a361a75fcb7715be2a941c68f9f0f9e3afa6dcc2df2131292e98f8b4d149636e2730c88b0e824b6c4124db991160c046c383929497292c3a092db1e1d292e3348667111618c45a28a4b159e2cac38c86c115d229c46dc89270ef62fbc42b8bd51cc2171451d82a910823be45a446c191161b02567c74d0b623c3a525c88b071a2d0c56783430376361c5748a4b14e21dec494885713423e1a990d1231be94c7e41b930f9fd23ece3338669110a384c7004e598b5a14747d940cb819614ea0b7c263164a20dc1318b9304c62c940b7942c8047008c72c402f908a00ba013c71b004d3b2e2918eca9f230dac7c84163802e058a5dec5291779284600b8a10a61719949b64e8387ae3a0a437c1ab10dd37a63a18de89cbb1d0c72e53058e32315a948c3612521494e17d92529b830bec6e050db911e318c5ed9022942f0d0c50b46a9a0b61aa272cd05b1cb100be29a941e804f009c0174ecb9d96155261fc523187d34fe0ad8d3e9f3f0d0c86d46d19d7a1b423b3c06b0ecd058e7cf816294230bec508518785e2461a741c7dd1d0534263948d088df7301c37d486f810e21ba88ac2f122293b160378ec4952319ac5484d4f8bee353a895c7212255484e178921294d31ab453449098cce2422878c2db21e1438e03790e2a5ff154ca4652f783564e3a976c52f28ed4a46290929098df178c6374e518cc63942960c3452581350e1198d4292bb18444ae43f386ae0fca0fac06b03e927963ec89e4a5d7201c9eb52e9900e4bda951c58b26ed488e911819aa52b06ac9ee4f7f8a4e3dfa737c6b71cdd49f62908d589b0b1aac6c251518e2e205a882c561252936fe3588dbe9c87148c7214d73846635ca679c6bb19e53d4e3588f52a073183ca8c45778a0215da6e2c2f322a122ae0458dc48af71aac45540b38af602ca495c3f71255001615b800499f30f0c0d98cf89c93032c7244fab812602541f6496f8f264412123c63f03661a020dac0c3208e3c640f4824700ba379c4b781b49b6f0f1c3dd886a82df098c440816f18092efe3c58bbe9b2321f419b87cf0f9a50ca68acc85071a25ac5c949b38d5a1e4c370927d0dc509ce40585310a5e26cc80f81f904e526ce403852f18410c0e21d830290a321447d58dec8cfb16642c194c90b01098e4d990390cfa222c8f7826320b2178430492a3090e)) (q (ReplayFast.packedGroup 6 0x20e44358b11161a0efc356879305ee45f41ef8bd71be2268a025c043009636d411f89ed101e05bc0e58e6104e620c47b0840c84e72e5c2fa83a105ee20cc3bd8b91175238ec26284b70baa0fbc37e41cb9b6a08fc021880f02de06544fc81cb04e60dce96a8b9684e718f4418886b268e2b7c1df86ad0f162efc91f91d7154a03c48d741cba61e20c446141959cc2010a025c043101e05bc025932f26a5012e021823f133a36d4407816f0396012c23581950fc225320cace6106ba11ac1398dcb17b20652139c749264a0bdc1398ba92635065623581950bea4c24239867e832b1d245cb934705ee09cc5d4404b9b6a08fc4f6899d1276010c407816f009624147c6935b032a260446a8c8512a106569ad82370d7e06543188dd90bc20f441ae80672656234c42486af007d0656459935a8097072c11f899d127636d4021880f02de0dcc99c81bb0686032411b86bf101e06544c088d50246012c45c89bf0e5506566ec85e1046e1afc45986310c7a234c17b835d032a4cac60086af13a522ce6ec85f30de6392465e81bb0686032482d8907024622ec4598f051ea9241e47488e71a3232647aa841d12a64af402e48b3809622ec45988b5000e111c47a889b0df20e64970821a86e7010c407816f261e0d9c3a482f7022209cc5d483728397010c0e5846b120e25362da835d1f91241e407816f06ce241c22293491376234499d490786ce11ac3a4880f02de0bdc1398ba91cc24d7a206c63d1e71072e6da8043046e08fc4fc89ed133a203c0b781cb021e24142068977185a326498791bd120d1036407816f008636d411f899d13da27e40e5890506ce4c3c31e886b077e10344c48bef0de2084c17b83349187044459d440d901e05bc482930f0c7a36dc206810f0d7e46f44cb89bb18aa2b1c88885650892111c46188cd11ca253407c80c3224614f42f9841c932f46f40878237261e241e31e9111081a159482d8db7089201e446186f1120e239410d800301f124163a48f8d233a2cec4e383a110661dec59b86ad13ca38ac37189c303f224120e5c23726c24ce406483430376265c4bb8981185a326446a8ca315aa46f48978ac5024603cc02588b3178a1bc40e58ed6932f4ce40dd8343019208dc35f8997131226345f788d515aa2bba99ccae110722b6c356932a932f4ce44cb86f30812398499e9362932f265c56f53619f1a39e4442935b201232149968aa4a693111437b8dc38426019a577cdd90de6048c2f988ba932f2b8488882f706ba4cac0788195066e1abc35883cd079e265c369815b0c2a03bc05c4ad5888e1bba563c111025d22ee02588bb083925465bb8adf158a03c417b83d106ba0cda40ec40908f1090607e8322847f010c9b0935326c22b1c6da80431b862b544a880431b6a08fc40e8e61068224944758adf019206ec09182411dad2b56492839d26922bbc3908b3102222b52987c1111679370e9b08ac71b6a010c407816f046e370c11fc23f12a339845bb423f903a1afc4078e61130e25ec992823f283a372c7aa85f30e5610744a889be9b8726dc4c3934906ba3f246e185b116621114987856a9b870e744928ad59b862b52987d30f0df14d865638db50086203c0b78f8d1f0e4dac9b08e79110a4024996821ca6d739e44429009154a19a43418c10a6c325ec9978c85261210249ad933d159e20cc59b872115e94d6e73c888520124cb47b1533b8ad603c46734ac780862b1c9a9880f02de2f1c6da8ac700864cec9a4881d9cc2261c40e534992f64c24204931b267b1d0478f533b9b6a2b1c02193391cc225eca0e874126752b1e407816f265e010c5638741110a414a563c80f02de010c7c6933d124a25ec6da8cbd26923e344758ac715be39e44428ac5201203c455283d1235f056455a4ac7936e25ec2fa8c852612448c5458ac708121d0473c8885235e3c7c8048adb1ec64adc0c594c0a67b010c7c3933d26a72c4c730883116214cf67c38043136e36d499e93530222516a9a9ce61130e4d4c40ec11110394d4e3a4897b26764c2299ecdb51f0e010c4928e61267a4d265bb8ad5073a370a99ed3390e9225eca0e933b88123c7c9af5339990a20c4570532f9cf222148049147265b19a41ea88788fc322143f04db58086203c6da816ea65734f41ae81949f1b21fc6c6cd8d1f1a3f526dace61169a36d44188b4ea6533c442988d3ca63f139c37c530f842603c47464db59cf222148048db50c3619a443c41b7836e1a0296dc1b30d09475e56291d70ad13a3617b8e8ca43306ec8b386a8a23b225c8be4d3b9a76215a4f2c9e505fe056c959510982b21bf4482c0870cd23f746a647538b621d4c4824fdd897213024f2c7d90512279435c8e7789721de26dac3d31b69010e407816f0086264644589911e65010e73b911d2212022c0448e77101e05bc0218b9717122d345c09347096e1f0c60e8e3b1fba178436985dd010a054c8c1c6b90f0d458e25b87c317ae307404251099cee203c0b791090ce63fcc0d281a903562ad288fc2ff1c8e485455e80b8956b0bdc19b8ab50679442673b9109223b2c444188b12a21339dc407816f00862e5c5c48b4d17024d1c17b8fdd17ae178446989eb07de32cc88486fc9fbb4c945bb8b5d1fba3ab41af8edf1675010e73b8831008544260ac950c97af1ae45eb404397162d3c5af8b791706) (q (ReplayFast.packedGroup 6 0x35346ab87411a0a2f6474a808b0a2e47fc27f92a90c0e182c9db8bdf100a0ab44d68a3307f610c274ac0431a0a2f643a088911a9a487c8bf8d571d2a0f341f780150022272c41c92209d2b31cc69d810d25d916ce00a80110026477c4e1808f1442272c22287212639008601085b29d1b1ab414187950eed39de79c8af395e62dea734c2f706ba3a34030833684af12f490a82569cc334ac37084d500e137c69db90e6945b2e2c5af8b3d145a2e0a69dc44f05ee34f43578323250134ae37282b50dc131fe600815918e61bf40404c01810e02247ee4bd982b2021c17b83cf156a0e2490a8c73070604049db94a32606020478881d7072e3c2412bc06d0779078644686091cd234ec1d78fd509b6303c352869f293216bc0e04043808603bc331888503c2095c4124ba387a221e244bca7d101a225c8c74a8d8d5e39ca518c2ff02b6004405c83770306482a465ca3914f62adc46549fd946229cc55788ca932f010401e858892e716647bb475b820a0d7c4b9908887e70f6ca3d423f85d2089c13740ef87e603bc8d4804301de098c33086650eb60bbc294823f1fed1d6e3a78c7f0af237c221fc74f1fe10fce1f980ef23510fce02180ef04c61994330875b087e4d641f98e6110624b921f9c0ef0086014c1f994591d2a34aa21fc6650cc21d3c1ae843f10551d6e445878d20b2216451d85c5055207d43bb83db00be301ca1343f38b3a0fca227c6b113f90dde773838681df010c1bb85990e9a20ac4c889970a520bdc75c835921562a340778c010182114c227804107de077c1c0875b1f8a15fc2eb8ba3097a133c86e40ef85ee166429486af0d6231f4077867c951b0bdc02185990a52369c5eb867d272203be0778bd886ef265c02183771519271e40287fb059e0bb21bbc52905e220344e38359142202b40ea89530d5e5214a7180e906ed2a364c8899700862a345a78b791626271c1b94a8d951a26449af4a8d932e010c5468e771dae20c4a0c4ed78086265c4e34e77911626fa6d3c2fd22e1265e11d8043132e4d7a546c5290d5a4cf43c593b5247e2a342ef85dd28ae369a732c36519c139862cc8529020a0d7c67083f3091e16126dacdb518750fce1f9810506be28449aa4df1991e36d60308cd6887f15e421f83390676202417c82fb07b60b4c16d8e77010535be14783849a9b0d747b64c718bbe31c42ec4d3f86ba20b23adc75b19d7076c19e4c01893e0fec5504bd98cc21994009930a97330bdc1e68b9881df056c29489c702120f3405c8383030603ba577c6151476333410186e2958f0adc1de49f1820a35ba4e3c2f720d604141af90890cc20fbc81949bf9cca34ea4cbc2f71d720d745eb86bb12a629240ad8109079e334c4b9c0610671254e01e803f067125462ce852920d6041475c86610bfe16124a6c4250dc1241625b938b0bb91d9641c8b588087203c0b780431cf222148048241a65a09ca021c04323de09049af4377862a0e1a120c80f02de010c1bb824113ca221465c90090cd209ca1bbc2f10d760a2c4a692d10f86004c0ac838706ee3a4a120c043048224144038ff7120a010c12086b9100e47bc407816f05e225443b283cd12e51d964a98f9906c61ae417880110da612dc3b29327252e0014a1f877506de335a3b2c9530022056c40384b70bbe13dc7cc874f06c61ae417889970be20c6c3b2943f0ffe093c61d499792a600440ad84b70bbe13dc3698f990e9e0bc418a800501724fb43ff836f049e3c224a9c3cf020e335a4a8d16313a6020c04093c2929b1f1414492d0920b203c0b789050085241e1308070920b0bc48be8bd7007e45ea120c04304821d04461c885243d22ee3348d4c91671e7c7b54241808622cc12047e180d6081c519472b9d2601c40a9918684831d04407816f05e20d64794882b0e56201c35782410b6a1f8410282070db2013c819807d0646461c8e88e93200622e628c849c8fc33cfc3cf842b135909063a083591e521cac357880705e21f84102824120651f863f0879f0e820d647948cbb135a035426e8c9127711cae1ac82f10e5634f48be90330a5e00f2459c80f02de010c178823e8fc30d94239472b8e920d8c750447385e23a4c79f831b040e037c038423f8d5a0d648be8bd70e821e2c794921126c906563568793295e012e37380ed0dc5010e407816f0086012c73c888520124cb48ef404b80862d7c0ca883116b9010e021880f02de012c11f8f8d171211cc2eac833170911ce35689e508e60f5404786670fae297425b88750ef2307486f905688e7279497a9109011d08fe5c58e612685012e021880f02de012c3d68e61047e11cc5bc8e79110a30448048669043911ce3d687410f5e443c5b9878b177e1b8c91f87710ee6087415381591e224b4c29882ff1a7e391c0d49332881b4024552423f901e05bc02587ad047e44dc33386691cf209ce02f8c0705ee33aa11fcdb5101e05bc021804b1cc208fc4188b1315862a1c2fa827313da27c44bd898713424c2464291231246091c2048ae1267a4c3c5c884450f66326c2b5423f901e05bc021804b1cc21eb45cb939b0d5a1e2c5df923f0ee21dcc9948aa48097012c4078bc702dd072e90a828e8097203c0b7804b265e010c0258db5101e05bc0e58c8526b604443a0908083973e349b5404b847e27e4021880f02de012c589863d1062) (ReplayFast.packedGroup 6 0x98c39a88851cf240244c5c7c71dfd225e11986b50e1914ce00d801308c21f74299480386ca29d2382c7dd010611447f0464f82e6070a165c3d31b2d095e3ed845b0e15078613181e105961ad435b86b304ae05640d5868a84af095c4c882630e6a0b2c35986b70d6a20240f0864f0cc21b4c00883cd193d1b4e35b86b51c45193e3398ff31922140427b850502b61b4c38881cb188208ac1769125056300143ff425784c61cd416586ab0d6a07843278651112237cc44b921f0562095c23087cb095308cc38843b99dce3f1482442b184c6078416584a90562194435586b30d6e1ad440485ab104a20ac44683b90e0a010477f815b238e0ddc86084bd09463d1477343b98942126401d83b9238d1a2e043808105fe072a344cdad002517c6a7183868597078413187350d260b2c6d6901b00250b2e13181e10e6a1a4c4c88e951c4e0b2c3df90bd0c5e4b4c0a985f10caa1a222f8ce690be23bfa165c26303c221bc39a86931cd20b2c74b801105aa0302165c7350d26006400a868b0f960b2c44884a910051a4e28085050e151a362e984068d1719cc9228a2c8d1306ac3448e97097245a47e28cd08d1306a40d5911e8397072c1c445f18faa0a243bc80c109720102165c2cf05961c32254c68d0d26209216ac2d105aa1c32158c6890d1620920f0c26309520ac40f085178d664d7a158c4a904c617c439a88910f92145c4c588030ff60ac49db86a50d3e176c2d794d69497292c5a745f18952098c39a88910be22fac00d8dad002605646388529104a16ac2308e6c97d7098c39a8e951a7917c644887350f7e42f43178df11c2e14a42f8462f85061e443b945f1904a16ac23044a984c6264431788070d6e1acc5f5815b11a628dc2ef8c41011612a42f84a3782b63294469462f84c61cd451b8d130c5d3ba67e28ee91dcf01b47e14a3784c61cd474a862f0f92262c38585df08b63032317ca3704c61cd41e78e688be318bc14781870be109fe13f8386994b329477e448d891a09aa74ac52f0a623a5a734ca2d00c230543864a37932231cc131873517d628dc3e489670e16116c118808497d71ad404cc6b725ba026251bc99104c61cd45f582fd1b5a28dc00987bf02b248541c1838903ae39a403681871dd139a678483bc97d7264463982630e6a2fac74b852f1d2a39a41fe84c10bbe1f2c0a9870d0c5e0b2c27084d90ffd3a5e01f80410e1d3a562eb85d902b228b41fe804097d731cc63f8beb0f7e2f3c03d8c6902a64e0c6534e699322310413187350e1e1c2c01f87cb153214bc14781591c4e3f141c24e1589fe13ec7374d89802a004c4cb4d4583ae3c22689c23112cd34065a78b3d16262bec570800f17052fae6398c7f035e0054009804117b348f4a204a378e1a08bc0eb92c31dfd28b63878a990e15262e27f84fb0e15259e38685030e1d25461b28c2684c7010c010865304c60f446de4897912e301c734482f91221d3c417489786ba2e623f4c4fb0931008602180210c9e098c32785291a263a5c0b585df1122165475c89510bfe535c28b86a68ecf0bf470a838107120abc9d6402180860084303c5ab11223402233c4ad09c510e61bb85f105fa020a1bdc6af0d62020a060c2ff1a890086021880f0182008216ccd8905b22cca12bc6510caa3d82060c0431122095c773876701810b664c58b7a81830dec021889101820b5416d82d9112d03061bd83cd0c0e0dec04584670086095c44887e90a121a34412843904ae0dec043808b1dce010c44882f71aae3a540608fe3067a084c5168b8b16be2cf457d896715c128b699b883927d51fa6303837b0116119c0218d0504ae224451b8439010e022c682889105ee355c74a80c11fc60cf416882cb07020e243f4880088730a24a678439278a35ec0ad8a2c946f200c3fd82c905ce10e491987ab158e135426f83810be2202440582fd1eb110e63c78bcf0872054c95f8a2c912f0bdc6ab833d00fa0e22303c37b079a225c1bd808b08ce010c682825718e6181c9bc8a2d008634149af4607810e224430393b704f60b9c40080051dd5225e1bd8897008528b665982650105225e0438d0511220bdc6ab83cd18e6043419e82d105960e041c487fd0fd3054c563437b9dce095c021889106f61d9e17880431aae425c1ac8bbd015a34f40ea889686f7010c68282571dce3cfc516837b0fd21c544488d5717b23dac7b084ff255217844188b4f17d62e0a1bdc0431a0a095c7738f3f145a010c682889105ee355c5ec8f610a2e1d9c40082ed055e01ac152837a8ecf145c6828bd91122355c17b8767246628dc563837b83820e1c92685cd0b960dec69e840108c9181e30385af0d3d28de7d08a370036004c232837a8ecf1d9c5e74f3f8ca219549f88aa4945b010c448921f0086341412b8ee71e7e3dac4488bd91ec2145c8ff87ad0f8620c45168b4e9ed72d345c08b3b16222be40078ade9ec33d8c51084111386186c00791469e7f010c788c8911aad3c1617682a5055e0e02773c0431122361a76bc2b5041d385e9db94a2945b3ffc5164d3b80364232518c78b0d5a48fa303c6a529ae07042ec817f1f25095e3a080431a0a22446ab8d4d243e2094413917f0c0e18c432886550d1216cc1e68e951a76095c70b8a309d2b02cc976425785ee34f469d86af02b6095c8e345b38b664882303c0431122))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6411092230fa24dc41468611179e4da41ec86fa85972ddc593917516210a36571929884f74a643598523176a176457181a301da39a2110c7d10d66198c165822117921bea093c07b0cc6148c09386ab0f8e1cb47b98d630ff239a2093c07b0f8e3dcc1ec807b0cc6049c3e38f7304f61834291828d07ae1bea146c6630116117c9078e1484f7049c03d87c71ee6198c29185d723562b8a0b4cb81162226e457c415782ae31c2093c07b0cc63daa03dc1690d66049c291807b2532488c4848461087a0f64030407b82d21f4435986670cd201ec01488971eb100a63e886b304f612e4230843d00c20b4401487ef0ee509ee35987d51fd60b4c01441698a4609ec14681690d5620343e38f4082d309ec093852302d218142eb91ab15c64b3a0b4c28d04f6148c0b48d9726e21f1c7f041698f8e1b6c307860d04820a3413d81270a4621f43fc816906f212a41eb8e151dfd0de69ff8703208232520b4c52304f60a343fc837902d11fe60448dfa86f321f41eb822b1dfe13ec388416984f621f409382410a4639342ef837903464e1c05a910b06b605a236dc27b024e148c2eb91ab15c61f1c43e42958d6a1adc040428d8e5a0a32076c6db01d90a3613d81270482148c3e3884d25e61ce443a88890ff21fbc0768ae30c223bdc306828d07b2376c70a84a9002e0edc14a44a996ae03740b4443395c621f213dc27b0e5a10ca13dc6690cce1f1c13d8eff112e1184254427b909a090432986670cd214cc31881270e2a09ec2f08ef7052e34b46de8cb49a5b0aec5078811181b403c5c94a0f93be2684934900f289629045418b7716ba1a0433f82470372143483d47039a32403c9bf8b8084f71ce442686670cd214cc32981270482148c13d8eb51b7a00445528a0f27ee0a1a13dc70304f6287c076427b8cce19a4299870301060904329812704f63b2a507c0ed254a48cc0ae47038cce19a429981271dd61ad43e386690a461fe4438916500320ff438185dd05ba0574035829289831f74114870d1a5a1c42219c6670cd214cc3558433084e3d6213dca0f2505049e606812680f7199c334807a824f3dac09385230cce19a429984c11dee183c2e2827b0efa32d60088a25a6262a923bec3d3144a020a13dc7c70d6a4a546de8ccb04f60b9c3f782dd01da1c0c20344c18cd2199c2998653024e1ce439687c70482148c7d284c1196a3ad4008807b0822288455289cb1a8a1df44dc93f7134532d67d282410a46387c04187ef05fe056c8e380ed06ee12f49fb8ee68983148c35a8d3c824f148c0938cb52356130433386690d124e7c3e38a2d1dfe3f848af808302b6390a65ac6ab084e113c65a880c89830b2c9b891ab04ae1302093c1271ed5095e35a82569ed70b2c89b83d105ee1f6c9248272996b0bfc74b41278482148c33386690ca61f1c65a8eff10e20ac494185550b760bdc119812698d3147c3ff4c3f971a2dfc3be8b9298471c8c3928ae685633bdc30685c704f60b9c28f82b1070910ce32986690cce09043558d2b0dca3d645168c3f041236f460f82292515090681b82410a4610cc3318c25213a117c22e8c6918462f9c19792989847393425e8c7100da308a634c2410cc6427422e845f0b1e148c97e8c69146e31f2634c241181b148c5f387d10d66369c4f282ff181a31a46de8fdc9eb3199c3348ca49e7f08a43884ed383720f9a65accb51dfd385e178919b074e0a9c1c34dfb90fa068c63885df07fa3f82696c6b508c131ce4429060903f1f1c60844338482148c71184330d661f445f3917d1a7a31a425c8ebf202510ce29182411c46385c1af835d06b210cc355872f22fa34b474b44339c2e09042918c73235637ec40f86670cd24e7c219806d0c1a390ca4993f510423baa219c43322be4d3c6de481fa356365c9b886b5132249cc4068879064a207c3874dfba356148c1208e231a7a1ad48af93710c1a199c33491c71a27020c1394c7386b20d7c1208c731da620846898eeb1bf619a46684dfb84823bac6898523181621e4037806b1bf53b4e29182410aaa156c938860d22c20bec0538ed30cce19a40088efd87ae501a769ced3182131ce1ac835f04820f4417b8c731042344c9968eeb04e531ce29190390aaa49c44fa8c729dd70f5c7fc4e179c2e4c1a711c2f926190a5614a93989c2b38546234e178e6a090270ad2fb1c2a5452120c885048137ce03e833c9817148c6054df18cce19a4438947b044e0cec19a82fb1fc536f633386690029365e1fa9370981b148c33387d7096e08842ef86b91819354e0088015007505f60e1817d030215625cfc6ad1bbd1fde06b855a839b16a429190cd01c60d940e685a906ca2e7c076882a88eb0994a6180828483361c1208cb90cd2402401682410f8221dc1df8cb90ca619a481b90091aaa1d5c291847507ae3fdc8338fb30fee2a9410e8a210822354c1a1914b03de276c49d4d6f906e0e8457e4241a012355475f82412709351609680ec9a5b109c846882324e1344e3338d2c98a31d1c6284cd18e6a262a652c4611459327e610908d041201bc2184c9184560d7454e8f6697d7463c53e47d58faa1de24c8c5df0bae05ec259487f84c607844c880890cd20f540ac932d253236f443f88bb05fa0e0c1c48d451dd122ee0ac83d50cd2021c04488bb039614bc17885d91dd231046b7499183c2) (ReplayFast.packedGroup 6 0x13411f422f84be08ba504ca0902610ac66348e1884d32a4c8e58a8e845f0ac44cf822f010504c63e78667109a01ec12085230aaa04c413492830b4e01ac79b81770bba12f400d840507fa34cc1499165288e1f3c1eb93ab0e073d6c988870313ad26a615b82b5135138560269092892b199c33480110fb201ec29186b317ce2a1405584950ab1382658e8e091595125624084950e1537ee33486670d76004c3ec8a849b9345cc0414d97800a3b0a3fbc5a70fed34b604484b7188d344e4f1807a99cf1d2c8154c6987ae49e25fac7310d5634aa5d5c4fb07fa31c2515c06d095a02040ae49e38a4628ac4f14b9b83fe401a59cc483226d28261e8934a84f73a4c13d49cd85e227d24c8c1e71bda3b0a362c3fd2005132626484c30cfd119635b870c87c719fc5bb42b188a2101a134c06d085204c212fc6b50d6e020a098c5230aaa282494141138e7e09a203dc24100f60ac408987f117262e6c5fa407b82260ac403d87c1256101ee08982b100f609043e0801d17360f8c12f81310d5a1e2c5df8f1f0fc23ea4371877317564be459c809c84bf148c04487910c223bdc3068bcf21b2147c3ff82a5055e0ab45e189a9010104c61f18b9b05621f04089825f0c223bdc5e78ce721b2148c04584b7132202143ba901301ba027409843e3973601ec120801d05621f0408986c508ca3dcc91189cd08c60f8c0d388a8939b1f042918bb5096e184477b8e51179e13d437d43e38562044c3e08f7300f6148c63483e288cb0ac43e0811308ca21f23c8c19b0bae1764258814d179e48ba232c2b10f8201ec120801d17361b141ec84648d8b1ab43c58bbf1b5e1b8c3b987ff013a0ba452a44658f220ac408987f1173601ec29189cd0ff220444eb89dd198a35ac6738bb5096e26442f0846527ca142493493cd106e2bf458c84450ae635bc362847699cf2e6c03d8241003a0ac408987f10f82097c3088ef7179e43642a582b10f82044c634887c84bf148c0cd937104bd31a62919223059a4dc457186110c1a2f3c63449cd8f222e6c03d95088f230ac408987f100f62e2459d8b5d0e3a111440889dd17de273415881130fe201ec5c48b3b0e3a1bd467382130562044c3e085230bbe4be425c879121b2494c0404ce78562044c3e081a310f9273612082b102261fc403d8b8916761c7440889df134227745f789d71a322e6c5938b77003a1f0429189cd17021ab43c58bbf1b5e1b8c3b98aa5226a29524e6c7f11676111438e8a83157e1d5c43093050dea084c1628ce7154a13945da87bd0bc22734123807899cf2c446f781e31ab60ba4135826906b601425cdc2b102262e6a64ac2072191278e29189e30bb129b65a9930516dd1336307879b1ff9044e12082b1022629b44269446822701ec15882410cc62134333801d192a044c33486311a5a365c65a8811099a4f2a65ac7f90e3a1c7c356878b24222b9a266c6530482198c31889d71a1e148c15886670cd201ec42684cd0812044c6968d9719ce1f0400e8cb5192a344c41b8efb296a2c7a6cbcb3b16ba2a9438e84451ebe204407889dd05de0f5c5f790fa9a5b213403d8b8905623254a844d138ef6544c04182f501ba15642dd83d701fa2fe2673c2b102260bbc7f34c958cd2199c2abc9e504e5044e26684090562199c329807b109a198c3348631192a339c08994610e3a155c4084113957e2a0c5bb8b3b16ba2a945938b110e3a11147af82bb1af20d141c691dd13ba33e40518d6b08ee11e428581131935339e5858b890aae35e264ac6690cce198c3188c94899b0ac433386530f8201ec120801d196a213433186690c62148c9fb8c95099932d63088ef70c1a17145e7851f0df71dd415287fe899b007437d8cb50ff220442918557099932d62918b0b09162c8264ac9e51386023c8ef9147255a35e25fcc357066d2f265bd8b3316aa1c7462b4b57840e1e843744a25939e3bda507c7cd226d273e1e889ce85b30bac100827085630b64307938505b23bdc1e882b1139f0bdc89b92150f9e1f344d1c15904e5225e4e787bc90db2e245ae8b3b0ff2315a3eac05302750b6616c86da83fb1ac40fe86e285b3213429182b10bae0b642ec815925f6234c3ea91368ff31c5c38e8b328fab1f3423e44a9999a01c442e82b30dc50b6629182b10bae022c78980872596097a158c84d04824e2403d8241003a194c33382d90c1a147c77b82970c22178442686630c6212a415d87cf05ce0ac436687ff10e22f7c15582dd141e20441138f5a895319a433384a88563194c33387cf07a60ac23bfc71d23711bee29193f725061554a1485bb01c2035c73086af0d6225b424589a285b30b6436dc84d270912a66de801108fb004c51244619c9e2fe477d42d98cd2199c291846121824a948e382d9084e113c68942d980f6198c33486670a460b64178880d01620fec35e81db07a6503419e83571fc50b660a9807b0482007442686630ca619a433383d105ee00b49ce827310da0b64254851f08fa01c2254c40908463b9c13d8dc888fb0b9c36687ff10e22b1ca4344618ca6198c1208523250615542dd9265026e339a146c2eb04e20ad43ff427b85fa004c1429373070108861b08ea0824f31b423e40b18cd2199c6de80130d7901ee03d8663024e4a641109223051a09ec396877f0a9a02c2146c07b024e1acc29189090cc6)) (q (ReplayFast.packedGroup 6 0x5763fa82c90ee502d6334807b00ca02d420f8287038a213405883b702ba148c13c82851b9109e6120807b00ca19a405a841f050e05d43e08523179e01c4a89902f27be020c2ac8809014e09e2143cf7f12ba4984041415d82ea1fd4173951300e2020c4ae81c5050902d63348667048201ec11780650f82213405880b50c223bdc6fd8a690b8a2f3ca8581f50eea3ad402f8aa51aa60274152826b050d02d605882410cd2199c291815d016a2ab403240b58162090433486670a4602d40aeceb5228e122c70040b590e2213405883b70cd201ec03281750f8202d40ae8bcf00e2544c13e93df05721ab49d5820c850b05448a7415d80ca02c4291855d2852036c25c8dc8816b148c3fa82e72a2616e4038808301b61572058c6690cce155c03240ab803202c203ec1211515019603280ab048201ec117852300fa184477b860d016a10b420f8553139e0bbc7398d97220e05743e384830f9a1af472690f519d5057603d85231d1e21f43ff8ea50a2a376a05bcf5b102502d603e8ef70c220194120807b045e02d45ef8284816b02d403d8065296e01f43068ef70c2202ac120822f0a4639cc05b87c70f9e1f346ed83d910f21fb40ae82cb0ce9057624c849d0a9e501402740b785de1834308807b0a463a3c43e83d91bb602dc88e80dd1e0e1d9c1948e7e816f184429184b30a2a52dc3068ef7188e057436a8bab08fa07ec24e854f2792013a05ac07d1dee02ac4e7407d80ca02ac120807b045e148c2eb85d9016a10b4789808907c64bfc03e80b7274a24c41778e7303aa0c7a03ed2ff0a46176403d89790bae3c4c6ac807d09f6120c2168e6f239a3c1c9d482ef065229f21f1c5230156175c59c80b58a46019403d8979015617642eb8241045e530c24d91a300fa02d43e387cf0f9a268c57183e31cc21ac43578a2b2a290f8e1778e73067a10140ed86bc816b02ac05a843282af01344cd40658db601940558523016a120c51285d6816b02ac89b4065891a0f8c055824100f608bc29180b50c223bdc306806517be07f469586e90d5e0ab436a80b10f9a14543ff40b182ae376a032c0b1016a3bdc14b860d0c22178424683e30156213403d846b0482148c3be887d0f8e1f346ed80650597163454a4065a88e124c4eb89df059634644d08065201e290455f8a8316ee2e045938b5d16222e246eb834b078208e431d83951ef9124e24988148efb123405a80b10c1a18441f18241109a02ac03d822f0a460efc1ec8ddb0596511c40a90910ece124e27484931c9e2c22165c9e1115e019480782ca8ecf08ac78340b1816a183477b8611091a02ac120807b045e148c0588bdf03fa34ac3fb86af0da902c603d85a7016a1834308848d07c602ac120822f109a148c85087671bb60f6443e88790f8e1fb470a80b08ecf14542518499009a115405847039756177a249ce4f1bba2b5a246c0ab144a02d223ec5150fd10f8e05581318f9e3a3a058c703016102d60558d12816330fc09840ab848201ec11780b10cce19a400880ab0f9e430405a83e308524a948e3949302a201c417389a9205d02d6120807b045e02c43338669002202ac05a83e39dee0b9c03d842d0f9e0f5c88e82330e220b7423f82ab0ffd08be39b801c82632c3c5928b7f170e243457b40b58cce19a4058801100f602ac95280af016a09047bf8278815702c403d80ab0e8604c417a94c301ba3bdc6cb8284826302c405586670cd2004400c8017109a04c43be9384826301ec3a187cf0032005c29181312506036ca148bdf097a1ba4037851922620822055c6670cd202c400887cf00f6148c05582f52986037477b855b1b2e0b9c88e8737046608bc63042b18466267a055c6670cd202c400880ab1dee0b9c00b80190f9e01ec12085230fee447417d83d704f21cdc8a4823318c250fc1b482dd0ab627fc246427987ae0ac2117c4850ffd02ae05886670cd2004494180a701563bf488e4131803221340ad91c705fe0f4c1c18ee7097902c63348667109a01ec12080b1081210b420f81311d6a017c5528013277a1044020871718c2023a098c07b0162107c09887cf010609e403d841f0106198c291897908f902c609886690cce01ec120849b045e36f402f80130082354c630801d093a14640388b5701610a1610386e88163148c0588e72845f04c403d94b70cc63f8c12086670c62213429182850bc21714117801d09260bbc73983d7066e31a433a833f009e127428483e3102a30321f1c9df1342403c1f1449387a62732142c131250601eca5b86631fc6148c14294291ce608b42028082850b0f4c1788337067a0c4c1688380826319a4333884d00f609040988409085a0a1475a8aa5277a104438a87171316023a142c07b0262107c3e78083050a09e677b82e704f20f5c2494285826201ec20f80830cc60a1423ecfe3045b0f5c11682f906790a16098807b083e020c86085a729261f3c333884d07a60a141168766826319a4333884d026236f423e41318cce01ec29181310e860dec6ef86e5116634ac2d38ef72506458479b85dd097a006c10486671dee148c94191610bba12f400d8a0905261f3c1eb93aa9413458469941318a4601ec09885c5045e090400e86631dee21345049447045e0b9c3e7870307ae386411393ab1fc627fc13c82ab18d209ac04187ff101212242034e1986b6) (ReplayFast.packedGroup 6 0x28b2018c6690cce009c0188aa504e64f2a018c0270cce19a403d808f1d6a004c6de8011128e24d4018821d0cc6477c032861b0c6209cc7009021228e353c6bc8345071a275c4ea89df13c233e44b58c811a3232644d088af060e15a42b280c30892326c07c83c111c24b140da40b1a28e323c510407b804e36f433486670022004c02f8041087a272c139802990823802013c07b004e0a7403282630d661f6433486670cc60b5c1698e69087a1de439d8c9c804f198c060807b13ca3e6c03286630052030403d89e502de00747e080271022205438e871f068a02d465a8afe804f01943188663057601ec4f2802902de03043338669003a09041eb8fc1022e275c4ee89d513be278412f822f1a1e320466a8c99134222bc01c843b0892111c2b480f125da009c38b871f202a20dc5c080b1296a3454588402781e208b4a258cbd07ae063413d909b106e03c43ab81f523820bbca5a8af9067a2e041a78213208e4874858802683eb03c415d8b1103ea345486b8c9a84f727946a88b76822f045c4088e4f1af21c7c58f8afd15ca1ab43c59210822f2c74a178dd7152e296c4eb89d513be097c6408c991342112429d8569048e045a120c06500f627943b540c1818201ea0fac33f24ce41020c6c81113aa326405091330106007c2048264827b1e4ca4a896e822f44cc64d40298cc601ec3ec86690cce1acc158823300521c32060c7d911021b0203dc66700ca1f3c03d8263053a221439a82d7059a32dc38886cd090a367a05ace63016220dc5728e19159502c657c8e1915bd01ee7c29385016a4e2405a8663050e019405a80c108d6198c03d801d0f9e18c405881f5022e0634408813d1eb506361e982f104f20aec4eb89dd13aa277c6878c81198a335464c89a1197a15942b491bd289606342ea883316e62df4625909b0e2e47e41cf934c831b03c415d8b8f17122ddc5c0909b08921c5c71c8c69066e0cf457c833f06ae084c90e86a915bd045e0fa86690cce0dec45987e104f61caa058c0c10cc601ec00e86690cce02c48488815067e00b470c8df08163019431880b504f2030423582bb13ae27544ef8c81193226842b28569237a512c5e380b10bea4c2433f86810992139c287818d177502c603d80b500ca18c413c89d7190232f44ea8c990aca46f44ef89a128962f1c2b480f10876343c060846b05762e3c5888b891a9e112408b8b810cce09041e980b105ee08b4152833d01060b44210868d0711045e38b8e390f2e017444d8975175a143c96d40c1822e4084060938485972dc438e8b30845f275464c887b24d1030608b90212712045c17883d32042198c03d801d0cce18c4165822f102a0cfc79482dd01820e041c4837b01063a4c2e38daf0f3e109423342dd85a2019a165c22f10220a163fc8b350e462dea08bc117270a01ec00e87cf0cce220436682cd17e5045e05a93890cce0a9433187cf022e04f48484117816a18c4331807b13aa326408b939484830a941bd41178cc618c408b422f93aa32649ca81179066504408b413d85ee089c79d40b587a602d47d2407b8f9e01ec396824080f704f4810807b045e36b438281f52709097e4ea8c990aca3e6a0fac7cf07a6056c0608cef05923a4c28c87ff000a13548e3407b827a40849c2813d00ca18c41e98bf30466019c1ab827900f62dfc5b78b8115ae17d46eb407b80ca198c1e98bf30466019c09e81f506ae09e43e78dbb22ca01ec33382850cd214cc9c4825f050f045c5ac425f98460bc49c186311022275464c85690aca03c421d825f02b602e405d801f082e46fa12fd38304be020c389840705a2174c1c4413d8cce0a1c1178dad0e0a0064152813d04660f5c17d8cda827b36b43e782e9045205c4165826b09120f5c9d5813d0ffd0b2e3e789ff041e0b7415a88710ff90a9600c806507a6056c17f8bf307720dda143c6630cd2199c2999383050a0a1c1eb8bf306f10a4e58a93a11d150a1e1e982f7046634f435a8cda850b1ce42604279969220cc5a642418d5633d20fac2ef1df906d685d889b02fb49b433f4175836a47720b8c73f1e7d04f61558292816b28ec2e385708163202c2e88c13270501ee1fd843480cb01ec032865311125342032c0650f8202c47358065048201ec11780b1016a05c409e884d0f823bdc3088bcf02ea43642a541758a2a12dc37d41718a4601945da80b501621f043c8884d154a4f2c03280b1027b273c0b840b581623e5c03240b18cd2199c3318631048201ec11780650f82213429180b1016a3ad46de8eff180e087455280131aa6400c0ba8f6301c6169c0be813c82eb004c6a98eff011e0d446eb81bb102a275c4ef89e11a1e268445786850a1212748498409085a104477d877b109640bc16f83ec816b01940fa8065155a19a429180b100f625e40e282410cc601944f282bb0c6208bc0ba87c1109a11ac4388fef016a10b420f808305ea03747eb84950ab2124413c8167050a05441c585dd01721d8c0789135205e3f9416f833f050e28f453f8b7516fe2e4c5ad8add170e2bdc52c893b127e26ac4c389a10dae15b42249218850f20544f088af1c1220dc5bb8adf14b22be213ccbcf00e20b9c81740b58a463fbc4f2866300f61574a61847528521c1436240b180ca02c405a81f59dee17140fa40b1816221343348667276102d603280b51559))) (q (q (ReplayFast.packedGroup 6 0x116c7f0451786b206f639a8e2d18e60bbc28b8c90815f0d647168c7305de1cd46a485e1037a05cc24a85790b3a200c331861b1922442c2f880af236d198e403852f1d2a08c480e461b892a21fc17783591a925214094833919ae186c119865383460f6a30dc49510fe0bbc1ac85e10672335c1198f470bb115e60de83591c5a125443f8c7305de1cd46a485e102e639545de85f10ca6186c2bc86651a860ce2329c1bd0bc20d641778e2d092a21fc72a8bbd0bb1186e17783591fe63d1c7848cd70462453400c8fe28be3442c2ec85dd0af213f423e455185e2222c79983ab10b228fc9e7817b0be10b9e41b8b28837b1cd4957417382e61cd41ac8f2882e71aac39a85510032186c44886531a920d641778c9102e641cc05a8f6f08ba0fd422d82330b6a014c37082e7037a2f7a0b9c61b112215443f181728ca7186c2a886ab0e6a1f842bd84270a4a01c43708fd901ca20842ae80051bc1186e39a921e8aa31cd490f888b0e6a1aac74b82f5101a221471d407b844a1f2403d44838136048a0b9c7bf0d561cd437084830f961f2490887e10842109400a805300e235241ac82ef02e6154430d8a43021606ac66b4551820215420dec101037a154606f813a8a87150c2a893d28c371bfc21085b48333485455e838282ff05fc0cc81c28c1b20e441d8b6684ff0bf413f45d5a70201c22e8c58f0a42352c61245718a42156c93880a700323094a3c85848aaf1c8c408454b8c922db2299c10526a9135610380708983156c25188070a42149c3f68f6f1ead12ce0f1830a836f17a40db449b87e2112a24acbf716d62ddc2f18b4c891f123c0294493800a40c2246c4290abd122e71f853c88fb06a421a44759012202c20344698de21b243d690ca88cf2d345ae8b6b0bc6357221ec7171cb6393a21ac66f004e19ca219c4e10c4d10362f183038c660c0a202c1f7044609b2181c9d713aa277c6408c99134214e42f5867f08120c0a1f1c4f90a0a1a9a1efc0e507be16942168d7d1fb207fc1fd43df85de0f7c1f143fb8a4a149c4e943e381ca0d646a48d6906361b740c3855e87bf0bbc1f18ae1167a039403685a10b1e2de40dd8ea706b22bec18d83df069a01146f68e9316da40ec5cb8b290bce1a044ce89a511d622bc0908e5322950f7e177849b01da16845bc85351b16039418e86df07f610145c5806b07be0d64404880701ca4a5c18d86d92271101669c85a5085a201c7ec43fb8e821aac1fd86e10dc6109c0ff8fd713a50fee3ce943887c72474029814287bf2cf422286e124221b8c204842f084e2bec02981ff00e2449c4e9872101ca149c0a18ae103760d34022847912be25a464c88d50c9204845b680f12475050e07283650b523bcc0a143b9976e1f8c42e43a386860e742f6897e872f1ab43ca86e7040e07fc70284d300e101963078619163618dc58e4029969e450c5c14027805201947c7802686f7081c37140b1980e017c0584029805221149c28065004e194c5d1418d802a004400989ca80530dec032818d005210320c6c39706f6009c1d18cdd03190e5e013865310f218240d1935d181e0e5a1bdc0270ca601941eb887886f31f7443a40659112009a014c6691e61009e013802900ca207c13142e7802a329214ed3cf21f903060ac8c70805f1e843ff4029853a009c014802f17ca3dcc060852907be4e1214ec02f004e283a112c6ab0e5a1c2a060c02f004e2ff2017c0290a5203040138175005e0f64777416f844a492a017c029004e03042948175053a00bc0b79384853b14a40d381a30e0622a20bac0111b1105be01485290182009c0328a3702de00bc6c481591176006c638416f87aa4dcc00a8996805f009c6024029804e0194014802f02ea05bc3e8887507720dea0bac02f00521d5c03280c1004e16fc173837b0fae4bd443a922325e22efc1dc83df100e38ac1bc877b1f823e6c0ba8837285e2c7c14e8d6e82eb2d3455f8a4115062ddc5c48b27170205d458843df896e1f5c0328d2d176a177c6208151179e37e21bcc4b70fae02243bc89090f0e027429893cf06f105d672789d5193227745f789d71a32320468789df0e2e0d141c68def1c9205d21dcc4b70d66306452e8feb05c21c321bdc027018200a4173802f1dde0f649d84379a6fa4d12173c029004e1fc216ecc3d102900be01480c1004e00bc1e892f518fe09ca017c0290182009c1e882f725ea3e8c1ef8273147612c40ac85da805300a4017938885a71f1c89b402f805200bc9c242a587b249cc008895284f31adc53e402f80ca00a40608027226e0f4417b87ad10f21f9c3e387cd04e622ec0ac82a500360e2477483a908d207440eb81df04be28cc03385b704f20cfc1aa88151eb6013c4eb89dd154232045f7886d005e46fc29c841717910ac610286e8854b05641ea8382853b331c72740298182009c0148c0517fa0f6487a92730022272a014c02717fa009c060829d180a0f64014429d87a23012147c2a7051d07d622481f484bf0bbc12f428791de08ac13d925b183d09ee115928a84bf04045fc4241807200d42b58a66845f08ac92b41f58c7615920dac039006a446c533418d80220054009929c803f105c3918e8b003e078c098c0bb254d045e20b801e8183009c09840b58d56364a018ca33040601c2013c0650cce19a4013803119a2098a03dc72f0d56) (ReplayFast.packedGroup 6 0x14940408807085a339a36ac5850daa16023b5c6ab0e621d8a3b3c2b504151d8e3498a2c8e0f202c74f4061a48a1c4c04180608a6314c42978080810b16242c184570b79020e0d58f4881030204042808300111c0e2af855d0a4216ea380c029262d133e2678770829b05342ee46ff84561ce431446918f961f2400446298d6647b230fcad115d62cb459f800f16a9174e5c98831172916ce1ab90888383070434f45ab8f3a31922bec0e30b461d8a001c1e9000600ac182816d20c513361aa951717fe351a253c3d707b21d9c004448f809a427c0828e9d033e2b02208c27b0d5208ac4778c15034e0ce422e927e87e71d2c69c42ab80121974558429d8c8e4c7212dc4dd143908761ec800883c3216c30f8db2831b0c041c68305031a426499f41c595da29c45b1418d9f3e2d120c4cbff0a92405a0b2c165038a06220bac2f107560e1c8c3806b00de0aac3138d46811f222c04741398aaa156426f862881631c1c370408f8756216c058808f004e183c0f040b18756216442d84e100820bc400b80b11b6601c490980a91d8902c603581850af9023e1d5885910b6138402082f10e020aac5ff8071053a06140e8857c80bf0bc41d5900d1ef1010617883ab10b2216c6298ccd0f5205ec9e781ff230d00ee80e83ff0e1d004e732859d0c9e0cb4082825b091e161a004c0090b6500463928de280130fcc004808f0f7e0fcc004808f0022017c00980150082129a004c0150022004c02f8009077e301c2d584112441002600a8011002600ec75b80b114420d3c38f85ab2442206c4ea8c790dd6301c02f8839031a20c441d883d13d6256c4b682f70012477c294833d206605d463e863110d61eb43c68e992782351c25885d306d23f541c38139026e0a0ca38400980763adc0588a21069e1c7c2d592211036275464c89dd17de00246e5886318ad002600980150022158426689f70162288401d8eb70e3e16ac910834f103627745f78d7f107a25b417b883b12b620c44f58839031a277c4d089d71902251c49a8c0700be270c004821d086a18f419e878d1cea21742f0817d1381002637585ab007600440098015244220ec4ad8009107a25b441889eb016220e40c686090f1a223c28e885f075a271a266c0150022004c2d59221107a25b441d895b106227ac41c818d0a4613344df94e5111e10d2316c7930d5a4602058c0b10b6748842d5c02715520054009801104e6245a058c0b1278510461e2862d12d902c6058821d002a004c008883d0e050fce41c818c816300ec75b80b1107206340088013002a20ec4ad83f310ca00ec430841128ca4f0c4f088af13be26843d6804100be0bdc25380090f1a254c19f835b1ec606ec1f5840b0d09104643183f3a78616ac2d989f919f600ec75b8861180e1a441f982f72216023c72784111af2451c369c3ab12591a4601d8de51d6d16ce4308c0700be5194733886a8b57005400980110c6218f431b86fe89df14743a884a0890f18c479a407b8e6a42f201dc03b00f62244243922109de34149e144efa44200540098011180e017c1ed833d0d224f0a243c0150026004401387e080f7004400980150076121c21a807b1972009c442802d20d2063203dc0110026005401d922100f620c44f58d5521d9121e2c7877c80f701ec910403b8fd2488401d807b91164f0a01dc013002a00444fb87e90f220d74603805f1876451c3eb8f63019200ec8ef807b04c6121c0098015002227dc5108c0700be30ec8a38041138613bc20887411942327c33892e880f728848a38f630026005400889f701920104603805f00f630c44c784ef138500ee0098015002227dc3f4879106ba48843eb8f63180e017c61d9147008200ec2d9807b0e6a3d845ec85ab10120874369833d0c7a0f6c85b85e11e6516ce2b092210026005400889f7011e098c55486470b66032400980150022010401d8cad088a270c2d590b7043916ce1318aa90026005400889f7008200ec2f085ed0bc627ac10e90590b6616ae2d5876a8fd300540098011004e22143f0c02d122e2aa23ebc015002600441af8791004e33444428acf184e2aa4047882720ce42cc4e1821d0e8227dc8ef85e30c663ab44c747a18c3241623c8c015002600444a982f707e51df62908c7c8ed71d346ba47638c321562058c815069e0d14058472b8f3a2f42382c06b05063a02381cd0512d91bfe8ef895b0a52265a37dc74f10551bb670d935f1dee18be35987bf0c5d1b6e2c984570b0d1b5e5a785f5172d1b361778ea08cc71b3433191fe8dab15fc0d48a2c8d8b031c29d464f86ca0bbc7789089033a193a360c73d05de47349138c908d5323bc22e822b0e661aac4b3827b1b823a5c17c8f651b7e392a353c4dd063e4f3c2a98626838306040e0468d9f4e1562337c005030e1ae43374673800a061c35c86e70cdf13741fb936f00e119a655380271585199e1ac80988cc7147c03782ec8c3701ac31541bd972e18dc5b540999c5a0264639861b172e20f40de8b268c3738b404c8c730be320c417381bd90fe386a057cf15180d02660de8e2d18e6386c39a8e2d02e6026435a86ec81332a0404c8523150249d474b403f82e60d6417780af0a2e2a0401f829518660d647168c731c3515e68148b96807f0d640b980af0a2e2a0439a8d490b1e229c177810d1b6a0ce43e48231007e)) (q (ReplayFast.packedGroup 6 0x3e29a87f101561d343a7825d111600848598d01001e20ec5b1400f9116008485987f101561d3c45f8aed160a003c56948bf84ba02ac3a6874f0a6a222c01090b310763402010c5350fe202ac3a687350e9e1c5412e888b117e20ec5898b8315f6340401481ef0682008245fcb6316a22bb45b28b05082e003c0f78ad3227a355c4d3903b117d063657985351b96261468c88d316122c7c56b83430319245e3c68772864f17441938bb7101a3d2c8af490d824203d44f9490990862d02469cead0bc2416414a48bba0a22ca23f8c0ab0e6a222c6aa82628fd3222c3f88bb68c3f29c468d9176820f187c58140ab9116041c0558f330f1a1f2e8d48695804e0a5230eccdd0922384c10e40b981720202248cbf304d63012083c88b104e0d7408341df90ee06ac43a41078156077c0834437801210d43e78c1083bf1e943c68a3f02f628ec0028d330529041e08380ab0f1a097421b888b0f4a2ffc51d85e10ef6414c3068b1315f62e0c5c58c891495041e055878d0f4a001451f817b1116209c0ef8a3b052900f6083803c890b1e3414a41df85ee0e0c1e78387224a0ca434881df0e1910de445921e852b41a4591884316cd03be1b1831a815702ac445885710b2061c4138825092201c415788050d2a10dc2d284850fea009c077870f064a20347368e948157222c42b8859030e201c412849100e237b47ea82af100a1ff47db8695086e16948f584850fea009c07790bd0d221f2c14a8dcf01551246445818700de187431084d9138e1fa460483b484bb222c3a0879d0922209c42b8859030e0abc03884dd09b226b412e89c684b7096c42b44918f3a1d044458805104a215c42c86951ada061c21b807109220acc4d648b385e20eac9538387015205dc02f48a98e8622ca453d0652629197e21386e6827b1e4c3568dfd027a197a219c85b08662162446cb03208618f40138b1290f71ab4366432381be450207ec01b0d624a6a058c0fd064602c4040486d835610d242fc7491cf91fd642b908310b10bd635589e885e70bcc17a80808d4f037c1ab831a8cbf1a9c42e439780821e4c6f58c530016061c1cb40d981b202021bdc7a906f5197623f92d884d71974135454d8a0a10d221cc4d506310bfe356878b20f1018e0f1806284d7197c00441dd88720ddc0ee811385fe0202053c22b0e72153487c826b067a029c089833f06ba1fd48db810724061c4421d8b9502122d7c078928e8feb43e419e80f1172a1c3c386843b0d22042c9478b5e84d71bfc115873904d61c3c3868f21235109ae1df854d21f2029c089835d172a0d6c5708b130dfe08ac39c826b1e2a1fd400482e9079a2ca41c689d916f214746cf888f29351fd65c883cf0fe909ae37f826b079e46a2135cb83014e153487c811306b62b841ae8b95167a0cfc391881713c222bc37f8b9110662e5c02886b7077e08ac39c86910e22217c13582df05d20f6c68291b116f1217e39c820f1dae097403787fd1eba1ffc447845f0a3d044e11587391ece442c0d38a9d240646dc35b8711021203f4089916b00a20a34107826c822708ac39c87111e2a0024174823f0226122476b87fe814f153487c822b0dfe1ce41aa91cd23e202641df8a9d172a46dc07e80a715c20c6c1c589d916f2436c9af454d8e7208ac35a870f0e1a1a44361801b0dfe2e442a687f590822ca22a6c2f71e420cf40d081ca87f7006c35b901c84df168461a423b8e9e0d0c08782370a6a2b0c543823b1b0e41f41ae8b9711222cf4028882b16f2362c1ce81bb07f62e0c2a68b8b088a1c6413787f5127626744f68fc707da4a84123839f057e232448d82e48feb1c64902454d8dfe4c621fdcd8711222de40dd823b172e0e7429a874f06ba20ac6c5810f20fa014459e834307f647dc138826d17160b7c3fa82eb04460fb44d686e31276153421784270d5a261c03880810c922db40a892a487f72e5c0fc83fb106e2ca417b8ba9263109be6c3889116f208ec5cb85fb0bf240a42f081bb073a14d43a7835d1056362c2c7907d167a0d0c42f886d10f6249c68c8bef12720fb416f826f1b62084c69a487b83c6148c617830b165202ec69e86d90ab921b61ae874f23ee09c413682df04260fb449d89b71a69217e0dd839d06ba2b0c522885f23ee09c41368b8b05be084c22283ed126e1bd242fc1bb073a08dc18081e313b624ec7e383bf1092083c14b8c2a909b1ab46d38ba9211a0bfc213808081a3048409180a301a11d4e4b3870f203a4e7c69d45b18f861f1400440218d962fb44ee85351c42205c5ca802116da178c2f68b79109a2e5a009cb790a6a00845b685e306be2e2c5af903b10be2e0c7568b3d0b621d4c4158013274d217e1af8741104e222c41a8b9680272de45a7826316da178c5c5801316be40ec8518ead21fd004e177835f21120cb46338012909b22346ab484b85e20e1a411c80710431dcc27f87768fa71f4c7de48038a5a14ac04047f9900e3a4c189855909ba156a3fbc3cd25751fc67ea888b0c423cca3f6cbb322151fa643f823b0c491f866878c8126411f5e33680088c23184413140db81b6020236ec19b11a60202094cf2905de35a436e90330252029ca1f8bc10646109c37246dd8d56363c37184df1e851b462ce88230b1e100c39782ef015a40cc36e85750da11f262978ca68f230a2c8b6477d8a4e) (q (ReplayFast.packedGroup 6 0x18c423845758b2e427a241c4830a7514b6030864e8a57037466d452781d62542218c0dd28550ede179914c859f1bb4a2e415d859e057217dc2f913e10a460aa868a84bb0bbc353422d900619f20ecc8b10225070617b87f682cb0bbc2d9415f8fa23b22086d25d01b903ae292810c81bb0be4075408181ba02020a7c14f010105260a4808082ab0554040410982120202069c0d30101035e06b808081ab0354040415b82b60202086c527010102a6054808081d70bec04040a18142020200cc01902bd005e00b815e8167005c08640679006202c033833903ae0cdc87a80b301d60f4434a40eb8f2a208a059c80b00ce0cdc1ec852d004e0f4419c8803045a4a1c87a852b203e1484403806d01660c640e088bf08a6161c2cd80eb02ca2ff431241c1984210c437387ef038902ce40580670672200c1169287066e43d41e8852d0a56407c0c1831d17fa0eda033c8030a5a202c013810b01660f4403381d71dca0762059c25d100614840828403052235dc5658afd162e032472b8521162e009c58d81050166042c2ba88030bda178c5938b1d038243d46784291821614b408280b30522470c43e42919006148487a8291106e2ff456f4291804e0a4478e8b051f222ff458841c1910607049374291804e2ff449b425d8aea200c290810508060a44059810b01e214ac296880b15ba2d2c587825d0d462c9212ec02707a2369412e46a3868603240138b69071a48041838b9312523234683907f0a7604745ba85e1035a220c351429194c20a424a9cb6b16ee18cc5ae4951993e0fe4846494796ee06ec56f42ab955a0f641554939910e1f6643c88770fb209aa49bcb4d16823e4458b49359fae3f9c04046d78dae2de2498d17d22e60202490c5f51bb124765248849010105460a88080921b1bf490d8c1c921712dc1f749099e462052089c2fd022512ce42e86e9071612ca45fc5931ac9017e0c28bff0c1e0374153805e9177202419c81db2065222e05890328c9f04141af80531422193c9aa47f581c632ea3f8c1050ba11fa62d4882a8f53125c1d68a2317fe215a24bc85b0c4636ca0e1c337028204fc24b80e103851d6e1af8a748c1b1cbc82940ff81fe46da030c35f020a01844058d5f100501861af859d213e2e9422f860d03560184404875a8c1b292430640618b3a2e9422f909f03561d6c60a82f905f60182336ce6912ce1a4c19991c88c1b49142bf8f648aa3038c5054545804e003ca0145338b4a465a27cc35d0df5121e5b8910d16f1121624285a500a2163c39e848689231a44388420f8e7a0d744b98e2300a247dc1078db0890f0d7411591f71b620fec107c2ad041d12161ae92aa889b08ac388443783060acc18a83b4864f0c9c013800f26bd0f8e586883916250c9e007810685930f540044107a002041c5c7429d9fa22ffc3d48f9c852b18345c8883f16d90a46055880310160d7c14889f100a50a462ce85210a5a0d7c299425d87123b8c1c041c187c613e40e040ab801e02ac2948e1a8157200c055888521ea07163358bfa820f20fc5b540ab8a5a14ac966866d0cd602cca2a408f90061cf42a28c1a802702ec753400f801e1fc444580130ac20a440478d1d0b1e362c41d8b40811f023c44580132166003c3f880ab0e9a1cd412e81070b1e148441483270ae1041e4848b16811f004c148800f0fe21fa45a0883b169d004e00787f101561d3439a874f0e2a097444580131a0a154479987e916862c045a28b2b16822ba45a38b3f0c6619240f784451e6a26143d68d0f23c61fd40378c0f09b2200417682c91d7e1dd47d64013801e1fc405587350e9e1c5412e888b011e004c58f8a9714322b9458d8b21162e2c648338acb008a0d340e28afd27420a5445d8e13090a2edc0c6843707162c742728633037619240838985131a343c68c88d5062e3b6c4864295808a1114323829d1e72348459187ad1216257c3c6844d1b7211ea0e2c88b001e413c58b4013801e1fc4484808f0fe202ac39a874f04ba004c4218b65160a2d440e289211932414414a89ef1b95121622281df07b21eb42438c04831b337410e8490820f11146fb40139116413a007c00f0156222c709801325e62ff410e4013801e222c70988bf090a004c14885350fe202ac3a687350e9e0974318826b0b6a34740c68106917f1214009800f052214d4055874d0e6a1d3c38a825d111615440838ba307a218c443b87ad1ced1216007888b123a14d43f8888b117e355c24287f1111621647a587f4854b43d415248bf801e14d449a4013801e1fc4055874d165e22fc4988012926b222c631902306ca254414887f101561d3c1778e1310aa0bb43fa84d910021f3421b90f104bd24c6445891d97460d7c17b83d1066e06a488948bf81561d3412e8b330fe22cbc3a78ae7159a0d340478d050aa22cc457f81ef20fe0324643408f81561d343f88b2f0027210c58a400f81561d343f8800f165e20ec59e400f8fe2003c0478013004340f45b640138a6a003c05587350e9e0974445801300420d6468e82ef015a28445f581d5039e30ec2ba880c8043004c007853501561d3444580211a39004e05587351116003c66c88bf011e1fc43a687151aae40ec009891d16e22d4c2228ead053a17846f58b72923b178c5f489771932234e41e9416917f1fc412e8b6310762e0a010d0db0b69) (ReplayFast.packedGroup 6 0xd1c180878b05fe4cf40f18a55084e10bc61788bf27de292205ecafb02862b841a38b3d008a2b0c5228a87170636540f7800f172e06c44d7891312520c5c12490e1042602f47e68b8b0e6a18a205ec7830f0a23041ce80bd25c622720d8cb3d03d62d7c57d832502862b846ca800f00f62e5c1a38301008a2de46838c5511a211ec2848479081206c43bd82d50c62464c81d867b106e048c0908c0b117e02ec078828303b22f0c8b989cc85ab0d7c35987350f7e0b543b9435f967a07ac5af8dcb171506c64688b3d03d62d7c192807b036240ec2b241b1967a2bec6ca814315c201140f58b5f064a2de45c18c55114245544d08d0700f60d1c1808ac3148a148c1af8b8b1f9a4e9c4d38a2322e634f461685e10d721bd40d880a113e50d7e18083250d66203417b93a680f710ec222807b1715070e5c582630a95050e167835f00a60c942d490670fd2050c00787ef064e4e9c17b8fe7038652cc08086bb2a26208a0f5c053064a07ac2ce83a3169e148403087f11de2427c7ec9236874707ac19285350a5907ae0f582cf801e2e5c41b88bf10fe38420f5cafb167a2b84022832516f22b0c5228a870b1e14841678585213a03c431881bb069a144447488ed11d6343c68c8d6b133a003c5cb83a3211e1a045c585e10af217ec3908fed13a2102405d912b0a361d046a48b13073a0c2c76d81ea8a3710245cb91ab1ff6288ca4943a38e6a42f419342cf95f62cf45708045064a2de421d82cf08120e8c5c585d10e4203c423c896911aa14460dd834d02410e8e16783f501ba102421d852115f62cf457080450cce2c4c75d8b831b2a07bc23c89611a1e1b2a167c3a31fda003c16743a38a42163c2b883a3001e2e5c4198ff717210e8e3a0882a864b224419285a11a3a181c59e8afb064a224458983a30a22355c570451192e62e2c5af844504de1d045c181ef001e2e5c390867715862a1c0228347073a146c204919516da0c1422289271a322fbc16285108a371c84688913c87472bec589832504de1d045c181ef001e2e5c4b98b8b0b422244303852110520cfc7888571081244f44d88ca31512146c6d088be864b0e8c19288910c0e25446ab8d00874732fc192cb4f001e2e5c4488607167a2bec2d78ae1064a2e2c131872116da17b41d18b13243e0d643a080ad170600a40f18e208747003c1d18b96864b181c2d7859511221cd43338d010d561b3c3a98231064a149c40648239a7a0bdc7f380eb051629244118a4294bb0bc435d87f901020c7a525c00f172d29263b9877709fe12ea521cee7146f0e041e783cd001128ce1b18fc881eb03d40798bae945736142d28f27085a03ac0e78d8e944b035405c47e986be1fa22a8c8090d6e1ad404082788917476493143659a1e320424586ca82870d942d481430aa1288e17b8bd7144511fe23f855e9447148c69e91730dba056c0e085dd1ed2002497b8f3c93ef16542c78bf70a52010c2ce820f0cce27dc5fb4a218f7e1dca107c99b041d284635f90250e2e1bfc5c54a0b94160ddc2ec85dd141f13f40044a0b82b22fc216ac2d51a461ffa504c1131d751dae3b5855397fe0ec42a9476b8d2a1dac66680e50766157436f84270d451dae504876b19ca125e358849694131a542ae876b885e079a2a9c62317fe33341038553063e202432f82f28aa72ffc1038623199a154c3738f53092d040e879859b02061dac2c049ff90ea21dc1e987d693f309ac16449f7872621fc45f457585f615d24f8c7cf04d524e60ef8e0f0011221e49c83d707b20024135888717f524e649c83268e7b1cf467149ef8d6a042243cc7cd05930b2443c49ed86c215424f5c04d080a14742d68e5909460fd406a94b3027d27a632b927c8cb7196c54a42c58dea0b1437749e586ae48d228dc06d0a36137483849db8b1e0d7c1ac85709057163c4158d4906be15c24e9c1a515691f5e33587d6939f00743fd49cd82b602e24e5c5a9196d271e44489c39c3e09ac43a49c19cde042419986b50e2526fe1668008889b1ce422644919012497a244c3cf092105c61158f15021a1cdc7b3910b034e002434882cd047e05c424487fe8fdb199433080088ec70d6c3f640ff936e16142c0810301fe1d8a4dbc807174e200a3f6c1050fda442c22e80dc9357102480549a981c616a483381431122282a4d2c9a50342005a4d2d475034200624d1c58b08be16024a4c67f0d02131c4a447a1911e1e82360ca9d0669083e360820e93370d74208486d89fa21b24cbccb7085a41743f9922a92631acc498498f85de388c40686b50101262e0d380b292ff3fbc04049738b4230da4b6c1cf041114f632192da813714f404d811e92cf115ca31452d8b3a14b24afc0130a7525763a38d3892b716844a8c7411869252e08485d092831b347538f29092f1abc040430d8bce18cc18686488927125c2498dea8a2311144b089850ad6191407a8510926f40f459448bf801e1f62458c8830c390aae3ec82ab0f951f66593945d004e3f3a155c7d905562ca23ecc7d90f1a4b7c81e47f79c6625023ecc88f28d51bb6115810d06791a9e27882c111911a8e179831e8aeb200c1968575044e373220ec41d1296143a34acfcb03fe03aa345c0bb017105b60b6853e8cfb0d6c327c59b091d0c2606183088557220c15587d88c4b1ad435b943e8b6700f40a480b88b0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5439891e4861f0d3c40a89e1115e48c47d542b58716340c7d5426d8c7a2aaa108caab1586512c326863d13ee2a8a0cac26d032a084455f86b3056a2aec1a7830f155e1e2c78f90c70812078c0ff83670e522a6c2108f1b153e24242f68aa70a6224c21b3c36710250c3e18782b58cce084610882b5218a2aba15aca93032a2afc136862904260ad41ce8cd5127a0d047d542b583de0254048834104890846359823714aa0dcc10882b514410dce11b8a5504da3c7c36f852686cf31ac877419586ce2abc359826d0f261b84204800f15760d3c1b9809d1a8e17842a98909153d02764b7819506f61e4c3709259013a13449da8bff03cd06560ca94be86e708dc1368367155e1acc3c9896f14aa28821b3c00f061f2aec392834f04da0254048881313ba335412582130c5109b61368735069e2aea136c26d0e6a2aea186c2a917b509b638a809501223c044ee8cd51ad6092c10987150d66024404b87bf0e6e1c4c8ab8a9a83d720ec53540ef8d66445a073d2d70d0101ee35c84b90b724cc49db400d801a181c073400d81ce22440068d4d00f5003603d80a701ce03bc5af8595001a039a077c1eb04c62db45c18b8b167a1c640148b4f01ce01ec222800f112220bc3a78c09172e2b840288b130bda03bc3798e2112ee078c6168eab04d907ae07385a1001b003403d40ef86ba01ea073c0e716f201ec007874f01de2d3c0f583731a922c4a0f5c07b01ce07aa077c07b01ce03bc0f5c3670df503be03d8ae103d601ec3a78d4901cf01ec2b885a915c207ac03d85170ae216a4570807b03d6003c2b88b790a6a362c2d28b3d0b522b840dd8b8b172e0c345b6852301ce01ec1b180510e9e0bbc18784052632288c5eb880d010203bc941936722bd15c6007822c8a97164c4b34545a8ea1622296c42d0efa1572293c6b3144113e62d484f88a3731b409744e193ba35ac8f242e7804e29aa16cc72908f1090e40190f684770bbc19692e7211103b620f82430ab5039e013807b00960d743a780a704c63bdc3f4907d15c2014411d82d91625012e07380ed0096009c17394a0861f0d740b9894104c50b9e013807b06ba21fc3f4894115c207ae11d8b128097039c0138b95172e012c2f081eb102a275c6408fe926360bdc3568a31177e48841e7815918fe1bf431885c30b8a4d2c3f6847d169e2d7c98b8e57210a102405d843b080e02e20f5c02701ce5174073802726be0bdc30593b71d1a0a0c2e684b703d60e22073c0e701db1cb417340e781ce28ec7a986150c12009c076830f040e080c15382b310121abc9d3815b070d0b9e013801d05ce01ea187ca3b01ce34aa173c749003903b60738ccd0dd1012e013830f1626138419f804b0a362e545ef86110d561b3c3f1873c8097009c1878b1309c2149c025820314763bdc5cb82e701da2e52173c02710fe0b9a293c027061e2c4c270833f0d56146c5ca8fc904c616a41a18ae08a37009c187946689c301ec57d834917290c3e19f802709c237142a28207040a28ec03d8afb172a0d4c28d85270a5a2b84002830f09ba1b84355888a8a8b4a5c19080050095138619f802709c22e5403d8749104e28cc34b854f0132010a270c185004e203c2a281ff040e08140388afb09c213741a9851b15c2120c3704545830a0cfc2a2831910122f7c0254545804e001402586af0d6214ce06a835115c114b619f85271d26001474492970095149e19f8de081db009c180946681cf137420485e1004e18243078b4f01da202435586d900862e5407394671211039e6f68319063e0cfc05d80e7102903b60768a3b004e2bbc1bd807b15f62c4c5ca8349102a275c64080270c1e2d3c2f084090a71146e396801c89ab1ce400e44c19e52120e35780d488571a542a988bc87bf039466643a38a6e0c1a0a6c531030e060c0a684b901710d7ea489433066d0c9606b855a862f006c35d8a4886170acc0c1807085ab037440642cf8a62056c2ee8a15141508b670d887f28b906c629c84090cfe48242b240bd8e8e32c204ec6ad12de1e4c92c86e1125610ac210808b013a292203dc07b017a1d1c0d88b13059e16942168a6507be3d145ef84a3135a146426a41b1801e2e5c05e807b064a2bec1a085f116f229942168c510b4a003c5cb839d0e8e04448558ae1132e127c26084a30176142428a87f312ba26b440386b10cea078c8c2822d0616178431889291342401205ec07b064a2bec5c180bd03622e2c167874d0fd2013c19393a70e9a1fa4589800f172e0e742d28825068207bc16a84091e5644f216ac2f70982128c8b08515033207ae0e081c3879e00220d8c00f172e17c4193807b0e7618a40d8823101d506c603d873b217a11443598325017a4e9c089880c8287038c91a855b08523a4a05ec07b06b2003c5cb85330be101ee03d8b1302862b841928b79167a07ac5af81bb001e2e5c05e817317160c345b682630a4652d42a240bd80f62c4c333832503d601ec589800f017a2e5c0a18ae116f206ec59e8b5f17160c345b685231fee151205ecb9716be2cf45bc870112ee326433381c280f72bec59e814315c201141928b79068e01ec5a780c90376120c00786d680f70c9c52580bd0d5a0c0457d8b3d02862b8402281eb16be06c462a807b0f160bfc99e8a55081211e439081d994422e2a0d8c929017a1ab457d814315c2) (ReplayFast.packedGroup 6 0x24c02a809700ae04a4551863d0d0a267467d81951332204438a8148832b0044547807700ea01cc02c805500ae1bfc122414980fa2aac049809702522a8c31e8685133a33ec1a28a93067e004454788391c9e2adc43d8aae82530d145498351151601f419f8011151e01dc03a807300b2015402b832d05f608ac401899902521c743278a9a825301cc03a805700ee015402c8011151e0d44545834515260cb41158999067e0bec401822704260594430807d1556024c04b8d6717de38a455b881113be268441d86850c9a2a9c31885e10dba194c2ec407d80fa0d44545407d867e014c1a28a9280a70044547857505de014c40380fd025201f42d68751009a101406a83f907fe127a095c74b0d9901f60088a8f00fa2abc0a486cc81fb27ec0fb80ea80a70044547857505de014c094812b00fa2abc0a480fd09061b320a4c011151e1c54399851b102104ae0088a8f0ea200444f58a8e825300445478575154601dc03a807300b2015402b8ea713fa01f42d6804d027e03c4094871513d504a60088a8f223610ec277407d953e2a6c3918811082e1382029c0e313f6080430b401180a62aec1a7807d29da01cc03a805700ee015402c80111332014c55d871f188a014c55d8129152601cc03a805700ee015402c801113321c7c15a807300ea015c03b805500b200444cc809100a62aec38f82ef21de078c0498319063e0d5c05d8a8b1a16206a094c07300ea015c03b805500b200444cc805315761c7c11b8093012e0c0409489dd13be278466a89a1115e09a43ce812b111e2562095c07d02562aac41e8a971b1a2a9c31b944a825701f4682883d152d04a60298abb00e601d402b807700aa01640088d37133101f60298abb069e01cc03a805700ee015402c801113321c7c409812900a62aec1a78ac300fa2afc039807500ae01dc02a80590022266438f823713ba278466a88af04d21e741bd8bd48253014c55d834f158601f455f888100e601d402b807700aa016400889990e3e436c8118aab102617844ef89a10c9901f60298abb00e601d402b807700aa016400889990e3e20440298abb069e04a454989e1115e277c68389dd19aa01cc03a805700ee015402c80111332014c55d871f012a0244049824b04260bbc1f583bf066a0cf41ab80f100f904a64f088af00a62aec1a4806a81b31ab43c58dfd027a1dc42688dec80a7014c2bc406b873a3eaa029c011046e01ac54980d9067e0d345458edf00a626a41318835154d03660358a93002208dc06c8fab05460e2c1c883bf152e0bc471e8f09039e08d404582d1146d03660358a9300e601d402b807700aa01640088999127624fc4d080d90e2a1c8454d86071a922aac4228093012e08442d28687004e125208cc3590252352206cc963121e23ac549807300ea015c03b805500b200444cc80950122024c877824b03c6084c177835918760c7407880bb02322a2c76f832d025501ae039807500ae01dc02a80590022266411b830106820e747d5893b121e01ac4fe871b04d101ae4198ab7073a0d047d5893b124a0bfc0f183048023065406c826d1526015c03b805900ea01540398195119600442ce85a0802309b4549814903c6004455f839d219e3eaa008c26d046e01ac0e98209056600443968809211a1b7c405825b17aa223c1c982ac802309b4549806b00ae01dc02c807500aa01cc0ca88cb046e27f40088abf0b3a074c10642ad9a7a2a5a136c2ef00d5052603583411526052455d833f013105261a482ef152501ae035857115760c3c0f1805700b201cc03a807700aa27f4392834f06cd01ae0358abb061e078c0a48ac3001e53b20a4c00f157e1aac04a80910126025c43088870f8e31cc3348aab1e5a0cfc2f3821302921a1a035c34f00d62a6c394830f03c60d9a035c06b032a1aac80887c71586015c03b805900ea015403982459072232a0a4cced048901ae0ca806b01b30c9c55d40b58e62417c51587e320b901ae035905d17be1aac21684571546114421d8731061e08dc05a8ac3133e073c84680d901d615741a7817b251e03c405c40b5816a167c2d38aab151618f482d83531a3e205205acf270a4620ec553406b832a114422a86ab061e22a425e8457154610ec3988237153e02d455f879d0dc2102432e814915260d240358071055a0acc4028bd5111e2b0c136908480d7115c5518455087601ac1048689039e267c5619085121218c432385e11b3a2a9a0a4c79d1cba41345ea8aa7069e2b0c3239084816b115c55186ab061e22a4228843b03c6025404885af1526081c0ff807101b20d3c40a89dd13aa335464c82450ad6084c07884510d5602d44cf86911586052441d80b90a622a9a2d7c6ab061e078c04a8091069241b44ee8cd5048a084c4cf8831158500461a481ef0e4a004469890ee861f015c03b805900ea0154039819511960c3c2d0c833157d0c3e1878a930ae22aec2cec34900ae01dc02c807500aa01cc8bc89fd03de1c948778cd513ba47d22bcc00f157d15c60ca832686e7003c55d430f861e199c55d430f80ae0164039807500ee01540ca830f157e20cc465430f869e0c3c05d805700ee016403a805500e60244049837313fa305c4ef89e11a0e22bc0918a8b14360dee1c58faa86e71aac05d8091012620544ee89df1ad6341c0918a8b01be333437386e30812)) (q (ReplayFast.packedGroup 6 0x53a2122c861029619dc01c803714fe0d147688a7311261e74180810314ce00d440a89d713ba277c68c8bef1a0e33fc5628a7b149e1ab41228a5307261c7c52d86f71a7a1eb4401828b1d8d09163a2835b05f61b8c40181e31a7a37bc52d4211945e0a2c289420d801e2a0a104c83d14b507ce4188a86829722145438129801e049e4188a828207052c5438127110a04a453580350072049c095856f130a32040a58a87110e29bc08181f314e61c6438d8a5f14a6003c60490371f162a0c52b8a631242293a0f9c12914d600d401c8127025615bc4c688d502962a1c4438a6f020600cc6a68a530e42297c56781df8a22293a093ca7f025229ac09381d3906a2a0a093c1030e2e29cc0a58a87024e158401b803911021e74120898917de1be43d68875211621dc3fe81df09ee26fa005c20500161ba20cad12d04062ffa0a5c12903d5040e0948a6b006e00d401c810314fe04ac916856e8257191c319800d110e29ba094c12914fe009c54381270ac200dc01a803922360904947871f0e2e26245298a7317de33fc53d878b0d5a4844095412f806e00e438e8e5b102104ae1a28a568253049c375812904de098a094c6eb04c6009c5438127006e00e4537863d025226244c38bef133a33fc53d87e9149e20f40dd88bf0d0217845114129804e2a1c537863d006a00e42b64127806e00e438a86f5137623448de41239ea2294a081c8f9237903ee35886af0649034640b8eaf237902fe177822b23e20d548e68a9d0c4a0c6a059c2ab01473f3c4218b6a812f20d43778b64812b2234583409385160a0c0aa814b095e01c2048c089146d01f619e833706b638d203bc00f16d101d637283f5184101ce3eb8932800f01cc0038abf106219a2039c007106a2afa003c00706e501ae4018457020500ee403803a80b3154c2ae842f084e37b435140579112271c70f87cd13f1015624b855c80a7053c0384011981e3f52003c007152601f440a89e1115e3eac1c68a9700d62afc6828aab000e2a4c03e8011151e02540488093102a014c4ef89e10c62082468389a1115e2a8c3268fab07d601ac2f0838b071a0efc55f8a9705ee0e0c76e91611516048409180f101922a7c290855d0ab221744068589090204b2029c07d22b5001e0088a8f06aa001c0298aab00fa04bc17780950126025c4ef89e1134222bc3428fab07d60e2c1df89e502ca2a7c5518c6f03e5001e0088a8f00fa02440498a8b03a62a2c180807d012201cc0498055000e2a6c0598723024e158440b89df1a0e048c09080d10146236407d400795160bbc0088a8f06aa01f4048807700ea01cc02c809300aa015c23580bf025226648a88717000e275c4ee89df1546343c5f78d0702460484051819482532a2c0088a8f045647c48e681a71e2a04a2003c30100fa0044048807500b2024c02a91510e2e275c4ee89df1a1e2fbc683812301a202ec46b88dd063a23d44a181e30d96106c003844704361bd205fc12b15562a2c03e8011151e024403b807500e60164049805500ae04bc4eb89dd13be343c5f78d071342048c09080bf01e247344cc8717032a2a8c82d82098c6607ce31e8668832b01cc03a805700ee015402c8011151e03c48e689990602158407d8c8f11c2239410988fb128a1bd4225800707e207cc365412f80fa2052095ca8b05de0044547835500ee01d4039805900aa015c0958a9f032a08244fe81271536164c097810b0252195c2298bc10b0207dc401412780fa024404b84170e46049c40b4209832a04ac54582ef00222a3c1aa807d012201dc03a807300b2024c02a8057040a104475384030e0e2f048cc89990176089c6e681230b06341c2c989df1a2e2a6a0caca8b00222a3c03e8091012606540e9caaf1d4e02ec694419581662a2c03e8091012604bc07881499a4e0482097ca8b00222a3c1aa807d012201dc03a807300b2024c02a8057239a26648a8871713ae27744ef8d0f17de341c09180bb025e0c840f18c8f0426093c129851d08d104be03e915113c222bc1bd412b95160bbc0088a8f06aa01f4048807700ea01cc02c809300aa015c09580b30b3e05244fe812f239a26648a8871713ae277c6878d07024602ec18e81e303ee1b2c0758eec825f015c02c807300ea01dc02a8011151e05244fe812b154601f4048809301e204bc09089991a0e277c8a8414986aa1d2c4a0412f81e2167c1778011151e0d540488093045647c439f84a7153a2b0c312848b23a62a9a059ca8b00fa0044547809100ee01d403980590126015402b8a9b025e47c48e681a701e2366c0598121287e341c75389df13fa1c8c40b412f953601f40088a8f012201dc03a807300b2024c02a805713321c7409789691ad623544ee812322a202ec7538aae825701f4048807700ea01cc02c809300aa025c02b858b0a42196c094865713d211c42c189a3153610ec07889990e3a11ec85c8120825301f40088a8f0122024c00491c1044e0efc64780f105464a7c090407d868a2a4c1a88a8b00222a3c0948ac300fa2acc11591f1239a1ce4253832d24960fec35a94b280fb04a45618669068a2a4c1a88a8b00fa2a8c0b283d110862a5a03ec1290cd20d145498351151601f4555833f00222a3c04980970c661a144ce898719f61924727881115362abc38a812b09823a9a094c07d155601dc03a807300b2) (ReplayFast.packedGroup 6 0x48e01f834f14fd040e32c8bb10db640b4401810b23cd026e03a808f14ce00fc53f801314ee0c043844075811e299c0098a7700ea1d8452f407580ea004c53b803f14fe1f1c391827b14e501d604d8a6f01fe298c0138a6b0bc600fc53f807514ae023c533801314ee3b343b18a4e81ff004c39c8a768137004c53b873914c6004c53b808f14ce01d452b809b100e05bc401409b802629dc081845d0cb203fc52f803f14fe048c527834b0135048e32c85970b0601cc8a287dd0452119204dc01314ee00cc01a80c90136105c53986ab0d520f643364103807e29fc0098a770cb203fc52f8033006a26dc2c08597149e0d2c064809b082e23bc53940ff88ae1cfc4db8bb0817b1cfc22b859b01fd01d60478a67002629dc3b08a63011e299c06c801314ee00fc53f80330072297c05e853912fa35ac23c87150e4629cc35582050f8e01d411240d9804e29ac0098a770bc2178c2f68a6f150619644418cf110ae0de469793af0012136c0ce86a4817b004c53b8409082e320c539408f8ac200fc53f824111a2277c40a8a63067e00fc53f801314ee0d3c1a8834514a6293c52b808f05de47c452f9149045e0a92047c561007e29fc12089891ad6004c53b80330072023c1438a73015b1c8c88c408f807e29fc5298729036900fe0568a6f007e32640478a67013300d401c856d262a18f404c403f807e297c303801314ee29bc05e866714ad02f605e8a6311ce00fc52f801314ee00d4562875b149d02f6473801314ee00fc52f873b006600d483e87e914a6293c056851114dd02b601f860714bd00fe01f808f14ce004c53b8033006a00e44b98a6f02522a1c013888518e629ac4e5833f0256293c2b3898d11aa429201fc08f14ce00cc01c8a63007e293c0568a73082e02f453791bd131235ac23c8727105e294a05eca63015a29cc20b808f14ce00d401c800f15064c244bb8c990ace44440958098815b00fc527801314ee052c306409985ce2a1a01fc03f01320d0c52b4099807e0cfc009809914ed00fe0478a6714c6004c53b803f14e602b401980350192047c4738c99237900fe531801314ee00cc01a84170136032452b803f0a2e294a01fca63082e004c53b803300721c9c23c8961190200fc29c408f802629dc0198035007202f4539814b21ca297c06c8a4f011e294c393810314c6105c23c896911aa144461c8a6e8207004c53b814b215d023e06c801314ee052c047820e81b3004c0308a76817b052c05e835914ae004c53b8061149e1cbc62c90ad0b2a298c5378c85041902f60098a770e5e330c05e8a6b10fe009c007945c817b004c53b91910b2a29bc3978ce1149e330c5318033006a02f44c088d501b2295c064811f068e266c52940d9802605cc53b40bd802629dc83f80ad82e6295a009c01301b2040c53380ad017a29cc38c871b14be34fc52940bd8206299c00980d9015a02f452f87211a9a294a056c037006653a44de8915025e29cc056812329d204bc53989bb18aa004c06c810314ce00cc01c835d198220b4531911914bd02b6a74812f14e626ec62a810314ce004c06c80330072295c0568d3f06c6297c660911914c502b60098a5729d204bc53989b51a1e03640818a670dd60d6468e80ad198216640f18a631852297a097c9bd122a040c533801301b21bac01b8033025e295c42f8a53029209240f180ad99b20d6466080ac829303640818a670026217c19f88270da220a2097c9bb1a0e04bc531801301b2040c5338033006a42cc6a68a4f2952294a097c01301b2040c83b8a6680cf384c3eb40138292293c53f8013150e009c535810314ce019c1a28a5702ca0f444218a5a80cf05245278a7f00262a1c01b8039025e3b44539881513ba2fbc129810314ce0d6c033867d14be1c74a74414994fe0d4409e812f14dd04f6019803503760522097c10314ce29fc0098a871daa29fc0098a87004e29ac0818a6707b20f5c3eb800917fa074a009c013025e297a009c10314ce004c09e92ef03d504f60818a67002607cc4018245027a294a122c35b05f507ce009810314ce166c09e8a5306b6123a09ec34f0495004e527801314a60d4c1254013949e004c52b834b006e00cc01a80391da2377453989dd13be35ac5f78d0719fe047c53d80c90e8a1ab43c58a631e36297c78f871d1039004e73189df1a0e0d4401b8033006a00e4768811f002629ca06cc1f315062204136814b14fe09a4529871f0206299c1228a5703e62a0c1278a7304b60bbc01b803300722a1c06c8a5b0756204c4ee8cab17de078c67f813d14f503661368a87049e29cc1228a5705de040c53381f315060dac41c8a7b0d5a2ea404e88030fce07fc06c426d83e6223c54142698206299c1228a57049e29cc0f98a8304d2293c75380bb0296096c53f8033006a047c68389df1cc509a6753835505f6200c54680d484b729fc19f8351069e293c52982fb1d4e035435785aa849f052c53f8037007210f20f9c1f3004e093a129ca530e3e53a2122c245150e009c535888103a509160a58a7f006e00e41a2824514de223c1298a7b11ee33fa129c039006e052c53f83451da229cc356810314ce2a0c41b8a5b1d72093e41a8a6a848b052c01c803714fe0d147688a73020609145318fa7049e1d1441c8a7b17523c7c21380dc849f052c53f8a5304971c7c40989dd17de))) (q (q (ReplayFast.packedGroup 6 0x1a4467a8008850f1d0c896426f8a0e2c4a136c3eb04d30a6c09e425b8b4e157a12bc6bb0eed094e35786b101a9092617b82490011093e3cf86e88497291451a87af1471030612580c10a46300425c86b922d23bdc1419331056e4942125c0c10036056404382f704930f3c0e5424382b2021c90a8383039605341de40c182b2030497c8113079e48520ebcb951706310c5c540c18182044c29181ab035227d412091688183148c0898089018206ac4fa9169097a01b40ac83890522075c723852302b24a942ae81a90356090c189833a8487148c0ac92a50aaa15740d481ab022a04dc19d424182b20e0c90a84b10dfa0534038422f8a62056c2ee422981ba07ec1008357296640ca107d33d171d08365b28dcb165d08261cd8ed281eb048404c401381fe0262003c013000e03d20f9c013000e25220f5c00700261a9a0efc013000e1f82001c0070005074e00388fe836b001c858419d800e004c7b8416f800e004c6fa414b800e285a0a4c013000e1ed209ec007074904be00386008257001c5094129800e42ea093c013000e43aa092c013000e44fa091c013113904860098bc4823f004c0038bac8207004c00388cc81ff001c00988c881b3004c00388a480f3004c003807881a3001c45140ad800e231202ec00700b9028e00388c08137001c44d4099800e379a047c5b1191501d661190a715e101ce26284d3062d01ae400922505d900fe19c898b066900e61d59217086500de3a88498806b2c948428b188067028c3ec401380d600fc53f8013101600cc1a7834506a2294c52b80fd149d00ce009803f14fe01ac04c8fa6802700cc543801314ee01ac01f8a7f006e293c01a833f069e0d145298a5704560bbc3fa8c8f24b645240fb8009296603fc12b4035806a026c5334037806a299c01f8a7f06a2026201ac033150e00fc53f803514de00dc5278351027900de0098a7700d616448508e8300e500d60198a87002629dc0358659195e268c89d810b1d1e0022019c06b007e29fc0198035007201d4529834f015a299c7d3803714de162c0478a4f01a2297c3948d09103602ec4ee8d6b1dda0b62068c01314ee152c0f5408f80d6162c32d8a53002629dc456808f020a11746b986ab01ba0cf4396866c806f00fc53f807514a60d3c01b813d149d00de01f8a7f00d602b47d38a6700ea294c1a7801314ee00cc01c808f21ee1aac52f8eb301a200da056c075015a294a068c9dd03c635ac16c84090e5a1b92056c03f14fe0d3c04dc03f14fe026601a8039251d00de01f8a7f006e00cc3948d411d65023e035803f14fe00dc0198a7323ea1c944ee8cd5239e092452b81e30fe901d603a801314ee1aac035883d03d64fbc52d4075807e29fc035808f00ea299c4568a4f06a204f453792a303d501d601c8a7300ea297c01f8a7f0e4620444ea8c992375023e539801314ee023c8e68a570132293c1ad910b05ee082204cc03f14fe29cc03a8a5f0e460d1440989df1a0e275464c89dd1ad601ac0198035007204f45378479023e102405d809914ce3e545359285024d0266035837f024d023e01f8a7f00ea297c391801314ee023c52783510132117422f810b0212002435b86c2813300fc53f80d114cd023e035803f14fe00cc01a8039020a299c40889dd13aa35ac64c847908f602642b68f9508121424537863114d6168c30286a1024a157a03ac01314ee08ac39f810d00ea023c22a8451013602b4527835b06be52cc35b8a9c815b299c01f8a7f00d600cc01a803906a204f453788150b3e27544ef8c991a0e3e5408f8a6b0176474a04dc07514ce004c53b810d007e29fc0358033006a00e48e6910b14ae0cfc1ad8a4f027a377441d8a6f13aa277c535859f1932341c302856d023e048431880bb035a11fc350408f802629dc39f822b0e1e1acc41c8a7a80eb004c53b873f045601ac62e8457015a3132035c03f14fe004c53b8033006a298c0358a5300ea293c1a8881513ba27544ef8d6b1932341c120811f013602ec52b822b1d4e4734539810b011e297c3489188815b39b44f7407580ea01ac5298a63002629dc4ee89d51ad6326412080bd14be023c53987330ec5023e01f8a7f006600e4056407580d6294c01f8a7f002629dc39c807514be2054408833f0e4629cc35583450d9a295a03ac06b14a600fc53f8815002629dc39c803f14fe0d1452b822b239a386478a943280d700fc53f8123140a023c01f8a7f00ea1c94539872914be1c540098a771932090422b8e6d00d5023e01f8a7f00ea1c543948a5f024608dc0098a77149e013c09e8e6314de275428e8c990482115c2c984a080eb00fc53f81b5007e29fc1a7803f14fe205c03a8a87002629dc01b803313ba335412481e3011e295c8e79179024d026e01980352251023e03a8a87041200cc01b89dd19aa09240f189df1a0e01d45438035011e0594527811f01764a9c093408f802629dc1e683cf0012117c3488e6f1382200c2c4866103d501d603a8a53011e299c01f8a7f002629dc091809b14be036453991f500ea294c0478a67002629dc04d8a5f13be341c39b801314ee040c5378457006600d4736824303bd036622b86ab22ba1cc43ed870f23fa28b204dc08f14ce01d4529809b14ae048c53180d9007e29fc0098a77006e00cc3948eb31956275c0f18c810a722fa42048f8914e5) (ReplayFast.packedGroup 6 0xd14582443f84be2b4a1c0c38107120ebc4d2417586d605d2219c3f11af22da2215cb1b02eb20dc5b581750c62106c16c40bd817a2d920bacb1b106e2dac41e8b6d00d7220403588770f821f2a035c3f116d2220430e8b610836087443984f708562c149448c6305de2d0481181750bc22d8c6eb8ad306ae21543fd806b0e2a1d446cc8f24885708741df83f116d2220458d8345071a35e44f088af07ca0b7c13c878d10822d9a20dcc0517fa0872207c3d108360f4433b840f041f0f44107441b90ee2204083440f980a041a1fac3f116d21c9438b8aed0dfe2d920dfc1bf1f9d0f2e1f8881516d10d8e2fe8345121220542658ab886b30bc443083d106aa2e6419a8f6704d6084c7c18b8b004e2d921a9c6ab06b20d4c086880c86bb18c481d8ef713c50d6639886ab085a0d6417782f921190d66355880d06a71df42168bf50e62363c1a9896d1b0a148c3558d390f3a1efc083433386662a721a9c42d01d607fc6c742ed81d60bb2167c113059d0c9e03c83ca864b0bbc5f340fb8b4e03ea16ac42f08550b261318b25004e210c5b442798fd62ff2131cfaf1f4908b61ea83d300121f343c68bfd09fa1dd41b78858841f1f342a6847d034a0bdc4378be1067905d63ce887721161d14035403987560bc42198039279e05ec0e881748083408c013804107560bc45ea843310aa00e49e7836129c50736576802715f506fe4228e1b200222243e083f4837b094c94b417380f2247a0a0c55d017612ca099c67d048a200a096c717053e0a647384045808a1dd208cc83915e9044635b86b501aa09e205ac1bf02020502055ce1f038a1f5c16440779d061f5a031c8031751010e007802d805a08b4021802d172e0c9ca358e0705ee288c060852317ae184477b85b122e62f3c141841a808b12dc00440438086018c57c4043808a010c28b848480c700b45cb86671622010c5c0804515be25cc5bb861f164e0bdc1938e070a462f9a022c4f900890186096880c808b419c030806305ee01142918d3d0fd216a40168b970e9a351441c8b8f1fce45cc1924063805a22449ac4061805a07347814043805a08b44ad802d172e010c022852300c20bdc5d4934080c300b4a2e4045805a01845cb4043805a010c0228adf0e824c945bb80b5169a16d46a48b11216e018c24a40458e821fa40224061907601da022c02d0459010e0218173008a02ac56f8b110d561d046508b7700c2018c2c7840f0535018e0168b97041e2d32030c02d0e8232840228adf008605cc5888b77037a01845a68495216d0186021804501561d043558d630b1e1b5422e82d4808b0184021c74123162b7c3a08ca1016a251c022804306a6330a022c741016a2cec0888af917121c840168b97008a163c2908d49107a2c9c4269340808b1d046508b77005a06f40888af9069a02d459d8045169a125476c90b7133a2c44177811906b2018a088c74119422ddc016843f15be266c1ae8cc3169a098c24a81bd1db242dc4ce8b1112f6257a05ac02d045a02d42cc87470a422e7c19340b5826602d41b1835916220d74016811115be2d343038b77264a42dc1c9849510fe2c9a1b1c02d0266044456f8b9714f241545a68b77264a05cc58890b7092a083e43f9101117d04ce3a3846d022200b45cb8b77128e0d8c2d28263169a119c099899d12f614e441c8409041d0d8e016932516ee044456f8747232e35248558b1106c6098c5a690b70267178424a85a5026511467539032805b1144016888716ee009c22a8adf08ae16642d28953092a2d3485b88c31621115e2288f0e88ab2b3c01644518e9a00b21afc3d1196500b67c38af9005a221c59d845116ba009c4a984551712504c390898917de3afc1af87ad18ad115644387c7103e0dcc1af402d910e11445ae802712a6221438a873517124a4c79a87ad182200b40194451910a11443e687cf0fae1a0a228c885038a24e2225c885199510f601383d305121f943ba84d30c550fde35783f70dc1106e3ba815b096e10460e08008862f2cc45368b7085b3414449b427f85b202ec40385490dce21740f1838b0323064440941638c422ffc3078fd502c609fa07dc42d1e36201c07d42818c422ffc3078281062d0d261a481ef192647d2202c35b29660ce2201c71723b90c8e0268361064627b21ffd2391025067e81a847d086a067c0a043fb8ea227aa1fac9c31c35084635d821087e30c9c0078b6b00ee22143e08877106e0f4445f4391910a0dac016839080ef01dc70d43d994aa337a1d2c83100190e4645f8e7910f221d2016c3d110ee141475f802d0352274a1bfc87710da1dc203bc80f00ed0dee06c889686f311d408943738116021c21a403f85f200fa1b3c0dd021240ca1b1c42d093e128c27a86751eae377a1afc8851822198c27b91fe826710b453291850e8e3d5c2af877d02650d4e1a9842713b50d4e29089db22de252a1a5c62117fe214c6c041958e96188c6668194868f03ac2ae4189831203aa1a0c52123410c8607f90be863b01bc30d430f83ee4f2217fc2ef13c90bee1e88df31a650bb6040855885cf213ca378a2685b3157c2ad8bff1ea603aa09fc0e306c2169c02689791dea04fa15ac6210f4610a49a842ad901603f201dc0eb0a4208c401d424f885e093a099c133009d0a963a28355128108761eb821c854710dc373429b9ac6)) (q (ReplayFast.packedGroup 6 0x2bb42968b62812f2d9406781bf108a0e8424a85e1073a03f41f88b69102a275c68c83070176275464c89dd17de313c04b8b5108862cbc2c6868c819f211470d90010f8240040df88450742125400b83f116d203f440a89e1115e275464c839d0602386c7e783bb0796033c1f69243077e0afc07f81930ad20bdc89b8b511522098c1f981c1056e0ef47f3814e819f28a40df8b61074217e42fd83bb031e028c46d83cb0bea0e7407e83f116d220544eb8d19060e275464c88451c363f3c0d981bb01fe033c15d913316a21f5c89b418f837e21141d08495004217841ce80fd07e22da45b0881513ae346418380bb13c222bc4ea8c9919523f3c0c788cf1c062d8c57681bb0a5a2b4c1a0855d16a2109c504820c879706fc5b083a10bf217ec2fa8845092a17841ce80fd07e22da440a89d71a320c1c05d89e1115e275464c8ca91452235c04c8e0303762b4c067834122662d421ddc8451c363f3c3189136874311b418083f116d203f440a89d7198a0e843bd83f308a22cbc4ea8c99108a386c7e7883107760f2c89b4475908a386c89b8fce88db211470d87c1200111464228e1b1f9e0f4418083f116d203f440a89d7198a0e843bd83f3108a386c800845116a21f5c7774451a0020fc45b481bf16c203f440a89d7198a0e84235839d19520a8468c830713be26844ea8c99108a114470d41f38cfe159427381f288a33bbc318867f0aca131c70e43f3908a386c80083f31f9d07a635d889e80571c5c1a2802b03d224bc78c91a5173a132c0da429185ee34f45f386b70d6a0a4408491c9067910e61f88b691022393c38a80bf16c909761778ded04ba17521f0c35705de37b412e843880ab201c2a9842f00a9094e35886ab04a652cc1ab845080d706cc0cb83e6808306fc4408041083618c4035424d97d2039c02483e1049911a604086b91ce5008601080ea88cf01bc5ff80eb085e119642e838b192d10f6357865e8857426c0b7422d8f822204116887687e7022c14483d319ee1dd43b98ee71d350f2e375846b0c621f5c1068b5087772db403b8b6487030fc45b482210e2e2bb45b186ad07e50d8e35d86b90ede13f427d854510950be68828ad285a727fc43887d7051210f43f28c7a84c70cc489b82890fad008600b8107002e2d9c010883916d9058e3118162804322045db82630855005e010801702ea0f4458d40218042386a039c0fd0795008616c828b002e1aec1e785b1122d005e00b8eef1c3600841f88b6905a62d940398e4f16c5008601082f916da0fc45b482d316ca01cc5b187170d7627745f7878d0ee620f43d68b1b0de20bf41c091c480430be4145802085f322043d4842a80e710ac03987c1196501ce35d801b20a22c6c659828b1ef61bf40bc8795077601cc037842f03fe3c7c3f3829d0779005e2158f7b0dfa06940bc801685a701dc70d82d3077e0fc45b481bf16da1aec17c881513aa31e464c801b20963e9c8c9856510d610ec3d68e6e85f30fc45b481bf00360cfc17c823120960ce454e8fa7232603c438a8f8085a71aec00d82f91eca08c40788335067e0b4c5b58837163632cc145846485a70fc45b481bf20963e9c8c991da80ef0b4c318807716a20fc45b4846916d603f440a89d51932279c169863100ee2d441f88b6908d211b4582836316d60e742338b1b07a20bdc07e8f65067a03ac1158aed1d76430c5b1436387e206fc5b58b6901fa20544ef89a113aa32644eb8cc519022d845148b41092a392464283630ad243a41d08573048e03e415088df013111b62338b1b07a20bdc1f88b69037e0b4c03b846916d603f440a89d519322d443188b6108da12542b48dd701e22fe4569446d88ce2c6c1e882f708da2d9c35987d1196624d2236c46910662daa233c46708d311a44408cca88d30b4c31883d100d50b4e1698b1b1032119e41b8b6a88cb4b1c90643fb85de1acc6b0880304620a2c3e98a36832f064c0cb8568837f06fc1fd8b6d02ea2c6c4448ba286b34a245b5434787561f2a0ffce93085e1b9c0ff8315068d06fe0df835888ab035c040836886b32dac1ac8b6d107a11521acc88904d60d64707445f85121ab45e9445786ae33a407492a688ab341458d435986b20fee81e8d051c0d0eeea788a4886b327c45b6432385b60bb60d585050011024e07e83f1102e2da2029c2890506024c00484ab1156014a152c4db099d08861f88b690e521c7c3928b2f16ca0d4c5b141bd81d6333c17640fd908a00cc22a833f07e22da411080fd16c608141a88ad3037a1d1436640fd87e22da422b845501fa088419f83f116d20fec5978723102227745f7835910622db2110c3f104422da207ec3f116d203f4110c34f15d903f622a82a516c608141f88b6901fa2d044228495067e0bbc75380bb06a22b4c0de82210e2a35c2152c455067e21141f88b690d7e0a9438a87230e2e2cbc5b282ef07ea05c48f891cd045648cc0d383331e2a1894004831b1d0a2e641dd42a587e22da44228455067e20444ea8c9906a220dc5698b1b05de386c1e88d9102ca0cdc31889e716a103f622a82ef07e22da41918b2f067e21141528b630aae1c8c4ee883317de2d9c37f8b6506a22b4c071923513f603f415981e3173a1024946855d16a23a1c22286f51b86386a191c45507e22da4191845786a22b4a191c5a7064604fa22ac3f116d2) (q (ReplayFast.packedGroup 6 0xf3419b833d24f208cc1688a3702ea49dc2c14175801e19c42c587f906d1053e5cb852115c2164468282f7214222b40828d3d0a0210040a180d70172467c0aa867082870bdc0ed83ef0679044640a800c81fb009c020404390120442007c00f117e20dc02140bd83a20a3a056c4bb1256134c2ae40a1830e0ef204bc52105ee3f9c6d38108805b20ec00b400f801e00b41d283d108960e42049c40909c500e645f8b24801b00345ca40218506024a00bc041052a0fc45b48039160a05d458d802116c6025c145801716d61e4c356843313ae34641a280a107163f5418288a908ce078c4b78dfd09ba4ed47f58fd08143010414a8039160a05d458d802116c6025c141801716d61e4c356843313ae320462991590bc22ffc5a08a070a72295420487450dc1025e00b8b6b00820a543c986ad00722c1421989d71a320fc45b483450eee1dcc27f892b1bfa1b840f18305071601e63f38c5280430fc45b48039160a005c5b5843313ae34640558079165e010414a8c81037e2d840ba8b1b0f1a028425f90471faa2d0442e85e117fe0a0c04b8021008206fc5b083f116d216342d3903b1bae2b4a010c039160a005c5b583f116d20d140108041052a1e341ff852707022d9204bc041052a00e4582817516360a0c00b8b6b0f1a078c0f7809681570d1492340a180f22cbc0df8b6107e22da401c8b05068a005c21989d71a32277c4d089e1115e01045b6808d1072341c4ea8c99190228a40da8099015a01744dc891f12ea265457680a101fa2b4c05580bd07920f7407f81331e9a2d4207ec1bb0296180c07340bd837e2d841f88b6900722c141a2843313ae34644ef89a113c222bc0208b6d011a28a404c8b2f015602f4067853d01fd02f60208b6d00722c1421989d5193231e40df8b610c8221ac49187b9017a2d42055c041052a2db401c8b050866275463c81bf0dfe04cc5b2903b1b6d0286576875100722c1421989e1115e275c68c83f116d20d140df8b61060a0b940f181bb15a6013405083e505be0d6c13840a1837e2d840dd8ad30366010414a8b6d00722c1421989dd17de0f1c37f83f5026603fc5b28d7f16a102361cd8209060e219c8d2407980822db441c8295002e2dac01c8b050866278445789df1342275c6408d0f07e22da40df8b61068a28a40398b4100421e340468409082a11945ff80a1052e01e2050c041052a0fc45b481bf16c200e458281751636005c5b58a290866275c6878c8116da20e40398b41068a00843d4878d011a10242328bff0506214c3918e711372078c04bcaed01270bac15c408d808206fc1f8801714522da45b08039160a10cc4eb8d0f190227746b58b6d107201cc5a0872313c222bc4ef89a1068a1b2c36381f100f238cc286846f07d219fc23b8ad316a210ec2c8858680f306d43c48209037227141e483c7130601e2039ce49208e375474582a1036901060df8b6102ea2c6c00b8b6b110202ac116840e80730104039801716d606fc4408dff204600e43e5404187e22da40df8b6100e62d0400b8b6b05b20a545b6878d1a8e178402083ab05e20c6c19f881513ae320429c89e1115e277c4d08e5720a20c04514835506ae2bb456981bb018e375c3438867098646cc13483e680830fc45b481bf00e62d0400b8b6b0176010416c829505e20eac3c68d470bc2061472b853b0c4e0cfc1a78c8109ba2bb44eb8da908722d8a020c0bb0082178400b8b6b1772005c5b583ab0f9601de4408dfe80830fc45b480731682005c5b58e5706a201045694073802e2dac9448077002e2dac0398bff05b20a5402f8283116501de00b8b6b00e62ffc14b86211bda154c5b186230bc200841f88b69037e2d84514807705b20a5417892a721c6385c1418a270636078c10081a30032292419f8aed0b621acc8fa87251df22d944eb89dd13aa277c25d8d0f19aa2fbc64c89a106c61b240468b51207607ca03bc01706b101ce00b8b6b00e6351c94482d880e7005c5b592890f1a0a5202cc55d00b210bc36f81e6802f211470d90010f8201cc7e78097160a211470d900107e22da40df8b61002e0f5477786311bae10fa039c07716ca3f3c04b8b0505e2400442281bf07e22da42f08495108e01cc01089d71fce3cbc687897f16c6238c77d40179f9e025c58288451c3640040df8b6107e22da40508b41002e2aa41e9887d0c6210d46eb82d305f1005e7e78097160a0bc48008fe70042389c79788451c36022c23a86310fae2d440df8b6107e22da46eb8ad300ee2d945b187170126277c4d089d51932400400b8021012e2c147e782f1108a1a040d6820d0b4e25e43ae8143063a082c52e40cf81363902066d1371c35028605080cf001102860df8b6101fa0fc45b4881513be26844eb8cc51902395c7e78097160a0bc44228e1b200228a414483d308be2f4c43e8cb316c61ae4318839f208e02848d28dd7019a028a067c3f116d206fc5b080fd102a275c640853913be26844ea8c99198a395c03b8b65108a386c7e784e5019e2d4489b86310cfe372c2648f5500460e7c20e40cf908a386c7e7866b226d01de42280771c35025e4228e1b00ee033c0df8845074212542f0839d01fa0fc45b48b61102a275c68c83070176277c4d089d5193227745f78b65029e313c04b8b5109d613c434281bb06822b4a0a7c3f116d21c741108717165e) (ReplayFast.packedGroup 6 0x2b424a881111e21702022c00f000a005c41a8b93003a2e0401980150036012c3598b890d7200dc5ae80450c6204842b4404b8ee6014c3b84045806e069400280331c36011402b8434808b00540028033022603c401b801b1c36022c27e84f702be1dd41be803d866e0cf411a8c7504aa1ffa01bc005019a00ca011c00f002e20d440a8b92803b00140198e1b226e0014019801b0d5a1dcc3b884fd1256007417886e70dc21d1452a401d801e001470d803300361ab43b982890fae09ac3b884fd086a0f54495847d178e18c400b8835002a014c5c983830716007458883a91d26398437384d3040a0c5418881ff092a375c1bf8adf0e861a7200ec00f002e20d45c98345179632a200dc78b001e1e3c5e78005002e20d45c0877b002a2e4c0198e1b05ee0f4489b89c710ee2f1c3f7801d1712008c0798a910166393c1ad89d5066e3264078801a8047003c17b8b9302d23a4c699833104c605dc144831b046a0d5c17d401d801e001470d8033226e0bdc00b883517261acc67a81c70d2605a41398e931c8d006e98a8b5c802b0014019835f1c350016013945d000a0054089815b05161aec00d877912162f4a00dc02728ba00140ac85b0802b009ca2e800502b2054c25c852f002a175c2d886b92a16241a00ac02728ba00140a985c7179e16e2002c02728ba0bdc00a8027003a006c418800d0a5e12e42ee804b170628443e486310d7251741c48383051219bc00287ed080e1dc45af843b0f5a1efc79a8b8a802b009c00e801b1062003429784b90bba012c5c18a110bc21f2435c945d064606ac3bc8a8505122d3c00a89ab1e490076013945d022600dc01e8383070e1e44141853114160114011801c808b14c40d581a70bbe374c05c4023804e5174089803d070e0a0c3c8853114164edc5e38ef70bc20e0c0ee8831001a012c5a78b831422204479289d713be105c20c8c81198a268429d839f017602e40d3800909ca12dc1b68022807b003c01b802728ba00f41d38e93075212c4108822f000a4edc26c826111261acc4e7403d804e517401b808f004e5174089803d0dba24140e08009035606a4121403d8a62009c01e883128ba00dc022838b02260284002807b050602ec3ba80b9096e4b1c2084045804e00f4418800d28ce009c01e8831001a00dca2e85bf074e3a4c1d484b104220d3c1a8822f039a2b849db84d904c252cc0c2403d801e00dc013945d02262e4c0228351068a2b7c588808f007a14c45124045801e009c5c9803728ba044c0228e93075212c47218211045e2d3429885e10bbe007472b81a90d15011601b802728ba044c0e0808f0a6200f405c818303322b1c1b783cf008900f6013945d006e023c0e0803d00120074482408f983a242c37e4037804e51740898037096e1da43b6875f07124da40e1407b804e00340258b13170628448ee4037804e517401b85df0bb614c41458257000a1e4201bc00f004e5174089807b0a0a2434298822f0bc24edc77b832307120e0c14487ed0ba611f405c80bb006e20c45a78fc50a66395a03dc283242a0e1c16d82b70eee201c17685de803712e4297801b0bb90076007802728ba006c089807b19e62f3c0ad814d00120a240d78d7b003a0b343fe87ff0d32224a03dd45d030e05ec1bb8791029a002200dc02728ba1ae425c808f001e05d45ae852f09721ae4013945d17261f24318801b03560bdc1c1866f080e10ec842834f01822be200dc7c90036009ca2e807b2a164edc06a843480f715349db944300f60a0c15b82db070905d6013945d02ea1f240e087ec82eb12e435c802728ba023e0a98159011d0356013814c806f003c5a68b93017614ec64089d71cae00dc06a835115bd00de0078b93162241b401b903e82cf14c42f08f250a76102405d81670f92044c05c41678a6218c42e28565087609941bc80b8829b003c70d853128ba2e5c9a38b931482022c27287c3177e12dc0ba8905029a2e042ef8b5d0bc23d3c57c86310ca22ddc40889d713aa277c6878c81193226842b4867f01e2063c3c3945f150a059c3bd8b4d1ce237543fb81ed019d063e0078b9310121ae405c80bb0a760d245a68081162105365cb9347006f386ca2e80c10b6203cc00484b7183a14c40c780370ca2177a01bc00f28ba386c06085b101e6002425b8c1d031e24140ba8b5d17261bfc5c48bbf17021c5c17b9325029a393c21d929313ae275428a8d0f19323ec42b480f1030a517c542877b140200da0c2c00f1c3614c4a2e82f709aa1ae405c8893030a2f3c3fd418f82a6460c0ad41758a621fb466990d50d72056a0a6c00f17262d74992856502433abc72740c1801e1bfc5c482f71726021c1e780c102b231fc1c186fd242a18c432a81a90fda14c4120814d16ba45a45e7807109ba136401b90850aca0cfc4c4833b20de2fbc10987710f5a1be201bc00f0a62135421d929304ca00dc24e80b9026a16da079c289079a4eaa059c00f17262b7c1a88b5d1482009c02080b316ee251c4a988151bae27544ef89e10bd2179464c89a1115e24042b48f4d0bd61a14079843b02ea2e246e58447019e143c701897101fe048410c8275118d05d63e3844c8167009c02b80b282ab08ac08686ab0d8102c6013879d110203ec5e88bd51bd2061c40486b10c4e02c45d08f4a8287148469e82f7028602e40ad81550012))))) (q (q (q (ReplayFast.packedGroup 6 0x10c084808484d306940b042658082502c00b4263a1823c4ca45821084c334f435b86b501ad09762d38cfc84af004c1f342558d6e25920e5c1cb06e60842129c8390019090e17b83ab13c9004e0dc81b30025090641e800c847f003411dc83900f908d6229858880871adc35a82ef06ae52cc8858042845f0ca418c40679102019c20d419f81fa007441f8b0c82e34b8495a40438d56010a05fc73705de055419c83351e2a067c0d386ab0d6a189400483b706360f340b880bf0f464d9a0aac6b704621b0205fc3550dfe05540b88e8500e21eac1d980be822f1c8c08b422d865a0b5c0b2422180de264202cc69500b1067e195819e82f71abc0bd421f8b7e19c200cc5bf003108762df84ba82c316fc0b040178bba005a108c5d9002d08369e8801682b7056c00b415182a2005a105c615002d07fe2e3801682a7054c00b415982b2005a0fcc5cf002d07ce2e5801683db172400b41dd8c1e005a0edc4ad002d075e309801683a7199400b41cd8c12005a0e1c4b7002d06fe3308016836312e400b41af8962005a0d5c531002d06a629480168007148c00b40018002000a076c52501d900c63a2803080b3154c02c419f865e0cca0cdc7171ce1066606e8404831f03742d9418d86ae08ea003c21f000d009601281d2830f01bc70b4185a6ae00320c0c35704b905ee1798252813b1ab404e417785ee28da0bac6ab0aa102561ad809482cf18848f9416385fa058a086ca1100190406165808e81a7519c00640b5a0ea01f2058d025001902be501808a812b04141228803016901062eb8016805b176c00b4015868a410419f8351159200b458180410162025457f804d002a043439f910b047e02ba04ac02d1606010404a402d86a22b24820813315fe034c8208213067e0d445648105048a200c05a84e90e3a00b421d8e5b1e1900b68208227020a09144018589250e1fb4016946681a70cfc820835115920414122880315fe053419d82f701ba034c080808304de0f5c92a410181ba0bdc404833f20820d445648105048a200c05a845902d60874a338839161a300c80940d3867e41041a88ac9020a091440180b509d21c743d683230b1210ec78b40b58456442c19d880901ba117491483230b1102568208561012a02c43bf8b0b016a27542ab8b090d2209ea05ad041067e32642b28569087603c419d910b05ee0374248826f0fb649ca020c561012a410411584e900821dfc57f4041a08208ac02040b1868a0d445648101067e493c19d8345079e09ba020c351002a2b22013c5df002d005682087511c320134274833f000a009c00a80b50a3a396444791470a0614043fd908b051a1a7c3c68a46802b0cfc820800509d2009c0209467009a1d445838133111a2c0c0cf826f016200cc4eb89d513be320464c89a110722c343c680d31602059c00a84a301121f0c20f918d03d252ca0b3c5090a320fa47ea8e3681a714d441d85650362005c21d85e103362a82058c0d310722c32020c7511c3201340c68133033e106a013d041009a1d4419f85ad0b36169c5838b031602059c5898027008202c42f183030065059e43083e30b362c0c2d38b010b5a025482087511c320cfc28380d3161200cc38b883b13ae275400b8c81193215a407881750d761ae40ad8167059d05d617b878d28be00241e7833681a71e3402687510d5a25bc78f88a903f210847ea8031296621740698181027505a62818a990fbe0b6c19e415f8b1213d46c18462829b04141ad8338828b202435b82330d6a03ca090c6af0d620422083c1bb06a21a1420583ec81e7042419e400f801e115206ac00f0591033600781d68183003c3814085801e021201ac00f006902ce00793f6815b003c29540a9801e0da2050c00f15ed023e0078b748117003c51e407d801e2e3203dc00f0b7501de0078b5a80af003c2de4053801e2c3a025c00f15b901160078b7e807b003c3aa40378d6617fa00ec01d000900ce40a8e4f068a2c22011c29f036900763c68bd51102416403b878d045a1f040138187076a0abc15482791d021ae46d58ef880371c8c6e840158ea23852002c005020e009c9af4005800a386c3e0800f000a005c41a8b93003600745c080230d721dc41fe80150e2a1c5c7f08b88802b003c0028017106a2e4c408800f13ae346401b80051c3600cc00d80230d721dcc14487d704d61dc427e8435095e0ff400b8835003a2e045c9801517121c2c17b8e4707163a4c58883450e72356c1824015806e006c0028e1b0066008c35c877305121f5c1358017106a1dc427e843507aa11f400a86eb05ee0cf403e80b30469008e0078045006e18c40028017106a00745c0801b002a2e4c0198e1b02264acc3eb8b5d0046057c3b88b89100e393c4ea8c990ad203c405c83d11a660cdc18981988047001470d8033003600dc02281130096005c41a92b30fae2d741358bc70c6200745c080150ede13f449584bb086a11f426982a507aa391c01189d5193200f40078b93002e17ac21d81130e160cdc63a8ee706ae2be439b831315be1c0c24a8a508047003c0028017106a2e4c00e8b810036204472780230aae3d3c5c4833f02e22cea025d2b307121dd41ea8a0e808b003c01b8631000a005c41a801d1702006c00a8b930066386c0a2804b100e1ae435980a917121c5c022866b0fae19641448775094a) (ReplayFast.packedGroup 6 0x45cc7f3897f101a042401b80b880b300641d58ded07620bbc00387cb0a4220343d18621035e1aec7f380410212074c13a80510d364752003d0db003237b431083ab071601f401f807b037a072402c881513aa326403080e510762ca459e8b5f16f20f0431985eb262a469c220800680c3278445780e5107649041f340598c42000c02780770ab1013e00180610ab1006617f928900fa013c30c8553003206245ff93010926213c140862303ba178402c81430111013e5ee8019a5120bfc02c801921b6013c0ee8bff031202dc2c6855b083e0bcc18f81fb021231242c180b908a6069410f40b7809e2ffc0ee85e121b61dac09d807c809f016400c90db030e1dac03e803f10b621741dc93230ef61fcc3d282ef063e0c6c1aa87671dc2075402784090e1a20ec0bf404f809e157424e8fa7232610ec38685651d5e02da0c3c05900321dac03e800310b6217404085590aba1dec3f787e30812107c24082f3063e078c0b0815103ee073c3888f5b02fe39c499b4161802e4304108401982c2099c1778521003220320b0c07d21b61dac13385e103ba2ffc09dd301011320ec043cb7917062b8457d817514a1020651f885c80c3000c13282630aa9016617f806100b22ffc3cd82810312188c0ee8081010e0bbc18f89351fce0a9c08480b9027600de13481610b12022401b413b85de02440bb836300a1021e5ff879b0aa60624310861900f6156c8af91ab26624964722408180c201645ff879b0502062423440758d7216c46458e81096a09f40044061a5120bfc02c855303121884030915f034d018602c861900fa154c5ff930100ea0bbc0c4862303ba1784040855b063e01ec0fd87cb1a7a061c043806105de0c7c0fd8d3d030e438c04386b528ea0f348f485890c62017c41d81988103016430c855317fe4c040c481dd0bc204ec0ed801980321f2a02fcb7310722de200cc54f05de062431181dd02c6017c0408319080211c42c2886f0656006467741db80b206240d3cd3d0f9504ee01f807d00ea206c4ef89a113ba2fbc4c7813b02ea1a0441f8ea88333253c57041758c6618dc5af413b890e0c5a030c0190d790166177885d00b21484030817480b3217402c82ff21b6088409d413981c6168c2be81390abd01661ef8058827701ec09d417f970611845c541758a4208842ae407d80fa4a241d581748143038c0504175848200e20a1c2ef0b1a3f9c4bf84310212114c0a180b904d2160a03ec07d25121e34006885d027f20ec0ee40559bda0eac34a87a7085e0154151855c80fb01f49448252827703042ac813987f2287a03bc1af04c900fe944803f027101462d88ef8807f00fc03b94c700a201b451f84cc827300fc03b835101cb2b2c41e8ae080ef014431090db05de0cfc3fa80e305fe039403b81f70aba108ca5980b902fe04ec128819881cb00fc121928901660d3ca7540b3869e2bea050c42904b5014601f82ef067e37b417f831b063203940388201298d00fe01f828d00960d340508ea7040a24b424b80e51f7637b201fc051007e02841a6804b0fea038c17f85a7056637b45ff848c807f0cfc0289289001a3a8c5ff813f05de01dc05980e500e2059c01f80811076076c15a40b3863615742148dec80a34a2402840778a4203ac156803f844600fa028c2ef067e02cc03b85210272203402880a102ea22ec1a68105009501460ee852105de0cfc9488051059a0eac6f681a70aba0c3c8d584230212010419c822704e9069e177843704ca069c0ed8080859b0bbc19f831b04cf2174110c0e5147d04e629082ef067e04e407280e3009601441a680a11d462ffc11083ab099a3f7c18c895505b2484c04380188443003409c80e50442255411d42218272038c025834d01420034177833f086e069c04088391fce01f20d3c22310920ce413381a7059a0f6a09cc52105de0cfc6b4831b05660eac6f683b317fe0d042ac855d0096108c1a680a1061e2474084854302c202e2059c00d1076158419f822101c6012c1a680a121b6038c00181dd00f602cc8d58265002e545c09c8d468443000c0ee8561001a0bbc19f831b044215642ae83ab1bda46ac26f80170082215c0d2868f0a9a0dcc890823a85f320fc00142eda3ba00320c8c6e10dce1c540f18190804728e401142df80e22ffc2ac818310b90b6e3968a1c81a3180c068899285631d1415842d985e6409c04042d782a60b4c679815a85ab068c01642d383621ae43b842cf8ee206bc03842cb835e0102164c7ad22410ae60a98016856f056c10842a59076000a112c83d007106860d0833c838f1cb43558691038e089467a807f273e116c8a9429b86ae11ca124c6ab0e5a0a6a007c0dd001e523a0ffc85d086e157206ac0d51d6107ce0ff815b10ba1abc4a68fd4805f1d1414f802702a6056c35783f70dc200c426e8040804f1d1410880270416075c1fb84bd1d8201c427982eb005d05ae0d482f71a7a113c0f98377049209d4975802708a605aa150cfd110b2075c7ea429f8d62349214ac6af084e1b82147c521212900ee1a9803a817b082c05e428d85aa0f8201dc6ab0e5a00ec69e427b83523aea107c8810836083c78542799d7a2a341b341f382b607cc357880c817b075c0384087810e02f404840e987563de467480e906360c7c1aa94e284eb074c0df800884e717dc362426b8d6a)) (q (ReplayFast.packedGroup 6 0xc29080eb232607240b180371626003452280d317062de45af8d7913aa278464c88af0bd620fc5c8810d0f1a21740f4838b0f5a1efc2d882ed019a2e2c0c5913325c204aa01bc2a50043000400380b9108a0114589800d01a62de4088802102ce16340a78fd5021e00dc02885e117fe188c6eb80ed0c6200f40898b910506012c04885b080a3011400680210002059c7ea858d234621742ac80810812107c3bd80db04aa05fa01ec9d71a1e00345c186310c6a31dc5c587170f2e034201bc03f006d008600380b9008a034c5c1811113c222bc4ef89a113aa32644eb8d1916f229140068b13000211ac5af803d02ea20fc5c887a9021a1e347fa8b8b0c8a02ac0288ae10b4e018471290a917fe214c0f1802115f501464ef89a10376035c0db80cf0d0900f600680b916f229140038b130a6a21140ee803d00a62b840dd82f700a20efc96080771f8d00de2c6800703ba014c01b4045808a20ec01f4045808a08ea025c28302ce1c1477c86b924fa0872022c83b0002001c0ee803f00a601142c68037a34600dc2ac4045817200040ee8053007e001c00a8535108a00f440a89d713be278468c8d07134222bc0258045141a0bdc02883bf10724cd40468ea900ef0e6402a40538b4e09742ac8fd501c20202028c03f03ba001c0288fd5075e10a412e855d22c204540e5405183ba02040a98382809700fc00383e2807f07743c6803f10b9011605c9206807f03d47ea403d83ba001c318821102a602041d68fd508520d72000c001000600f415280a0807b02e40008521232603ac4038007007a2c4c0068b3d16be35e44ea807d19320a2c3c68dcb03b100f61528001800e02e40008051007a2c4c00680d316522e0c59e838d02221c8c4eb89df23ba34644d080ab10862de45228b130a6a21140ee8077007e2b8431881bb018a015201ec83b00a2000400380b90a6a21140ee803f0c6201dc01e804b0116014c0228039011e0d0c0dd838d22ee24ec49f892513420e5418281f100a900f600380b9002a0004028881513c222bc4ef89a103ba00fc3e5863128fe074c03b883d007a2b2a03bc1dd06820a3c8d58264807b45cc0ee81bb0b621e34169885d01ba04241c58be707ce041c1df8c75007901460008007017221141b5805100f62c4c00680d3029e2e0c5bc8b3d021e37740dd872313ba277c4f08bef134222bc03b813717221e3417b8d3d1fea025c5c581391bae178442e838b1f8e0fb41df82bf20de0cf419380a904b2062c2d88106827318c431c858908761bbc162837a826f20fc02840d1801a37744f088af03762e0c1b586310c7202dc5c580d701a20c9c3d9813585860332068ca4507d60824068809881af179411c40d183d603fc15e80cc816f34f435b80b6818320e45b940b79a7a0a4435a83cd079e04248f4858880f720ec028c36b0002001c05c8535108a077401f863103a609d415d805100f62e44589800d148a034c0a78b8316f22cf46ee81bb0e46275c4ef89e11a1e341c4d088af0f2e1a1402a850b1c1a08240c9832680f702e4000800703ba00fc0e9827500a201ec11d405183ba0a24028878d035e3f6a03dc0070172005400081dd007e18c429a884507c62f1c41c8a39166e2df4391855713ae277c4f08d19134222bc055808d00aa3aa41a080e1017602041c580b680ab1a048b380d0807f00fc10880410b2245848d580c08003000402a807b0143210c594407b9076015600087cb03ba000405c800720b21e3442e838b1e9602841da8da305520acc02a855d0aaa02ec132807b036204d409b80d70d7628bc3f3827107264e8401c8afd002a397a000c0b9000e00040ee8bff027204fc589800d16f22cf45af8d7913aa3264324862f171504e600081dd011204fc000c0b9000e00043c6885d1faa03d407180f5002a20544ea8c9902722de459e8b5f0c923fd45c54139907603d60d7801701cb0b5c0ac85b0800308fc09c8b91107e04e45c88007162602e400a881513ae343c5c18b3d0e461e5c5af8b79148a277c4d089d51932346429a80e501020e2c7ea84bf060e02ec2ac855d00f646ac0878041000218c48d391a5226603d209cc83b0172039451f80811faa04e42ac855d00f646ac0b08fd309ae01041b8837502b2056c2bb83730a9a39bc09d8f05007a1ffa09dc35b109104e605c80070272005440a89d504c23efa09cc07b22c205842aa40e582a605842ae855501c201ea071c83b001902e668287a10f9502de1f1834523b902860c181790aba46ac00b407d85f22e42030c7a904ba0b9c7ed4055a356457c3bb403f800646b40204037a2c2058200cc003030605e40b0855c800f4a2400c8ded0c4201f400391050142038c1d883ab071600fc01b82ef06ae20544ea89e1193222bc05b805500c220ec1f38b3d16be2de40d68649262a2e2c07886ff0fa902de1a3801880c30efc02c88a716be20f458c405996f20f1458e40558f32188400181af0082005c1b981a50b62448201bc0191bda188400380a100aa04e47184007a51200dc86d80191bda001c0b3846b097e0eac1c5807d007e20544ea89df00c232644d080e510762ca45af8b79078233e40ba81bb1e9a0c843424037803237b400384290c420eac001855d04ca06bc3e540078032001c02c8037068d022641f8b9080ef142c31a8684806f148417783b30756) (q (ReplayFast.packedGroup 6 0x204419f80150e2a0bbc0aa81ab101a010ca63808f1599008e045807b107a008c0d4883916460bdc05b81d304ea1a4411983cd067a05142bf91648047011401d89df1342426c4ea8c9913ae34646408d0f108a32f441c8b590f9647ec2b280f1208e10ec0118b0d00e602ac59b81b50e6e26e457a822b09121bb2011c9d71902011441c904713aa326401d800123f603c43e582f713be268484d89e1115e343c42291cd007e0eac57a83bf079a0f3c392834f004600246ea86c9166e078c1178f1480f7000495c403f85ee0eac01f404590764cdc000803b011602140228015257220544f088af13be26844eb863d108a218c41c8a39161a2e14028c71700f5011699b808b010a000401d8631012e06a495c8845008a219c180883914722e1438b8e4f1e2e275c4ee89df13c210ec6878bef1a0e22bc2c48055107a03c405a8adb1d521fdc08e812d07ce031c09e40458c861904318824b1f7221a4177880d008a2e143dd87171c9e047c4ee89e117de22bc02a80b500a204b40944055865a041410988950b11014672789e1115e04b44ef89a113ae320406c897515b63aa411c83e701ce024446540458f5e1edc0a4811f00a20d441a78ad927c6041412280450b11014648d881513ae277c4f08d0f1902268445780551eb60a1439281331a1a0142042c097035218c4042883d016e2c7a042c097035218c401d8001011a0054054881513be341c41e80b7010a025487b8292810b02140788ece80c338e403040a9800202dca5d408d835200ec000808c812f022c31e8764811f08ac05f405592e238e4047812901320154009850f07ce024620b816c811f1e0414c86c8811b49d4177826b1019022e01d92068107408c63180bc8103075c165407d9372086a03dcf171a32320468786410fee01cc0468f19013606d44ab849b1df501de3c987730ee229549da8dfc80ab004c094868680a737ac10581d71bda36ca027cfd10542082c666403b809e00ec006404f80aa00ec0298b83021a436c58980d300022d3c522878d0eae223c422881713ae320468c8d051652434c0558077009e06d203bcd191a1e1b2436381df033a17848434069832e0c9c16381348077341401d40538f1a223c0294065800252ea030c7970131017e2f780ca80ab34143e5405390ae073486d878d111e34143568c5310ae01547a5805317b501564479059061a0782029c2b310421ddc339821c80171d2c7538205125a060c4288ccd001501461f58e9107cd0086513802100de079a027c4cb2591012e00083bf0031011620086bc80330bc400c403f9ef247c4a718457063100f61d583fa807720f41554021944e0b3a00cc16501d1003e1038130800f06ac15b4003814e2bea000c00700020354003800d044a001c006800f1076000c01f400f847e001e00c8001000e1cac758879d17fe0acc14340078172006401e8001000e00ec29088810e563ac40e28bff0c420acc157851f087a200423187cf0fae00240418c04800f001c05c8019004200f40cf80fd002a0004440872b1d621e7420d8bff0c460d2c15982af087a09a43f584350e2a1d1400785410a8e09fa007c0dd22de003ca10403d80021aac00c803b110215ec16d403b8f3a000201bc2f7258e0cf2010cfb50033000405c80070f3a00ec00c842d1e3603ec143880703fe17840ca93a70726019458e8dd71595006601d80191076028200cc03b0042000400380b9002a20544eb80191a322ca49d38def0e8a078c4b787ca8033001c05c801900760774000879d10ba00dc7a58857007a074c13a81bf0f9616c408d851f1c5e1ab43b982d302ba0b443ff8745015900f60018211008205e4a874037802a20544ea8c99006e234a01dc02100021e7400c80070172005414e803b085a3c6c3a180fb050e201c40486af0d6220544eb8d1902822ffc0ca8853054e02a41ec838725ce51d419c403b8076006400380b9002a000401e80450a42012c02780691721013e41f803a809720ec01d4045902a275464c804510762cf43248b5e808b20ec5c5403d8076006400380b9002a00045bc8b711662040440989d51932017c356803d0a4234f201ece0b16a500ee01080010f3a006400380b9002a0774001885d07163f54217855d0176397c0c881e30d5e1ac41278745001d0086010800704dd00860038b131076001c001803f07c5006600380b9002a00048bc81e30076008400c82dd10762ca201dc001000e2c4c010883b00331cb43ce829522f215ec355835303ba000c42e84a9056600640bc82df0a4e1efc108857705c21c42010c03b0003000400e87cb1f6a00060008021007a2ca45c180451086000a022c00701a62c4c594838d0222275c68c8307017601142c6855910860772022c00701a62c4c594838d017204444eb8d19060e02ec00680ab13c222bc4ef89a1274e08dc5bc8b5f1086435c1c68a450a6a21140ee85590b4e2b840dd9175072a015417283c10c7605ca01ec2a50042089441d8001007a163400380b9002a00840ee804f0ab202ec41e878d01de2bf458f885d16420e2c201403d9076001c05c8015102a278445789df1342275464c89d71a3200840008535108a07743e5803704de317c903883d0f1a2c6458f885d0ad20234055838b01e201546548307035a06ec62d80bb02ae2b2a01bc83d28d1008600380b90042) (ReplayFast.packedGroup 6 0x49a009cd470bc2075c6eb829b15b5003e3ce801f22f1002e0098003007620e4007802f000e2ca4005801516264e9c0138815071a1d1413a89d712d60ba41138d1915c237bc1ad8f74801720e4001800f005e001c5948b8b035245bc01d8b79148a004c3ce800105de002c0118e73031a18c413a80b315f6048457082bb102a06ec6eb89dd13be27842f08bef134222bc42e8685071629641f382e3077e0f0c094833d023e084c3d8931e801f003c3e5402381061e74632892d1d4e0ac440388530045003e41c8013006e2e2c5af803b16f22914001879d001e0054589881513ae27744ea89df13c2320468c8bef193226844578e4903ea00fc6e58b3d00322bec38f92b70082047c4678129013613244844041848e46d403540198e861e7414f8019035621bc0f984350a9a145427e87ff002e0bac05e403f902a275464c81f513ae34646408e4913ba2fbc52286310c7e006457d871f256e047c08188b7119e04a404d812712123b34209821503ca0124655400f8f3a1b4c6a380b315f6178410581d70e3e371c0078070806f000c3ce9179003e1f2a013c1a900061e743a2802710120374370842507ee00c41058040804f06a4001879d004e1d14017800722de2034357812125d6057c0a8820d02d21ffc1758da300e2075c42e4007835245bc17b8d3d0d5e04840ad8037000e09d41e6927a806f013c429816a801706a4739812102f645bc3ce85890b06015c3a1800b090209e43748311040e02f442e402f835209ec12480dd03a6042c664402384c6099200fc2f50d561cb469e81ab046207f40e88e6d0e1a071c790803680331e740178745053e06aa009c00127b5000e11f80231706000c0c28e4f0025000e0118b91107e000a009c0a71715000e4eb8d0f0002008c5a7803b16f22e0c5c88a45003200fc00a8b1300062e2c38b879700261f2c0218afb003e2b8417b8133029a2cf41098dd50eb2033200fc9df1a0e275c68c8c810192045c0a54013969e275c6878a4513be268484d871700c2237c71c879713aa326468c8b5f23b6372c0fa8b3d019e1a140d981bb0026010c57087b315f603e40268c430ea20d6c85a83088007008c01f8b13007600540008b79003e2d3c5c189d7148a34640558043000500fe00c89dd17de00040118b4f00762de45c18b9100ba1f2c420803f17161c5c0228b5f008e06ec02a404597062e2c38b89d71902411c18089df1342426c4f088af13aa32644ee8bef1a1e291442281f5008a2b8403d8afb11324adc04c813d00d603fa022c9d519322e2c0fa8b8313ae320482389df1342426c4f088af148a01a4022403f8002008c01d8b790032017401f87ca80bb275464c89dd17de275c0008b4f17060cfc059835115c2029c0c08b8b0e2e012c5af83650aca1024014843b0ea2013445c405595c2012e0d48055045a09d2023c9d71a1e2d3c5c187171c72277c4d0909b13c222bc5228072803f029c058401993be341c4eb8d191902343c0008023169e00ec5bc8b83172229140258b8b0e2e38e43e58841003200541f18e490f2e026c02188b515f6011c59e814b15c2007c0998b5e803f275c68787171902392403088f30f2e38e405189dd17de278431f805d028e1ecc1628c4315aa158c10c80a50245006601d8b7900020064059835100f62b8200ccb4f1706007c42089d71a1e2e2c38b8e390c6227745f78a4500322b8403d8afb11324adc02e8b5f0352015202ec9df1342275464c863f03ea036408f801312ea04a407340198602275c6878b4f17062e2c38b8e3913c222bc4ee8bef1902291442281bb04e6006402e813d01362d7c0b8812513b101ee17883ab06c24e4c88a831901be075c11e40198352275c6878b4f17062e2c38b8e390c62278445789df1a0e320452281bb003201cc1e783cd0bee031c004853f023a00a4078823480bb278445789d71a1e0172039c301108a0dac00c83bf010901763c08e030d91012e4eb8d0f00462e0c5c8803b16f200045a78a450f96029c05880b315f601cc021803f1625010e4eb8c81208e277c4d089dd19aa39241a481ef00ba028c0648b9d195225d445b807a807f2d3c5c189d71902411c522803f003e012c1e783cd167a2b843488737008601fa03dc5370499011e4ee8d6b13ae3204391841717d2513433c804680e71e04526404b8602278445789d7190221141b5803f077e49ac022c1bb04da2762011c83b004601144088e7b0e2e4cda022d337000200ec0228023257203044ef89a12136341c4eb8d191902343c422883914722e1438b807b0fee012c586807301562cdc0da8fcd0232052c0998ada809700ec4eb8d0f0002011401192b90f96030441c8b850e2e1fdc03d81a91472277c4d0909b107a278445789dd17de2114180804b00320f3413a8055016a3aa4042c12d027a0f9a03dc03b13aa31e4022802300024ae40608839170a36dc38b8a3913be268484d8c9913ae34646408d0f108a2d648fd81f5208e01ec58680ab036a232c07b842a80f7000401d80450046275c4ea8c7913be268406092b90f9620e45c28db7193247ec5ac8c81208e03c438b909b05ee20f44f088af13ba2fbc03d886b0de20efc10980e906ae0cea03dc301170a2114432807b067e0d3c05a911527c6075c0c0407b83ea28e409688cb027a01aa011d3370076008c7318557102a)))) (q (q (ReplayFast.packedGroup 5 0x275c6408a450f1a1d5c4228631001e03343778213087613b4013820b03ae01c40158033042e0864009402b8c62062c31f807516be06a47f791e0804f1e340f3802d005e06bc16a85b0801f18c41778053021a20444f088af17161d5c3d682d3005e178410581d710a601c400782c107d606ec570835704520c62007c4f1102227745f78a4500921ef431f89c916be026c025823915c1002e00180090eae00ec000884500160f1402c93fb078e286458b8027002a2bf440a803513ae277c4f08b211a1e320468c89a1115e1c5c724803710ca1fdc0558c43013606d4015800e806f18f44348050804f00241e28b170f1a00dc59087171c9e275c4ee89d517de3264013833f069e0d445728acb0302012c0eb81af28d2505c1b285190125009e1e28009006e2c8472789dd17de1c5c1e483c7077e1e34013886518861bbc109804303ce00b40d780210f8a16c413a81a5002f503c00b402183ce06bc037806d05de0b4c01091210d7603cc1b940439c9e277c4d0909b0bc253fc019402d85de1e340f3802f035e16c40d0802c8067082c0eb864b0091009e17783bf10d251a462181a904263fbc40680450679002e00180090f1a1d5c01d80270116010c0238015107a00cc4f088af13ae34646878845163e2bf450c8717025a08243fb800a808f010c013808b000600ec023834f06a220f4004878d163e2b9456587171c9e06044ee89d500de06bc01f8bef18f218c4025886b06e60b22023c009108a205441e8046809303fc40a89d71a1e02bc38b87f70131011e4f088af13be26844ea8c7913ba2fbc4eb8d0f06022c7c50c8717025a1fdc0238db710d6426c3dc813d04ad011e177863110c651a437781a908763fbc4068589008b1ae408440438006002401d8043002a406401ac0090f1a1efc01282d301ba2f9c0d481ab28d200d421d8e6e8087000c0048037203100fe0d781d70f1a00bc01685b10346097a01bc78d0f7e1acc192877103f207b4017c1e700da02044038020804f000c0048064804b1e343df86b30dfe1dc41c981af064a07b40f340098f1a039400481d7035e03d426281aa8013070417b8fd50f220e0c1c381ab079e0a0c00480710386082c15c40238102084400fc20b00e1004e8238012803306e41c783e6802700940da819a801f240c03e400b836a3bec0ef91b50745000e001823e800f17cc0be4003800e022400140079076000e3e58003001600bc003400b86d600ec0058b7300022d245c88a3900061e745ac800f0c7a2e140098015161a20548428d4f13ae27544ef89e10892111468c8c79193226844578b371b6e010400c811f15ea23f44678277277e) (ReplayFast.packedGroup 4 0xd40208b211b6e001a009c1a91751003e00486ad0f1a037416981b10f8a1ddc92c809f00f225ba003cb171c922c8450c8b19282e001c0fa8743023e25bc04d81e317c50036356878d072e02743a18feb035e4ed40f38c95003d002e001800b001a0024112400b800600243ab803b000221140058a45169e2de45c18b29021a20444eb8d0f190234640078015162602ac868838d060e030c0b790470369003e01d800b16f200045a780031706043440889df134227745f78009165200945c58013001e0efc1e183c1004e426c00b85e1008600cc33f84eb0ddd005e3c681e7003206bc01087ad0f8a16c40668275034a084c00b40218f1a079c0d7806f0012008489082d11df1009e0048b2907820f0c5c1810d1022277c4d089dd17de275c6878b8b0eae211431880190bc2082c0eb8071052e009c37784ed025e03fc019891912e2016c0dc87891baa039a013c4f106f500663c6802f004e1eb410980cc8027002c5c18003021a2044059835100ba2b84318803f0301003e1778053169e2e0c086881113c222bc4ef89a113ae32046878b8b00122ca400c812d001e004c2f088531db22b841ab8bcd0635004e5c18a450f1a1d5c42281e7097e06bc0da8efb08124d44014400f9706043440889e1115e2e2c09680091652006418089dd17de)) (q (ReplayFast.packedGroup 3 0x2e003800100122d3c01d8b790bc60bbc001878d102a275c4ea8c81193214e4204800b0d5a1b8417a8b9b0e862e2c59e864900c62d7a005c00700120284000803b0012001c5a78b79102a275c6408b83208e278445791030176178c52282ef00060eac18d835706aa021c570803d037609cc0398b8a801320ec003c003007600040058009001a003c1c980070071003e007801300121ab43c68745053e26cc4b786e1035622a492c8203084200c40e1820b02a22174011830b031e10d2003c0010006002c004800d007600540078013102a278445789df1342275464c8c7913ae3464640878d16522c7457e94691632) (q (ReplayFast.packedGroup 2 0x102400686ad0dc237f43a1874514aa4e9c316807710421f9c0088176801b005440a89d719022d3c5bc8b130bc614e4881805f148a34643ab8b83021a41140ce8e71015606d2005c00701c6001c001803b000200245a78b790bc6002c059835112221bfc5708b831716006c7278b3d009a1d44099840d16bd) (ReplayFast.packedGroup 1 0x140018001003a019c10787ca800722c4000c00701c6002c01d8015000e000c3c68001108a20544eb8c8100122d3c5bc85e30a72))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h64 h91 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2909 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z3897,Z882,Z882⟩,(R u65 Z1682 65),Z2353⟩,⟨⟨(R u71 Z308 71),(R u120 Z3292 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3974,Z1037,Z1037⟩,Z1827,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u91 Z506 91),Z3498,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,(R u71 Z2002 71),Z2627⟩,⟨⟨(R u70 Z674 70),Z3715,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1476 u125 125),Z4151,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2217 u123 123),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3097,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3917,Z925,Z925⟩,Z1722,Z2372⟩,⟨⟨Z368,Z3324,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3994,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,Z2483⟩,⟨⟨(R Z552 u44 44),Z3563,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1321 u122 122),Z4084,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u121 Z2093 121),Z2657⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2261,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 (R u57 Z3123 57) 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z967,Z3935,Z967,Z967⟩,Z1751,Z2390⟩,⟨⟨Z428,Z3375,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4012,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),Z2554⟩,⟨⟨Z578,Z3619,Z578,Z578⟩,⟨(R u32 Z1386 32),Z4114,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2144,(R u120 Z2684 120)⟩,⟨⟨(R Z786 u96 96),Z3810,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1536 32),(R Z2298 u41 41),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3211,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z3956,Z993,Z993⟩,Z1794,Z2419⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,⟨(R u32 Z1168 32),Z4031,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1951 70),(R Z2588 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3653,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1415,Z4132,Z1415,Z1415⟩,Z2170,Z2730⟩,⟨⟨Z840,Z3864,Z840,Z840⟩,(R u32 Z1601 32),Z2329,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2943 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3901,Z892,Z892⟩,Z1693,Z2358⟩,⟨⟨(R u71 Z312 71),(R u120 Z3298 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3978,Z1045,Z1045⟩,Z1832,Z2462⟩,⟨⟨(R u91 Z516 91),Z3506,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4056,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2011,Z2639⟩,⟨⟨Z682,Z3721,Z682,Z682⟩,⟨(R Z1480 u125 125),Z4156,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2222 u123 123),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3101 u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3921,Z931,Z931⟩,Z1730,Z2378⟩,⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3998,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,Z2487⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨(R u91 Z1353 91),Z4089,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u121 Z2102 121),Z2667⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2265,Z2797⟩⟩,⟨⟨⟨Z163,(R u61 Z3168 61),Z163,Z163⟩,⟨Z975,Z3940,Z975,Z975⟩,Z1763,Z2395⟩,⟨⟨Z437,Z3382,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4016,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z607,Z3632,Z607,Z607⟩,⟨Z1390,Z4118,Z1390,Z1390⟩,Z2150,Z2688⟩,⟨⟨Z792,Z3820,Z792,Z792⟩,(R u32 Z1544 32),Z2307,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3231,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3960,Z999,Z999⟩,Z1798,Z2424⟩,⟨⟨Z469,Z3433,Z469,Z469⟩,⟨(R u120 Z1196 120),Z4037,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3660,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1427 u96 96),Z4137,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2738⟩,⟨⟨Z854,Z3874,Z854,Z854⟩,(R (R u32 Z1611 32) u64 64),Z2333,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3905,Z897,Z897⟩,Z1701,Z2362⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3307 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3982,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,Z2468⟩,⟨⟨Z528,Z3512,Z528,Z528⟩,⟨Z1306,Z4061,Z1306,Z1306⟩,(R Z2035 u56 56),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3743,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u32 Z1485 32),Z4161,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2253,(R u120 Z2783 120)⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3106 57) 61),Z88,Z88⟩,⟨(R u91 Z939 91),Z3925,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1741,Z2382⟩,⟨⟨(R u65 Z408 65),Z3341,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4002,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1886,(R u121 Z2523 121)⟩,⟨⟨Z565,Z3610,Z565,Z565⟩,⟨(R u91 Z1362 91),Z4105,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u121 Z2109 121),Z2676⟩,⟨⟨Z746,Z3783,Z746,Z746⟩,Z1525,Z2269,Z2818⟩⟩,⟨⟨⟨Z189,Z3199,Z189,Z189⟩,⟨Z980,Z3944,Z980,Z980⟩,Z1775,Z2410⟩,⟨⟨Z446,Z3388,Z446,Z446⟩,⟨(R u71 Z1148 71),Z4022,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2568⟩,⟨⟨Z613,Z3639,Z613,Z613⟩,⟨(R u32 Z1394 32),Z4123,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2158,(R u120 Z2692 120)⟩,⟨⟨(R u65 Z824 65),Z3830,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1573 91),Z2315,Z2843⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3247,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3964,Z1003,Z1003⟩,Z1806,Z2432⟩,⟨⟨Z474,Z3439,Z474,Z474⟩,⟨(R u121 Z1249 121),Z4041,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1978 7),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1457,Z4141,Z1457,Z1457⟩,Z2197,(R Z2747 u125 125)⟩,⟨⟨Z863,Z3878,Z863,Z863⟩,(R u1 Z1644 1),Z2339,(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3911,Z911,Z911⟩,Z1710,Z2367⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3988,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1846,Z2475⟩,⟨⟨Z548,Z3519,Z548,Z548⟩,⟨(R Z1317 u122 122),Z4080,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u120 Z2049 120),Z2650⟩,⟨⟨(R u71 Z714 71),Z3758,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2257,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3116 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z3929,Z952,Z952⟩,Z1745,Z2386⟩,⟨⟨Z417,Z3357,Z417,Z417⟩,⟨Z1105,Z4006,Z1105,Z1105⟩,Z1895,(R u121 Z2531 121)⟩,⟨⟨Z572,Z3615,Z572,Z572⟩,⟨(R (R u91 Z1372 91) u123 123),Z4110,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2680 120)⟩,⟨⟨(R u32 Z755 32),Z3789,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1530 u96 96),Z2273,Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3206 u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z986,Z3948,Z986,Z986⟩,Z1783,Z2414⟩,⟨⟨Z453,Z3413,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2577⟩,⟨⟨Z622,Z3645,Z622,Z622⟩,⟨(R u91 Z1405 91),Z4127,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R Z2166 u122 122),(R u61 Z2702 61)⟩,⟨⟨(R u65 Z832 65),Z3860,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1579 91),(R Z2325 u125 125),Z2847⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3968,Z1031,Z1031⟩,(R Z1823 u44 44),Z2437⟩,⟨⟨(R Z495 u27 27),Z3479,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4046,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z1994 71),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1465,Z4146,Z1465,Z1465⟩,Z2203,(R Z2752 u125 125)⟩,⟨⟨Z875,Z3883,Z875,Z875⟩,(R u65 Z1675 65),Z2343,(R u120 Z2903 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2910 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3898,Z884,Z884⟩,(R u65 Z1684 65),Z2354⟩,⟨⟨(R u71 Z309 71),Z3293,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3975,Z1039,Z1039⟩,Z1828,(R Z2459 u64 64)⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨Z1286,Z4053,Z1286,Z1286⟩,(R u71 Z2003 71),Z2630⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1477 u125 125),Z4152,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2219 u123 123),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3098,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z3918,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1724,Z2374⟩,⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3995,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,Z2484⟩,⟨⟨(R Z553 u44 44),Z3564,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u91 Z1349 91),Z4085,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u121 Z2096 121),Z2661⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2262,(R u120 Z2793 120)⟩⟩,⟨⟨⟨Z141,(R u61 (R u57 Z3124 57) 61),Z141,Z141⟩,⟨Z970,Z3936,Z970,Z970⟩,Z1752,Z2392⟩,⟨⟨Z431,Z3376,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4013,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1918 6),Z2557⟩,⟨⟨Z579,Z3620,Z579,Z579⟩,⟨(R u32 Z1387 32),Z4115,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2145,(R u120 Z2685 120)⟩,⟨⟨(R Z789 u96 96),Z3811,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1537 32),Z2303,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 Z3225 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z994,Z3957,Z994,Z994⟩,Z1795,Z2420⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,⟨(R u32 Z1174 32),Z4032,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1952,(R Z2589 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3654,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1416,Z4133,Z1416,Z1416⟩,Z2188,Z2732⟩,⟨⟨Z845,Z3866,Z845,Z845⟩,(R u32 Z1608 32),Z2330,(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2944 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3902,Z894,Z894⟩,Z1696,Z2359⟩,⟨⟨(R u71 Z313 71),(R u120 Z3301 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3979,Z1048,Z1048⟩,Z1833,Z2464⟩,⟨⟨(R u91 Z519 91),Z3508,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1295 u58 58),Z4057,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2016,(R Z2641 u123 123)⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2250,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z933 91),Z3922,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1731,Z2379⟩,⟨⟨(R u65 Z402 65),Z3335,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z3999,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1881,(R u121 Z2516 121)⟩,⟨⟨Z560,Z3570,Z560,Z560⟩,⟨(R u91 Z1354 91),Z4102,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u121 Z2104 121),(R Z2673 u56 56)⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2266,Z2804⟩⟩,⟨⟨⟨Z164,Z3178,Z164,Z164⟩,⟨Z976,Z3941,Z976,Z976⟩,Z1768,Z2399⟩,⟨⟨Z440,Z3384,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4018,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1924 6),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z609,Z3633,Z609,Z609⟩,⟨Z1391,Z4120,Z1391,Z1391⟩,Z2152,Z2689⟩,⟨⟨(R u1 Z795 1),Z3823,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1560 u27 27),Z2309,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3236 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3961,Z1000,Z1000⟩,Z1799,Z2425⟩,⟨⟨Z471,Z3434,Z471,Z471⟩,⟨(R u120 Z1202 120),Z4038,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1428,Z4138,Z1428,Z1428⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2739⟩,⟨⟨Z856,Z3875,Z856,Z856⟩,(R (R u32 Z1612 32) u64 64),Z2334,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3906,Z898,Z898⟩,Z1704,Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3313 u96 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z3983,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1837,Z2469⟩,⟨⟨Z529,Z3514,Z529,Z529⟩,⟨Z1307,Z4062,Z1307,Z1307⟩,(R u120 Z2040 120),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1486,Z4165,Z1486,Z1486⟩,Z2254,Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3110 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z942 91),Z3926,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1742,Z2383⟩,⟨⟨(R u65 Z409 65),Z3351,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4003,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1889,(R u121 Z2525 121)⟩,⟨⟨Z567,Z3611,Z567,Z567⟩,⟨(R u91 Z1365 91),Z4106,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2112,Z2677⟩,⟨⟨(R u32 Z749 32),Z3784,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1526,Z2270,Z2819⟩⟩,⟨⟨⟨Z190,Z3200,Z190,Z190⟩,⟨Z981,Z3945,Z981,Z981⟩,Z1777,Z2411⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4023,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),Z2570⟩,⟨⟨Z616,Z3641,Z616,Z616⟩,⟨Z1395,Z4124,Z1395,Z1395⟩,Z2161,Z2693⟩,⟨⟨(R u65 Z826 65),Z3854,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1575,Z2317,Z2844⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3257,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,Z1811,Z2433⟩,⟨⟨Z478,Z3441,Z478,Z478⟩,⟨(R u121 Z1251 121),Z4042,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1988 71),(R Z2617 u49 49)⟩,⟨⟨Z656,Z3690,Z656,Z656⟩,⟨Z1459,Z4142,Z1459,Z1459⟩,Z2198,(R Z2748 u125 125)⟩,⟨⟨Z866,Z3879,Z866,Z866⟩,(R (R Z1661 u41 41) u49 49),Z2340,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z919 u27 27),Z3912,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1715,Z2368⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3991,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1847,Z2477⟩,⟨⟨(R Z549 u44 44),Z3545,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1318 u122 122),Z4081,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u120 Z2051 120),Z2651⟩,⟨⟨(R u71 Z717 71),Z3759,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2258,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R u57 Z3117 57) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z3930,Z954,Z954⟩,Z1746,Z2387⟩,⟨⟨Z421,Z3359,Z421,Z421⟩,⟨Z1110,Z4009,Z1110,Z1110⟩,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z574,Z3616,Z574,Z574⟩,⟨(R (R u91 Z1373 91) u123 123),Z4111,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2681⟩,⟨⟨(R u32 Z758 32),Z3791,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1531 u96 96),Z2274,Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3207 u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3951,Z987,Z987⟩,Z1784,Z2415⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2579⟩,⟨⟨Z625,Z3647,Z625,Z625⟩,⟨(R u91 Z1409 91),Z4129,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R Z2167 u122 122),Z2703⟩,⟨⟨(R u65 Z834 65),Z3861,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1584 u96 96),(R Z2326 u125 125),Z2849⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3261 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3969,Z1032,Z1032⟩,(R Z1824 u44 44),Z2444⟩,⟨⟨(R Z500 u27 27),Z3486,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4047,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z1997 71),Z2623⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1466,Z4147,Z1466,Z1466⟩,Z2209,Z2753⟩,⟨⟨Z876,Z3885,Z876,Z876⟩,(R u65 Z1676 65),Z2345,(R u120 Z2906 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2911 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3899,Z886,Z886⟩,(R u65 Z1685 65),Z2356⟩,⟨⟨(R u71 Z310 71),(R u120 Z3295 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3976,Z1041,Z1041⟩,Z1830,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u91 Z510 91),Z3501,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4054,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z2004 71),Z2632⟩,⟨⟨(R u70 Z677 70),Z3718,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1478 u125 125),Z4153,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2220 u123 123),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3919,Z928,Z928⟩,Z1725,Z2376⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3328,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1086 70),Z3996,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,Z2485⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨(R u91 Z1350 91),Z4087,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u121 Z2098 121),Z2662⟩,⟨⟨(R u71 Z727 71),Z3764,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1506,Z2263,(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z972,Z3937,Z972,Z972⟩,Z1754,Z2393⟩,⟨⟨Z433,Z3378,Z433,Z433⟩,⟨(R u7 Z1129 7),Z4014,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨Z580,Z3623,Z580,Z580⟩,⟨(R u32 Z1388 32),Z4116,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2147,(R u120 Z2686 120)⟩,⟨⟨(R Z790 u96 96),Z3816,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1538 32),Z2304,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 Z3226 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z3958,Z995,Z995⟩,Z1796,Z2421⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,⟨(R Z1186 u56 56),Z4034,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1958,(R Z2591 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3656,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1417,Z4134,Z1417,Z1417⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2733⟩,⟨⟨Z847,Z3868,Z847,Z847⟩,(R (R u32 Z1609 32) u64 64),Z2331,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3903,Z895,Z895⟩,Z1698,Z2360⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3980,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1834,Z2466⟩,⟨⟨Z522,Z3509,Z522,Z522⟩,⟨Z1296,Z4058,Z1296,Z1296⟩,Z2022,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3724,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1482 32),Z4159,(R u32 Z1482 32),(R u32 Z1482 32)⟩,Z2251,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3103 u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z935 91),Z3923,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1733,Z2380⟩,⟨⟨(R u65 Z403 65),Z3337,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4000,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1883,(R u121 Z2519 121)⟩,⟨⟨Z563,Z3602,Z563,Z563⟩,⟨(R u91 Z1359 91),Z4103,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u121 Z2106 121),(R u120 Z2674 120)⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,Z1516,Z2267,Z2806⟩⟩,⟨⟨⟨Z187,(R (R Z3184 u58 58) u64 64),Z187,Z187⟩,⟨Z977,Z3942,Z977,Z977⟩,Z1769,Z2401⟩,⟨⟨Z442,Z3385,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4020,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1925 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z610,Z3635,Z610,Z610⟩,⟨(R u32 Z1392 32),Z4121,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2154,(R u120 Z2690 120)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3824,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u91 Z1571 91),Z2311,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3245,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3962,Z1001,Z1001⟩,Z1800,Z2427⟩,⟨⟨Z472,Z3436,Z472,Z472⟩,⟨(R Z1210 u96 96),Z4039,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1455,Z4139,Z1455,Z1455⟩,(R (R Z2195 u44 44) u59 59),Z2742⟩,⟨⟨Z858,Z3876,Z858,Z858⟩,(R (R u32 Z1613 32) u64 64),Z2335,(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3907,Z902,Z902⟩,Z1705,Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3984,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1839,Z2472⟩,⟨⟨Z532,Z3515,Z532,Z532⟩,⟨Z1312,Z4078,Z1312,Z1312⟩,(R u120 Z2043 120),Z2647⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1487,Z4166,Z1487,Z1487⟩,Z2255,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z3927,Z947,Z947⟩,Z1743,Z2384⟩,⟨⟨(R u65 Z411 65),Z3352,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4004,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1890,(R u121 Z2528 121)⟩,⟨⟨Z568,Z3613,Z568,Z568⟩,⟨(R (R u91 Z1370 91) u123 123),Z4107,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2117,(R u120 Z2678 120)⟩,⟨⟨(R u32 Z751 32),Z3786,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1528 u96 96),Z2271,Z2820⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3204,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3946,Z982,Z982⟩,Z1778,Z2412⟩,⟨⟨Z450,Z3410,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4024,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2571⟩,⟨⟨Z618,Z3642,Z618,Z618⟩,⟨(R u91 Z1403 91),Z4125,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R Z2164 u122 122),Z2697⟩,⟨⟨(R u65 Z828 65),Z3858,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1576,Z2320,Z2845⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3258 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1005,Z3966,Z1005,Z1005⟩,Z1812,Z2434⟩,⟨⟨Z481,Z3456,Z481,Z481⟩,⟨(R u121 Z1252 121),Z4043,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1991 71),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1460,Z4144,Z1460,Z1460⟩,Z2200,(R Z2750 u125 125)⟩,⟨⟨Z872,Z3880,Z872,Z872⟩,(R u65 Z1670 65),Z2341,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3095,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z923 u27 27),Z3915,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1716,Z2369⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3992,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1848,Z2480⟩,⟨⟨(R Z550 u44 44),Z3546,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1319 u122 122),Z4082,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u120 Z2054 120),Z2655⟩,⟨⟨(R u71 Z720 71),Z3760,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),Z2259,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 (R u57 Z3118 57) 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z3933,Z957,Z957⟩,Z1748,Z2388⟩,⟨⟨Z424,Z3372,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4010,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1901 u69 69),Z2537⟩,⟨⟨Z575,Z3617,Z575,Z575⟩,⟨(R (R u91 Z1374 91) u123 123),Z4112,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2682⟩,⟨⟨Z766,Z3792,Z766,Z766⟩,(R Z1533 u96 96),Z2275,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3952,Z988,Z988⟩,Z1786,Z2416⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨Z1158,Z4029,Z1158,Z1158⟩,(R u70 Z1949 70),Z2583⟩,⟨⟨(R Z627 u69 69),Z3651,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1410 91),Z4130,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R Z2168 u122 122),Z2727⟩,⟨⟨(R u65 Z835 65),Z3862,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1590 32),(R Z2327 u125 125),Z2850⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3263 u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3970,Z1034,Z1034⟩,(R Z1825 u44 44),Z2450⟩,⟨⟨(R u91 Z503 91),Z3489,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 Z1260 121),Z4049,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1999 71),Z2624⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1468,Z4148,Z1468,Z1468⟩,Z2211,Z2758⟩,⟨⟨Z878,Z3895,Z878,Z878⟩,(R u65 Z1679 65),Z2346,(R u120 Z2907 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2942 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3900,Z889,Z889⟩,Z1687,Z2357⟩,⟨⟨(R u71 Z311 71),Z3296,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3977,Z1043,Z1043⟩,Z1831,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3505,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4055,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2005,Z2633⟩,⟨⟨(R u70 Z679 70),Z3719,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1479 u125 125),Z4155,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2221 u123 123),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z929 91),Z3920,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1727,Z2377⟩,⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3997,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),Z2486⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨(R u91 Z1351 91),Z4088,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u121 Z2100 121),Z2663⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2264,Z2796⟩⟩,⟨⟨⟨Z162,(R u61 Z3166 61),Z162,Z162⟩,⟨Z973,Z3938,Z973,Z973⟩,Z1760,Z2394⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4015,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1921 6),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z604 u5 5),Z3629,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1389,Z4117,Z1389,Z1389⟩,Z2148,Z2687⟩,⟨⟨(R Z791 u96 96),Z3817,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1543 32),Z2306,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 Z3227 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3959,Z998,Z998⟩,Z1797,Z2422⟩,⟨⟨Z468,Z3432,Z468,Z468⟩,⟨(R u120 Z1193 120),Z4036,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1965 7),(R Z2592 u122 122)⟩,⟨⟨Z633,Z3658,Z633,Z633⟩,⟨Z1421,Z4135,Z1421,Z1421⟩,(R (R Z2192 u41 41) u44 44),Z2736⟩,⟨⟨Z849,Z3873,Z849,Z849⟩,(R (R u32 Z1610 32) u64 64),Z2332,(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3904,Z896,Z896⟩,Z1699,Z2361⟩,⟨⟨Z315,(R u120 Z3304 120),Z315,Z315⟩,⟨(R Z1053 u69 69),Z3981,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1835,Z2467⟩,⟨⟨Z527,Z3510,Z527,Z527⟩,⟨Z1300,Z4060,Z1300,Z1300⟩,(R Z2034 u56 56),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1484 32),Z4160,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2252,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3924,Z937,Z937⟩,Z1736,Z2381⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4001,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1884,(R u121 Z2522 121)⟩,⟨⟨Z564,Z3609,Z564,Z564⟩,⟨(R u91 Z1360 91),Z4104,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u121 Z2107 121),Z2675⟩,⟨⟨(R u32 Z745 32),Z3782,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1517,Z2268,Z2817⟩⟩,⟨⟨⟨Z188,Z3198,Z188,Z188⟩,⟨Z978,Z3943,Z978,Z978⟩,Z1774,Z2409⟩,⟨⟨Z443,Z3386,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4021,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),(R Z2567 u58 58)⟩,⟨⟨Z612,Z3637,Z612,Z612⟩,⟨(R u32 Z1393 32),Z4122,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2156,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z821 65),Z3825,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1572 91),Z2313,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3246,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3963,Z1002,Z1002⟩,Z1803,Z2430⟩,⟨⟨Z473,Z3437,Z473,Z473⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4040,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1977 7),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1456,Z4140,Z1456,Z1456⟩,(R (R Z2196 u41 41) u59 59),Z2745⟩,⟨⟨Z860,Z3877,Z860,Z860⟩,Z1640,Z2336,(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3908,Z905,Z905⟩,Z1707,Z2366⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3987,Z1057,Z1057⟩,Z1841,Z2473⟩,⟨⟨Z538,Z3517,Z538,Z538⟩,⟨Z1316,Z4079,Z1316,Z1316⟩,(R u120 Z2045 120),Z2649⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1488,Z4167,Z1488,Z1488⟩,Z2256,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3928,Z951,Z951⟩,Z1744,Z2385⟩,⟨⟨(R u65 Z412 65),Z3353,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4005,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1892,(R u121 Z2529 121)⟩,⟨⟨Z569,Z3614,Z569,Z569⟩,⟨(R (R u91 Z1371 91) u123 123),Z4108,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2135,(R u120 Z2679 120)⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,(R Z1529 u96 96),Z2272,Z2821⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3205 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z984,Z3947,Z984,Z984⟩,Z1780,Z2413⟩,⟨⟨Z451,Z3412,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2573⟩,⟨⟨Z619,Z3644,Z619,Z619⟩,⟨(R u91 Z1404 91),Z4126,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2165,Z2700⟩,⟨⟨(R u65 Z830 65),Z3859,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1578 91),(R Z2323 u125 125),Z2846⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3259 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1028 u5 5),Z3967,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1820 u44 44),Z2435⟩,⟨⟨Z487,Z3477,Z487,Z487⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4045,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1993 71),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1462,Z4145,Z1462,Z1462⟩,Z2201,(R Z2751 u125 125)⟩,⟨⟨Z873,Z3881,Z873,Z873⟩,(R u65 Z1673 65),Z2342,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3096,Z35,Z35⟩,⟨(R Z924 u27 27),Z3916,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1721,Z2371⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3322,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3993,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,Z2482⟩,⟨⟨(R Z551 u44 44),Z3550,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1320 u122 122),Z4083,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2059,Z2656⟩,⟨⟨(R u71 Z721 71),Z3761,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1496 32),Z2260,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 (R u57 Z3122 57) 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3934,Z963,Z963⟩,Z1749,Z2389⟩,⟨⟨Z425,Z3373,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4011,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1905,Z2541⟩,⟨⟨Z577,Z3618,Z577,Z577⟩,⟨Z1375,Z4113,Z1375,Z1375⟩,(R (R Z2143 u44 44) u58 58),Z2683⟩,⟨⟨Z772,Z3799,Z772,Z772⟩,Z1534,Z2276,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3210 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3955,Z992,Z992⟩,Z1789,Z2418⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨Z1163,Z4030,Z1163,Z1163⟩,(R u70 Z1950 70),Z2586⟩,⟨⟨(R Z628 u69 69),Z3652,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1411 91),Z4131,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R Z2169 u122 122),Z2729⟩,⟨⟨(R u65 Z837 65),Z3863,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1595 32),(R Z2328 u125 125),Z2858⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3291,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3973,Z1035,Z1035⟩,Z1826,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R u121 Z1261 121),Z4051,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2000 71),Z2626⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1471,Z4150,Z1471,Z1471⟩,Z2214,Z2759⟩,⟨⟨Z880,Z3896,Z880,Z880⟩,(R u65 Z1681 65),Z2348,(R u120 Z2908 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
