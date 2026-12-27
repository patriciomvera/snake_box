import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2430307 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138553498501216) (lf 286739) (lf 286739)) (lf 3288703013) (lf 40136939708425) (lf 62129722662957)) (node (lf 117108525703317) (lf 3959840803) (lf 16040714443) (lf 9445818464107209818288)) (node (lf 12684894365) (lf 104466222637210) (lf 14765605018) (lf 3227927)) (node (lf 29140078370853) (lf 292768064666533936) (lf 9445746397716005126304) (lf 98966247473176))) (node (node (lf 13423149193) (lf 1433647) (lf 8560262142083443753096) (lf 139104127639725)) (node (lf 18143619768329) (lf 103915996881045) (lf 123709085573321) (lf 140754468831420)) (node (lf 12819112095) (lf 68723839311917) (lf 15101304989) (lf 3309863)) (node (lf 810742502202319010) (lf 9445602264933327044768) (lf 55531914428452) (lf 1376296))) (node (node (lf 1204243) (lf 16040452263) (lf 5436448837) (lf 7584210991)) (node (lf 7969822186296669536392) (lf 4362543157) (lf 46734814781461) (lf 141304157438144)) (node (lf 10625756950164884652056) (lf 106115557138589) (lf 794719) (lf 3178821)) (node (lf 97318121824421) (lf 55531042021443) (lf 131957033566408) (lf 116560715481146))) (node (node (lf 46731190509587) (lf 106114751783085) (lf 15906611405) (lf 132507192107241)) (node (lf 837756402579759250) (lf 106115288703129) (lf 5503500310) (lf 3244301)) (node (lf 2617548835) (lf 4228341807) (lf 53332622835744) (lf 3195229)) (node (lf 102815948431523) (lf 125907840344261) (lf 130857723322538) (lf 123158724870216)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 40136872591368) (lf 68726792429613)) (node (lf 954848893111279762) (lf 31339638579221) (lf 8781650092566125297862) (lf 811059)) (node (lf 14832607389) (lf 1548349) (lf 68725987057749) (lf 3244315)) (node (lf 10773132750418941878306) (lf 141300197744829) (lf 6778806339) (lf 123155503644696))) (node (node (lf 147339658756124) (lf 4228243499) (lf 13893214411) (lf 139104396091597)) (node (lf 252219172996694024) (lf 103366241058964) (lf 132506252353741) (lf 1153060608667254972)) (node (lf 14966579355) (lf 95507501207548606221221916) (lf 16980353229) (lf 3309867)) (node (lf 96218610196643) (lf 5570601027) (lf 130307766132901) (lf 102266661453876))) (node (node (lf 1812127763) (lf 35737416622121) (lf 7315497029) (lf 132507192090831)) (node (lf 1270031589472165906) (lf 35737953443865) (lf 46734747664404) (lf 3195139)) (node (lf 106113677910169) (lf 139100905971885) (lf 778319) (lf 3342661)) (node (lf 128104984289445) (lf 55531042086981) (lf 1925227) (lf 128655343566906))) (node (node (lf 46732801155093) (lf 132504104607919) (lf 6376005711) (lf 132507192074449)) (node (lf 2214830101) (lf 1531963) (lf 119311307448473) (lf 3162383)) (node (lf 2886000675) (lf 106115691405487) (lf 123710025179345) (lf 3309923)) (node (lf 129204361715875) (lf 1026932878649893058) (lf 1941613) (lf 131954818023496)))) (node (node (node (node (lf 1122313) (lf 131957099724906) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 128107668906183) (lf 132507057873125)) (node (lf 2080579607) (lf 33538661720085) (lf 53331750395977) (lf 68726792364093)) (node (lf 4228128799) (lf 33539064504365) (lf 68725718556749) (lf 3277089)) (node (lf 125905424130211) (lf 141300197728433) (lf 13060772240729089523746) (lf 131951596797976))) (node (node (lf 13691617436) (lf 7449600047) (lf 15772262603) (lf 9298240007368016167116)) (node (lf 119307280507017) (lf 1515671) (lf 696403) (lf 770110)) (node (lf 8191210140627843104918) (lf 106115557187741) (lf 123709890928797) (lf 3277107)) (node (lf 95668787273890) (lf 13624713411) (lf 129757943210148) (lf 123157382692916))) (node (node (lf 3025491222364862709779) (lf 62125695672361) (lf 13758980293) (lf 131957436039342)) (node (lf 10671595675) (lf 11511056563710483300376) (lf 120960776315076) (lf 3293443)) (node (lf 123705863938201) (lf 9298023808194401697948) (lf 123160269275294) (lf 3342663)) (node (lf 8560118005452542083208) (lf 11953940565911115702338) (lf 61030076801099) (lf 116561118134336))) (node (node (lf 10182981059645553156114) (lf 132504104607913) (lf 6375989319) (lf 132507057856689)) (node (lf 6241361941) (lf 279256166205636634) (lf 123159866572952) (lf 3293455)) (node (lf 11208532131) (lf 12819325103) (lf 123710025113761) (lf 3162479)) (node (lf 1053937981860438178) (lf 1630279) (lf 62129722712109) (lf 1736788)))) (node (node (node (lf 145140367032329) (lf 12684992677) (lf 7969930299079227113608) (lf 139104127639781)) (node (lf 10671546515) (lf 270245118056103956) (lf 12396644407632502292552) (lf 141304224653533)) (node (lf 4228112407) (lf 68723570860061) (lf 12839492374438441746460) (lf 3227941)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 55531981545509) (lf 105564391079976))) (node (node (lf 1433759) (lf 11745452199) (lf 1053955576194228418) (lf 9298240007367613317292)) (node (lf 119307280490633) (lf 104465954029718) (lf 679955) (lf 141304224555201)) (node (lf 53328528777241) (lf 139100906021045) (lf 139103053717661) (lf 3277117)) (node (lf 252227970163589156) (lf 46734143692867) (lf 132506789388489) (lf 131953475846196))) (node (node (lf 84672462880915) (lf 11216124826914795126824) (lf 14832771277) (lf 62129789829200)) (node (lf 102815008776339) (lf 12953526441) (lf 120960574849172) (lf 3211529)) (node (lf 1008894837821505688) (lf 1564735) (lf 53332689952801) (lf 3178833)) (node (lf 10994520702001000833058) (lf 117111747289283) (lf 495454789460115498) (lf 128655746220096))) (node (node (lf 99516339626131) (lf 1080969475564863656) (lf 14966989007) (lf 132506789224625)) (node (lf 10537361557) (lf 105016045559963) (lf 14966939803) (lf 3227925)) (node (lf 1351717) (lf 35738356260913) (lf 141302345441441) (lf 3252619)) (node (lf 1417261) (lf 113812943986883) (lf 68726792478797) (lf 125359358771296))))) (node (node (node (node (node (lf 548883) (lf 1867876) (lf 548883) (lf 548883)) (lf 4094042157) (lf 44535120453641) (lf 68727060930637)) (node (lf 117110136316053) (lf 3959840787) (lf 14966972615) (lf 9445818464106941382832)) (node (lf 14832378013) (lf 855787295844155546) (lf 14899822746) (lf 3277079)) (node (lf 55528357437477) (lf 292768064666533920) (lf 9445746397715736690848) (lf 102264782405656))) (node (node (lf 368669) (lf 3288719399) (lf 1663051) (lf 139104396091621)) (node (lf 18143619751945) (lf 103366442524836) (lf 132506252353743) (lf 140754468700348)) (node (lf 14966595743) (lf 68723839311901) (lf 14832804045) (lf 3162411)) (node (lf 1026915284316102818) (lf 9445602263833815416992) (lf 486444291670442020) (lf 128654135607336))) (node (node (lf 1543675923) (lf 16040583343) (lf 6241787981) (lf 7449960527)) (node (lf 7969822190145161576584) (lf 31339638497305) (lf 51132995510293) (lf 141303352131776)) (node (lf 10625756967207516225564) (lf 139101174472885) (lf 6510338079) (lf 3195205)) (node (lf 128104447402149) (lf 46734412161093) (lf 131957033566376) (lf 123157785346106))) (node (node (lf 46732801122323) (lf 132503030849709) (lf 8707854109071898132676) (lf 141303419363565)) (node (lf 1286173) (lf 101716973658265) (lf 6308806678) (lf 3260685)) (node (lf 2885984291) (lf 4228341791) (lf 53332488618016) (lf 3277149)) (node (lf 129204227498147) (lf 125908377215173) (lf 1071986469458493610) (lf 125357748158536)))) (node (node (node (node (lf 1597587) (lf 1917034) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 43985364631560) (lf 110016824881924623630630956)) (node (lf 954862087519248530) (lf 33538661834789) (lf 1712209) (lf 679987)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 53332555767837) (lf 3277083)) (node (lf 10773348923201055662114) (lf 141300197744801) (lf 6778806307) (lf 125354526933016))) (node (node (lf 1417373) (lf 7449468971) (lf 129206509478091) (lf 139104396091565)) (node (lf 252219172996677640) (lf 846777897163456660) (lf 132506252353737) (lf 7449862207)) (node (lf 12819095703) (lf 95509714830349899919622172) (lf 16980353181) (lf 3178801)) (node (lf 11342766243) (lf 6644342851) (lf 128108474179749) (lf 105565196386356))) (node (node (lf 3422740499) (lf 62125695688745) (lf 7315628109) (lf 132507192090799)) (node (lf 1270046982769180699) (lf 4362543145) (lf 50583239688212) (lf 3219847)) (node (lf 123705863954585) (lf 139100905971869) (lf 778271) (lf 3162439)) (node (lf 128105521225897) (lf 11953868503918762827842) (lf 61030211084387) (lf 131953878499386))) (node (node (lf 46732801187861) (lf 106114751766697) (lf 7449747535) (lf 132507192074417)) (node (lf 4093911069) (lf 34638710399019) (lf 123709622395033) (lf 3211535)) (node (lf 3422871587) (lf 106115691405471) (lf 141302345490649) (lf 3244397)) (node (lf 129205167055019) (lf 1026937276696404162) (lf 62129722712165) (lf 138551887888456)))) (node (node (node (node (lf 40134926082057) (lf 138554169589866) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 128107132035269) (lf 139104396091627)) (node (lf 1252017190694215698) (lf 270246767524986916) (lf 62127843418185) (lf 8389492828)) (node (lf 6375612447) (lf 33539064504349) (lf 68725718556701) (lf 3293473)) (node (lf 99517413499043) (lf 141300197728417) (lf 1876069) (lf 138548666662936))) (node (node (lf 385055) (lf 11879702699) (lf 13893198019) (lf 9298240007368016167084)) (node (lf 88520954912905) (lf 12819161239) (lf 5704933443) (lf 7382745150)) (node (lf 1318945) (lf 139101174472891) (lf 139103322218701) (lf 3309875)) (node (lf 1384489) (lf 13624729795) (lf 127558718357668) (lf 125356405981236))) (node (node (lf 10134659219) (lf 62126769446957) (lf 14832738507) (lf 131407344681134)) (node (lf 102814874558611) (lf 12953526453) (lf 990910679573102740) (lf 3326211)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 1843297) (lf 3162443)) (node (lf 8560118009301034123400) (lf 112713432342723) (lf 495455339820105802) (lf 123158187999296))) (node (node (lf 86321931657363) (lf 864788446912544936) (lf 7449731143) (lf 141303419347121)) (node (lf 6241624093) (lf 279256166205571098) (lf 14967087307) (lf 3326223)) (node (lf 11476967587) (lf 12819325087) (lf 141302345490593) (lf 3285391)) (node (lf 1053944579064430763) (lf 4899528771) (lf 68726792478821) (lf 128657088397396)))) (node (node (node (lf 110512261243017) (lf 15906218149) (lf 8560226109437932765320) (lf 130307900350669)) (node (lf 86871620378770) (lf 270246767524872212) (lf 12396716465226540220488) (lf 141304224653501)) (node (lf 6375858207) (lf 35738221977645) (lf 15101305045) (lf 3309861)) (node (lf 125905692598437) (lf 9445602264933595545776) (lf 59930162274341) (lf 116559507521576))) (node (node (lf 1695903) (lf 12819226795) (lf 1679437) (lf 1957999)) (node (lf 119309428007061) (lf 1515577) (lf 1744981) (lf 141303419248833)) (node (lf 53330676293661) (lf 139100906021037) (lf 9298167940976408625308) (lf 3162431)) (node (lf 252224121671548936) (lf 55530236715075) (lf 132506789388457) (lf 138550545711156))) (node (node (lf 1220629) (lf 11216124835161333678124) (lf 15906513101) (lf 62129789829168)) (node (lf 10671579283) (lf 12953526425) (lf 990910679573102740) (lf 3227913)) (node (lf 1008911880453079196) (lf 4362592315) (lf 53332555735073) (lf 3293521)) (node (lf 10994736874783114616866) (lf 125907840311491) (lf 130307900137643) (lf 131954281152576))) (node (node (lf 117108525670547) (lf 3959857203) (lf 16040730831) (lf 9445818464107210014928)) (node (lf 12684861595) (lf 103916399583387) (lf 14899970250) (lf 3277077)) (node (lf 29139809902627) (lf 35738356260897) (lf 9445746397716005191888) (lf 3187075)) (node (lf 3288703019) (lf 13826064583) (lf 68726792478765) (lf 1835104))))) (node (node (node (node (node (lf 548899) (lf 128658162139236) (lf 548899) (lf 548899)) (lf 7315267629) (lf 44535120437257) (lf 68727060930605)) (node (lf 117110136348821) (lf 11289668610479358230546) (lf 16040714439) (lf 9445818463007429755056)) (node (lf 12684861589) (lf 103366643761306) (lf 1810525) (lf 3162395)) (node (lf 55528894308389) (lf 292768064398032928) (lf 9445746396616225063072) (lf 105563317338136))) (node (node (lf 630813) (lf 4228259887) (lf 1486230763086635074) (lf 132507057823949)) (node (lf 252219172996694036) (lf 103366442524820) (lf 123709085556937) (lf 1153060608667254972)) (node (lf 10671579287) (lf 68723570810925) (lf 16980353237) (lf 3195179)) (node (lf 1368103) (lf 4765294659) (lf 59380406452260) (lf 131952670539816))) (node (node (lf 1812111379) (lf 8781505959783715651750) (lf 7315529805) (lf 7449960495)) (node (lf 7969822190145161560200) (lf 3825639465) (lf 50583239802948) (lf 3162371)) (node (lf 106113677910173) (lf 139101174472877) (lf 6510338127) (lf 3227973)) (node (lf 128104984289447) (lf 55530505183301) (lf 128108407095464) (lf 125356808634426))) (node (node (lf 29139004497941) (lf 106114751783081) (lf 1695823) (lf 132507192107217)) (node (lf 1946378261) (lf 106115288604825) (lf 123709622493385) (lf 3293453)) (node (lf 3422855203) (lf 11732417495893935505438) (lf 123710025212113) (lf 3342685)) (node (lf 129205167038635) (lf 125908377247941) (lf 129758144315562) (lf 1638472)))) (node (node (node (node (lf 1597603) (lf 1966192) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 43985364615176) (lf 110016382146554406048989228)) (node (lf 1237015) (lf 29140480991253) (lf 53331750412361) (lf 6577340466)) (node (lf 1302559) (lf 35738222026797) (lf 68725987057741) (lf 3178785)) (node (lf 95119098552483) (lf 141300197728441) (lf 7181459523) (lf 1245208))) (node (node (lf 1679517) (lf 4228243495) (lf 13758980291) (lf 139104127590605)) (node (lf 88520954929301) (lf 1564857) (lf 1008921229322191048) (lf 901214)) (node (lf 14966579351) (lf 106115557187765) (lf 123709890928845) (lf 3211569)) (node (lf 11745435815) (lf 6644359235) (lf 130307497435301) (lf 109963242962996))) (node (node (lf 5570224147) (lf 62126769446959) (lf 3984911095072614334532) (lf 131957436268750)) (node (lf 87421711769747) (lf 4362543129) (lf 119311307415701) (lf 3227907)) (node (lf 123708011454623) (lf 7084401006900703232156) (lf 15101321423) (lf 3211591)) (node (lf 6789194545579406164104) (lf 11953940561512800755778) (lf 61030211084331) (lf 138550948364346))) (node (node (lf 10182836931263069331474) (lf 132503030833321) (lf 6375989323) (lf 141303419347177)) (node (lf 6241394717) (lf 34638576050203) (lf 123159866671304) (lf 3244303)) (node (lf 6644097059) (lf 12953575599) (lf 123710025179297) (lf 3309933)) (node (lf 129205167022243) (lf 1026937276964839618) (lf 68727060930667) (lf 123159530176596)))) (node (node (node (node (lf 145138219417609) (lf 138554572243056) (lf 145138219417609) (lf 145138219417609)) (lf 12685025453) (lf 128107668906181) (lf 132507057873101)) (node (lf 10268893331) (lf 270246767524986900) (lf 62128917192781) (lf 8389492796)) (node (lf 4228112411) (lf 68723570860085) (lf 12839366271999003951132) (lf 3178789)) (node (lf 125905692565667) (lf 141300197695649) (lf 59930162520133) (lf 98967321215016))) (node (node (lf 647199) (lf 11879702695) (lf 15772278987) (lf 8855504637150434525356)) (node (lf 101715631349909) (lf 1564839) (lf 5704933395) (lf 141304224686305)) (node (lf 53330676293663) (lf 103916399665325) (lf 139103322218653) (lf 3211577)) (node (lf 26940786647049) (lf 111063963566275) (lf 129757741613220) (lf 1474612))) (node (node (lf 10403094675) (lf 62126769446953) (lf 15906480331) (lf 1974385)) (node (lf 10537361555) (lf 12416622761) (lf 120960776315028) (lf 3350935)) (node (lf 123708011454617) (lf 9298010295745849426076) (lf 53332690051153) (lf 3195211)) (node (lf 8560118009301034107016) (lf 117111478853827) (lf 495455339820105770) (lf 125357211287616))) (node (node (lf 99516071190675) (lf 1080961229026328744) (lf 7449862223) (lf 141303419314385)) (node (lf 3394471143134332141588) (lf 270248416591036442) (lf 14967087259) (lf 3178773)) (node (lf 11476983971) (lf 864796144299262110) (lf 123709890896033) (lf 3309935)) (node (lf 1053944578930204834) (lf 5302198343) (lf 59930565189709) (lf 131955623329876)))) (node (node (node (lf 11275534473) (lf 15906349229) (lf 8560262138234951729288) (lf 130307900350637)) (node (lf 1253401) (lf 103916265447573) (lf 12396716473473078771788) (lf 141304224522429)) (node (lf 10805829787) (lf 35738221977629) (lf 15101305037) (lf 3211559)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 59380406698052) (lf 123156577386536))) (node (node (lf 1695919) (lf 16040452267) (lf 5167996997) (lf 7584211051)) (node (lf 6789122479188201341064) (lf 35737953542185) (lf 51132995625029) (lf 141304157569248)) (node (lf 53330676293657) (lf 139100906021021) (lf 1826911) (lf 3277119)) (node (lf 252227970163589128) (lf 46734412128323) (lf 128108474212521) (lf 105565599039546))) (node (node (lf 29138736029715) (lf 11216124835161333661736) (lf 14832738501) (lf 62129789599792)) (node (lf 12550660251) (lf 12416524441) (lf 6308905030) (lf 3178765)) (node (lf 1008911880453079192) (lf 4362592303) (lf 53332622934096) (lf 3342673)) (node (lf 102816082665643) (lf 125908377182403) (lf 131407411765419) (lf 138551351017536))) (node (node (lf 117110136283283) (lf 3557187619) (lf 13893198023) (lf 9445818464107210014896)) (node (lf 14832345243) (lf 105015911211163) (lf 14899970202) (lf 3162391)) (node (lf 55528088969251) (lf 35738356162593) (lf 8302034753247350751392) (lf 3219847)) (node (lf 3020251173) (lf 13826056386) (lf 68727060930661) (lf 128657893703776))))) (node (node (node (node (node (lf 141841429446674) (lf 131956697071716) (lf 141841429446674) (lf 141841429446674)) (lf 4094009381) (lf 43985364631620) (lf 68726792429645)) (node (lf 810733705035423890) (lf 1482805) (lf 16040845519) (lf 811091)) (node (lf 14832345237) (lf 104466155389082) (lf 53332555767885) (lf 3195163)) (node (lf 55528894341157) (lf 292766964886405152) (lf 7181475939) (lf 116558433779736))) (node (node (lf 630829) (lf 7449485359) (lf 113813212455107) (lf 132507057823917)) (node (lf 252215324504653832) (lf 101167217803412) (lf 132505178579145) (lf 139104060407996)) (node (lf 12819095707) (lf 68723570810909) (lf 14832803997) (lf 3244331)) (node (lf 161631296610338) (lf 5033730115) (lf 130307766132933) (lf 138549740404776))) (node (node (lf 5570207763) (lf 1450033) (lf 6241755205) (lf 13503521126143666798638)) (node (lf 1269787) (lf 3825639449) (lf 50583239802900) (lf 3187075)) (node (lf 123705863954589) (lf 139101174472861) (lf 6510338079) (lf 3260741)) (node (lf 128105521160359) (lf 55531042054213) (lf 131957033337000) (lf 1523770))) (node (node (lf 46731190542357) (lf 132503030849705) (lf 5436465223) (lf 141303419363561)) (node (lf 6241361947) (lf 864792845361676440) (lf 123709622493337) (lf 3326221)) (node (lf 6644080675) (lf 12953575611) (lf 141302345490653) (lf 3318163)) (node (lf 102816082649251) (lf 954875284611965122) (lf 130857655943338) (lf 128656283091016)))) (node (node (node (node (lf 13020446866) (lf 2064508) (lf 13020446866) (lf 13020446866)) (lf 11611234469) (lf 128106595147973) (lf 110016824881924623630434348)) (node (lf 1677910035) (lf 33538930286629) (lf 62128917192783) (lf 2072701)) (node (lf 2214846487) (lf 68723839311931) (lf 68725987057693) (lf 3211553)) (node (lf 99517145063587) (lf 106115557105825) (lf 7181459491) (lf 128653061865496))) (node (node (lf 1679533) (lf 7449468967) (lf 129206375243971) (lf 139104127590573)) (node (lf 119307817394327) (lf 1515687) (lf 1080978823360118984) (lf 901182)) (node (lf 14966841503) (lf 106115557187757) (lf 139103322218709) (lf 3309873)) (node (lf 11745419427) (lf 13356277955) (lf 129757943210180) (lf 116560312827956))) (node (node (lf 5570256915) (lf 35737416605737) (lf 14027432139) (lf 131957436268718)) (node (lf 102815008792731) (lf 3825541145) (lf 121510330671253) (lf 3260675)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 15101321375) (lf 3227975)) (node (lf 8560118009301034123428) (lf 11953940565910847266882) (lf 59930565173291) (lf 109964048269376))) (node (node (lf 10182981046451145187346) (lf 132504104607917) (lf 7449731147) (lf 132507057856721)) (node (lf 4093878293) (lf 279256166205636650) (lf 119311240331416) (lf 3260687)) (node (lf 6644129827) (lf 12953575583) (lf 141302345490641) (lf 3342701)) (node (lf 837765199746654370) (lf 1026937276964864197) (lf 62129722712141) (lf 125358553464916)))) (node (node (node (lf 145140366901257) (lf 15906250925) (lf 128107668971721) (lf 132507057873069)) (node (lf 10671562903) (lf 252230719546621972) (lf 62128917192777) (lf 8389361724)) (node (lf 6375596059) (lf 68723570860077) (lf 12839492374438441811996) (lf 3195173)) (node (lf 125906229436579) (lf 141300197630113) (lf 59930162520101) (lf 102265856147496))) (node (node (lf 148439304618014) (lf 16040468655) (lf 15772246211) (lf 9298240007368015970476)) (node (lf 119307817394325) (lf 1368215) (lf 680003) (lf 141304224686273)) (node (lf 35736342732825) (lf 103916399665309) (lf 139103053717709) (lf 3309881)) (node (lf 2066251531580122365960) (lf 1613893) (lf 1062977070777794724) (lf 128654940913716))) (node (node (lf 10403111059) (lf 11215908654132681343016) (lf 14027432133) (lf 62129856946257)) (node (lf 12550643867) (lf 12416622745) (lf 118761551593620) (lf 3178761)) (node (lf 864779649745649816) (lf 9298023808193998979228) (lf 53332690051105) (lf 3342667)) (node (lf 1400875) (lf 125907571876035) (lf 486447590205374506) (lf 1572928))) (node (node (lf 117108257235091) (lf 1080969475564880040) (lf 14027448523) (lf 141303419314353)) (node (lf 10805813403) (lf 279255615845777434) (lf 14832722075) (lf 3195157)) (node (lf 93469629776035) (lf 1581121) (lf 123709622460577) (lf 3342703)) (node (lf 1053944579064422562) (lf 1468216364308684866) (lf 59930565189677) (lf 138552693194836)))) (node (node (node (lf 13423018121) (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 139104127639757)) (node (lf 18143619768341) (lf 101716973625493) (lf 114912858317001) (lf 140754468831452)) (node (lf 10805829783) (lf 68723839311925) (lf 16980386013) (lf 3227943)) (node (lf 125906229502117) (lf 9445602264933595480224) (lf 59380406698020) (lf 125355600674856))) (node (node (lf 13825851550) (lf 12819226791) (lf 7315497035) (lf 7584211023)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 51132995624981) (lf 141304157569216)) (node (lf 10625612834976808796184) (lf 106115557138605) (lf 6510338127) (lf 3350935)) (node (lf 252227970163572744) (lf 55530505150531) (lf 132506789159081) (lf 109963645616186))) (node (node (lf 46730922074131) (lf 97318524526761) (lf 15906480325) (lf 62129655382064)) (node (lf 12550627475) (lf 106115288703145) (lf 6308904982) (lf 3195149)) (node (lf 1335331) (lf 4362592287) (lf 53332622934048) (lf 3178845)) (node (lf 129204361732267) (lf 117111747322053) (lf 130857723322570) (lf 116561655005256))) (node (node (lf 99516339658901) (lf 3557187603) (lf 14966972619) (lf 8892402629997261095088)) (node (lf 10805813397) (lf 104466222637226) (lf 122060556288154) (lf 3211543)) (node (lf 55528894275619) (lf 35738221944865) (lf 9445746397716005191840) (lf 92369177608216)) (node (lf 7315234859) (lf 1646665) (lf 62129722662989) (lf 131956428636256))))))
set_option maxRecDepth 524288 in
private def p2430307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x614149475b8bbe084c2f342c9827a0b241c34755841e06823a3c6b911a91cfe1b3887680531cfc01440078e7e001a01bc767006d1b463b386d08e771d9c3ad47138ece1c4a371c7730dc51b4e3b986d28d9f1dcc36747338ee61d1a366c7790d991c663bc87188e031de438046f98ef21be236dc7790db51cc63be87608e4b1df43aa47238efa1c9238bc77d0e2d1bde3be86f68dfb1dec39d46f18ef61c8a377c77b0df916463b48590850b1cc414246e78e660a1201bc6f1006d1b8e377803680531b9c01446e18dc200a2369c6e30051001e36980068da31b4400346cf8d9e001a366c6cd000d26f62308030919f1adc467497785be25da4a5c45112950afe09e82bf070526ee00d80c2937310d427d49b7886a17924dac5810af6055427749b3890e11e434149b18cfa11ec34249af8036107a4d6c01b018926ae0cd81d49323176c28046eb81ee0e7236fc9930c8600dc375877d0dbe26442fd85f9005126a61eb83b4934f0f842db49a582520c024d1c6150c2e00c24d0c5e90cb5267e30f86a0933b079417f499b81e21a5a374c6e9006d266610981f0932f122c2b04995881610341d283d09327143c193869693231a543498327064a1434014498f8a8e1ac24c6c065064e0a524c5c0f105291b9601487670dc92626343859c930f17b434a49858cfa116c34146c98d92001a3a2c7790e89260e18482fe8e871df43a149818bd61fca4bfc01b017925f60ba82fe92f7083c17f497983da0bfa4bbc19d115d25d608e80f702b125ce184869492e31aec255868292df0f842d7496d811a0ae2452c30705fe03ec41c46338c4e2292318c631005e18ca3a5c77b0e9525ae016802b0c6925a629286a312cf13f427d821d01f625964248030927b143c49e869692c7152c35849618f3a1ffc3e1825506b60e024afc23d03e1257629c85370061256e29985350061256623384dc92af00b4017834c92ab0a9c15181050111254e3e4830f0fb125460c885b0929f08541a6494d8b0e202a374c77b0dd1252e1d884389293041444947718ef61dc24a3c03701261bbc3b98702928b09ec14949438c02167a4a0c5f30d2524fe12a865e927b03ac2af493b85b20e8a49cc2e5073124de31d86ae926b0d6c35749338bd6241a498c5b90d091bb63768036925f0edc2ce492d862a1a5a495c08d09bd24a62fe8692924f19442ef492581060312491c37b0abd24860c285a0923f17a42ce485d90ba00da48ec069052d246e24b855c92330c2434b4917830a0a6a48ac4b109bd244e25884c4922318f4356490f86121a9a486c4b1098d242e258868c9213147c35149078b0e167a482c5410d59240e24b8658878b0f142ce4901896e1b1247fc53d09f523f635a869e91f706d41c348f985ae0a9a47bc6b50d5123d62f486a691e7142c478c4b3096a20b2477c5870bea0f242ce48ed8be61a52475c587107f17ac2ce46c98efa1b22365c6cb078220fa41bc837006d23a6032829490f701a443d48e7858209ec18582928dbb1b7401446c78962238a362c6c70d8923961ac8309073d238e03484c691c30c7c34b48df80d20a5246ec5ed0d25236e1e3859c8ea71dec3a94351876211441f6434f86a200ac1a748718d6e2364433862910e1236635186a10a72224a44ec4a91139219e1a3886691ab235446bc5330c5a1a7a46ac8730d3e1a8429a886691a711741f348d188ba0fb2466c8c90c5a18bc46648cf919218ac31488cd907a00c4465c3470d45232634f86a1068a20f2463c2c3118b004c055483d8a5620f2461c2e502aa030a460c4eb0b0522fe1a182a4917b18ec35648bb8a5e136e1f184da9173086401848b7806e0d9437787730e7922d60ce85bb0b6122ce0ce85bb0c2216c244bc469112d21b616f886c916309941cc48af865a0a8a379c2df04e20e6236ac0370daa1bca456c31505e122ae24b856091531a2c26448a786721a9a452c6250061228e1a186a2914316d42f48694913f0f8c2d7489d8c4a1a12449c6291125226e11f803e913315142b0889788d61ab244ac53d0d59224e315803091230f7c26847058ef61c12447c6b108ea1aba446c3090d451c1e3be8706911715043584889884e0ed2443c4dd08e61ab2442c63f0d59220e13883a091030ce4180487f854216d243ec3e5006121ee25884c890f30c3c34b487786660c0243ac3d909a121ce317803090e314dc34f486f8a7a1ac2436c271074521ae21b850290d3146c27e4867868a00c2432c6b50c461a8238fc7790e3d218e2dc83e30841217e01b885f0dd5218630c86a090bf1b2c38380c890bb1bb43a7c7790e9d216e13d83150525216622e803090af0f1c2d04855867e00c2424c4531091214e1d3843d084a0f343a9877b0e8121462d985b108be189c018484f8b0e17ac2ea484d8b0e17cc2e9484b88aa084c018484988aa1a7a410c821000d211e0bc85b4908b0c0409784fc9087037c27e4841878e131241fc6c9000d20ae0038187105520f6294803090770cf430f48398bc2179c10e8455006120de375883580521b2c36f48338d8e018c362c6c5000d20c621b85e4905f01ac416c007105700a4362877b0db9187e310861f006120a61968300904f17f4412c31f0d29208e1fc84330769208601b86c90efa1baa40fc6eb006d20761d885de90370b7406148198106135a40bc19d0b65) (q (ReplayFast.packedGroup 6 0x20d2024c4b90092137a534c3dd09a1296e13d8a13052a1b4c022870b01912966387881f112e04fc2b04a578222157a521c01714862804525c27b062a1a5417786af0bd217340eb863b0bc21ff2521ca43002d221e2a48886948b11cc26e4a43945628043ce4a2b86c20d8c50cc2c504f60c544968695144e25145208295089605ec03184bf0dba1b84366868d0e0a1bc42c680c903b60bd2500c509125925a62a28a56877b1ba41de881e802f0ba400b87bb12d21ebc29289670a7a27c450d87aa93e3149434f86a31456259a4f5c9db0ab9278e03380aa93c31a8c350862f107925a63d8888b0f760d8c1b0835b12d21eaa02fc6e9103e28a402f84c1098d017e033805f077b1b741de86c892d323343d988c9119e27ec2f487b90f6e161c31e88eb11de174c48883c108da1094392881e8d97258434685a105021b2a4b0c58b0b121b220d2c5411229005e00b88010f3a06944b487ec919724342d1c447099106963ce81a50fa60d6c15e830b146e1fe417486af0d62168c31189608b4711d41858a5b02260e0a0d2c8cd0ff2061413d82c5146e0c2414b806300d21e240d285a30d5d1c0623a84b10a961a342c5858913d5168e46789fb0ab31ffc31e87fc834b0d641b1836105b60e6c12381b9034a0ae404684b109be13843468549075a278a00bc017101d130625984b50d910bb60ba81ee81eb0d8c4f840179402005c2d1879511160d841b188cd0f3e09ec4658a43119e23243d285e90c3e1e8c2c3868d11d6167c42786590d5a12f4260828f148a0bb42ac80f513b5168e162801683031b5437687510e02024c03183f702d30f1c264401784f6292c1bb85a303022904509829700d205a41b18361036e1514374881f0dae1c3439586dd145204fc2b18491092a005c50c41b794b204fc4f0416984f60a5c03480631426290435786b10a8e15145328a550dd2207c36b870d0e561b743838a29027e03242b182f7092212540b4801704b606da533c6db002d2996113822f03712976115883683030ddc13d818502f606045208a5d14ca1aac1b1836113c2296409f806914aa225c321855d0a0e288437285918d1a13241d5859094cb1ac42a285470d5e29040bd827b14ca06040bd818504f6141c5148a210dca207c3468645045616441d582ef05221322532ca5113d612cc2628a6387561a324f5c6cf0d9a1c2c37680c914c5168e13d88cd0f3e299414b89eb0d0e13042d185e911912996466879f148a05fc5218a5c94c708ac17b4a61818e0bc252fc6e9103e1b7451483c90995297652086ad0d5e151c2a2836114ab1ba4376881f0dba28a41de8a510d99292e52a85411495296e520827b0d421a7c184850505e20bbc42f8a51896a018c26343bd89660ef42624a4b84f61ac41b1836106b6290450989e114b204fc0348a51052a292c4464a598e1a1c3c3748a2914af225c2ae4a5584f61e641ad830b0d5e1ac42a3854514820a5417882ef00c6217a529c3c70b492946350830911bd293e403863d100929363ec863d0fb5232e29588ca949717a4295883d0c3e18bc3ec87d50b0e29260c2859e948f078c2f04a43919e1e9431e8a42948b0c4413d818703fa1e7c17788cd06b61e62521c9fb0f45290613d8313147f01ac14a4a019402203a51ec013037910fe2ea843f0bb128ee02280c894731c8c40f4a358c3a16d2517c013081928065008a2e940b161c3228a04945f1e6c2a08a2e940328044b4c2c50a4a1a7c51a853d12d128d650085250d460c2417486b106b628d451b88cd13fa233c4028911100d28de0c28944946b1494351869f043a17a41a6896701f6041428084d908fe0edc4a586190faa28ce0c285a494570d1c433884908be140451584d8940314944b3853d0d620d6c3cc89fd119e28043d14a31808a039442fc22b10bd259e35189670d3d28be51787ef119a286c3e84a2f8ec21f4446787f512221fcc4fdc9f50a5214ac4fd4a2d88fe252a515c055138d28a628585071069289e1628a1384f6284a512c29714471a1c26085a0944305ec0c088f0943f12cc25a86c4943b141c50b4a1b86b61ac2307c60f00521dba50cc25b037d285e248855c942b09541c04a13862206041494a11837e06f40b081a6941f095432e4a0d8fe624443fa4a0b84aa0af41c04a0993fa202a503c24b0cb928162cf881f0bea20d2501c36306c220da500c9110f4927fe1b086ad08e621741fb49fd93ea14e429b89fb8c3e219c3504007879a001c3a449f984f61a324fbc3c107ed27d634f86a313e70d1c30f49f186c2251a4f7c13f13db1b4c38849eb84f61a3414b89450b12162c035806306221b1436e89e98a0e279e1e484c493cb1c3409f49e38b1620824f0c55f1132141c41b479593c20b2c160879493c31e6416287aa8ec30c2c3b049df88f2120c20f49dd83da22924edc495091e20da4ecc08506820a924ebc2cf002606fa4eac12302b1274e319803107ca16d24e8c23d048205da4e7c1ed134617824e6c9a30bbd272e26a84d907aa13c24e4c48308fe0ed24e3c12901c127164a685f30b39235646a88110be6201a4e1c4870ca2270601c8550937f199c33685de91ab17b42fe880490ef135c08384d08efb08342f0477b87620f643b94779925a1a4c2fe87b28ee7177c3ad86388ed316d43aac1730ea91d9e15382a50432068a3b0c27b057a) (ReplayFast.packedGroup 6 0x2b145708adf0d7e0b140dbc8bb036e272c4f5caa90fad05b63768a6702d9272e1628a2706b614f413d82e901ea272a0dbc8bb036e14f4357863d13d52aa61858a1493d70b0c13d82e913d6232c5728aa900d20c2c14b81850fa92b963e887610fdd27ae161827b05d2147c46587f115520c2418585910fb106de1618a2711d20d6c29e827b05d215240db86c713971f44465c4e5153122ee13d85530fb60b141ad830b11760a5417882ef111e1abc1c180e9022e08ac4e548bb858a1f6c1858a37100e09ec14a8aa900b61fd427288ba82db207c3918707144e0b1413d84b114820ef43468835119609ec1488063037603240b689ea81eb152452081b714a203d2571c4e50a3629aa570c6b106b61f5c56fc6b9101d2b760c285ff052e167c02e896095b719043574ad98a1a180c3494ad78a1e2b5618c869695a724f404986dc95a30c5c567c6050d292b362dc889e959717ec34a4ac989a22b1e1d8845107d12b1600b87b49587150450d4ac189fa2afe54f84d8957b15043d84abb892a112432c4ab9836a1362556c3f315592ade09d80f10abd2ad637786c507e60132559c05b09b129c629284d49397272c0a0416f82de29c250bc6e50e520c5413d8a169563095c32f4aa98586237a50bc85b142e2aa2557c3e309ad2ab625b84dc955719040ed86e50e512aa617a817b03b52a9e0468914954312c426e4a0b8616282a17bc04505ed23d647a865a94f711f421c405f80be13ea525c6110b5d1bc63648a8c802f005c378879d14f61fb45158a4a94f712ec53d46f18de2297616287a08de3005c37886b1111e151c4c98315125a1a542868a5c953b16d43aa85e493db157c2ae810f027e12544f64a8b86b60c2c15f4a59892e246c0768560802f005c3fd4491892617bc32c41b587c613c200bc80f002e1e8202fc1290a01005e00b805f0a8206d424849e5827e272e371871089231ac41ad82c506c20d8c4f28a5909221b8c388813f0e1b1584221855e89231ab42398899027e1c34377804c836b06d4248479b80262a2a2ebc4470ab9124629282c50d620d6c356827b092211cc321889909c6027c14a82970612061435385d70d6e184c3ec45d790221644403449186b6149416288e9144e027454688350bae2a74278849109a20edc51745d7951a149416288e9144e02741ad836106c609ec55083e309b2016c54f8295052e140418482eb02f6108c3538591154a17a43cd84df10221a1c2eb41b5858a289c35686b10caa244431f86c311d20d841b18a8d13b620d42ae844b0cbe23a4546827b036a016c4e541b5852e05ec0da80a7154b023c36484b70d1a0eb426e49cb951a20d421d8525013a13644e583b706c20d8c4ed8a8d0aba20d42258a2f154a0f8c5198802954b0fa43f38aa390ce1642550c0370eea2a844038185140a191a550c2c50d6e1e6c3ea86a7061228da54fc0f900aa021a4f2c6b106b60d841b1827b0626217c4f28294953b1f3c35b87e89533149426884d509fa13ec02d80f900aa03841d88451052a00ec18484391443187c3534a0d82f601bc14b485f84f62a7a3cdc6b70c46184c3ea87d9030a281202fc05f0ff50ef613d829505e20bbc031811710bd06de5468a99088620d207ac36106c62a3407a83bd0dda20d4002874f0962138426283c307ed017e00b879b0a821e84358835b06c20d8c3568505036e0b0c02f87f70fa2289c35b87f5141a18fc474881f106a10ec225844710ce164451987ee8b231864353405f8a16141c03482c30d620d841b186ad04f6289c14b818502f6017c3728643144216420dbc6b106b60d841b186ad04f606dc3fb87d1058a1adc3fa863f0dc61c445138a9d153f0c4c4c54a9d827e276c2b041b78a161ac41ad836106c6289c0db4a998d562a3432c8a93889620d24f5c1db05ed1e6e13d801715261504358836306c20d6c4f587a70f361e6416380690d6e1e9452082950aba0c444ed49eb8d620d6c1b0836305862a643fb87d1144e1adc3fa88e913d52a66358836106c62a6254dc17b052d2a664b4805e952f18642da48e984f60c4c474405f80d20b0c13d8a27052e05ec02f4a9395261e8254ac0f509bd2a4e2a087f10d620d6c1b08363144e06dc548c2c514812a3e18b869503fe0bba503c641140d2a361b18361103d2a2e44b84730815005e00b87b495131ac41b083630d2e1a4c2ae8969062e111441b4a8785de0bcc14180c8950b13a45354a83889e12b24f2c9690abe1ba407489e49503040c0624a7f891a0fd42054a5b823204440544a43823614fe29f881e942f045452d40179486005c50b879d14f70b1453d4a7d8a2a1b4c3b14a7b862a29e613d892d0d2a262c536c44b0a2a1d945138028942f285c4454a5d84f6251417786af0412297250bca6d0f41024e2868a16809b138c26e804d01251bc61ad836106c609ec18a8a79125a264c34a8945052a1434104805d0a8220d436986dd0dca1ab440f870b0de21db436f863f0192183417a817f03b529e618a892d13261a544a2850d041229ca53bc0430972137a539c83514e6207a536c017058a29b253ac05b09a929ce2a28969112e14344f7856094e3173c0ed4a6f87c616da536c92d0a1a264c1b0836304f60c544a28a1314b605ec41a86e505ea207c394854503b61b7c3564a6b87c6134252cc54106b60d841b18a591426))) (q (ReplayFast.packedGroup 6 0x55a3a0c61d0c360a8c153810500611c460bf882a8e070c9437bc6090d291bc62c5827d0d191b2e17088ae8d4b046c40f43f3896e0fcc270460b80ba174613f82948a2f276442a44018b5216ac23140a5880228ac052440b889629f2200c0a5062a2b142a982c514f1045e134803e814b0d6c50b865504f62b1405281170612102c3ee82c505260a540bd805b08021fdc46f80630f2613ac0aa82db00421fac05e84b1011a2454270854907e61bc2200ca27058a139c3c988e90801102e35a830906b60d8c13d82c5144e28dc149829502f6102c548806900c60eb43ea878b068a219c275815512b610ec25487e30b021b7429e8ab488e3147c34f440b86120b1451b86b506b60ba41d687d513e21fba08bc117101d10061ad836106c613943f5801308020fd437680370e3e1cbc12d8a108803102c20488971411045e28f846e814b285c56280a506b60d6413d82e9058a045c18488df08021f743c986bb02aa0b6c1d0821506aa04240828585018a12ac010440184f60b1418488df146e0d6c1d686b50faa1e2c1a2886702aa256c2548584875b147c31188fc822f0b141ad835904f6045c51b88df0a2e1ad443287d5075a1e2a08bc80f0caa0d841ad8311022e0b1413d8185052e018c51186cb0d1a1c74396858b079d045e1ad8865119e1f52052ca17158a029408b87f706b61a9208bc5d1058a0d6c1b0836306b20c4c1888117030a09ec305411786120b1432a8553022e202428b809d003a10043f5801308e21b8c01b87110e5e050c12d80ab0522275a052c2c506b60d6450b8ac5014a28dc37b87f70fa21fbc31189eb0d6a1aa44ad826f073e15d437fc8bd0d011bde56285d1858a22ea2e5c05b0529145e3ee87930d760eb2226c26f0d0110062558862822f1ad439940a586b20d6c18480a508020c4c2a985cb151a1cc428b811688031fdc3c387d10d6a0eb208bc65506220d841ad8363006e1cbc12d831314060b1413d85d10f9e016c14b817b0d5a0d841b186ed0e3e1b8c381804d0dee045c36684b914221a34201840108991bde00184b71529174636a87770d5a195432345cb8d5a0d8c2398313058a09ec02684dd0dfe1c0c25c84b70dee2834367444d8b96174422643cf834e096c0dc40a586220c4c18482c506b60d841b1827b0aa60f3c54686e30e22050c052805b0f9e1fdc352c8cf0fa111be35a86a2814b0a5c052817b15490f3e35686550c8611ac23784730f36138c26e808f096e0f3c3fb87f30d6a147c30986a4879f0b142a98a19079e182e4468296879f05ec0c286cd0d8a1dac37087410c160f3c2264a198a0a145c3af86c502f629d414b4a1781ea1e820fec16303fa076a4fac85f14f91db60b3818a81eb03d456289f50ed927fe2fe865893eb0c5413d82c5125a1a5456882930586217c30185ed02f627d41778aab0d5d27d642f8a168edb0c5413d8553058a28dc513892d0d2a217c22586e50eda18344fa89fb85de173435749f5925a0c5434a82c510be0d8c1b08a1914d9272e28985111405232e2e385b0917709ec14a888d80b61f3a439c477095d20ce10e834c8f9f146c26a47018a6a1a8a0dbc911101503d607a87a0830327d429a8832822f0d8c4ff40f5958a06dc07a82c5022e223207ac1b70e022b143e7880f158a03d40c047df8bd619621d5c069118d0b0e1b08ada82db18b443940f5858a289c1748549119a05b41d5863d0d5e27c416180f50b470f1c47543ab858a2334174816d13e227ec40287f3146e0f1c28f8309075628ca07aca410a92168c07a42c3858a1abc1ac87ef146e0b0c1848787075b055416d839c875717a4352416d858a09ec17487e313e206143ef829700d205b20c0cac5058a244446681810a5e272a0c0c6ad0c7e1ac41b0836304f61fc425883ad122a13741f98803058606020dbcac507560b140db888d902a2b843ee41b7858a06dc53343ab8e022b1445d87cf101e0eac562483393ea267c1a2895a8e6714bc35143ab858a09ec29e83ff0aa62234258868d0756061451885890b1620ca1d5c2c504f612c43468a41075605b61628a2701ea05b4363c63d0d5d05b62a4854b058a289c07a86af0c8205b21d5c4b100d21b1c26483ab088e0f3428c87330ec52236162827b05d2233446587ef0a3e2232504c44114051f3e3e78814837706fc0dd822304b51f3e162827b05d21f3c28f89f1119a1fd44038185146e0c24352868d0bd216242c58a33079220ca45dc701117628244074a99893200a43ae483384f6284c520829710661b72518c3c90bfe28ca504c3ff04f6244450483ad0fe127ae1a38746875b1ac41b184b107590b0e16188e904f6284c5468add1405168e3f780690d8e12c42d18a029397272c446c88d146d272e4fe88049177205435883ff06c609ec17487cf075b137434683ad13fd1f3e25889f10fe91c0656288bb15be1afc08bc2c514ce045c4e58a1314622aa444786af0f9e1e1431e86410fb209ec29e82e90a96207c28f89eb0fa212c452083bd106a0c241e1859109921f54031870094630d6c3c2827b0a7a0ba407a87d113d7139c54c49cb822e0b1450988e913d60d6c3e7801308e2272a08bc2c504f61f6c1ad830b052a0bc4177888f0d5e045c5184a67858a299c3eb8ae186b62aa2533ca1b0fb511c644b84710815272e3558a03092619642248a2e9177) (q (ReplayFast.packedGroup 6 0x309e50c82a70a2e309610c810906a5308e2a084b10a1224144c9855f11c625a4358811104622792610c61f0bc1199621684fa8cc7198c33249a5825e269260fc4d509b213941f44c1d8a5a14c40184c1b8a46140260cc5e50bbe08f40f74c178a5214ac506899e96a72d4c34f49bd87c629ac2d785b310ee26f260ac43100621484609c0d109f92fd60928bf4982303fc0ab4c0f825e302a203c3c7080d1d8e2c388ed0be62504322859f078a03cc10386d3106a1d8c40f85470a29303606b830497d716fc5f54c0b824e13f2604c5bf0d09301e2c3868c980b04ac02c4a8388ee2a0a601c57102a6268c3404c018906226a5ffc54d007d2ff6229843897f71f140c2879697f300ac29d4bf78f9617f43e24bf580ae03825f9c4b302fe20ba5f8c3510a0613ec07e845d0a752fbe082835697db006c0ea4beb8036074a5bac241007d1bf618f86fc814b0a1c05240f5836603d200bc287002d27162e489c4945717dc515464f81f200c2326c64d007a193a37ec3270df902960d980a4942f0a1c50b4427884e2dd25b6c58716d92b7616c8adc82df07fc0b742ed84720bb259cc17316712cc602b8b3097d31b0c3514be786661a8a5f2c009032e25525f1c6970abe082c5f0c11109192f7e02e829697bb252c27d4bdb8eaa0bfa5ecc5411221021e004808697af002c0704bd5906a1a920dac4d9036a13525e9c1ab03992f460418bcf85c60a9a5e6c2d505452f2e0b981a2979313a426a4bc783da178212cc383070e089412c4bc5801205c44aa4bc386421a52247c48f0c7e196237bc3170ded2f060bc859e977f0b4c1554989931213122b1c44b088a158a5dec04305292eee2f9858711da2ee62cf8309176f05e41514bb58c021b725d9c6130d4d2ec6309869e975f03b41c1492589ce24923bdc3dd0ef52eb600480e0975717a44b94ba98d62046426f4ba78c762e961ac86ae97470c8c5d0c5130d2d2e7e1908695040a0e1a5cec51107861312495c92b01852d1e1268b46959f0c845674b9b8406197a5ccc0910a96137a5cbc6050d2a080c32d4a4588ea29125cac19705512e4e1878694972302241544b8f86420e025c6c46908ea19625c5c63d12692e26555891c970f10dc27d4b8584aa0e1a46fc6510bc122a616388df00d222a25c1c05709f9228e35b88a2970308141c04b7f81be0c125bec5f30b3d266e193899b05352dee284869296f30c2414d4a9b81be1402367c27d15350a16367828496ef020c26a43fd883e0ff42104b758c360f6c2ef848507692dce1b38b7101f220a25b8c2d305492dbe19c82fe96db17ac2e94b6b83da17925b1c2a7054604145b14b6985462d9e19a833700612d9615382a30b6216cc082845f16c708740184b618a821ab426e847307ed2d7e0f582ff048617825aec22515b52d6e34986970c060c6436e4b5986020c1c084821100612d5e23081090061256e5aa853512b6224c19d86a096ab1a8c34f833d11252d4e30f834b0d452d4626c85ad05512d3e25584e50af50f1630383c48dfb0c5419283650dfa1b72246c0930aba157c24680eb106d155e2ab8382969b1abc4478111044e207a3b7c4ab0d761612306c0290ede183259bc5970eed28c651884fc892b12542838b36969704ec285855e969304140434b4784a620da5a2c6a706120e1a5a1c10901fa0c0a5a0c45f07d12cfe2748086817f13a405f4b3d81f6038259dc52f11f92ce610781ee8d4b11a435246b38a960d7c3594b378a821572388c3c907821c420c0c6b903012cd60bf827d052d2cce16c82b89663049404d46658cca1602597c31b030e0a6a4cbc99708310196193806505352c460d8824116212cb61ce83990cee1af2595c3bb0b12168224ec89709392ca61af8836964f14244894b258a121a5a591c4fb0227121c2ef41118222044c3584b218a0a1a4a58fc14d0af9088e16a82a682d708b4111416182d60584149422384460e0258ec467093929b61e38a6d11b52c6e19c82a8963308041c04b1780c6014258ac1eb060d2c4e38c818a962308e42f04b0f863e0e02586c1f1060928fe18e8a3e87eb15241fa84dc96171b4c3b1851896130c24583c5050d2d2c1632186e89607225c24c4b018c0e28cc223869295ff0c945674ab188862ac252bc52509b10cae19586d30e7110962888692877b0ef453e43a7874e10922a1c54314ad2bf6369873906512bee19982fe95f30cb417f4af786c6263a57ac2c711bd2bce31f85490d65242635c890895e31104221891295df2bb41c180ed01d22432576c0f301de2432575c65d06fa158a574c63f15cf15143564ae582fe1302442c54911092b8635c86a295bf0c5434a4add835a0db415c4ab583d61782552caa50d252aae2cc84c89553130c14b4aa58d1a16542624a99825e04a41814a958d622a4644783bc94f316242c586c494eb09540dc4a6d8d0e132208fc0c50182047c0ad4a6780d628de1e483c1105928c623f8500937b086c4de4a2b830e241a513c61d0c3600c250cc083054928361a4834b00612166350869f06920d2c42c48b98d421a7c2d881091171282619d833d12ba00c422f869e93e3035c28043fd875e0ff24f5c213060926661808211060d22ee08e857c911b0c04182823b133121960ce85b090c7110c53e482b8d2a1a4c191832108862a623cdc59f0eef1a24149476b8246) (ReplayFast.packedGroup 6 0x350a6a3ccd903ca35162f085e5086a19426a1c5051a83244c3f84d3f907a34f619d89e09a77121c2a84d39922634a269bc4f30bbe121c3284d358a4200c2699c85919861b0a46ec7b911ba1eda692c1071a4934c656287c69a5f2b14696c7c1197e1312695c177001d34a63e08a170f5d349e3da892d0f8d349608482a89a4708442f24d2186de00fa68fc059001d347618a830f0f55346e3e288790fa9346642a82a49a2f146c65b4d1590aa2dc2687ccdb1a1d344e66d86929a23244c3fb4d0f8d2620fa686cb871a17210c0074c0b96ce0aa20f9cc9703e633646058d09937200fa13bccff04ee0f9a683c4fb09fa2b1c6728cd084ef00bc60c41f383e609dc64b83889a0b003c5eec03f08fe2a6a1c5ca9b001d0e264218cf709f509de5ee838904ee0e2c5ee85ab07ca145c1ac8d028a2f0b4c28b82a29a071ed4405880f0f8e09ec18a89fb15bd340634b85090fe6261c3fa438b97ba0d6443784fb06b2252c23b8cff082a0e2a67fc45107620f9a67ecce509fd33ee42a82a897bb325c5ee4cbd8f9a285c3dd4bdd997a2f741ba4cbd8076252c65e4c9984f60c2c178427784ee07cc63a80df19ee326267cc6c10d02170267bc3b1001d2fee5fd87a899cf0b4c3b3427799ce0d64437827699eb15a42b5868099e7339463a4bdd807a2f72678c057013533be6758cae99db0b8c1524ceb8826115c256427798ea049c67284fb08a20ec413b46b78d6e1a02674cb3d0d4d339e1a88c9899cb0154669483f9012204c41f881491ab235434a43ef8826115c1f74ce388ae1a02670c02d005e0d4a11fc40f075e0faa0f9c23f03e6303c66b4cdd8326087a11fc1f3181e00fc11d889b047e16ac0bb4cdb91aa3374404423f99b200e411f800d001231d40708cd3005a09de66883e8847f07cc006827719b616ac11f803f01ba04bc27f894b086207b41f385e10b72194211fc23f19bf079c0bb4cdb84ee07cc1a88cdb025e335a66ec8130bd6205266dc4ff01ba335e1b8803e84ef07cc66b85ab04ee252c66c803f025e3364605803e99b3090c11d85e084ef09dc66d812f19b1336e27f80d119b300fc44d823b02ed335e00683ed06a200b413b4cc78d761a0213bc277197b04bc09384fe84ef002465e41f384ee331c0f98415007600245188cd309a933566618085032600c2669c0f901c107ce01d8277007a002466985ab19aa11fc24385df03e533564dc803b007a00240f9ca3101c200ac0f98c9c98af171c61f82d902ee315c0e64cd3807609dc006800907d200b40708a3099a3105426a48ad84f622b2663c277007a00ec0068359198e10a423b847f07ce10541ba838b994615ec1c5857c94171e843e387d714161ed2667c2a305520b5c6084ccd8bda196a665c0c1018603fc0454cc989621fd2663c35909f615346514cc590ce1a9a661c85519830b4c1514cbf89621f02645cc8b0fdd32f6070850087131a9c1c4869e84ef28c417e82770b56327265dc5a1138a1edc0c287a284ef0d64437827699370b8450c4277993628c417c86a701ae0bf400683b709f610a421a847707d210542df8cb70af61aec13b8cb582f232d265cc5f3149132de1ac8ca2996b25342d08802996732b440749218f4224844014cb184e632be3608680995b1fec3f88cab8f6a308e3188c2299530a8c15482d70111329e2a08800994b15043fd4ca18a821ffa64fcbd9101525364a688029937326c2d58ca108fe327c2804ca1993616ac6504ca391161fea650c4fd193f0bf464ec2b502ed326e51882fd05f2326421480d70062170c0c6821f038a05da64cc4fb192f14f464ac3590d61324e353869f06661b0a648c81312662022647c5410ff132360d58176991714243fc4c8985460aa41718088990f161c2d04c85902a204c475880899071fbc3f988eb0fe9320628487d298ff0cf40184c7d8bd21a4a63dc03108622732606cb6718191d1e016802f06a91c0635c87010e8d31e61328c7786da0e825f9c85714a2132c5f984c498eb28c44a585008b97172c26c4c738a4a278434f861902da31c607d8105146214044a584d898df1a0433d8233041a16ec1394c6d87a6106c22783b4924700c442a8922918312ac4604c6b8b762192634c199055528561658a1498cf037401f4c6585b60ae2631c01f03993186397825898bf04f418f882704b131762b5856709a1316e1b383008c531a7c314846e98b3121c0978243007d278e09b89e298af09ac0f94c558e321b8258ec437183110262048b1d0819314e01883e509a125564aa80890056068a628c4e7183a1352627c197054d15e601080c1017a15e42764c158a9e3052582c6451609138625884e0924701fc15246318a82142434b8923111509de01e8031086a313413b8631043d313633b866d043d21561a08854989713f427d80d7161f10c40184a93863e2c3c1c1882511c208145a680ed1525312619d899c8ed716143b5857a988f1a8434f8537141931160c885b29887063c15146298c5228320f4c1e9007d31061ad82ee987f06ac2e34c3d8cea15fa61dc331065e00c261cc6a7186f0cf461ac33b006130ce351869f067a05b24adc6b512b52e061058b809633081c58c4c318c9230be325803e985b177c2f2823d0c9200fa615c20b15f930a629385230061309e0418c2696fb161c5be4865833a21942d9845f16c5)))) (q (q (ReplayFast.packedGroup 6 0x36343a38d7d16ea10d42ef89c309f535f601d80391afa194427e85e1025a084417682b89b370c241f185bd07c221546948ac5197a2c943e1438d91be048c2d5838d0b8e36343a38d2b1b262dd65ba8c6385b200fc0d68add04ca02546314d939a56153c6be84fc9b1b215411184511b210e3646f812307c616f41f088551a520edc69584b10992016c1c64d2b886a2fc62a684fa871b10542098b1f07c221542de85ab16ea002401f8b1114e20e3406a84fd00b214f4553438d83e60d5410885e10c762fc427c8bf51aea0e3415c4bf1912a13f25bacb7503d2003a5bac5e116ea34aa58fc54f163d237e1a78ce1024616ac6c68d9307ce171c1118d91020a01f421a835304222fc446f4d93876e0f8c6c7cca31b1e0d6c3e687c30c621f026c7c7d10fba2c9c3e94d8d869e338435f81230b5636341f385c7044613346c88105010610d4257876a9b1b0d3c2d581f3082a104c6ba85850a9e153408083530ed6084447c82d70bc202b45ba82b89b170bbc08a80c8840b19741028658970b1f5c5c287a09b130bd4178822903b5360e18f87bc8dd703ec3754d6381c200b407b83e7082a104c2be4d5f81aa003a69bc0690991341e1cd839f05ca25d245dcc550311177626480f10989048e0918d630bba341c01d805f129610c456386a710ce1054209869f0d86153c45d84fc9a0f048c6b18d371abe360c353869f1a0e15ac29e87cf1b2204142188031042222f46104d839a6e048c6b183ed06a200b401785011b1603826afcd370246358c2ee85c11abe0f7c34f8cc50d8535ce029800e9abf358c6c74d378246358c6b9853d0bba33be6ad86ac92af14243fd477981c207a424384fe8247048c6af87790a9e35b427e8415082622ea3bcc5dd12ae048c3bc853d0a9a170420a803f1abe29c41a8803f09aa22f45fbca71086236942f081df1b2d29c62ef823d0bc91de60918d5f09f6341c1a8412392ae17740f98a710b8210543bc8cef1b0600ec01c812d024619446c4800f1b1a203c35e853d1a6e1784108820d073e135403e8bf69b1b00e40f785e09b130f7c29e8a471a6e178401882ed101e13540428b3317ef1f5c50d87a917ee20926c1c5dd12ae1de44e18551086a177a5f8c1df17e2003a677c8d107da0d44016802f1b192fc60d481768ef317744ab8a710b822fc41ef841519de14142678c291b061de44074d838332088a0adc18d02ed02fe05f80c105ca056a6bec0390ca2361a677c4fb086a13546838d8919cf00e4328477999ce1de449487c499cf1f2c49687b8907f336c41f49578bba07cc1db8a7119ce33bc4ab84150b8135760cc82a29a1f1afc2c0811d02ad33be1db83ed07d60fbc1a8802d082a13ec280805f17ea320c2a6803f15ba06b435f876b05ba0ae2641c53d190632144a68d0f0a1206dc3ff4ce78a0a33764a68d0e907f343c41f859d191529c62ee85c292af357463a8d8309a923f6240894a8bbb07cc2ee8d6311fa35242df802d08a20fac6b685011b221a9c43889c700ae35f44ab48fd91fa171420a85dd1ac62ec446786a70cce36741ef8a71141a04141a682111841177647e81f319de177422e88d1099e30a46af8d4904de34c442a8cdd0cce0b4c1cd4cdd9a62291c67345dd99de23f46cd805f08620d445638d49082a364c33585dd1b5634c466e84d49b5705343b74cdd810a01f442a803119ba003a6c9c8fd1b36017c5638415086235241a88d8709fa364c26a4d9b91fa366c6a485bf005a00bc2288d8d1ad9369e18a82f49b4b07a42f04d9d86a2177a677c8fd19de117446884cf1852357c1f48d49082636946ce8da709ee17746988dab001e026402c4dab832605dc15782a69b4f369c00780db0a0636a609680589b4f078c2f24d9d8d8236726d2c6c1186236763be868099df23f46ce8d490b7e00b4017845107d635b42808d9100be271c0048c310bc607bc26a803d04ce33d46774d8781a2036c6c34d9d91fa171420a8d8f07be13546cd8d9d0c76199c44a8d751b47367c6d0c9350f8d367e48287d29b3b36246c9c54f1b2634c26cdc8fd0b8a10546c784d51b2210d41ef8c2f0bc207a46cb8d9983be00fa6cbc0311b2b01ec0074d93810a01f46c3cd870061364627d8d830a01363e1f68351005a00bc27d8d8d8a02271c6c5c0091831362627e864f00aa361e523800e9b0b1f1c6528d8194361f5a6bfc7fd1ace222a47ecd771ac623f46bb8d631ae635fc20a85bf1ac6360463a8a711b0704a46724d818a7a358c1db83ed06a210ec28081290aa2119435888cf1ace35c464387f10f421f1c3fd87d703062d2c5014d7f9aee358c6b981f3158e0fa41f58501005a1a9c43889c717ea255c02a8d7d8b8a0b5411181c3057135ee35d82690dfd35e645e82449aef0edc401880f138a202a6bac415082615ea6b9c4fb1aba0d426b8c7c506b61f526b7c7a10f8e02943da4d6d958e0fa46b5c45d09f535a63e6835b0fb9359e3e4835b0fb135960c287ba9ac714944684d6184d21a026afc51b11a1357627d8d070076252a68dc7ef1916244a4a9cd1b0d2e25044a94d5b901a18f44054d598a9a12226abc7b5101e355647087d69aa717b43ed4b0d86e22c326a8c9131905353e0f285e49a9316ec2df83e89a2f17e4322883683e707cc68b8d489a9b2d9c605820f03260c146a5c0df001d35260f98d43876e) (q (ReplayFast.packedGroup 6 0x356611a80af03e613546ac807d16ee364c6c18ac70b8a007c6b6805f0a9a003c6ccc18f007e079c0d4826705fe0a740e64d8389aa01f40428d829b27356403e80851b1b17046c1c3df1a35356603e80851a5f0f9468dcb67006233de17f88d183c2003a11ac0af03e608d422e88d111a62d9c18080df1a5d30b615480bb05452e4654d8d3887df14243f943ed84f206bc122423f82f2169211acd8d015e0fbc1f581f319ee08fc61685bf076e2a6c1f6800f16d600bc0168cb51722229c5b58d590d820edc68d8a9b046a360c6544235807e337c4e882350d01360e1848b6b007a32c431d880f11da24143fe4d59807600e43298cb09a37346c4044c2d847e363405788a703e633dc54d83b7001e2dac41fc94d107d08fe6c680af03e633dc1db8d99047e30b465a80af03e633dc6cc8a9b09f615346c1423f815e07cc67b8d991b1a08fc1f78a9b0b86003c5b5818f0c9a35646c94d9981ba153c27f4d9399be06a401f4cdf99be00fa6c7c8bd0bbd363605788a7076e21cc05781f319ee2a6c2d584fb0a9a153c6c1c00f1af700fc0f381af02ed2e4619686cb172134e65b5800e9a67177c53886509a5f16ac1f08b670602035c6544cf788a20d445b385ab05fe0c0460580df0c9e078467b41ef83de026a4e0c03d138134b601d8ce4924f29c41c689268ec3200c3d087d70ec21ed2688c1230fe133ce40a85090ffd048e4ab880e815f048c2d580af19e6149446985bd0b72147c2928505076e34bc28f845d1a6533ce057845d024616ac67985b90b76234c26785050a36364c6884d1d8a861232688cd1d1a22282a68ec7cd0fba2b0c4004d1192320aa2679c0af0a0a048c2d581f319e6234c2e38c290a361af4688826b101e246416c839a9a23203c48c8bcd141533ce22e85050b560edc1f185bd1a2234e469688791986244c3e84a0b8d2e34743d488e10f791de668e8d830f5102be3bc8123015e1a7c3538cf314160f9450688670d8616ec6984a0b941633fc6b18d6f919e3612681c7c7194a286a679c779015e1a7c35a86b919e3356c593cccf0d5d1de609180af0d4e282c59385bb0ef20f943e386a710ce283418487b50fae333c13d8c41126f075c49b85e0964f1a7c3538a0b0b8e1ad44df8451141a34c2505c5bd07c216e4506886718c6333c50541e9942e051649a87aa815f048c05785bb028a16ac0f483e5164e364c6c24b278b7616ac1f28b2718af35bc6814b278aa612ec66189f510161f1c3d087d7199e1e34165880f061e2e4c43c8383170217e409b8a7c93eb139c5bb41e9876e07a4439c80f0fe22c9c3fd41e9824602bc2dc83e708ae07a443986bb136a14f42a68d7b007d21ce67f86eb89f6145e29e8397999e1ac21cac7c715be1ed2058c443145d02be0f48145024616ac1ca83971b1a0f9437582d90a2e33cc26a88730d7a13c40578095016231e462b800e90e7139c6788c748a2f048c0f985ab028a07a41ca83971b1a0f9437585171ab62b745998c75038a30fc0078ce503ee035426a803103f2087c18486ad194a12ec2a984e7101e1ed434b869508961f1c4fa82c70f2217b43c746eb9ab6368c356853d0dd621cc27d4d8d99fe358e6ad889509f5318e3e58a170f71103e3e48a170f6d0e5e2e3839583d2051409185ab076e105420983e30b7a0f843268c63198634a465e89130a12356c356853d072a2b143e143958826103c20a81f31b1a35d427f857d0912358c07b839507260e5c01f805700620ae411c821e9b1b104c20a894b007a11fc6ba857d02a605541ca8393072e00c410f81f7001205d404d82b898c71afc6c7857b185f14f46774bf7945e1e322b4c7cd0f8614243e041e9828a07a20f7c12d024a13fa0f4c03b1296017a0a2c12303d20e341f281450b5607cc6c681ef185e17846d28d990aa213f20f7c38d0ad21aec61785e11b4a366427e81ef089a08441378571073d07be0f78d9704d233d426a4569871a30bc2f08da51b3213f42b484d517ee00fa2b4c56b0ad2318a6cccd5f1b32274a6cdc0d509f9363609181e9071a0f940a285bb0b5609dc6758d8d1b27330c6984d8d84ee1b045ba8c6398de17825bac63b1b4509de2a784fd1b0e047433386690b0107a609181450b7233fc13b85df0bca192402f81e896472cb40e5839e91bf020426a46eb8d7e2dd4273857a871b10d4591425f83be098410f4145871a048c2d581f311be171c3bc825f05b20f9463186bd165a0e6c132826b00621bac0a28d7d946200fa631c5c71a56364c631800f187e07a40bb425f84be3612089c4350225343e2a087c2999f1f5c58fc35b0f8d097e35f88df071a048c2d581f30b8e1de41f28d2b1b2612bc58f84cd09ce2dd42b6825f007d30461608a9284bf29c427c810b0062077c12f821e96eb1afc27e858101ee343a58fc4d50b0a304405a8077015a0ae461f800e91bf0e3409185ab076e105420983e30b7a0f845ba8cc31a5232f446f8ac50f86142469748df8b7a0f842d58cc307c634a42098415076e2c7c667853d0a9a12c446f4ccf8826105458f83e10b5635d42be8153072e00c410f81df1a112dd66c786bf0b0a15ec2a7854d199e34a4258853d11bf2454264808d00b614f4356863b0bbe369427c8d1e8ef333fc1f382770bbe1794538802d00121de401d8650871b237c09185ab03e60e346cd85c705b2) (ReplayFast.packedGroup 6 0x2c131883d09ea07cc29e89990acb233c1cb4263917a098c1db887284c7098c2bc8c2e84c7002c22e8521006215942b3825904c60fbc34048bd8af2002c292838907ba35da33cc4f5133230a22e8c80f19be1a5a2bcc389103a0fbe31d88948713002c27a845d03e62d6405742598a9a153c01f423587de1ff20fac2ff04660e6a005c3890762002c27d41c7987a15f208bc6bb073e19e42c0400b87120ec40058235022e140402f8ce8822f0e241d88501046a002c4e380f7071a364402f81f3076e071c08b81f50d7e170420a841307aa161464141f58016271c07b802b167a14f400681f503462efc2bc41f583ea1af459141f58a9a00fc13281f4822f07cc1c482350762017c1c6850100162cf44e380f7038e145c08b8b2d04b216fc1698d30822f1aec2a68117073d09662e2827103eb0b641cc41c7801a002c1d88501138e00ac0fa80f700be2cf41db83d707ba09640e3457998c6244420741c78c9a171c6c9803f0a2e09941cc81c7048909661ee800d00160ec428089c7005607d407b805f167a0edc6c9803f0a2e09a41cf83990cce0abc1224235846a0e241d885d10a02035c2bc83d304b2170237fc6a707b230d212cc65507120ec428080d7046a15e4453838d00be0edc2e8843b07a617140d986ff06120ccc12c895b0aa1096629e84650a9a096237fc6a7046917461c483b10a02035c69782348af30f6c69745718d7a341a11ac23507120ec41c68c2e846b0e241d8838d00be14042b880d703e6174417d8d77061219dc333800b076e0f5c1ee85bb07b6364c5b3803f0116091415787b5056e15e411a45d19aee0edc2d583dd07b6364c018803f03ba31322b8c3890762140402f857101ae07cc45e85d107a600c45b382ff03ba08344e8803e8ba314f40f985c5153600fc13385d105fe2d9c22b86fe917b0e241d8850100be0e342b883b711f622f25eec20d05fd22f645e83890762140402f857101ae14f42e28a9b007e33ac13386fe95370edc6c989d107b209b401849d188f2121c34048bd87120ec4280805f071a15c429e83b70a9a00fc45e88fb8b7e23f245ec3890762140406b81f30b8a099c2e88267035a35e22e8c1dd047a338c018457181ae07cc1db85ab07ae0f742dd83db0062364c01f81dd04c6087c1848b670aa2008429e86ad0c761ed4340824519ea15c415782b7018608d611a87f0871b017c1c68a71007d13b645e8c7a87d713b427c81ef060e07940f58031020a003c6d48bdc87130fac1c480af03e6174429e88fb1b1d248669988fb89f20c022e8c3eb071202bc0f984ed08a213e40f784ed09f20c1c2e881e5025a003c018810500b1174627684f9060e07ac68244ed8a020bec2f243eb871202bc62581e509fa037427d843503e60bfc4218219001e27744e8803e8713174432a838909da02bc0e281f3076e248429e8a2d0a02017c54d88fb036616fc6a483eb08761a9c4388a0906120bec4ad86670cee06a401f846504b3253435888030b42167410486ad0f6a08c409dc7fb0fae0b041af86e9106e1cac09d8258835306a412248fb89da07141db88fa953702bc4908a2d00be14f42e8838909da07cc1db8a9b0b7e332c17f81e7007e1534358880f1976337e4a688030d5a16744e282310c121a443f38d1d0ff9332e2768309101e32ee34a8caf900632162f9880a953713b40e283b711f924862e880af071213b40e281f3076e35b46c685bf03c20bfc19d88fd929a200c65d8cf30b4123ee4a689210f69174627685c1015e0e240f985d1145a140402f80d711f61a9c0f980af09da0e242e085d1145a017c28080d711f619342e182fb1926153401f81a9153635ea47dc3b7190a235418482ff03c2079c018803f07be153441f45d18b8636340f0815b8356056a276c0af038a0edc2d583890012337c2dd85b9004217444ad86a706120cec19e89d319fe140417d817709da0abc15b8ccb0fe208d43da45d18b560e2466f85bb0b7202bc0e281f30ba228b4280805f11f6078417f8215065e35ec23c84870a9a32ba47dc0d7076e274c6c98d7a8ba319540af83b709f636344a588fd03f20784232847705fe0c2410a832f0d021b042a9879511f61ab43da86b10462202c358880f0fca1f5c34b8695155a0d7c2fc86ed106e1b3407885d091f7202c3ca87a10f6a203c3f287d70a961a5c34a8a9306ba17e437488370eb2266c07688fb0811337e05783890b5607140f98cdf19261a9c19d8d8d0a9a153c6bd4cdf8b560edc6b285bd1aea3634516850100be035c01883e5187e337c6c9c54d10e5363627d84fd08a2360e06b80309aeb30fc68d4d658b8e0f8c1f08c2f0b8e13f406b803103c20bfc19786bf1aea32ca1c4c0af071228b41c54d2f9a5e00c26acc0dd060d34be19d86a69a3707840bb4cf39aca1e9a54dc1c9048925ee35d89b48de733cc3fa423591521e320f7c1ed060d071605781f3046a071422e84cf18522d9c4bd8c0a838b02bc11a81c5082a13340f78ac715361bca67bc32d19351bce2e286f3031e003a379c2230b8907be2d583e51815071611a84d500fa003c057823503e6229c5bb84d5010a01f46ac8cf71a36114427d8c1b12ea0f7c00f85c500be115c697818f1b32121c0f781c50de60a8c0e58cf8838b1714196829d19f2071415c4cf79a5e16ac1f289d316ce33da697cd2f1b19))) (q (q (ReplayFast.packedGroup 6 0x6542f08c4b0062194466c8b428257037c1ab88430a06351c66c8431086a00c4095803e8ae3002c00784ed886e0ed42ef84851a65090621a85e104821942057c0a7185e02bc00585b5014e356c5d284ec89f330a426c44ed832e0d5c0cf84ed09fa13ec06b88fa89db1414614857919de329c650869312a617b43f987d90c621ff2057c0a71ab630bc5d280ae822f13f427d80d7085a00c2057c117014e13e42768191015e0c1c17f80df01ae0c24018800f0ae2203a057c357015e13f4281845316b115c62168b0709f502be06b803103e20bec0078233085a13ec28285790ae202bc40744f9822e002c27ac19b0b6911e628283ef884613ea1abc0df108626641808503185215e408484530a75045e05381170b8e002c1f785b50eaa35642da8755022e0c1c17f80d709ea13e41ab8c3b08c611e425289c1007d0fbe08b800b07de03742da8755060d0fbe276800b014e171c43781a100121d5417f830701f60d5c01889d1061206840b887550b8e19341f7803f048a0e441c789c70de5274661484d9167e1342379cd5b0de6329c35646f38d2e340437989870ff9271e2bc833687df002c24f842907de30a4200486f8eaa086443748bd86ce0bfa437c11705fd208e411800e89db002c2da43ef893e10a4231857919650cde2c084170afd045e1ac83671179029e08b80a70b76002c1f785b5033e14f4437835909da035c19b83008ed30b8449143ef8ed20fbc2f0412b8256271a08bc0a70016045c2da819f13a20374625850308620dcc5ac49d18e7a0e2401f49c7820e016208bc0a70e7a0e242dd800b022e16d21b2c5791895045e3aa85e10bca18ec357835908621d5401f80dd06ca13f408b8b430a751cf63258ab48af3147469a4389886a19242ef436581ba15e460a41f5953e0c1a058c36718c9029e05385b90b76002c4e3853d03ea203c3d087e501621fec1c48542816314f4356863b0d6212ec2a9851b0a9a153c4fa84d109b200fc3c68cf500b60b3c009826914b602c405541f5850e14f4174837b0a9a153c40787a10fca202c3f8803f096208844438b9d0d5a1ac448a835902322c1437a8365013a1cf428988370bf61a5418483210fae1aec17081f48e7b243434b80ef008601b21b2c91502321b8c39e86ed0e3e1e34167801306ca28444f1824f106d271e05385b90b76002c29e85d1101e1e843f2880b0f6a1ab4358823106b2271c3fd86df071204341af84d109b215443eb84f1017611e423f80b708c630ec59649c78a7a1ab431d86b1058a12ec2a9851b0a9a153c26884d9007e139c67a805b0f1a09a400988c714b602c24afc51b09a1174635686b11016203c3f287f10f6a08c432184b1122a2e7408c85d10a2620dc192c32515951746486869700d60c9441b437b8d5a1ac41bd82310c86203c3f287f10ff624f40918b7b143a1a5c2af85fb106e04d461543898d621ab4118850518521a5c2af81f917c10dee35886ad0462204c3f387f30ffa14245f18b7a814f029c1c485b90b76002c1bd85431852067c2da454389a2136404184f086f7203c3d0880b0f6a32943fd82c50d621ab41ac86450dbe04642a1835f09be14143eb868b09a213642e584f101760c2405b8b2c822f13f418182191851029e1c484bb0016146c43484d109b2139c54f85b90b76016c2a9880f0f421f943c682cf0026029c0558091026602c41968367022d02c600982cf10161f5c09b837b0ba22c143af8515088e02c22e8c6af0d5a0d741be85490dda1c7c508437b8d2e1a4c105837b0d5e223c68b43898ba20e246598953865a0d9c1698b7310520bfc45782a5165a037c0cf8197011202b40f8823984720ae246ec02f17f10e262dd800b11ba16ec2e8800b071111666928ca88713203c2828697061232cc36083890b6a065c4a980fd0a7611644af82ff06b20dc4357863b1961257e4af8c6e92a7140c2298b67103b2c3418045d18ba216e42dd800b12a625ec2548c3b103a360c27e49bf889a00c24a9c5d10b76002c46e48fd910e20da46ec8430b6a13ec27e80d711ba067c0cb88fb806210b400748dd8eaa0d5c17f88d186b222f63ca87d70f6a2a4c40748738222345a1abc21906ad174628e8521006216ec00585d1187620762da8367033e2f6a2e8c00b0a3a14841c480308af3086418143898a0a16d40cf8d5683e700fc06e8502838b15d41cf40af8d2e1a4c46e80af063e354a057c7b711c21f62005c0af1a86002a057c00b0a4a14140f983b7038a0e242e083d5015e174466e41f78af2353a0e2c00b0a4a0e2428d8c29099e117428283b703ee071440e894d101e254c34988030be616843ec817911c2302c3da481d876220746a78b74838b002c292838908ba07cc1db80af038a352447e85d19852079443941f7801614941c4851b185207dc28281f3076e22f41d883d50a061714468880f0d26200c2f987fd0a82174444548d184de20c44df82111a0d22f60058c2908ba07cc0578c3b06020bfc06f88d08713002c292850503e60f740578389101e246417f4873985217942bcc4f71331159e1378c3b043d0e261ee8c2908ba07846a58b5884c730ec18141f7801622f42b385790a0a0edc6a8800b04c614f40f98873072e15e42b3800b04c6147c4e081f308ba0e2400683d710e607dc2d5883d10ce087c13585c690e720f427a89988acf) (ReplayFast.packedGroup 6 0x15bc358835f140a01ac18e829a8adf190c355856f15de28122b7c1110a8e0e0c3fd83090a3e23da23cc6ad12b632921f5c11d01ee055a122c80f00ae202c4a687a10f6a32e440141e9928211e442641c389860a6a0c8c2cb059a1dfa053c07d09b1015e2b78057038618642da8179014e07a40ce81910336306441e8431198a1ed43eb88e70f8d07a62b78057038618642da8245014e07a41bb818107d61d542f28431198a141441e852503f2318c6948ac50f521f0c65f84c711c615040d2806b13d90fae1a1819f107a16420f4c61907d617443aa85e10c7607a43e345d1843218640cb8a0d0b5310c460c41c380ae070c2f682d306860a8c2d4819f107a1a9a27ac7c1126a1f420e1c245014e015c2e885ed119a1ae42de8d5b03ee33bc1ac853d038617a43f2880d12061fea0e1c56f09ea1a9c1a38637038616d231bcb3317ea13f227ac4f5107905160a287a88bdb029c1228cf08ba30914053805719e2233435c840f18c62b14276cbd90f850fae35389e10a3e1b0a1d6c3ad19dd029e02b80a702da0cf406b82450c32356c5d28300875b14f427e424580ae188c05383ad1add04de2a087d2824b144c28886dc822713a440c405780ae044c0ce8bcd061215bc450880e82270fac02b8113026e04942e341af812a003a092c3ff0bda203c2b781250c76091427685b50bbe067c0cb8431006206bc0078d8100f234520d7c63b0a7a1aac0d78ca28ae3366c00742458bd216a430d8b9319861f5a0d7c4ed0b6a177c0cf8197086215e4122800e824b15bc35789350d5a0d641b083630a7a04942e885e909da16d40cf8197183210c4018800f01aa15c2092c53d0ade1f6c65082d3024a13b40d785b50572067c0cb85791706003a2f6c1f7101e33bc1b183611ab60ffc40685d10bda202a2e8c6930cb22e3422185550b9b2c0c374875887d7044c3e342459b3600c2092c5a90e81015e089813700ae09142de87c7158a2b8c6948cbd18c60494258836106c6221c56886e913962d6a0d7cb1107d606bc6a242458226015c3e38125048a203a092c12504f61ed2122c56f022604dc02b85c70f8e0d641228d810f6a0b6413d831515be24b42e685e90a0a0b1c27685b502f206440e18299001e0ae402d8095011a136448a8786848b14f42e887b515be24b42f485050b6a13ec27e8191033610c4122800e8ba32e1c276849d8a0a31f2122c0d5006104963da880f062a2b7c2f4849c80af044c09b864d077a1f1c6ad86af06b20d6c3da880f19de1f5c13d8315125a2b7c29e85050bd215bc27d84fd018e0bd40eb85b50322070c0e48b33048a049402b803f0866003a2e6cadf10b617a442343bd8f8e285c3da41378ade0ef409b86110b6a067c0898197183210c401884f9086e16e400787f101aa01e402c808d056202540d28915054a13bc3fd853d020204240e3457189fa01e4084805905620a9227cc08509f1127649b82ee877b044c2dd87c7158a154c40787a10f6a029618a892d15be02941628a1308961abc358888f10be0ef21f5c17516210f4618a827b05dd0c6616282cf0f0104de09b880e85e7146c4fa413787d6044c2dd87a10b721f1c32a85930fca202c09b85d10c86191418c86970d2a112c2fd85cd07a21ac4179854b01ce20da1e8c5050c860d8c3558a8d14062c1455687430a26143c3ac87f107a21fec24e89f517ed0c66184831706320a8c152819f0ae21ac429e854b194a20dc2bc843b0c9e13f22b8c30f0fae0c6418b835906c61aac50180930ff61aec2b845d18caa164c49a86af0d5a24143eb835906c20d8c65285490d761b543a4875d0ae21a5c34a8505089617ec41b849d0a2626543f8801313ea1e322b8c309062e0c64151839d106e067c0a9843b006104de15d82d305ae1f5c667878d126a0c3c5c98383026e2e0444788728adf169c00543eb822616ec62b4113814e044c51385e907d6203c06b85e912e610064c8830487d71414349880e86f70cbc10982fe8227044c053837b0c6e11542308d6286f7084c10e82ff04f30d640fbcd5b0d5d044e05385a90b4e18442dd85b90c4e189431980d70226079e61d8c5a8227035c17481130a7a07dc1438b67181620744d28305010a079c01f854d06f507de29e80d703ee234418041f796ae041426c85d08227035c0898d2509f9044e4688112834330a427e411381ae0c045ab84fc814f002c05381130b6a0fac0d0827909da07dc41e8591067a00c42188b9083ef08646a381f70b2109e62dd86670eaa17820d0cd3f0d3d04ae1b98cd68227029c00585b50226356c0958191033620f434f8c930d4e0cf401881a1001e225442141a1822e10b42b784008257029c00585b507d6044c6ad864d0b8e1d54095819502e220f434f8c930d4e1ae419e8279006212942318429174a15c2095c5b507d6068410c86a713c2147c3618755034208645bf882302560dae1b58369007d044e2dd800b014e16d41f5875512b6044c0ca8171107a1a7c35386750cce19dc19e803108c610a42b882f909fa1bce09785508ae30c1c1228c668227029c00585b502260fae453819f1079044e00580a70b6a256c2dd81a104321d54089412b834208645ed4113996e0bfa057cb670601029e05780a70256325c0898d33086e13cc21883eb124104ae00580a7015e16d4276812b1a7215c4218843503da)) (q (ReplayFast.packedGroup 6 0x14f420085790062366c29e80e1001d047606d80a3023a3292070cc130712038401f4147801a2c7208ec00b0a7a10042bc80311b3614f42bc8b870016100401885bf001e04743338669024f15ec2c0815109dd04761c4818f0b7e36940a381c709de01fc5e740e18c96369206dc0a70a7a015c06d815b194e015c29e80a701b6056c00580a30b7e072c27e854301c2015426c40e189fa2e1c136802b005e002c070800f1b0e049c08e818d0cce0d3c1d082e5169213620e5c0a70146141469381990a0a24645e6415b805e146c4348b8704ee339460f40db814e14f40e58057014616fc46e8b8704da00ac017815b001e13f427d8bf501b610d46188d09095a2b7467c415b83c6056a0e5c365014e028c0e5853d043e13f469580db007e30c40ef85e0843f14f45c3826d043e1aec0078a47071219a432586610b01087e1a7800f031b06340f1821e839714f43148199005e21540e5825f1a1118a629e8b870c52003c523886d8c762c9a314c19909fa01541114365814e028c28283650c52203a338c015081919860a6803e8c531414505826d0aea09b42828a0b0d761a5c184893a8aeb05342ba8c31198d159e172815507450d9605180a7101e06641368919043e077c1c4803f03960a463e388790fad072e35d814d10d9029e29e80a70c2e203c2f486930a0a312a053c057014e028c29e800b03961ecc647880908020d9444081e50522141433084fc8523238434b85670fa9072e29e81cb191d029e29e888101460a4405381e505ce203c3da86290a0a13f427d80dd086a19c2314c02f11c21a5c3eb8567861218a42b346619a5603743384291814616fc33087e50fe2203c09183c70d2e1314265830900b6288c0bc829105521ed21abc357180a00fa440c43707121cf40f94847805a31ea3aecc0d0061198629e80a306ca203c0f2826d10621984421815b001d19860f288310a0a1982338c73d007d198648c821f0c532dfc0c6800e8397002c0e58401895222020e5c4010392072c5b442e7866a09b4173440196ce0d94173c1e50332087a0c1cb670801055e549811386ba18a2051c0570146200a053cc291895028e02b85c50306028c0ab80a70a4a21c43098bb100161a9c46684d109b21ad42748a9f05ce2d2427e8a310012014c2a889c1181e03de0d882b8814f015c2e281830146029c2f486170cda19bc4d18c2901ee044c562880f0f6a1f1c41287d7037b035c1988c5a822730a427c808519a103de272858501fe1f3a053c0f700ae17140c180a302ae002c0de87a1101e029c56287b50f8e061416286b10cc20d643eb84a7063e2acc14d40a7901e1fec00581130d5a18ec49e86b106b21d343e38ccf15120b4c42a8505165a27644ea80a68cc31ac41ac8157187619aa253c50518521a5c0f28982837b002c02b87570b8903de02b85c50306028c29e80f71949055e30a8431094e0f7c2918462814f13f45c380a709b2361c66940f789ca146c4348b4f038e34ac5c3866d0cce1aec07b811d0016055c6d284d300ef01dc00740a38306015c2e280a30f42200c0de86130016247c42386b106b2116456289030f8d06f63f883ff0caa203c0de843b0c2a10c4253800b08c6050428287fb127a2dec35686b112d219820dec80f0fe20ffc32a89210fae06f43fd8123127a2dec35686b112d2181c330c60904621d720dec6bb037a24dc2f486710cc21ac434a8c0311c924de35d84ab037a24b62a7854d0d5a00fc31d8d6092430b2c50d87c70d620d64335830916ce1a5434b87b5166e06140e1c1c30b41247e3098431094e14a423149038cd6312463f48cd941a1a9a447cad71405126e3ac849a90df144c56a485b934626fa3a6cb670cd70c0417f80d7111d028e0c180a3070b211c652422f8c26216c0f2833b07122d7c6338304814721bc02b81830b8a1e8440780a3194906e653286af044a08b40dc40a38a7a06f43eb82cb014506f625581410d76233431d866b0c92192c357803f06b205341cf8b090b01050630a800b1101028e2a983ff11ee1fc45d185490a9612c447d88350bda1c3c3a6824906ba0e143578141045e06f405180a1099227dc27048fb8fe20f242888d4091ef18245e143238a8a151c40f88350a1e0c8c34b48d188961672466c4ab0d76233430b844c919b00c40a989c6918321541b38b7305fe223e0f2803091031854218851d08c521ce1918baf0d2d21be02b880290b720f462548478a3e1ad45d848198862118a127c24f171d1e0622486928eff0c9c5d047618a1a181c349475d805220d43ae881f093604442b0475789ca257a3a0c3b7123e002a39cc20f179518de5bd8509127a2a2461586968c532e8c59441838306202a2f6c54b103e20d42b7c51315da1a5a122c3c90c0e16720c1c24500ae1e84401856f0306203c22c86b083070a1c5be89c5128223b40c1844701e60ca636987390dba1ab43588643160a280c1af83288adf200c2b7880f194a174628f86b50c5111664678359199e0ce45b7888101be035c44988a7107a149410784588adf2df44e2894111da081c22380f300521b743ab846d109a152c582446d88da0e9a23cc6bb02aa2302122c80b00ae09144a687a10f6a200c5248185058a17a42fb800b0ade1fc446787b50f420b1440181850ec211e43e3456f8a4a1364353805b16f111e63eb84790c86) (ReplayFast.packedGroup 6 0x314406880f0bfa048c3fd82030d622ba4349869506b21434184821f165a1f1c4ba8300824717f409186930a0a0a2a101c80f0ff617f42a2854712521554286850f0cbe196434a8227040620da062c05710060d9402680570b82170c20384130f6a203c40685fd0aa61a4c34a870315be1ab40db86b10a0a0c2407987c70c76190431f835913ba03143c68459097629f421d866a818b0b940aa84eb0036031406183991ae6099412c8b868827015c02685c306ca0b7c2e0880f101a17f420386930d2a1ab4358830901e6190431f84130f1a11643ab800b07be357431c44598fe223ec48a8119011e20dc40f89610141104e16f82f302aa13ac00d87f1154e030a203c80f101a154c1bb83ff0366152c2a485fd0d261a5407984070c821ba4395875f082612ec28a80271561104e2a4854b0bfa1a4c34a84070c821ba43ac87f111f617b424c8b9a880f03cc32d86590d5e080c5ae844317a90f163b2851886cb013402b8365078a200a200c50d0d250f16406880f0fae1fec1e285fd11ee1a4c3568ae90d621434287864116510f163fd880f0bfa23dc34985550a1a1964320832282472034401880f0fe2048c4944365809a1afc02b85c106ca0f14272851b05e61f3c268808508261daa1e2c80d1006203c3da8385904e1f5a1b2c553009a015c2e083ff101a200c40787f10fae24a428885fd0fe212c444388f70d2a20ac32c865f0c820de42f686b0869f03fc08082a48653252434f42e791c21414269428b89d22dda136c03103bf066466141cb83ca0c120d4c23b0601060e134864b180504ee61d8369073d045e512868c81470024044404d80ae060c02680a3022e200c29e85bf027606a44388396835314f44a681a9072e1f9435886ad11461f1c11887b506c609ec40587f10c860f1c0ef881e83532534282883d03f20a2a09dc53d0b7e06cc32a81a90a4a21c45aa895b0cda229c3538309186e10ec40587b50fae28ac35886ad06ba190c09d41a9929a06a429e87e510161fc447788db0d621ab42f485f708b218ec32286430f6a072c13682e70ff509b635a854d0a9e1aa401f8c3704ce12a434041a98a0a14a441e81f904d9045e02b880300ae028c2df804d03060ca408b81a910e2259c35a8d8483531f1c40587e5129a1fc41e3885711de236c2fb81a90ff60d3c3da88a31b090d3e13d817f039623cc34641a98bd21f1c35a85d10d521ed4184827b115227ec3c68359199e0b940aa8882822f015c05185bf009a060c194884309fa13ec4b380dd0cda199c33b86a7067630dc17d82f9022e10a400781a9007d0b9e285883702220d7c2b087d709160b9a194c94d0a0a20f429281f910060a2e3f2880b0fe223bc1e388570396132c0bc87b500b6088a136c94d10061f9440587f111de0f1c42b81cb099605e43da805b181508be36c86708307060c026822f04da0a2c2b242fd84221a9a173c2710d6d0a2e309800b0d620d64481843108c619d434f426d907a13cc356863b0eb508be0c1804d045e15920efc68d15ca16820c1c3850099031e0638c98814f20f429480a682831f0c13d87b0814f28340c6404d80ae028c2df80a7009a203c401894d0fca202c2f9859f078a02844a088ed155a03cc19486dd02fe0a2c36284b90d190286304859f040e1a52026c057100601341a780a70d5a1ac41188141101e1f1c3fd8a1b15ee2b5c37b8093106e29cc2398a7f113202842714141809a029c35886ad0c76028c1ac82e7199d0136407814103060d3c0ef80a700ae028c2df81b30caa1ab4358863b06b208c4253836504da1ed43fd87d70e06024c49e8ad3063e0b041af88350dde04ec396847318be0132136c5bf04e209b426884f105ca30ec1cc80b709b109b630a84311836118c2f182fb0cea341a0c1c1df014616fc02b815b18520d942a1414183be029c02b80a30282060c40785bf0a360d940a08553097606cc32a86ad0d6218ec1ac823109a2139c17e87b50f1a1f5c38182c711c220942258a7d04da2634345888686cb002c56389f11345060e0ad8182869f028c2df87e485fb09c435d8c3b073e15dc0a9885a84db0c7c136418398521d343ae803105fa13e40c1800a85cf0b6413885bf02821aec1d0839b02a605340aa803110b6007c10c84a3039a06b401f41df8b92029c02b80a30b7e19540ef87e510061fc440787b50e061dfc35686b1046209dc36e87710c8e11cc235840684ef0f143438b9c84db23841af8a7d006e03b463041e9851a13220efc80f03be029c02b80a30b7e09b43f287f10f8e1bdc35686b106b208c4667836303d2048c3fd848d0d2d09b614385bf0fc61fbc3e286b114360d646b881e90ff2287431b41e9828207a210fc6f7111d07a613882df0d7621541cd4141895205020efc0a302b6029c35686b10c760d64423874c83970f1c5f941c78996131403588f082b7185c17340a780ae200c407815b014e028c2df880b097614f40f486430ec61f920c6c1991799056e02b8803014e015c4a680a30b7e203c3f88c8501b7236c3f240a7814e268c30b866f0cda17a429e8057014616fc06d8c29034213ec093c0f9023b2b1c26c40db8a7a036c40780e182b61a4a06dc579024d029e06d800b0a7a0384053880e81c330a40d084fb0862193c26c40a7814e036c08e80e11a4e056e3fd81478a121fc2070c1470016))))) (q (q (q (ReplayFast.packedGroup 6 0x2df445148dd8fd218f43f348d783c20c121abc1a906ad234631e8b6c9147294c3f3488f8c7a1fca440c23305fd21fe0f588a4842b09cc106821505fd21a6130813a90bb079451385e490b704441c145b38b66086c2d741f3807200ec0f9484780d20a62421c267102706b40e941a983520c123b8c6970d2a04cc2f98c8a8ecb140c5fe84fc8ec715dc3dc475f8fe23444486475d886a14023adc62512dd1d5e015819f10a11d365b38b69054a067c03f8030801716d400585b08e9726640f841f3886e07ca3a0c6b10d5a0d6431d89dc8e232e4c64086928e031aec13486110c9619f2377c26b033619a236fc4eb095626ba36cc06b0a16131a367c6450dbd1ade5688b5a817f006c05f46a58aa6005a25ac27f096919de35c870111ae219a33ac64314090d5e06f8356817f13a405f45738ae6300a07ac28701e9060e2b98182896b12d458b467184f6369a337c2d918f111b616286ce887b10f4236466d85a622fa1d3c43d074d19ae10e8b568cd30b945f646618c3216c21c4c611071118e60228d8882bb18642d7815d0b6118de34d89a7141918a622a86348bdb06745e645e3897224022ebc19716c9057667f812194e22ce42f240f9821604840ae408980aa03e404445778f6617ac3db4565873a0e8c1b68274895f00ec673447788ee113c25744f982e2003a279c87f0d4d123e0ce8222882f111c46843c5833628d2100ca2704010e3616f8d18861709ac1cc423599222052100ccd90bc22ce42da4133846a204a086c27b0b9503fe0a98580818b10dc1c640a7805613e203dcd9109b1015e18882011289006602b8019100501363458a3e8033013402b84170bd2203400c894d1ab6202c2ce86590cb62db448886af0882225c5ae83a70e4a1a9200cc0a70266013402b85c30b820ffc0628417003201ec25380c5009a105c02b85c30b820ffc053813300321ed43c6880d00f617a43fd848f01fe1fc430f80e30c820434343858916c22e6442e410d8f6a1fec247859f0e8216740c384d9194a2a7c27e8a310aa204344ed85d7106d03fe3fd861f058e20340348b350aee1f1c41d80d70d46316c361407b8c3e038c3da878d0bd21a3c2a983c50fe213943e7875703022a7c08280ff00f60edc1ea85010616169400785db02f232740f743c5858e01a41e286870d122e221e2c59f0b3a061c1e4871100520f145284019836600643da4417809a13cc6ad8565101a105c40543379ab60cda2b2c04d09e6031428f851489e7002c09980a7018a015c02685c107fe170c0d987b50f1a0b1c00c85e309e633142b245e3880e1d5c3f8887b096230e43e3827b13f2166448e4577858e09ec57b82c311d22ba457a891d040e29522b2c7fb0fae1b0c54586a9186e1f1a00cc78d058e1414292883d0a3e1fc40fc87fb00d2238c59a84cb0982287c1e486d90dba006409c80aa89e710c4279881883bf1ea4163878282a304b42a8413380ae01342e185c1018a05440ef81330a2b3294677441796da24441b2c42311fd04ce0ef87fb101a0b941bb809d07fe04cc20b84e9082a1fc465284b109be145404685650c3e053c4bf805b09920f045748ca30d5a2d8408c83648acb2064662413383be1fec40682e506ee006c04e8ca50a2a04cc00587410c3e1a1c0a7892a826713443f889150962023426e80c307e204cc4cb45158a0a149441e87f103f215040d2890d0abe03a44f644f3893e34ca19bcca10d59077e172851f0d72055419b854d0a9e31e401f4151809a05446ad81df094d134e27484d083bf013402b85c107fe05444a6880d1ab6154c40585eb03bd129e65286ac88b31a2c26341df91d61964356844108d212642e987590ea60e9a0a8c0a7018a015c02685c103be054418484a70c3e20ec0828bc908b1129e02684a70d86077c34f80c4895b086410a81cc894f054418480a7018a015c02685c109d612b430f883b094e1162256c057009a17040a8830903be029c062800b080e30dc3ab84598fae1ed43f88ccf0f8e0b0413d829500d62a5449a415183be03140268be903be029c0628a2102a21164185c7d70f6a333c3e382c1061609ec14a805b14c2042a253c0810f9d1166015802d189615342a7803f06e219aa0efc0a7018a20f429584590676077a245c7d705821ed20efc1df164d116602680c50a3e1b0c295899e8827120432841df8c761f5c3da8c210f8e075c185827b1881029e0628057009a170c0538413129a0d0c0ef84588827031405383431212015c02685c305be17041ff823b03be1a9c2f48bb70b3e1a1c2c4880d0ff632943c68ae90d5a2d845cc83658c82217211dc34306ca077e29481df1079029e0628057009a170c11d86c3014e1a8c1f7c3391b0908ee062851f00ae01342e1823b1ab6203420983390d5e0e5c6b3853d07de2db2209c94d08b108ee02b804d0b861704062851f082608ec245818f199e1ac429e8b870ae1122e1a58bcc88d7176c0bb423b8a3e00b401589030eba312c11d825888b31a9c2f48bc11799104e28f861f00161a9c28f8b53141a1a6c203c4a510310d963538ced00fe187a10fcc1716a5080e0f68c8c8247142449440c580ae200c062804d00ae17041ff880d0246203c2fe87fb0f6a329435686b115d21a4c4c987030c82143436e88370e96046426f84e3096e0fda091c057009a170c1b282df0b82) (q (ReplayFast.packedGroup 6 0x21406a8b63056201623aec611101a1fc430c880f01be1f1c51380e3084a2b44161875d0c7e20dc50189628ebb1ab4357854914051bce03c82a486af10dc1ee897081bf037c51380d706ae153c2a685e7938e00fa1abc35701be289c06b85e90bce2c843ae43578c32184406f8a2701ae187440a880106ae1fdc61485011462176c379830686af14f406b83570bce1d742828107122a244c48d808d076e1fac02c88228bcf035c4e3803f134a0dcc08483070bb603421abc1ef03da31642f3847f0255037e51380d701be07bc4e2810909fe10d409540df944e035c435861d0c32343406f800f0cd6041c1ab40df9a1a10d428180fd01be00c4213800e940b12c4443499f82aa13ac2be44bd8d0e1a4c25e859c820711841ce839b0206085c018409f92de027a47cc08311f120ee323833b1076257434f46478d4614e44cf4035806600d4323411f8106047a4fdc02d12d623324fbc10504320a841a643c3986634f44ae424b84960f0c51748d98c8208123d6c7f90ffa17ac3ff45a38f72168c3d9432991b214bc194875e8133026400745a38f5a168c3d749f582aa1aec1d1475b8b721d6a440c7a30be61e7a1bdc4610cd60dea13ac39917ba220413a408b820a022c00481b093db128c2a6858093c709a463b47a58f4a1e5c5c587a280ff01fc54049ab80fe0b5c152462f8c5e18645a9886110b204244d5407980f2003a4f0c089054902a613282a280e302a4055804300e1275660a805e93a32cbc14b8b35053609fc18e8a36877f1b241df88349397117426b49c786e22c521bdc30106f603f401849c583da0c1207fc6bb01fd26ee60e8c5290fb16c42d7819f10f926be10d81a2930b0b7c4ec8855056d24de22f84d8889f113c2ef40d181a214022bfc15509d624da277c5810afe12ac277420d841a09d241fc4eb003620fa4c0c4e70ebd25fe36484c1074a13224b8cc2900f525be35682310d61220e17288828a6b16f444f447188e205b429a833d0d4522e630c869f0b5e117445c494188be134247fc4d109aa117c327462f86721a84351886102da18bc07e8d25032e207247bc7e30bd61f9a479c9810fdd230e28888bf8bf21a4a44dc619153922264b489e50abd20fe25585bf083d204e13885bf12e11d7e29784d48ea313942978a6a8dab00ac0f28c20893f139c534406780ce131a20ec08516a10ec633581090b6a11741d88d230061014e3b3805311e5105625887ec87a726645f78300872714bc47f42b79aba00c2135c5ff176909960cf80308393188c56641c182f20a6a05fc66b188d02de36a87510962245426e894700060fda056c03102da25ba04ac41d056e13a404a80bf0686070420a8411015a063401840ad85ca22fc56e8075015a003c05b834305ca32a40e4839906de222401f41c1817e0d0c20e82b709d20254172801b072609ac1328031093e01d4056800f07a630b40e084f986de0ae224fc2e5117d0e4e05f866d083a19a40cc803105ca006c0e980bf06860adc03a80b709f20d441c983d2817f006405f43d387a600fc1fc883e817f127c02d80be872707041c9449f856e13a4275875e883b0254172807f029e25fa1c9c36f11ed0ade04a8937056e05241c942b7883a006c15b8019102609ac018849f085235ac2104813812a006c17280c1003201d415b81d30cd205c4007819907f231b4018441d8036107400c89de883b006c04a89370292230c2a8439395ba00fa15bc2e500fe0ace0a789ac812b006404a423589c21fc2056c18f0686322204ac09707260b9400d80ad056e0acc01f83f9012a08d2159c2e50036204a056c39305ca006c03a807f015a226c6b982b3083a0fe401f881384ca204a44dc00d04690ace6b983d310aa00c413582b2907f127c20d439389d213ac04681a58fe206943fd42b383a60acc1cc4351807a00e413281d311360e6215bc2e5003626b420f841d029e115c42a8c69006108d600781d1831e06ac0e840bf85ca006c15282a7071a063c05f81d304ca0e3c05e8097007e025400783f918d902fe172801b017e0adc05e40bf85ca0a9c0e0818f02f20a941a0833f065a0e3445f8865003605540a48393056e02fc0d682ed007e127c1a8841b090a20e44c287fb0fe208d42848d1286a30edc1a8845f18321a1441f48fb858e09fc5ef45839456161c4a088ed082e23ea23dc47b090e160a4d5ca270b6a067c0cb8c1908a600c23bec6170efa19f24d3c19f0b611126224844b1225265e2fc85fb0dc11e663cc82cf0f0925665c689590cb110963018424905720ac49f476581ba1d9235bc0c902c60bd2092cad1024a1ada4cac0c905e9264610781f09307067417182a292bf094c2f8865a92ab196c32c8af1168d254e2f882510cb50f0e1e1883688cf21440cd8030861b2d1c41a830d0701027e284893d121a2a8448a855d0abe119c04f435587360e8461d8855043a04041aa409f821e027c4f2493b8fd2236c40348338d4620cc34f49398b7a31121cac395101d24de17289ba89a7134c560492b832e16d2480c9010f8d248622384410ab9247e2f1868c923309ac4d5490982da00c435382190b61240e17d884b0d4d24063da8315101d20ce4b5883291ff28243514261865e09841cc48fb864e29f247bc149127123ce4aa876691e300e43a5c74b060d223e44787f491cb079430b85e09147) (ReplayFast.packedGroup 6 0x112c10486dd0016029c13d85530d760554052876d0d1a1e84441835907a2058c50f8a7c80172b7c18a86970896029c022816f04f603d400582f509761dfc3b68cc90d190bd60b787ff15be0c5434b844b008a08242f4827b0fea29f427380e70ce2058c062880703ff23c43e740c5841223b42cb8d890d1a1ca425c84b70da1002e0b780f515be0c5434b844b008a082413d89930dc21b7438c800b02fe244a005c5e902f2002c40340a7808a05bc18a827b014e1e4407a8adf0d2e0b1c57a898d0c16082422586d30dc229f40ff870b0e3223b41c440a7814e005c18a869715be17a40228179003203142c985b7076e0d5417a8a6f003e25c217ac01703662b7c18a869708960114104827b0fda1e1c17a8993058e182c4cb86d30e321c2c1c4c18b15ee1ada062c315014e1a5c56f8045195e17240628c8b0b360bd41aac50911521e2217ac3150f0e0b1c30581fe818b12ec0538adf0bd20c5434b8505195e03142e48017003209c42258045041205e413d82d9039e06ac02081ff0f121e2c4c9817f0b2e1b8436684b70d1907fe56f83150d2e112c022820902de09ec163898d0da61b9453e860d0e161ca40bf8d8915ee0322053c01903fe154c18a868f05d21a5c05280a70533217c14c40a78d760a1c15d80a70f410a6613d8045062a1a5c56f844b0eda1a3410485530e8e0a520ffc01909461aec0228179062a2b7c34b85e90a0a26c433d826f0c92121c65780ff03fe16dc01883e1136907fe25186bb03fe26c42db826f07ca307407f803083ff189c3198c1d01fd029e138879307420d540a68881007e007c4214047894626c434189b30cd6198a022c27b062a0a640b78adf0d2e112c07884cf0b26011c02286d30c1a1c2c34685cf12c5011613d83150d2e2b7c5478045108e14242fd81f9099e1c9c4a282c511ce1e842dd81ff0f121e3c3c283890e02029c01f41ff86b20ba44ab875d199d011613d831505322b7c0ff82f5008a2a3c08a869701e21c244a244758d7611d2023c27b062a0a6434b80f115be251425f80470dea07fc54782f5022a1c2606487090df2263a37ac047097e03c422586d30df6263a267c27b062a0a6434b80f1128a133c25f80470dea263e163806e923f28c42a846f5862a1a5c56f844b04f61bd437d87050da607fc54788ad85ea0d8c06444cf862a2514163827b15be32bc2e483150532200c18a869701e22b7c225827b0e061bc436986e50e161bec39484cf115a3622393c80d02df195456f85fd15fe0c544c3869702de03d448f80e70ce2263c0b18b130e4d247e56f85fd062a1a5c2258aff130e09ec36986e50eda1c2c38d87290d1a062c4c7804f02c6362a456c77f062a1a5c56f827b097e018c34680c9022a22b20b7c3150d2e2b7c2258aff130e09ec4a28299058e03c436986e50e161bec39484cf097e018c34688ad06c20d8c0b78994915b0f44456891f02dd07f60fe83d0931f0c5413d82f10ce208a40fe4747897e29f21aac39b0e8e0d524b8c5bb04e20b640ea476d841231543b6496385de0bd408a8a3a923f00cc06449138eda247a478c05b053205e4005476d8b2e1db21d4c3a914c5234e35c89fc827704ec01f48b986863302422c019113d0ec6042816c8503162c140868c81df186443088b9152e1a7c1d885bd11a50346084810501a210dc68f40eb81d603bc0554821894a0f84210412b82560bfa048c091011e208231cc639035235f231cc0dd108912b63c9803f061606b425644f386ba191435743d3953e0f4a267c06f000218e21a5c34b069325741a484ce869713cc0b6808506962d42279c91311e213ca489c4d911e30f9446644cf92ba067c154895d033e14e40b684cf0b691b7e50b87aa823f0b8c08f43af86be263a060c01b03a212ac27586df08420ebc03a81af0181231e13e818a90b70d7c42d48c385ae2862440c6bb04e212ac604486b81da231a411c67d1362194a40dccaf101d2056275876e9003152c5d4479386da34822f9c7930be60b3c44047938f4e0b3c3c945f38f1e17cc3c547eb8d7621541ce839b02a61e061378030845f009c2258443019a28cc11746d7878e1a1c2d088db030a061c0bf8a1f0dae1b7422584450996103403480148ebb055435d88828b3316645544711921a13145288a66817f191c05f8b52822f05fc08b86f088eb055416d83a0844f11d411386e880cf144c033460f8a221e0448945699746230c36e8113160a1aba2afc6010636061c3cd453186be258a26dc64106ba1aba235c5470222157a20ec2c508da0a5c14d8a370d12082c5244395858a28cc2d08c870c1e082c59b435784fe018c14b41178d0e1a2c08b40cd92c2167c2ce817f077d026604c80cd1a3d0ac627384d514d201da06cca41152101f604d88f0801f01f400740d381a6003a066c0cd001d026e06c800e80e701cc007407580ea003a02ac055001d0106020800e8013002404d42af8f2e1ef450a87ca81bf020429884da81ab006c40d40598c32203c02c80d50c32037c51385e90d2a1a4c184850505621074157856885631844513805901aa17a430c869506121af4169834f19460d641ce42af97261c443e840d58c32035202cc61900b2035606f85e90729029e2bc89d480b3187406f875d06ae00642bc8a270c36029c04285ad00b2003c2eb82a901f60abc235850080b3))) (q (q (ReplayFast.packedGroup 6 0x3b436283870e2a09540c5422f8582157c1e386d71a6e13242628063045e2c2a215c5dd00d6166c4e844218ad20c84565441d921a2cbc264844707821b74366827f147d07f65b383e50b6a0a8426c404f809e07f2208c04f097d029613880a4880b12ac2dc867a879f116c22743bf84e20b7c1cd43bb8112316a1cac0ed14f9052643a84be824b0b0c374812480ff13a403f828a81ab052406a428f8b3e0a3c34a431584e227d2173c5bd13790b26522895880db13242ee806c857f221c3078836857b0b9403980bc84eb1fdc47087d0849314f461484d2848309042f241fd89a213541ef8d96839311ac4b488b6838711ac18a41bf89aa134404083e51211069e49e855d0d261a5c5448445185506460c8879882d7268c618867b089a1044018842b091105861678a3c81d3055416b832d06ce0e7435d8274802f058422585e901d219544018185057a141400b880f02d61fc41ab81a70ff61ad435483090eee070a0d3c1850a160e54261841c82d71a9c18487770536168402d83b714ad005e22582bd030a0c7c30482930eee0a6c345827d04fe16840788a37077e1b843f886f90d9a01bc1dd83a50fca005c3fd82bf059213741248a4282c303a4282880302c2061415e8777149105864018309063e203c5248bb3129903a64018185057a06cc406825502c2110c2af8a75037e03a407980290e9205ac5248a330d1216242028599079505ae0d982bd030a110c2af8a7501d2209c0b581a681d30ddc07441a781e62c2a0b5c5e9057a209c40782550a0a156c5a24161901a0954401865f0bfa058440740e982d603a20b0c255030a0af40d9850506ee197449f85e90896180453a8a65121e03a65c2829b02c203a40d3871f0dc1019601b872e802f139400b8803030a0ffc25d82c70e062c04173806511f620d401486dd14f21c7439687490b420f2c00281b9079d005e00b8844807316e41f184e509561924210819b0039005e1438039050e0f8c0e481fd101e005c63e8505185e2b020fecae30ff6203430c8c9e83930f8c27481c902da020426b41c9901e127454240398bd218cc31381c9101e192434a89011852035c0fe8039123d19262728c1d14d518e616984a909461e4c3f5456784e2159a306c3990ce60e722e7c6431015168e28688be8a731c0c36e449b8f6e01a43c740c38296025c06144138b461eda04dc09b06010a7e53b8a78846f225c11b425f94f2168211bc6e9093506c60b881b082b3018c417405780ae056430f80850cd9056602b83430d4e25740ac820f1171056602b83430d4e257429c88d310e2326c209866d0bc21794257848102b200fc12f8237053e0e62209c8710bc2179466c84128b6f0d0c2db405780ae0ccc2dbc5251442035c31c40578b9e234c43883770a4a16dc35385e90f8e1ed4406805701eb0b1c3c6405781ea1fec1618af715d21ba439580570cbe17e624b87e480af015c02245b793fa1a744f9886710e216da2e7c871101a027446983770ff61f94652891b115603b444286ad0c8204444f245b78862249a08fc081023d0b1616285b6856723ac3ff411f85ca0aca03fc01b05c601fc08f45b7830a0a5a173c31f05361ddc02d85a1076e0b9a06ac09701a90b7616e89ac818316fc06045978c7e207a113c2270db904be0978c0086eb12bc1ba44cf8bd61f52111c18f044512fe00784d488eb1a6446f861e88130d0c57043d181060b8c0ce82a682eb0f940ba429d8b760b54432426584ca330a0f9c5b914dd068601e82d90f2622c20bac6250b6d01f65b381a880bf03cc53e4039807201f40f9843700be30a40f28d4f043a2a6201cc07d001a037401c83730e950346657869280fb037403e81a106e6266203ec07d025e04b433c80d100bd01f601d8765025e19e402f8439005a0374183807d02ea269406e8c7509b204b409783d1053a0ae21e8c0dd18ea134426c812d025e021c05d82b881a303741808999086207bc068803086a308640c982d706a10e262fd85f90db90dee0cb86ca86ab2ddc67b80831396309a1a8c07505490836119820c862b25bc49e888885eb0bfc119839885e3055440a4299833a2f342dd819d0682214212bc19d10b216da0ffc51113cd07f606b84fc82df0d2426c83e5141a0aa208ac27105ca2faa083c33317ce0dec35040e789ce314404089ba8193084c47f40c582aa0b6427585bd0afe006c4d686ef012e20840188105020e0d4401f84a113be267a053c19d117102962dd889c80b3020c5e8819918a1013e1ea84d0808b2d7412b401985c227d200bc059108900460188c1d1121002e272876e8003002c0d980110efe0002005c31500161a5c14386a50f2a005c052829880230c54005869715be17a4022827b05d206cc000850f01ce217c1788671058e0b040b187850fa21f4c27380c503fe35c2000cadf062a1a5c2258045041209ec369876d0e160002005c0a7008a05e40b7831504f62b7c34b85e90412112c005804f0a1e039c42f80a505e219c415d87a106b2058c13884750032075433480110fc203143fc818b0b6e1c6c1db873b0811013e56f83150d2e112c022820904f61b4c38582f5002e06cc3b680018d1a013c0008163115a0bba027c04515be082418a869708961b9439486e10e321b4c385827b031623b46c4804f019200cc08a81fc85eb011456f83150d2e) (ReplayFast.packedGroup 6 0xdcc098445f907614bc1f785371441047605f85d308be14bc05f88330ad6047421c445f817e14bc22f83ef0d4d117e4b5852f017e0fbc38d802f08be136454f808710391c6e0188213060a04ac54f83b1183d11d641d860b08ea30e2351cac70bc91a8656484fa821b10c40868b6b00ed18d626881bf07ca169c61c410189561dac2c2810108dd189e61b861713d61a9a027ca9f0c4e041419d8087009d189e51089c50056013a2e9c52f09a21d7c54f8c748ba314f44b3411d89f62a7c08e453793e2035c56384c598ba13f221cc4fd18ea31721f7c52f186e11444248a09157e14020ecca9f09f904a60ec884e817f04a41f780be884f343c1cb43498a6e0aa438d84d4825317441a4812888470d6c3e54349817e0ce46674129817e07dc5068537067210c46c881288553109c26a41298a6e1364086845f188d02fe29280bf0a4a0aa4145812885531494094842308720d2435385e9055205e44a6859f100510e629784e509a9108e2928085084610ce5f488930d4d108e094852f09ca108c213cd910c4e1342211c1290a5e139420880850022078446b812b07d6128435041298a4a04a405fc5910d4e184c5108085005a02fc36182a9054a0b5438f89ae84f31f0c2ac893482df286c52686ac82531a9c35188c30252109c31a86c282531a9c0b785d113f617a4351827902522d0426c8c5d1b22003c27e8455175a00ec21c4129884613ec280812917ad108e211894d1ab607dc2e98d6684f31a9c0b785d113f61a8c2198b4118ba13ec425827916dd10ce353816f0ba227ec351800d111a0ec40958903042613ec2b588fe876310cc5f8416f876205ba1a4c4c506921b0a38fc00d183d1c765638d908e3710c46c84719886214021a4c623069223340b786a7005a00bc15089d28e2b0b2c3ce8ac30f2d18d604288928c1b10b40074451821a2a7c28084fd08a23172086c4d509b215ac22884fa81cb17a430688710bd214943538c9301ca0c2443387c9100a0f9408640e58ffa204465185ff0c0217a43538c9306121f244a28ae904f618d4546817f14061c8c0728d888c6b09ec14a831304d62bdc1618ae90dd107060e085b485671ff415987f88c2f18d4018895d09aa04143534575934a2ffa093c52514421644093442789e2135201ec00d007a109c0f843a38a3a15e442a826f0c2e15d41d141cf839a073c2df801e8e1b310c007470b88621792384c0d70e0e273c6a54707886e177a285c9b704c707946a7836b09ee098a283c43506d50cae28585070655132e2838abb09951c060aa86d706d61bd4197830a8deb05542bc86ef086230ec03980308ddf29c401f854f09f51b5e21a85630409165e32085968da72c3c2ef46d18bbe239458746b78ce61ada306c6b90a5e1a7a2a2c59d0b4a162c10388ba80e7035c4e2810b00e610dc280414f8c66053c198860c840b15e469540658a8e1514355865d040a2d7403280448b6710c427d4495868e02b2087c4950a82125c52c88ab110a245408789ef11b227921f6c3e30b7a16cc40b83ec8bab03d43da43ed849233ba183c3e1094a118c21685d5060e03746a5803f12720fb2367c51f0d4d1b3621484628d97147c27d42678b76099c33e46b792a2342a354c54f09dd121616b874c87fb107c24283fc8d0b007c48c803089031aec251848101fe26fa052c6bb014908f6134823d0d01071628e85210f021aec4d8868506d60712350c54d0af91a7628f88a68d3312ac49843b3876629ea33cc75b0eae248a33ac52b00610af61eb80ad029e0af217fc5bb12a1090e2dd88230cfa090c11e82fe83b308a40ec467387ba16ba338c88709b919a629486a68cc72a7c0da46498c862b9a313ca2d129634b427e460b89d22242304c74b138213f2267c0a3044507ce3ed84cf0fb1037e47987f4807300e406f8633159900e601c86490c4e07ca2eac5af0b6a16f43aa45ad896215044868887100225bc514881e8653139c194459b8a3613ea12ec1eb0255092e128824a808b011412e409f8a82027a2ccc6890b31158e015885c8abf1a3c689455d8d1e1dc21bac24306e912b616c84ac8ab70b042af43298d6a0ca2008c4e50021119e2dd846682df0d240b74557859e23121aac2e106a9030616b80c0856f0b5c15b411f89d2047a0e8c2d503a1040e335810281bf13a406f453f8b7a1bba130c36904c1143e01788688a1b18744d3438d806201e467d838d034513761d7896f0dd10fa626c828b07d1134e251857b01fe05aa263c94d0baa1e8c4028a490f6d106e252841a898b0d2435144c38f3628ac30588e902fe20b225fc8f70fd112760b9899083b328e40ec446188c22502244c74119dd04d609a835f0705013e4ae804e82df13640b783e50b5a233218ec31f0582238434a850f0a1a17ec5498835075e0d7418e446b8c22178456685df150631ba22dc2c1155a1b245158b3502fe2adc33a43238dd20c8c49e870d0db90c8e19184018ac6100215bca0d13560ada0fdc35b169a0dfc383883503f62a1a054c2d7141a26ac054444f86b6155c50d444d8d0e2aaa036c6e1146e1be40364445810633b2221c92107950ee635383090b950e1e13f86cc863b14fc16f40358a8e00d435642df8d9e1ab212ac32d05520a9416f81a28087010c36440238582008c18e8a3f00d60a6c345827d04fe132426383c70772)) (q (ReplayFast.packedGroup 6 0x37e32f893f04a60622035c06b002a356c08d87d701be043440240df9ab6037c49a87c881bf356c08d83ff0aa617ac06f411b8fb624d43e5410d9ae21b1a06fc63d0d5a23ac32c8469088212643ac88d10ea610f2043c117018d01ae08d868f009e154c00a80870ec6122c06f81f307fe04340b98805149e17c42f786b3140a136c41b881f0dd22bb451f806b0e2e1d6414d827d0932283c0c54173896218042ff842b140a136c2988836821b12c440888070bee17d4378810d0e21021e17483ff101a200c04387d6826f1bc451580c6810f04dc04384b10cb61964359824d15e205ca0bbc933180e05940634087810e1fca09bc88f0f6a122c066c55b0962190431f81170a62165c37686e9083a01ac03180cc82371a7400a804f0fae0ffc4068d5b12d617a42a9811b06b20d7c1ae8b6f03ae084c018843b026e12c432c81738592173209bc7f3109e1fba08dcd5b0aa61fc432c865b0d662bcc578824d0b99010e34681e910ad005600a87d6804712c4556891502d20a0402140158046046c00a835b01921f1a08dc015101a008c1ae835b06be013c08d80610fca200c1e384b1110a1774374812784d6255208dc63b0c7e1aac2cb86e90fe2049c3e287bf197e0f1c0b485dd14ee09ac09b40158046013c00a86af0c3218ec2f085df19fe2a5c107851f02e61ac429e86190e0e15c40944015802a1aba030c04f0fe1009e24c8b470cbd00564018023101a013c3f885310c8218fc31d85c90aa61a3c2cb86ed0e621b6c093802705960b3400a87e5078e103432b849311b629b44c4896100c21462013c7230dd212c4577826b02ee1efc140830d004e0f240ed84c9023616720bbc7310e2e210411788db14a614642c58b19092624fc0c4413792c2236a094c61f0da5049e36a811d0a9e153401f81eb06e2229208ec51f0d9610c421b8c370062342c06b89c48193186436b851f0d9e1bbc2188c368047008c0648d6703ed046e34482f712c1032601180c90fae2c7c36340c98fb6108c0fb408791e61fbc3d785870b3e061c0bf80c68047013c043802308e2147c3da87d70fe220340fb8359017e1a9c61b843b101622143f289110d8e046c31e8126817f05b434d80c8810f008c19c81f706b20c0408e869c80470ba42a9804f0d1e008c19c894d0fe2200c05f817905462c6c28f88a713f60b5c04340bf8b3e215c25f40238252104c24580bf0b0e1f643f388110fe6008c117412988261f5440287e3100e1fbc52784910a622814093c4db0046257c41b40bf817e07cc25f80df10ae0f1c1048d510962112c086c42b161502fe2cf818702fe02fc06387e711b61fca063c9110d8e18f45c6811b025102fe49d87f4810f028c044888c809f013c3eb408182f21982027c0bf009e0204292808714361f1a05dc27d070d020606380810176188c05f848b0a4a1a9c1848c3707ca136402d81c0818f02fc3da40bb809e02043618c72816705fc2d040818102149402780bf072e021e29e8abd026e343c27e835b018d020602780810166325405d8525017e043461b833d07be182c26c8a9f010e1822086c5250866032606b83008177149441d810d0d8502e66a589c10e9502ce29280bf0a7a13f406b8433067630dc1ef82488103020429280c90166013c05f8bb10c261a9c18484c5069a253c10882190d461364268805b09e202e405d88390cce07545628bfb0f52122c14d4081809e032429282a909e202cc04084d9158e1baa040c0bf009e122c29282a9099a020444983970a4a2af4687827b0771032629280b30192043630986a7186e0406218850101f71c2406e8c308193013c05980b5112610cc61b80c909b20edc5638c750dfe115c27d82f905f603746a589c11a7603ec65a8c8c81f708542e2867e8193013c05a8433061202fc02d80c9013a04045638c7509f6037429e89c1007e1194245896f0f6a0a54345827f100203ea080c48b0ff6329440187d70d5a25bc2e785310fca1ed440f85cb101609fc22d40fb928e137a064c4f1153e31d426840b581ae31d426c84d1010213c2059c5250166013c36180b50c8e1a7c262861e816b02fc41940b38a4a013c361883b185e259a027c04f0652013c05a80b30c462cea05ac6b50a5e139408040b3809e02cc563895b0a5e02fc280846f167603ec315834c8167013c29784d90a5e11bc4a48b3a809f02fc086804f0a5e139426883d50ebe02cc0408077002202d4510861f03c627dc1208176816b043429784e5017e013c15440b38ebe02fc54f852f0a2e13f2027c52f09ca13441ea83df0ebe1d4461b86a7009e11d403b86270c2e032410d82170942153427d857d076602d4059841f17a6170a027c4d107be013c54f8626821b0434297812709ce127c4c081bf09a201dc04085a70b5630fc4dd82fd02ed049e08681d90a5e049c63980bf08a2164430c83970a7a13f407d8031042221b42f041d999e2049e086852f024e139c31a4127821a02fc1e1852f07de16443538439023b035c0b6410d823a139c297898109a22b1c6c8852f023a139c2688393158e1a84280853d0a9a032461b869b07b2043467740c98d4e0324095411d88be047429780bf024e13141a6861f04221a7c35184d918ba0762262c10501f613645638500824f14bc3238537158e049c26245379b2213ec2b584d488bf047405f845e8263) (ReplayFast.packedGroup 6 0x19b402d82d30686063408482c315ee2ba4376881f0e9e020404480610a7a1fc42588023154213241d28b60810300541a18057023a1c32012c015000e22e401287390f8e012600a836715f5009600a88b9031e1f1c00a83670b6e03ba003c0071ab624140844007800e00540848049004a02741bb82c315ee2ba43f88541021e02da024c04d000e033400a8025158a015c274811f0a4a0d244338a20804b03343e34007809a00541bb8049004a1fe43c587b30fde01a404087c5019a293c40289110d8e2ba42a388b716ba08b4072879f099619744a9846d02c2155452888e3038e12cc003408180d209ec57a83110b5900960268049017e023c0128ac50fe21ed4040801506ee1a3c043849b0f460b1448b81850d1211644a1832a804b013402480bf011e356c0728ae903ee00940ef8a8d0e4a037c0634025809a012405f808f1ab603940fb8ae90f8e2a340128725018d039600a82d906660d9c39f897501ae0e641858031048e14a447a40df858e037c3c7402595ee2ba4161881f0e4a041c52080e5004a1e3a083c0df0fe5023e3fe87890f621fb404782c7020d02fe2ea804d00921fec57480cd017e151c3e382c30fe21ed43c680e584f629040348af50622297a05fcae90d621ed43f887c7151a1e3413d8069022e130447184c90b321a32028c805191e2442024c803009a0394024805100bb150467740518ffa1e242ac87ad0f861ec40868141058e0acc3ef83a90882130c17586c680931754084804d1946039425d801500ae0ffc3e3878d05862ba457b86e9151a24143a186ab0f6a09ec474826b00920ea422140498b3a02fc343805d0092014208ec52507aa10dc03d411b8a8e22da084c04d0ff5039602680150e7e2a7c4ba810901ca046c04040e5809a005439f8a9f021225d408d801506ce2bec0eb8d5b098e213c0728576823700541b3833305b20c2c1cc8d5b12ba091c4d08c92821b1ff42ac884e8213005439f8367066625e4624895d1442136402b83d501a5041e5208024818f037c3db408f8ffa15643d687b11456213c4838163018d0146047805081df00544148c4901120952043c5eb1456021a06cc9b918ce13f2066c0c9002a14ac294861f0062079428540c9802a0ccc3538a2113e210d42ed836b15f502fe4b0859c81231c7426a408186321e82026c0150cee0132027c22d02c1013600a8181009a013c40687b5129a005435c80910fde12c44fc851f01021f12048c0150d72024428f84b1017e1fca048c01513f202443e48367020d02fe488836511a102462f5813681032f9c00a404f8a3e102400a404d802a1ae42978be711a6232433b8733043a18a44338d91126d00563eb804d009e020400a8d028103184c07d80810a520402040c9c7186e0c04182837303ca00fc01884350a5627c2030c0810cea13f2027c80b0192013c00a87fb0fae16342c7868900c2329405f848b0f6a24545a58a050a6225bc0488a55128e0c6c5de404f80c2005402780cd0fae32943fd896f0d5a0ebc0d287b50c86242c550804b128e207c13e806912fd033605f80c9802a361205fc061009a02fc31188a70a0a14ac2948031033e2c6c02d890c804b00945158587022e287c346827f146e13241468c86817f1f5c40180150192013c0268655129a1fc43fd880b0d5a190c1d7896f16960694258868d13d2012c05f894711b604f411b8560804b23bc01240c98a8200543fd40818a5216ca026c081002a1b0c02780cd0c3218bc430869f021201343e987ab01921ef41a686a5043203ba026c0150d86020406680d90c76013c317848b0c321a7c282886102120c243fd8135126a032427a87cb0f520d3402681f9042208644db80ef0ca20abc11089db15d5036630c869f10c204242f085df04222592066c0cd0fad013602686d8819b013c00a80d909161fec3f887b5101a033440140d981020054361821e81030054040810d002a1b0c06480d8821b04343eb40df81be23aa086c04f002a0cdc6ad8c9f126a1ff43fc84150f5a257c0bb40df874e234206cc2791afe2f64650816f0f9503362ad84db075e2ba408b881f14aa130436c40c99a7e30ca05fc5410bee19c436e4081949a367a012ca2b0db9005601280150d6a147c2e8839680d71fcc2c387ee804f03742a784fc804b256c00ac015004a02fc01380810916186415d806b032202a40168533094a0f844958463162210bc0d782b906ea0802040c48b00d61f5c16587a480d716f4247819d0bda041431b816d04ad009e05f802500d6186400a851f0d9e009c1848a0d00c20e5c06481451b421ef436f89450b7a0202064c6ab0f6a03643e340bf804a0324035ccf1004a11c400a851f0c9a07dc1ac80bf114e1b3c19d8c37094a0f843668306804f12941f08818804b009459388030fae00940358015009e1fc425883ff0aa614c41cb85490a3e203432085970e2e0334160848b05960b3401387a10f1a038c2ee82b70c3e0edc20340cd8b2e1c5c2a486410dd21aac577826b019a009e374875904d6009c1e48af10b4a16742c580de804b1f5c401810d00c2046c406801507fe154c35984b1140a136c37486ed0eb2049c01285dd09320f0432c85950d1a02ec3da411b901a043403088030c8218fc3da848b096214c406686e9085609aa086c06b0672147c34e8a210c42035c08e81a90ae9)))) (q (q (ReplayFast.packedGroup 6 0x148c30a810080df14f42814069886a140a01ac7fb194a24f43b0870312de0114345893d0e061d8436e85e302fe0a4c34386e50eea25bc031808716fa00d4348848c808b200447e404186ee0724282871903cd002e00d800b00ae01a43da80070976154c2c180010f8e1c0c0d9880d1016209c2fe89290fae1a540798a7d0092218c21d89ff0cbe18ec02287730e5610dc21a8a7906d62774020406980d2015c3da87d7063e154c00d84bb000223b4381882511c21f1c40585e90c0e141453e802701c630c4368406980d2002c13886bb00ae006c3da80010f8e146c0138053186213f428085730a9a10c409d406980ae006c25d87b5002f202c2a985828017006c25d855300ae026c3da800b0e0620343d08929030a2c04034400b8036002c3eb87a1002e2382005c3770caa1c0c00084bb0f421f1c0c28b010372146c013800b18621f94595899b010e20d437085e90e5a1be405d8bc70e0e096c162804113ae01ba005c6bb0a36009c5a7800b0a9a060c01f409b80ae154c00d84bb0f6a32bc4a68a490b061e8a047c67b1506177a044c5e10efa19f41198272810f1a5434980f30e06017c36e86e10a822ab405d80870b3e0a7c14b4087920a222c118817f0bc6200437e406980d229f2040c09b007d01a607880f30535019e0a9802280bb1aec16d815509ce278c4f680c3007d0126079859f082e081c53e4043903e165c44b89fe80371fc400d80690092006c021805700ba0b04030c09f0ff5017602e8043800e1eec3d881230f71006e3f888030092006c3da8057070a203200dc80300861ed400d80611005006e3da8a5d058e1e34275815501aa15fc00d82dd011a016c258823509920fc41db84190942129401f84ad006204140d0404380861ed2024c7f10092019c034c7b3000e1fe4611880880cf015c033804900d21fec040850909622a92040c50905121162034c48b06ee01a43d840678fe2001c0248081010e202464587f914021f1447087d50d2e03440338692810f0124040806180ae0176381805d010e018202ec6890d160172043c6870b1616240ff8159089a0a5a040c0070f761ec43188069800e027c3dd405d822e1a34381877f00b9012602487f080cf17a418480fb18b5018e25b84b900c50196193898b0d2d018e01486dd0e921b141e580b280a7035c4d180fa8093200c3da80490087015c3f284b1078e1dfc42081690a22018c0218a790a7101263da804900ca014c02b40658916297423c883f022a04bc3ae4061822e0182029c70300a613ac25587a10b7e006c3078a0507fa055c40987d680931ed402b80f50e061dfc08b80610d0e1a240ff8aa500921e32030c7030efe091436e8a1f0d1a017613f8a3703d2168202bc007101d014e0c281170e061dfc58083570dba28dc12f404d90020afa024c0490db9008e1988022809301a459a8a1f09921664346806704fa09fc51b4015929a1a32003c007119e0052012c14d06de0e82011c36b073d00261ee8d5e800f0054003800900460d0c054862d0cd1008e0048007009a008c01283370c320194631805300c10096003804d004a01241de804d000e00940848009002a14fc41e808700b900960848023000e013400a837700ae2b1401287bf0f2e125c50380810f9224443638ae90235015e011804d0212001c00a83770366015c030c61900ca0184043c0150c3216444338345068e10c40948d33095e34ec4dc408180ca171c0ae40658c320054064883d0a520142011c80d0012001c2928a85009a008c0408065158a13b42074065800e008c026801506ee06cc1f680648103149464980b502d9008e29280150046164443383e50862226a029c0150a7e16f400d89510b5e0af41eb81ae80130024406402580920202004c007009a00540298009014e19b445c82d30112065c0cf883d0a0213f423f815113821e4c07b4009809a001c0048ac5004a1f1c024c0150e7e012406b80dd02da324c41e84f703ba078401f8d4b07f226a2012c04d00a600245628025000e02042078d290f521f0c3c187970f7e18f44888ae90756125c2a3813904961972040c0150e7e012406b875502da232a004c025009a014c0038d5b010200243fd87b50f8e09ec3f8878d058e2bd40fb831106260bac1b18361123a2ba452a8a0302ce10fc4054081804a06cc026801506ee01963fd805783ee06dc2fc8064801316f400a82d906660d9c39f804912ea068418581f1015a06ac0678009166500960298007019a0ef4066801505b2015c2de8661033620f401240578c320054464801f00ae1644030c83d0a5614a41e28cff07ce177c69984af090e2f5c2814057802a219c1a283910e1610c417681210399014e003834b00a6001c026852500ae0aa46ad88950a4a13f454f8ab880af149400a86630e7d014e00380150c32008c1a580530eaa1c2c2928aa280a7005454b83e300ad014613184350ac5009624a85908047186400a853500ad001e4068023009a014400a80071172008c0bc89331015008e00380250046200a012c015117219b41a189ab0c3e2884012873900a6064c2f284530ed1014e39c883100e9009611d80148047005400382d3117219b4026802319460d64012808900a62f1405182b90a56002409684fc80a71ce44d7805304820ae2012c015068602142928a20804700941748015000e) (q (ReplayFast.packedGroup 6 0x1dc57f88e1104a112c1ca8b8480170004245800b0b26008c0d9804f063e2384412885b08962a4c1ae880d15fe221440f88370e2e0194463899a809f00043eb400780ae1ed400387b500ae013c3fd80010916002c65183590a821f5c1cb88e101ee14140da404f80ae32b43da808b0002122c0058001009e3552003c0010ff6051c003408b80ae1ed403b800115fe22143f287d70ff6329426e8ad281030cbc4ce40678a3a186c21886d70ddd01765d28102809f1414542404180ce004c02080eb0d2e03b4078855680832214009805d008220d42cb881f0d5e2d7402740418a960102033c60504a21a5410389d680bb180c2498693088e28ba020ca5b0d61006e31d8904802f2ba440f8ad91069000602b804101161ed452e82c70f1a01dc0118017018a1f9400087c706ce0174040880b036e07dc6668491130e152c5ae86fc802f010404587b5058e1e3415d801b1006019c27381550a36005c0398d2b138e098447f86f4802f12ec00b408b80ce0ba4005807700820ddc011836701021ab444286af0a9622dc11282210cb633342f4880b0dae34cc01f843101ba079a040c63b1ab621fc452807303ca15e203bc023101901ce0138d2b007d018627282e680bb0b940aa87010c3a289c2bc833100e501462a583630d61010602b87b5008203d43fd802306ee00040058ca50f8e241404f8cef0c7601443f840418f6a1fec02b810705d201040118377094e18ec6ad8ca300a208c43f8850903910106011809d06ee006c3fd805700021f1c6518541120a33bc244896f038618ec020850501ba352c21b80c3076a13ec241855080a30d9c45281e500a2186c29183e508620f3c23140519b06079a023c0610fe1008e3da805100460b1c52e848b0f1a1aec138875d0ace05543c98047094616ec00d84e708f616143358cc680a31ed401182c70f1a01440118a5d091601743f887fb1846015a02ec07701250146011848b0036015c0288803195e253414740518002029c3e34035940a055a011c7b500ba008c01a805710161f5c3f8831f0c1e1a542fd8a050226304201ac023016600d400586110dae1cf401f80570fae238428280268053271c01f854f0296025c098402381660ba402e80350aa6002c2c9837700a2008c02b880b0f421fc4258860f140a1dfc1928801106a1b7401482bf0e1e1c1458287490286032c3578229010200843f283ab03721e340bd808b011a0fcc25a86c481030ffc040878d10f6214c1e6858d0bb1022e1b386bb02aa0b6c05889e3017a022c1ce40818d7611e40aa82f10a9a153c2bc850f007d014630886d706d6020461880270a3a01442bc4023814a16ec0118c3b0a4218cc0e240b380ce015a02ec05d006a002c05980570f6a041401c80b90a36009c25d855301a61f94405878d0f421f5c19288e1104a112c53e80f110d5034e01c809d09ce0ac426a815f00b6039c0ca8d7b1a36119415a897d06120a54345827f10021f9440587d709e6207c4a383f30d9102e628d8027020a02e431980d718e213f42a681a9007d02e62dd851b004e1adc17f86730a7a15346a586ad007e10e431d82668167017404980b30f561ea43bc8a0b0d2a14c41ad8383089621cc04cc1fb0701024e083805680bb015c01a800b01260174033c1070f69017601c80210d76026428d8027007e09a4033805d06ce1aec31980b909520f9411e81f509b102e661d803103ba04aa04cc51b0946153407f84fb0c6610a42404093806a024c005402384e2029435d8c3b048618cc0a989ed0045024e13885bb014a146c01c82d9012605540a9868481271aec4f687930741001e470809f000d00d63fd80350fe232ac02b408f813e015a040c05303de17842ef86d10e0e07ac21a83310101018e3e0809f00c500d601a808f158a002c21387fb01261f5c02b87b5063a202a049c0b708d618ec32586ad0d5e14f41ac80d90136014c5ac403580ae023c56280990ff6002c1bb87c70caa00d465187b5132632943f2880b0f4225bc049832505be1b7441a8045022204642f1872d0ac2138c0bd8403037500d630880350136014429380308133002c0478ac50f8e16e4084408f8f6a015c08680d30016000421380b70b76023c65187d706b2238441285050bd21adc4a886730171023e2dd8611149616c404789510ce60f940cd8c310062365404c410d81a6002c02b87d7104a17a456640d38f6a015c00585bb020e034c084c89f0eb618cc06b81e681a701dc084836705b209c42dd801f09e2074c421897102e2127408683e507ba30ec23380d3060504362dd88770c6616ba03bc36705b216ec0a789510ce606bc03b8d1f0b5e034c1f28466821316ec3088a4b12a219cc1f2846701a6079a083c0010f8d041628d80fb804e014c69585e6800f001c13a40f7800e0f4a077c00706a90396003881a81c7001c2f940df800e309206ac0070265033e0038ca6819b001c66d40c9800e35a2063c00719c1030e003877a817f001c35f40bb800e1af205bc0070d8102d600387dc8167001c3dd40ad800e14ea054c00706a5021e00387a680c7001c3e6400b8016200a01ac053006a141c28040358136014c61d83008017001c005801b097600d43fd87b5101e20343b08703132617f4652896f010e01143438062806b001c005801b0976195440780350f69029e02981e70137) (ReplayFast.packedGroup 6 0x961798000801b015c007800700460004012800d001e001c15d809d0182011400587c710061f943f887d7199e0c3c49a86f704ee12c4502856f0a6220dc140806d04560a0c17740258002001c007800d00b2008e3c682cd0fad003600780070046003405a82cb010d00360078023001a001c38a87d3013e1f42006c001000e064415d8083118623e410c80df01520d3c006808b189e008402380bc801b00040038191118623e406f80c701060aec3b3800d07d1008e007802301920312011c025001e008a012c001001e001c14e801d0fae0b343c18ac30f110076000807f118623e406380df03321314018400f801e015a00cc00109d203ba007c001005a003c00382bb0c72029c00e8019006600943198265198e147431d889512f5009600086390d76171401a806e8033001c15d80190162017c05884bb057600642a9807701c6253406880490d290076003802d0576003c00c801d00ba00cc012805f8f3e0b3c3c540338002006405386bb04d209bc12c8579006213bc04c838f007e10a44f084fe804b002c02e86bb000e0aec01a80250d261a5428280f306121fc41cd84bd0a220db43c9825909a6253401987a101421a3414082cf050601b202ec0010a36139403284d109aa0f7c66a4019800218e435d815513c609642c0851d0af221541378018805b003c000800705760a6413880350c721aec02f802d0d261a54282830912f6024c1df402d8d76204c440863b00ba000444086bb005a11544b983bf17e21e4a037c695061201ba016c0a70059024e2a6879280bf000414c8271006a154c25d898508761a4c34a805f062e1f1a037c683174e0e6a016c26d0001003e0078377000e00b404980ad019601bc04b40ad805a024c1bb809d0ff6025e2a08147038500b60078007005a02463c6806f859e1e82016c7fb001e028c00382bb012201bc016802f0c2a10c44e6870b18620bb404b84f880df000442a806f086e0a8c1a887688147000446188f90612215439c86950bd21c2c072400f8ff6000414c8271000e0aec031800f0122028c016802f0c2a10c42678c188147000442a806f086e10d43c982a5073206341a780a3071902466578b7b0fe101be000885506ee01bc6c882a480df002c28280ad01fa01bc0d3400f80022614291800f09e202442a1400f80022614291827107be136406982a1039e06ac067800e81a700044c2852307be136438680cf885a3642031c00b03660ddc003809d05a21cd439b8713019e018c57b8ad7027e100441a86f71005033e0008095118623e44c28309067e063c29186950a8617a46578ac71831032e3ce82cf0f11031606786b0809b12c402640b3801632bc527888f11ba09dc1e3854481331aec0a686a88117000404184e9155d011e26c83dd035d01166358000806700043e28bbb0f9100260508afc800f015c02280090f8e1f5c667880d008e2b4400387f1096221cc443804d00660492003c55315a20c3c25d88790d2a21cc003408987d61602022c04500121f1c3eb8ccf0fe20c3c30783830116014404c40798bc2177c0448c6f0b722a0a022c00100f2011425d829d0012154c3e387d7199e1e841488b930116093c20540798012011e3e387d70ff60c3c22788788013002402b403b8162024a015c51d005a00ea004c0010166011c3e3804505a60024062802d00560d0429089ab16e22f943278079075a10dc6c840c5800201143e3804701660024132843b0a3a030c01dc04f086200ec5138d32807700ec2a68bad09fd030e40687f103ee2b444378a0514050026000855309762b8c004826508760f9405c85e90d261a5418b805e8173000443e85b5033a171a059c001008e02ec02282d3011a099428a8a27009e10c42ef892b189e12bc4e1845d19f90076053801c8013000428d81530682021408584d9172a0022023c001008a011c35d86390162029c3198265003a14744bd853d1259029e00086bb05a600b40a985210fd627b43c9401d80020a64052801d014e16e431c86bb0c66099434c84050a3a0f84134841b08c611f432940b1800218e416989d90a3618cc13283e51256118c30684d8808f01141bb8093008d029e00082d30b72175c2868a4b0eb600c41eb88550de5029600082d30b7219e2049c00105a62764319826507ca148c5668542811b0004169802b06820d3c2f68564809f00bc51385a8808b015c40180450f8e1f5c667830f10f2013c045844f0dee2e4c3038a7c81170d6c4394045808a015a032c00109ca1042022c80300020b4c1bb87c7008a1fc4307809f09621fec44386f710de0144501804d024a1ac435782210c8a203429e880b0d7618e41d1857b0b0225ec07f814d02d600fa022c00109760b4c5dd86f7101601142a98077101a24a42fe86950612017c6608447047d011600082d31776202c02886f713b21fec652890515ae1d84445896f0dba20dc1ac8017008a11cc40685e309c6268c0af808d00ca0ae44c28b1080cb0004291806480ef000416989d91346146c69587930fd601962188d9102420a9a027c30f10f221cc28886f7143624d442d8227070100d600086390d760b4c01285e9195e30c434040238ff6051c148400b850e0002003c60314f9000602b80010916001c3da807700022bfc3eb87f1084a00d2003c0570f6a12ec00385530002122c005804f063e))) (q (q (ReplayFast.packedGroup 6 0x243c68191004a154c3eb880d0f42200c2fe8885008220aa012c7d700121e343fd813d075e2e7c44c832309b62032008c00700a6004407d85790096072a008c011000e003404d805300da0c141808739055a0142010c00d000e007602388bd0e72021a006c021001a1fc401a801c8043003401287f100421fc42b784b1000e0ba43498697089201bc10588870226013456d880c8043001c010803d0a0a142468687fb0a7a01cc48a8371035a25b2012c00d000e00a4008401d929a32bc00382e90d2a0344289851100f60284401400b86d207ac04740058d261a5407984bb00120284005859f004a1b8403e84f10e8a00141ff83ca801b00ac00e803d129a0034401402b803a1a4c34a85050612001c01e8021011a013c686805b012e269401883d9085e27241da855100ca0fea012c6930a0a24bc268401d803a17f4401401d995e20340038009005201e404d805300da0204018830100b6149c07c400980ae00ac3f8801d004a002434a8aed09621f5c40084db06420afa00ec01d101900960178009003a00943f884b10fae2e8c298880d0c0a136c15f402f801200ac3f887fb0c621f5a015c02b000e021403680590a4600bc26c83e5006500ae003808500da0c240418059003a00fc0158091019a1a5c28284d908620f641c5400b80161512000c5ed0001025e3868000812b22cc000409384ca0002048c2230001023e57c8000811b0634000408b96e20002043ccc1000102164618000810723e40004071801601c2040c985000101fe057800080fb002c45d407b80162bf203cc15b000101de2a1800080eb302c000406f801630aa036cb67000101ae5b4800080d3002c373406392ee0002030c8af0001017e45a800080bb0b4c000405b810a000202cc083000101461518000809f0a94000404b866a0002023c32d000101160cb8000807f0674000403d85aa0002015c00112e6111200ec057003a00ac00080250012001c24280670fae00d63f8802d805a12c4400402d8fe2202c2588887084100ae0008007003a1214312802b005a1fc431887fa805b000424288c30a4607f2015c0090fad009e3088078803f15e407d401d80ae000416b801f007a009c004801d0aa6001c01a850501f632bc34a80f300561444016800100160c2400382e9097a228c0bc820705562bf402d8a6d0fce28144008568802b00d401f8014806b00d4003403f800e141407d8caf1006253446d87f0807b001c01783ff004e00560038015006b1a5c068830900a6271c00c40158aa6001c28280fb195e1a54079802b0a22200c0058caf129a001c174859f097a1674050801507821b840b2874f050a012c50283f709c100ce000808311f2230c39c83090d2e1a5428285e9195e1a8c26c4027800200cc16b80268067007c00ec0010106001c16b88c30ece0c2400e8cba804f0044013402f8002020c274828b09ae149c29183d51a9a00c200fc01f00ad00b63ea88050fc614c419084b107ea15a2015c7ef00d60122014c00102b6014c2bc850100e610c403e401f8002001c00f8059018200a4657894d1006036c3f840298002056c02982050051007600080530039007e00082e3000e007c0088001004f03446458bbb01a90086000818f040500460038053138e004400c401f8002020c461822316ce026c29184d918ea0f646a5401d83da27145b386150e150066003805306020d641b986b1007e14f403440118002001c1848b670d2e157430a800f8a0a0402004c00f00020b84003832d00120a941bd80750e9a00440aa851d004e0ec41b582f5007d00460008007065a00244c18010801f002400380a500020dec170832d054a1d34017807507b610b41da88bd007a0fea004c001000e0024074800e802302ec00082e1065a0d9c1cd820d1179002602b80010016002404a800719ee1fc40d9837705d2004465780d111aa144c2888afd0166081c5cb88a3100d0046003800f02aa0004460851d00020cb40d08072801f0004003837719ee0042004c0570002001c00782e119ee0cb41bb836701d20024040897903460a8a004c00b000e0ba465780d1129a1a54645841701e60022007c001000e33dc19682e1062a1fc402b8c5b00a632bc5bd87fa801b00045dc8694800f001c007802d000e003c011800d0002003c1e880590039003e007800d801a00cc3e340118ff6023c3f8400f801e001c048805700020034007800705760064010801f002202ec2e388c3011a2eac43e401f80020554492401180ae028c007c0570002007c00885ed10aa003c21d800d0056030c3e3401f800200442f6885506820c24007800d00c20f9405c85e90d2a015a008c00d0f8e00cc02b8001001a2614007852d000e0aec4ec802f002217043e38035003e07440a484bb0aa601144a680cd1006157c02488d4808b00044c2852d0862166c29b82590ada19ba01ac00100b200ce3f88057140a0144092880c801f0004007800d0176001c15d8033006a17b4046885509e201145f284a7009e356a022c3e508c202e201ac00b0002003c019800d003e0ddc3fd85c103a213c42a08057034e027c28287f102922612019c00b000200341bb87fb0a8233bc02b81a7013e14143f8898507be10c403d400f8002003c2f683d10612015c3fd8b250fe1003e3fd806300ad0036007800d000e00b63d082cb0fad) (ReplayFast.packedGroup 4 0x148c33240058fe2000c00a800f000e1f5c406853109b62b3c0028ca50ff624f400b400580ce146c0368004801f003c008801d097600b43eb400f80061844003873d00320c24036800f0d2d00463f880070006006c008801d0012008401c87d70f1a1e8440587e509e614c400980250c8615243564025806e1b8c37487210df62844012887300e20e241bf8694804b0de41be8697015603c403840218fae008440587fb194a192427985a3075e04f449e8b9f106d0086004878c803700fc2dd805f02ea18cc02d8074802300740018021012a001c00880b70fda006c01340218006007400380530022026c05b846b00fe0dcc618401d803a12ec00fc007008e00241dd808a803b000c01d87f0802b001c031800b800e002c0238009010e01741b38c5b03622cc415c4011803e012c02981cb003d000e0018056801b02fc04440059a5609740394003800e0ba40068caf129a000c40188d50d2603cc050859d082e20d403d86dd0ea6356c67781f7087a0d7c1ae884d00862042001c003002a003465780e08007001c006894d195e0ba425d80210d261a5428280f300220c84401859d0b3e105c02483b70dc21b942a980770e8a00141ff817d0796000c03483a880231f544a68caf000e0ba434986950142105c079807a801b0044003800d003a)) (q (ReplayFast.packedGroup 2 0xc0048007032200fc000806b06120f94450400b800e0aec004804700c601841b38c5b117a002c59882390939001600780050976007c3eb880d17462814307853109b62b3c41b4005801e00143f880030012001c677853d0022329428d8ae309fa13ec23b800c8023011c0de808b010e024c62d804500aa) (ReplayFast.packedGroup 0 0x2b8001000a002400f802280030014001800b0576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2430307 : (runProg 6 (evenMask 217) (s2430307,get4 s2430307 0) p2430307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h45 h51 h52 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have u109 := (R (R (R Z4134 u45 45) u51 51) u115 115)
  have u60 := (R (R (R Z4155 u51 51) u115 115) u124 124)
  have u63 := (R (R (R Z4157 u51 51) u115 115) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2430307 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4145,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),Z1803,Z2766⟩,⟨Z460,(R u57 Z1234 57),(R u71 Z2000 71),Z2909⟩,⟨(R u70 Z673 70),(R (R Z1477 u89 89) u125 125),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3425⟩,⟨Z856,(R (R Z1609 u64 64) u160 160),Z2485,Z4016⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1110,Z1851,Z2788⟩,⟨Z532,Z1312,Z2042,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z720 71),Z1496,(R u109 Z2359 109),Z3505⟩,⟨(R Z892 u66 66),Z1638,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨Z368,(R u71 Z1155 71),(R u6 Z1918 6),(R u63 Z2815 63)⟩,⟨Z577,(R u60 Z1388 60),Z2126,(R (R Z3313 u124 124) u127 127)⟩,⟨(R Z761 u8 8),Z1519,(R u63 (R u43 Z2388 43) 63),Z3632⟩,⟨Z978,Z1701,(R (R Z2694 u115 115) u124 124),Z4079⟩⟩,⟨⟨Z428,Z1191,(R u70 Z1951 70),Z2886⟩,⟨(R Z627 u69 69),Z1413,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3375⟩,⟨(R u1 Z795 1),(R u63 Z1549 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3743⟩,⟨Z1035,Z1731,(R (R Z2748 u113 113) u125 125),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4151,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2771⟩,⟨(R Z469 u66 66),Z1272,Z2005,(R u57 Z2927 57)⟩,⟨(R u70 Z679 70),Z1481,Z2341,Z3445⟩,⟨(R Z866 u2 2),Z1617,(R u57 Z2496 57),Z4024⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1124 7),(R u109 Z1880 109),Z2793⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1320 u89 89) u122 122),Z2051,(R Z3210 u122 122)⟩,⟨(R u71 Z727 71),Z1502,(R u109 Z2363 109),Z3524⟩,⟨Z925,(R u1 Z1649 1),Z2580,Z4049⟩⟩,⟨⟨(R u1 Z379 1),Z1168,(R u6 Z1924 6),Z2835⟩,⟨(R (R Z602 u5 5) u45 45),Z1392,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨Z771,Z1525,(R u63 (R u43 Z2399 43) 63),Z3641⟩,⟨Z990,Z1710,Z2700,Z4085⟩⟩,⟨⟨Z437,Z1198,(R u7 Z1967 7),Z2891⟩,⟨(R u6 Z644 6),Z1428,Z2264,Z3382⟩,⟨(R u1 Z804 1),Z1562,Z2466,Z3773⟩,⟨Z1043,(R Z1742 u66 66),Z2753,Z4109⟩⟩⟩,⟨⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u70 Z1091 70),Z1833,Z2780⟩,⟨(R u43 Z481 43),Z1286,Z2022,Z3178⟩,⟨(R u7 Z694 7),Z1486,Z2346,Z3472⟩,⟨Z875,Z1628,(R Z2511 u51 51),Z4028⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1130 7),(R u109 Z1886 109),Z2800⟩,⟨Z562,(R u123 (R u91 Z1358 91) 123),(R u57 (R u43 Z2067 43) 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z735,Z1510,Z2368,Z3559⟩,⟨(R (R Z947 u67 67) u115 115),(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122),Z4055⟩⟩,⟨⟨(R Z391 u137 137),Z1176,(R u70 Z1938 70),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u109 Z610 109),(R Z1396 u27 27),(R (R Z2164 u105 105) u122 122),Z3325⟩,⟨Z778,Z1530,(R (R Z2433 u107 107) u127 127),Z3651⟩,⟨Z1001,(R Z1718 u2 2),Z2712,Z4091⟩⟩,⟨⟨(R Z446 u2 2),Z1207,(R u7 Z1976 7),Z2898⟩,⟨(R u6 Z651 6),(R (R Z1451 u61 61) u157 157),(R (R Z2274 u107 107) u124 124),Z3388⟩,⟨(R u65 Z821 65),(R u91 Z1571 91),Z2470,Z3818⟩,⟨(R Z1053 u69 69),Z1746,Z2757,(R (R Z4117 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u70 Z1100 70),Z1847,Z2784⟩,⟨(R u91 Z512 91),(R (R Z1294 u58 58) u154 154),(R Z2033 u8 8),Z3198⟩,⟨(R u7 Z703 7),Z1491,(R Z2353 u45 45),Z3491⟩,⟨Z882,Z1634,Z2551,Z4035⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1148 71),(R Z1901 u69 69),Z2805⟩,⟨Z568,(R u91 (R Z1369 u89 89) 91),(R u57 (R u43 Z2080 43) 57),Z3306⟩,⟨Z752,Z1514,Z2374,Z3602⟩,⟨(R (R Z973 u52 52) u148 148),Z1695,Z2685,Z4059⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1186 u8 8),(R u70 Z1946 70),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z618,(R u91 Z1406 91),(R (R Z2168 u105 105) u122 122),Z3352⟩,⟨(R Z787 u72 72),Z1534,Z2444,Z3689⟩,⟨(R Z1025 u5 5),Z1724,(R (R Z2726 u61 61) u181 181),Z4097⟩⟩,⟨⟨Z453,(R Z1215 u72 72),(R u71 Z1993 71),Z2904⟩,⟨(R u70 Z664 70),Z1457,(R u109 Z2317 109),Z3415⟩,⟨Z845,Z1589,Z2480,Z3854⟩,⟨Z1057,Z1773,Z2761,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4147 u51 51) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),Z1806,Z2767⟩,⟨Z463,(R u57 Z1235 57),(R u71 Z2002 71),Z2910⟩,⟨(R u70 Z674 70),(R Z1478 u125 125),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3427⟩,⟨Z858,(R (R Z1610 u64 64) u160 160),Z2486,Z4018⟩⟩,⟨⟨(R u6 Z261 6),(R u7 Z1116 7),Z1852,Z2790⟩,⟨Z538,(R (R Z1317 u89 89) u122 122),Z2045,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z721 71),Z1497,(R u109 Z2360 109),Z3517⟩,⟨(R Z894 u66 66),Z1639,(R (R Z2566 u58 58) u178 178),Z4043⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1156 71),(R u6 Z1920 6),(R u63 Z2820 63)⟩,⟨Z578,Z1389,Z2135,(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z763 u8 8),Z1520,(R u43 Z2389 43),Z3633⟩,⟨Z981,Z1704,(R (R Z2695 u115 115) u124 124),Z4082⟩⟩,⟨⟨Z431,Z1193,Z1952,Z2887⟩,⟨Z633,Z1415,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3376⟩,⟨(R u1 Z798 1),(R u63 Z1550 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨Z1037,Z1733,(R Z2750 u125 125),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4153 u51 51) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2775⟩,⟨(R Z472 u66 66),Z1274,Z2011,(R u57 Z2928 57)⟩,⟨Z682,Z1482,Z2342,Z3446⟩,⟨(R Z868 u2 2),Z1623,(R u57 Z2497 57),Z4025⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1126 7),Z1881,Z2794⟩,⟨(R (R Z553 u44 44) u140 140),(R Z1321 u122 122),Z2054,(R u63 Z3231 63)⟩,⟨(R u71 Z729 71),Z1505,(R u109 Z2365 109),Z3545⟩,⟨(R u91 Z926 91),(R u1 Z1650 1),Z2583,Z4050⟩⟩,⟨⟨(R u1 Z382 1),Z1170,(R u6 Z1925 6),Z2836⟩,⟨(R (R Z604 u5 5) u45 45),(R u60 Z1393 60),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3320⟩,⟨Z772,Z1526,(R u63 (R u43 Z2401 43) 63),Z3642⟩,⟨Z995,(R Z1715 u2 2),Z2701,Z4086⟩⟩,⟨⟨Z440,Z1200,(R u7 Z1968 7),Z2892⟩,⟨(R u6 Z647 6),Z1430,Z2267,Z3384⟩,⟨(R u1 Z806 1),Z1563,Z2467,Z3813⟩,⟨Z1045,(R Z1743 u66 66),Z2754,Z4111⟩⟩⟩,⟨⟨⟨⟨Z161,Z4160,Z161,Z161⟩,(R u70 Z1093 70),Z1837,Z2781⟩,⟨(R (R Z495 u3 3) u27 27),(R (R Z1291 u58 58) u154 154),Z2023,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z695 7),Z1487,Z2348,Z3473⟩,⟨Z876,Z1629,Z2541,Z4030⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1139 71),(R u109 Z1889 109),Z2801⟩,⟨Z564,(R u91 Z1365 91),(R u57 Z2072 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z739,Z1511,Z2369,Z3560⟩,⟨Z951,(R u65 Z1679 65),(R (R Z2591 u113 113) u122 122),Z4056⟩⟩,⟨⟨(R u65 Z396 65),Z1178,(R u70 Z1940 70),(R (R Z2858 u115 115) u127 127)⟩,⟨Z612,(R u91 Z1402 91),(R Z2165 u105 105),Z3327⟩,⟨Z781,Z1531,Z2435,Z3661⟩,⟨Z1002,Z1720,(R (R Z2721 u61 61) u181 181),Z4094⟩⟩,⟨⟨Z448,(R Z1210 u72 72),(R u7 Z1977 7),Z2900⟩,⟨(R u6 Z653 6),(R (R Z1452 u61 61) u157 157),(R u109 Z2304 109),Z3390⟩,⟨(R u65 Z824 65),(R u91 Z1572 91),Z2471,Z3823⟩,⟨(R Z1054 u69 69),(R u43 Z1748 43),Z2758,Z4118⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1102 70),Z1848,Z2785⟩,⟨(R (R Z522 u67 67) u107 107),(R (R Z1295 u58 58) u154 154),(R Z2034 u8 8),Z3199⟩,⟨(R u7 Z706 7),Z1492,(R u109 Z2356 109),Z3495⟩,⟨Z884,Z1635,Z2560,Z4037⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1150 71),Z1905,Z2806⟩,⟨Z569,Z1375,Z2117,Z3310⟩,⟨Z755,Z1516,Z2381,Z3606⟩,⟨(R (R Z975 u52 52) u148 148),Z1696,Z2686,Z4061⟩⟩,⟨⟨Z421,(R Z1187 u8 8),(R u70 Z1947 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u109 Z619 109),(R u91 Z1407 91),(R Z2169 u122 122),Z3353⟩,⟨(R Z789 u72 72),(R u63 Z1538 63),Z2450,Z3694⟩,⟨(R Z1027 u5 5),Z1725,Z2736,Z4098⟩⟩,⟨⟨Z454,(R u57 Z1223 57),(R u71 Z1994 71),Z2906⟩,⟨(R u70 Z667 70),Z1462,(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3417⟩,⟨Z847,Z1590,Z2482,Z3866⟩,⟨(R u6 Z1060 6),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2762,(R (R Z4141 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4148,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),Z1812,Z2768⟩,⟨Z466,(R Z1237 u27 27),(R u71 Z2003 71),Z2911⟩,⟨(R u70 Z676 70),(R (R Z1479 u89 89) u125 125),Z2329,Z3441⟩,⟨Z860,(R (R Z1612 u64 64) u160 160),Z2487,Z4019⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1118 7),(R (R Z1874 u5 5) u45 45),Z2791⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1318 u89 89) u122 122),Z2048,(R Z3208 u125 125)⟩,⟨(R u71 Z723 71),Z1499,(R u109 Z2361 109),Z3519⟩,⟨Z898,(R u1 Z1644 1),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4044⟩⟩,⟨⟨(R u1 Z373 1),Z1158,(R u6 Z1921 6),(R u63 Z2821 63)⟩,⟨Z579,(R u60 Z1390 60),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨Z768,Z1522,(R u63 Z2390 63),Z3635⟩,⟨Z984,Z1705,(R (R Z2697 u115 115) u124 124),Z4083⟩⟩,⟨⟨Z433,Z1194,Z1958,Z2888⟩,⟨(R u6 Z638 6),Z1418,Z2260,Z3378⟩,⟨(R u1 Z800 1),(R Z1555 u27 27),Z2463,Z3749⟩,⟨Z1039,Z1736,(R (R Z2751 u113 113) u125 125),(R (R Z4107 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4154 u51 51) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2776⟩,⟨Z474,Z1277,Z2016,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z686,Z1483,Z2343,Z3469⟩,⟨Z872,Z1626,(R u57 Z2505 57),(R (R Z4026 u51 51) u115 115)⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1127 7),(R u109 Z1883 109),Z2796⟩,⟨Z554,(R u123 (R u91 Z1355 91) 123),(R Z2059 u72 72),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z730 71),Z1508,Z2366,Z3546⟩,⟨(R u91 Z929 91),(R u1 Z1656 1),Z2586,Z4051⟩⟩,⟨⟨(R u1 Z383 1),Z1172,(R Z1926 u166 166),(R (R Z2853 u115 115) u127 127)⟩,⟨Z607,(R u60 Z1394 60),Z2158,Z3321⟩,⟨Z775,Z1528,(R u109 Z2410 109),Z3644⟩,⟨Z998,(R Z1716 u2 2),Z2704,Z4088⟩⟩,⟨⟨(R Z442 u2 2),Z1202,(R u7 Z1973 7),Z2896⟩,⟨(R u6 Z648 6),Z1442,(R (R Z2270 u107 107) u124 124),Z3385⟩,⟨(R u1 Z808 1),(R u91 Z1565 91),Z2468,Z3816⟩,⟨Z1048,(R Z1744 u66 66),Z2755,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4163,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1839,Z2782⟩,⟨(R u91 Z503 91),(R (R Z1292 u58 58) u154 154),Z2025,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z700 7),Z1488,(R Z2351 u45 45),Z3488⟩,⟨Z878,Z1632,Z2547,Z4032⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1142 71),(R u109 Z1892 109),Z2802⟩,⟨Z565,(R u123 (R u91 Z1366 91) 123),(R u57 Z2074 57),Z3304⟩,⟨Z749,Z1512,Z2371,Z3582⟩,⟨Z963,(R (R Z1687 u105 105) u113 113),(R (R Z2592 u113 113) u122 122),(R (R Z4057 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z399 65),Z1181,(R u70 Z1941 70),Z2859⟩,⟨(R u109 Z613 109),(R u91 Z1403 91),(R (R Z2166 u105 105) u122 122),Z3328⟩,⟨Z784,Z1532,Z2437,Z3663⟩,⟨Z1003,Z1721,(R (R Z2722 u61 61) u181 181),Z4095⟩⟩,⟨⟨Z450,(R Z1212 u72 72),(R u7 Z1978 7),Z2902⟩,⟨(R Z656 u142 142),(R (R Z1453 u61 61) u157 157),(R u109 Z2306 109),Z3412⟩,⟨(R u65 Z830 65),(R Z1584 u127 127),Z2476,Z3824⟩,⟨(R Z1055 u69 69),(R u43 Z1751 43),Z2759,Z4119⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1103 70),Z1849,Z2786⟩,⟨Z527,Z1307,(R Z2035 u8 8),Z3200⟩,⟨(R u71 Z714 71),Z1493,(R u109 Z2357 109),Z3500⟩,⟨Z886,Z1636,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4040⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1152 71),(R u6 Z1912 6),(R u63 Z2808 63)⟩,⟨Z574,Z1386,Z2122,(R (R Z3311 u124 124) u127 127)⟩,⟨Z758,Z1517,Z2382,Z3610⟩,⟨(R (R Z976 u52 52) u148 148),Z1698,Z2689,Z4077⟩⟩,⟨⟨Z424,(R Z1189 u8 8),(R u70 Z1949 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u109 Z622 109),(R u91 Z1409 91),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3372⟩,⟨(R Z790 u72 72),(R u63 Z1543 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3696⟩,⟨Z1032,Z1727,Z2742,Z4100⟩⟩,⟨⟨Z457,(R u57 Z1225 57),(R u71 Z1997 71),Z2907⟩,⟨(R u70 Z668 70),Z1468,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3422⟩,⟨Z849,Z1595,Z2483,Z3868⟩,⟨(R u6 Z1063 6),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2764,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4149,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1074 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2770⟩,⟨(R Z468 u66 66),Z1269,(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨(R u70 Z677 70),(R (R Z1480 u89 89) u125 125),Z2340,Z3443⟩,⟨Z863,(R (R Z1613 u64 64) u160 160),(R u57 Z2493 57),Z4021⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1120 7),Z1879,Z2792⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1319 u89 89) u122 122),Z2049,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z726 71),Z1500,(R u109 Z2362 109),Z3521⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),(R u1 Z1647 1),Z2579,Z4046⟩⟩,⟨⟨(R u1 Z377 1),Z1163,(R u6 Z1923 6),(R Z2829 u51 51)⟩,⟨Z580,(R u60 Z1391 60),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨Z769,Z1523,(R u63 Z2392 63),Z3637⟩,⟨Z986,Z1707,(R (R Z2698 u115 115) u124 124),(R (R Z4084 u51 51) u115 115)⟩⟩,⟨⟨Z434,Z1196,(R u7 Z1965 7),Z2890⟩,⟨(R u6 Z642 6),(R Z1427 u124 124),Z2262,Z3380⟩,⟨(R u1 Z802 1),(R u91 Z1561 91),Z2464,Z3756⟩,⟨Z1041,(R Z1741 u66 66),(R (R Z2752 u113 113) u125 125),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4156 u51 51) u115 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1089 70),Z1828,Z2777⟩,⟨(R u43 Z478 43),Z1280,Z2019,Z3158⟩,⟨(R u7 Z691 7),Z1485,Z2345,Z3470⟩,⟨Z873,Z1627,(R u57 Z2506 57),Z4027⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1129 7),Z1884,Z2797⟩,⟨Z560,(R u123 (R u91 Z1357 91) 123),(R Z2060 u72 72),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z732 71),Z1509,Z2367,Z3550⟩,⟨(R u91 Z935 91),(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122),Z4052⟩⟩,⟨⟨(R u1 Z386 1),Z1174,(R u70 Z1935 70),(R (R Z2854 u115 115) u127 127)⟩,⟨Z609,(R u60 Z1395 60),Z2161,Z3323⟩,⟨Z777,Z1529,(R u109 Z2412 109),Z3645⟩,⟨Z999,(R Z1717 u2 2),Z2707,Z4090⟩⟩,⟨⟨(R Z443 u2 2),Z1204,(R u7 Z1974 7),Z2897⟩,⟨(R u6 Z650 6),(R (R Z1450 u61 61) u157 157),(R (R Z2273 u107 107) u124 124),Z3386⟩,⟨(R u1 Z811 1),(R u91 Z1566 91),Z2469,Z3817⟩,⟨(R Z1051 u69 69),(R Z1745 u66 66),Z2756,Z4116⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1099 70),Z1842,Z2783⟩,⟨(R u91 Z506 91),(R (R Z1293 u58 58) u154 154),Z2028,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u7 Z701 7),Z1490,(R Z2352 u45 45),Z3489⟩,⟨Z880,Z1633,Z2548,Z4034⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1146 71),(R u109 Z1895 109),Z2803⟩,⟨Z566,(R u123 (R u91 Z1368 91) 123),(R u57 (R u43 Z2078 43) 57),Z3305⟩,⟨Z751,Z1513,Z2372,Z3586⟩,⟨(R Z972 u148 148),Z1693,(R Z2593 u122 122),Z4058⟩⟩,⟨⟨(R u65 Z405 65),(R Z1184 u8 8),(R u70 Z1944 70),Z2862⟩,⟨(R u109 Z616 109),(R u91 Z1404 91),(R (R Z2167 u105 105) u122 122),Z3351⟩,⟨(R Z786 u72 72),Z1533,Z2439,Z3670⟩,⟨Z1004,Z1722,(R (R Z2725 u61 61) u181 181),(R (R Z4096 u51 51) u115 115)⟩⟩,⟨⟨Z451,(R Z1214 u72 72),(R u71 Z1988 71),Z2903⟩,⟨(R u70 Z661 70),(R (R Z1454 u61 61) u157 157),(R u109 Z2311 109),Z3413⟩,⟨(R (R Z840 u89 89) u113 113),Z1587,Z2479,Z3825⟩,⟨(R Z1056 u69 69),(R (R Z1769 u3 3) u51 51),Z2760,Z4121⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1105,Z1850,Z2787⟩,⟨Z528,Z1309,Z2038,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u71 Z717 71),Z1494,(R u109 Z2358 109),Z3501⟩,⟨Z889,Z1637,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4041⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1153 71),(R u6 Z1915 6),(R u63 Z2814 63)⟩,⟨Z575,Z1387,Z2124,(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z760 u8 8),Z1518,(R u43 Z2387 43),Z3613⟩,⟨(R (R Z977 u52 52) u148 148),Z1699,Z2692,Z4078⟩⟩,⟨⟨Z425,Z1190,(R u70 Z1950 70),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u109 Z625 109),Z1412,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3373⟩,⟨Z792,(R u63 Z1544 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨Z1034,Z1730,(R (R Z2747 u113 113) u125 125),Z4102⟩⟩,⟨⟨Z459,(R u57 Z1226 57),(R u71 Z1999 71),Z2908⟩,⟨(R u70 Z670 70),(R (R Z1476 u89 89) u125 125),(R (R u109 Z2326 109) u125 125),Z3424⟩,⟨Z854,Z1601,Z2484,Z4015⟩,⟨(R u6 Z1067 6),Z1799,Z2765,Z4143⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2430307 ok2430307)
