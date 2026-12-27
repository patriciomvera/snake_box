import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 128658162139236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666533920) (lf 15504023779)) (node (node (lf 1187857) (lf 589829) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 3246879176145877778452) (lf 524305) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4353683833214512447510) (lf 1761367) (lf 16040943823)) (node (node (lf 35736342732825) (lf 102266795671606) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221082) (lf 999920078253867210) (lf 545000433077911608))) (node (node (node (lf 172037) (lf 3211543) (lf 172037) (lf 172037)) (lf 101716705222823) (lf 8338874188302428700867) (lf 486445941139210276)) (node (node (lf 10403111059) (lf 16912449541) (lf 10403111059) (lf 10403111059)) (lf 11879702701) (lf 14832771277) (lf 130307900334251)) (node (node (lf 50031738707987) (lf 16643981329) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 118211661586583) (lf 17248936173)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (lf 68723839311917) (lf 68725718556749) (lf 8523833435))) (node (node (node (lf 79791760533807327459983364) (lf 3162439) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 1630279) (lf 4353927054535982596166)) (node (node (lf 99516339626131) (lf 524295) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 14966972619) (lf 68726792478765)) (node (node (lf 2214830107) (lf 126454038577176) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 48934106505241) (lf 1153052362329948336)) (node (node (lf 125905692565667) (lf 17046683712) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 8523603999) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 1106053) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 44535120453641) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 16643981319) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 5704933395) (lf 15906676909)) (node (node (lf 4228112407) (lf 136350717116456) (lf 4228112407) (lf 4228112407)) (lf 1116994424494424216) (lf 16644776088) (lf 1728691)) (node (node (lf 56628540153895) (lf 16912449620) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 1144036915261587614) (lf 140754603065566)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 128658296356966) (lf 57727112241189) (lf 57727112241189)) (lf 1597507) (lf 15772475619)) (node (node (lf 663569) (lf 14362001413) (lf 663569) (lf 663569)) (lf 12819243183) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 119307280507029) (lf 688145) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 4353854988144777773078) (lf 16040911023)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 1548349) (lf 990912328639266970) (lf 141303956054201))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 55531042021443) (lf 130307497681093)) (node (node (lf 14161240211) (lf 1187847) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 15906611405) (lf 131407411765419)) (node (node (lf 102815008792731) (lf 17046683665) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 972895731106496662) (lf 16040927441)) (node (node (lf 29139809902627) (lf 136351925076026) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 138553297944780) (lf 8255135803))) (node (node (node (lf 237585) (lf 3342673) (lf 237585) (lf 237585)) (lf 129204361715875) (lf 56630687883331) (lf 4353927053985891008550)) (node (node (lf 810733704834072708) (lf 688135) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282388643) (lf 16040845519) (lf 13429788191944442740780)) (node (node (lf 14832345243) (lf 139648178307096) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 5973385241) (lf 974947)) (node (node (lf 125906229469349) (lf 15301640264) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 69825364418591) (lf 69826975096895))) (node (node (node (lf 647185) (lf 10200743941) (lf 647185) (lf 647185)) (lf 12684992683) (lf 3837319124235667931144) (lf 57731273498697)) (node (node (lf 100615985488019) (lf 17046683655) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 14430134467) (lf 139104127590573)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (lf 4501284809600976371738) (lf 4501428942933745877018) (lf 8121147479)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 860289795624386718) (lf 51683221241888) (lf 141304359002361)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 3837174995301750325284) (lf 136355146301546) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13624713411) (lf 15772442787)) (node (node (lf 1712273) (lf 15301640197) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 5436448837) (lf 1117020816129425576)) (node (node (lf 6789122479188201341064) (lf 14630469649) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 122610110882003) (lf 131407411994831)) (node (node (lf 3422871587) (lf 128655075131446) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 8389369947) (lf 140754200232120))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 46730922074131) (lf 11274616839) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 100065759117336) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 5973401685) (lf 17248919761)) (node (node (lf 55528357437477) (lf 688192) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 1826911) (lf 68727664771132))) (node (node (node (lf 1286289) (lf 3342701) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 14630469639) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 5436448841) (lf 15906726061)) (node (node (lf 12684861589) (lf 11274813480) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 8120901705) (lf 1007699)) (node (node (lf 8412526037914533249156) (lf 16912449608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705591) (lf 140202699612367) (lf 572024230804963390))) (node (node (node (lf 1695889) (lf 12080021509) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 6715326495144419672198) (lf 11274616849) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163571348) (lf 981902380672499858) (lf 61030076833839)) (node (node (lf 14966579355) (lf 117659824472116) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 122610379350171) (lf 8523800631)) (node (node (lf 100617059360931) (lf 139652339056726) (lf 100617059360931) (lf 100617059360931)) (lf 1144019320927797406) (lf 1859683) (lf 141304291885304)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 3837174995301750308872) (lf 139654620758136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 14161600707) (lf 486445941139456068)) (node (node (lf 1812127763) (lf 15704342533) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 13758980293) (lf 61030211084331)) (node (node (lf 7969822190145161576584) (lf 15435874321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 122610110881943) (lf 140203773452495)) (node (node (lf 15235063971) (lf 12482773050) (lf 15235063971) (lf 15235063971)) (lf 68723570860061) (lf 8389369941) (lf 8389615723))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 1026932878448541828) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 12214255623) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 14027448519) (lf 68726792478821)) (node (node (lf 120409073868947) (lf 10201235480) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 5973401673) (lf 15638077617)) (node (node (lf 95119098552483) (lf 15435874368) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913260) (lf 6376054863) (lf 141304224653533))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (lf 4094009387) (lf 1035941177349128326) (lf 131407143297191)) (node (node (lf 84023517438318590189256710) (lf 15435874311) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 252230719546621972) (lf 1728595) (lf 139104127639757)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 136903762043033) (lf 679987)) (node (node (lf 30239321546787) (lf 15301640276) (lf 30239321546787) (lf 30239321546787)) (lf 96111964126363120197550110) (lf 1144036915530088654) (lf 141304358887647))) (node (node (node (lf 1433759) (lf 12482723845) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 7896026205551422750854) (lf 12214255633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 414379549934632980) (lf 69826438291503)) (node (node (lf 8191210140627843104918) (lf 128654940913716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 122610245066955) (lf 2039929)) (node (node (lf 6715398561535624495238) (lf 136354072559706) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356228129) (lf 6778806307) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 292768064666468384) (lf 15772459235)) (node (node (lf 139273) (lf 1089608) (lf 139273) (lf 139273)) (lf 7449600047) (lf 129207314800843) (lf 16712016103)) (node (node (lf 3246879172297385738248) (lf 1187904) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353710855362368028694) (lf 52232641372183) (lf 16040943791)) (node (node (lf 4362346525) (lf 12214337590) (lf 4362346525) (lf 4362346525)) (lf 855787295844155546) (lf 8191345281055680184474) (lf 66527433523256))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (lf 128105521160359) (lf 1613893) (lf 130307766132963)) (node (node (lf 12013723795) (lf 16912523388) (lf 12013723795) (lf 12013723795)) (lf 11879702697) (lf 15906513101) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 16644186232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 122609976533143) (lf 16040960209)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (lf 68723839311901) (lf 68725718556701) (lf 8523833403))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 56629748359235) (lf 4353927054535982596134)) (node (node (lf 99516339658901) (lf 1105984) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 16040714443) (lf 68726792429645)) (node (node (lf 10805813403) (lf 128653061865496) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 66526426882073) (lf 1153052362061512880)) (node (node (lf 125906229436579) (lf 688200) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 69825364451415) (lf 140754468700348))) (node (node (node (lf 918828892453732484) (lf 1187845) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 57729796874309) (lf 1071983720075411622)) (node (node (lf 100615985504407) (lf 16644104312) (lf 100615985504407) (lf 100615985504407)) (lf 103915996995749) (lf 6107619411) (lf 16980484301)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1794139) (lf 15168323762)) (node (node (lf 56628540137507) (lf 17046683732) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 6376104025) (lf 140754603065534)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 136354877866086) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 15504007363)) (node (node (lf 1187977) (lf 14362386518) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 1053962173398221003) (lf 15638241449)) (node (node (lf 119307817394327) (lf 1187924) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 4353827965996922093590) (lf 17114718415)) (node (node (lf 88521290514576) (lf 119858981978166) (lf 88521290514576) (lf 88521290514576)) (lf 35738222026805) (lf 999919527894007962) (lf 136904835801273))) (node (node (node (lf 1351813) (lf 3178785) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 46734412161093) (lf 130307766132933)) (node (node (lf 7748434236364146507923) (lf 1187975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 120407194837147) (lf 17046839422) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 999917878962077846) (lf 16040927409)) (node (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 121510666272924) (lf 2072701))) (node (node (node (lf 368657) (lf 3318163) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 56630687948871) (lf 128108608643271)) (node (node (lf 810733705035423876) (lf 1106004) (lf 810733705035423876) (lf 810733705035423876)) (lf 12282388627) (lf 8781650092566125297862) (lf 15906726117)) (node (node (lf 10805813397) (lf 98967321215016) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 66526426865737) (lf 974931)) (node (node (lf 125906229502117) (lf 15435874376) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 122610245099727) (lf 69826438225983))) (node (node (node (lf 9961593105864873607174) (lf 10201636888) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 3837319128084159971336) (lf 57731273498665)) (node (node (lf 118208171532435) (lf 17046757502) (lf 118208171532435) (lf 118208171532435)) (lf 101716973625493) (lf 14430134419) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 12080119860) (lf 14966595743) (lf 14966595743)) (lf 105016045559987) (lf 4501428942933745811482) (lf 8121147447)) (node (node (lf 100617059377319) (lf 128657222615126) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196298414) (lf 51683221176352) (lf 17249067261)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 3837138962656239321096) (lf 138554169589866) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 14161584323) (lf 8634112179769926238370)) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 7315497029) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 14630920282) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 119311441748167) (lf 131407411994799)) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 51133398294605) (lf 136904768684216))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 97926681079912863791333380) (lf 1062977070778040516)) (node (node (lf 46732801122323) (lf 11275395112) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 6375989319) (lf 1062978719843958954)) (node (node (lf 102815008776339) (lf 102264782405656) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 48934106603593) (lf 17248919729)) (node (node (lf 55528894308389) (lf 14362001472) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 6376087639) (lf 563017030879117372))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (lf 1053944579064430763) (lf 127008023044291) (lf 131407143526599)) (node (node (lf 47832446984211) (lf 14630838362) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 12396576851988690042896) (lf 139104127639781)) (node (node (lf 14832345237) (lf 11274879016) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 5973286937) (lf 1007667)) (node (node (lf 8412526040113556504708) (lf 17046683720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 140202699612319) (lf 572024230268092478))) (node (node (node (lf 1302663) (lf 12080685108) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 58829979639883) (lf 66527500738633)) (node (node (lf 7895918115861830975622) (lf 11275477032) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828761849185206420) (lf 51132995624981) (lf 69826438324303)) (node (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 121510733439179) (lf 7986798679)) (node (node (lf 127005338427555) (lf 125358956118106) (lf 127005338427555) (lf 127005338427555)) (lf 9371806279240076607646) (lf 6913040483) (lf 3162371)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 139654889193596) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 486445941139456036)) (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 14832738507) (lf 131407546245347)) (node (node (lf 7969822190145161560200) (lf 15436226662) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 119311441649815) (lf 140203773452463)) (node (node (lf 11476983971) (lf 12482838586) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 6241820701) (lf 8389615707))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 125357547602052) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 12214919222) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 14966989007) (lf 59930565189709)) (node (node (lf 837756402579759250) (lf 117657945423896) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 8120901719) (lf 1153052362330144976)) (node (node (lf 99517145063587) (lf 15704342592) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913244) (lf 8523604055) (lf 141304224522429))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (lf 7315234859) (lf 1035945575395639430) (lf 1071984270166999238)) (node (node (lf 84023517546408279781031942) (lf 15436144742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 270245118056103956) (lf 5839167571) (lf 139104127639725)) (node (node (lf 2214846487) (lf 125355600674856) (lf 2214846487) (lf 2214846487)) (lf 833265998702641304) (lf 16644776150) (lf 549504032302579762)) (node (node (lf 56627600613411) (lf 15435874388) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 1004422578034032798) (lf 141304358887615))) (node (node (node (lf 1695903) (lf 12483338298) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 129206375243971) (lf 13282196222757233557544)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 2287648496959042666518) (lf 396363501956268052) (lf 13503584176538449985582)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 122610245066907) (lf 66528373178456)) (node (node (lf 8486285992611741450374) (lf 138553095848026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356162593) (lf 7181492323) (lf 3227907))))) (node (node (node (node (node (lf 548899) (lf 3326217) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 292768064398032928) (lf 15369789635)) (node (node (lf 270353) (lf 688133) (lf 270353) (lf 270353)) (lf 11879702699) (lf 129207314768067) (lf 15638257833)) (node (node (lf 3246879176145877778440) (lf 589841) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015777091763) (lf 4353854988144777773126) (lf 17114718439)) (node (node (lf 4362346521) (lf 12214403126) (lf 4362346521) (lf 4362346521)) (lf 846779546229620890) (lf 999920078253867162) (lf 141303956185305))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (lf 101716705222821) (lf 46734143692867) (lf 128108474425541)) (node (node (lf 14161207443) (lf 17046683653) (lf 14161207443) (lf 14161207443)) (lf 11879686313) (lf 14832738501) (lf 131407411962059)) (node (node (lf 10404368998033204142098) (lf 16912449553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 999917878962176198) (lf 16040960177)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570810925) (lf 139103053766861) (lf 8255266907))) (node (node (node (lf 684626317392527492) (lf 3178833) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 47834058006599) (lf 4353900032388126785574)) (node (node (lf 702645114753925252) (lf 589831) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170899) (lf 14966972615) (lf 68726792429613)) (node (node (lf 10537361557) (lf 136349643374616) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 5973385289) (lf 1153051262549885104)) (node (node (lf 99517413531813) (lf 14362001480) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 69825364451359) (lf 139104060407996))) (node (node (node (lf 253969) (lf 1089553) (lf 253969) (lf 253969)) (lf 11879686315) (lf 3837319128084159971396) (lf 1908841)) (node (node (lf 118208171548823) (lf 16912449543) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995733) (lf 5839151171) (lf 16980484269)) (node (node (lf 10805829787) (lf 139649252048936) (lf 10805829787) (lf 10805829787)) (lf 4501284810151336230954) (lf 52233044189267) (lf 8523817079)) (node (node (lf 56628540203047) (lf 119861129461846) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 6376103969) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 138553901154406) (lf 57728185999399) (lf 57728185999399)) (lf 6644359235) (lf 15504007331)) (node (node (lf 1319057) (lf 14630469637) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 1053962173398212802) (lf 136904835899561)) (node (node (lf 119309428007063) (lf 14362001425) (lf 119309428007063) (lf 119309428007063)) (lf 105015642841239) (lf 4353854988144777674774) (lf 17114718383)) (node (node (lf 88521290481808) (lf 125356540198966) (lf 88521290481808) (lf 88521290481808)) (lf 35738222026797) (lf 1810525) (lf 140754200363224))) (node (node (node (lf 1613957) (lf 3277089) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 55530505183301) (lf 130307766132901)) (node (node (lf 1220629) (lf 10200743943) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 5436465223) (lf 1071986469458690250)) (node (node (lf 102814874558611) (lf 92369177608216) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 999917328870719638) (lf 17248919785)) (node (node (lf 55528894275619) (lf 139650460008506) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 138553297944732) (lf 68727664902236))) (node (node (node (lf 630801) (lf 3211625) (lf 630801) (lf 630801)) (lf 129205167022243) (lf 98531217785703672605851654) (lf 128108608643239)) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 1712209) (lf 16980484331)) (node (node (lf 12684894365) (lf 100066832859176) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 48933972287513) (lf 974899)) (node (node (lf 6641602578041397330052) (lf 15704342600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956079) (lf 140202699612375) (lf 572024230805094494))) (node (node (node (lf 1302673) (lf 11274616837) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 3837319128084159954952) (lf 66527500755017)) (node (node (lf 118209782145171) (lf 10200743953) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 14698569923) (lf 1957999)) (node (node (lf 10671579287) (lf 12080185396) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 122610379350227) (lf 8523800679)) (node (node (lf 127005338443943) (lf 136353804124246) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298398) (lf 51682952740896) (lf 17249067257)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 3837174991453258285064) (lf 139653681234026) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 15235326147) (lf 1876069)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 7315628109) (lf 61030211084387)) (node (node (lf 7969822190145161576596) (lf 15301640209) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552530070) (lf 119311441748119) (lf 140203773485263)) (node (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 68725718605909) (lf 1153058409375531192))) (node (node (node (lf 581639) (lf 3162419) (lf 581639) (lf 581639)) (lf 1400875) (lf 125907840311491) (lf 1062977070778040484)) (node (node (lf 29139004497941) (lf 12080021511) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 7449862223) (lf 1071985919098699946)) (node (node (lf 120407194820755) (lf 10201071640) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 66526426882133) (lf 17248886993)) (node (node (lf 55528894341157) (lf 14630469696) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 6376087631) (lf 563017030879117372))) (node (node (node (lf 1679505) (lf 3342703) (lf 1679505) (lf 1679505)) (lf 1053944579064422562) (lf 127008023109831) (lf 131407143526567)) (node (node (lf 47832447049751) (lf 15301640199) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524986916) (lf 14027448525) (lf 130307900350669)) (node (node (lf 14832607389) (lf 11274977320) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 8120901657) (lf 811091)) (node (node (lf 8412526040113757855876) (lf 14362001492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 140202699579599) (lf 572022031244836926))) (node (node (node (lf 1433735) (lf 12214255621) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 120410416455883) (lf 66527500738601)) (node (node (lf 7896026202252887867526) (lf 12080021521) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846776247694688404) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510733439131) (lf 7986798647)) (node (node (lf 127005875298467) (lf 126458467762266) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260921) (lf 7181475939) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 14161633475) (lf 468429893160960036)) (node (node (lf 10403094675) (lf 16643981317) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 15906480331) (lf 131407546245323)) (node (node (lf 1269787) (lf 15704342545) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 122609976631495) (lf 9372022478413690945710)) (node (node (lf 12013854883) (lf 12482936890) (lf 12013854883) (lf 12013854883)) (lf 35738221977629) (lf 8389369933) (lf 8389615675))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1026932878448541828) (lf 1892455)) (node (node (lf 83417800140907063963435012) (lf 12482723847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 92484965266054652776169490) (lf 16040730831) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 119856968712216) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 5973401625) (lf 1153052362330144944)) (node (node (lf 125905424130211) (lf 16643981376) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429847708) (lf 6376054815) (lf 139104127525053))) (node (node (node (lf 1417373) (lf 1105925) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 44535120453701) (lf 1071984270166999206)) (node (node (lf 87421443301523) (lf 15704342535) (lf 87421443301523) (lf 87421443301523)) (lf 270246767524872212) (lf 6107603027) (lf 16980484325)) (node (node (lf 4228128799) (lf 126455112319016) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740264) (lf 14564376728) (lf 1859795)) (node (node (lf 30239724216359) (lf 15704342612) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 1144036915530088606) (lf 141304358756543))) (node (node (node (lf 1695919) (lf 524293) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 129207314784459) (lf 15638257893)) (node (node (lf 31338296188951) (lf 12482723857) (lf 31338296188951) (lf 31338296188951)) (lf 4353710855362368127014) (lf 414377900465750036) (lf 16040943847)) (node (node (lf 2214846489) (lf 138550545711156) (lf 2214846489) (lf 2214846489)) (lf 102816351084699) (lf 122610245001371) (lf 66528373178424)) (node (node (lf 8486322021408760414342) (lf 139652607492186) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 2398355985748246003744) (lf 6913024067) (lf 3326211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 292766964886405152) (lf 15369789603)) (node (node (lf 401425) (lf 1089620) (lf 401425) (lf 401425)) (lf 11879702695) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 3246879176145877762056) (lf 1187912) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015777091751) (lf 3468384250458863616022) (lf 16040911055)) (node (node (lf 87045020344130017658339344) (lf 12214501430) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855786745484361882) (lf 999920078253801626) (lf 141303956185273))) (node (node (node (lf 1122437) (lf 3195163) (lf 1122437) (lf 1122437)) (lf 128105521160357) (lf 55530236715075) (lf 128108474425509)) (node (node (lf 12013756563) (lf 17046741118) (lf 12013756563) (lf 12013756563)) (lf 797232803100295312) (lf 15906480325) (lf 131407411962027)) (node (node (lf 87421711769747) (lf 16912621692) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 999917878962176150) (lf 17248936169)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 139103053766813) (lf 8255266875))) (node (node (node (lf 756683911430455428) (lf 3211601) (lf 756683911430455428) (lf 756683911430455428)) (lf 102816082649251) (lf 56630687899719) (lf 4353927054535982366758)) (node (node (lf 810731505810817156) (lf 1105992) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550856883) (lf 16040714439) (lf 13429788191944845393964)) (node (node (lf 12684861595) (lf 138548666662936) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 8120901717) (lf 1007735)) (node (node (lf 125905692598437) (lf 14630469704) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 69825364418639) (lf 2089087))) (node (node (node (lf 385041) (lf 1187973) (lf 385041) (lf 385041)) (lf 11611234469) (lf 3246987285079943315464) (lf 66527500755045)) (node (node (lf 118209782161559) (lf 16912539772) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447589) (lf 14698602707) (lf 139104127590605)) (node (node (lf 10805829783) (lf 100067638165556) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230938) (lf 4501428942933745877066) (lf 8121147495)) (node (node (lf 100616656707747) (lf 125358687682646) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 51683221241936) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 139653412798566) (lf 57727112224777) (lf 57727112224777)) (lf 13356277955) (lf 15772442819)) (node (node (lf 1450129) (lf 14630821978) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 1679437) (lf 16712016041)) (node (node (lf 119309428007061) (lf 14362484822) (lf 119309428007061) (lf 119309428007061)) (lf 100617327796375) (lf 4353854987594686316566) (lf 140203773485287)) (node (node (lf 88521156264080) (lf 126456051843126) (lf 88521156264080) (lf 88521156264080)) (lf 35738222026781) (lf 6241869909) (lf 140754200363192))) (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 29138736029715) (lf 10201653272) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 6376005711) (lf 1071986469458690218)) (node (node (lf 120407060603027) (lf 98966247473176) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 1777753) (lf 15906709713)) (node (node (lf 29140078370853) (lf 589888) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 138553297830044) (lf 68727664902204))) (node (node (node (lf 9887797121271134814212) (lf 3178861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 118211393151171) (lf 131407277777095)) (node (node (lf 30238650343447) (lf 14362402902) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 5436465225) (lf 15906726093)) (node (node (lf 14832378013) (lf 102265856147496) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 66526426865689) (lf 1007715)) (node (node (lf 8412490009117514285188) (lf 16643981384) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956063) (lf 122610245099679) (lf 572024230805094462))) (node (node (node (lf 1433745) (lf 11275378728) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 1663051) (lf 66527500754985)) (node (node (lf 118209782210711) (lf 10201735192) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571364) (lf 14698569875) (lf 69826438324327)) (node (node (lf 12819095707) (lf 12080283700) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 122610379350219) (lf 8523800663)) (node (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196232862) (lf 50583441113120) (lf 17249050873)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750325256) (lf 138555109113976) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 13624729795) (lf 59930162274341)) (node (node (lf 3422724115) (lf 15436128358) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 14027432139) (lf 61030211084363)) (node (node (lf 7969822186296669536392) (lf 15302008932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 122610110881991) (lf 140203773485231)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 6241820749) (lf 8523849851))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 112163408068740) (lf 1044961022799544484)) (node (node (lf 46731190542357) (lf 12080701492) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 14027448523) (lf 1941613)) (node (node (lf 120409073901723) (lf 10201137176) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 48934106603545) (lf 17248886961)) (node (node (lf 88253503491431971867082756) (lf 15301640256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 851282596235411612) (lf 8523604059) (lf 68726725247036))) (node (node (node (lf 1286277) (lf 3252619) (lf 1286277) (lf 1286277)) (lf 1417261) (lf 963883583311200390) (lf 127008828350631)) (node (node (lf 84022336846697872777953286) (lf 15301927012) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524986900) (lf 114912791199888) (lf 130307900350637)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 66526426767385) (lf 811059)) (node (node (lf 1368103) (lf 14630469716) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 140202699579551) (lf 4686022498755334094910))) (node (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 129206509478091) (lf 57731139051561)) (node (node (lf 7896026205551489900678) (lf 12080783412) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163456660) (lf 414379549934633028) (lf 69826438291535)) (node (node (lf 14966841503) (lf 126455917625396) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 121510733373595) (lf 7986667575)) (node (node (lf 127005875364007) (lf 128657491050586) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260897) (lf 6778806339) (lf 3195139)))) (node (node (node (node (lf 73733) (lf 3162391) (lf 73733) (lf 73733)) (lf 92919941079177) (lf 15235375299) (lf 486444291670442020)) (node (node (lf 14161191059) (lf 16644087928) (lf 14161191059) (lf 14161191059)) (lf 11215841098488869093392) (lf 14027432133) (lf 131407546245291)) (node (node (lf 50031738724379) (lf 15704662122) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558581) (lf 122609976631447) (lf 16040960233)) (node (node (lf 15235080355) (lf 117660227125306) (lf 15235080355) (lf 15235080355)) (lf 68723839311925) (lf 8389369885) (lf 8523833451))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 125358017388676) (lf 61029808365639)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 12282405043) (lf 13893198023) (lf 68726792478797)) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 66526426882121) (lf 1071986469257216176)) (node (node (lf 99517413499043) (lf 16912449600) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022027194524) (lf 8523604047) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 1089543) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 48933703852103) (lf 1044962122311188646)) (node (node (lf 100615582834835) (lf 15704580202) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447603) (lf 5704933443) (lf 15906676941)) (node (node (lf 6375612447) (lf 128654135607336) (lf 6375612447) (lf 6375612447)) (lf 1116994424628641944) (lf 136354006220952) (lf 1859763)) (node (node (lf 56628003282983) (lf 16643981396) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 1144036915530023070) (lf 140203773386943))) (node (node (node (lf 927837191354318982) (lf 1089600) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 48930482233367) (lf 12483436602) (lf 48930482233367) (lf 48930482233367)) (lf 4353710855362368126998) (lf 414379549934518292) (lf 17114718443)) (node (node (lf 4362346527) (lf 139650057355316) (lf 4362346527) (lf 4362346527)) (lf 855787295844221098) (lf 120410684874907) (lf 66528373047352)) (node (node (lf 8486322024707362447494) (lf 126459138850916) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064666533936) (lf 6913024035) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x740238119022e052c0b4818a96cb19941938b7696c303f44348793168714bc2ac8b43111120de44e8b65106d2bee1e582fc906f03f4434883710e22d844448afb16ce1e425b5c6ff15552d8607e88690ab22d843c84b678a5e2d0a5b2c89d16ce22142a2888096c303f4434883710e22bee011802106a22bec43a4adf8ee22b7a5afc6890f1d2c7e1e58b16906f20dc5a188370a722202585c3570f212b7e1e587d0906f222407e886906ae15643c980cd15be21d456581d70cca008c00f883716152b7e41b886d0cca008c00f8b1f042920de3328ade87b301ac1ec881710a620da5a5c1c90d1618d25a3c3c50fa12cb63728b2187661f0240dc3b50766206a589c6030ec52b7619e877e81fb03f443e4ad98eca1dea567c1c90d1620ae30186cb0c69207e40f8859105503f607e889d06862d82538c7650efd29be2578b2c90371b8c03147ff80d61ffc40d40fd9642033456e80d101fa21d45378b6b169621f2537c7530046008443e8a6f10e20cd416c4a6f90fa218c42e801d160e2b2c15f834b162622843f488a50f461e843cf8879111a22641d68ad909060bc4177819314de2d7c3b1833f14ba21b409c80c1038a29c207ecadd01a221d459080cd16ca03f45a38ace96eb0e5c1b34b47968e21c419a887c968f2d1c5838acb10fa0c7407d833f10da07bc44a83c116f222843f48b7496f30f043c2886310ba00745bc8879072201144408447004a007c2018469053619a411981c911212de61e083df16e92d1e18e87930cca2d1c438833916ef21b456fc68715bd2d1e18e879315962d1c436833f10f92dd658b88a4968f1a1c5a34b738ebe1aba5b8c3c10fa12dbe09c858a95bb222459080cd16ca2d9c56e887c95bf1a3456f889495bb0c74194833f10ea21b456e878f112a19943468adf95be22425b6c31d0f212d9e442802500421fbc5b34b6b96be21f25b4c40f08b12d9e59488a096cb2d8443e4b538eda2d4a5b1c34b0f252d865908b5f8042007c0c2810696bb0eb43e24b5b82720e1a5acc6df00c52d5e337877c96ab16c43b287d096a71bdc3e64b51873e10025a7c5bb0fa92b7e012802315bd2d363b4877a94ab1b8c52a4b4b863a0cd419f887110da2b2c0f7878f168f22543b98b46969317cc3204b478cca075c0f7868d112a22044488447168b17cc3224acf863a2b3a5a1cb0911092b3e3c78665159e1a0c44a4acf804a007c5674b4183de197259fc2c707be0e0259ec4c70e852cee2ea8b398e321f8259bc6f90f9d2bc63f18af10fc92cd6149807e966716442f44b318d061e32597c34b0f212cb625887cc965716c43e64b298b3213fa593c38908012c96377864896470acc17e4b218aa6220258fc6830d1e22540f0886c963b16c43e84b1b8ed61dfa58cc17707e112d63e884b50f9d209e42d8826962f16ec3b787d0962b0e2416e4b138f3a1e5c43c83df11492c461d68380961f1da43bf4b0d8b861f42585c21510d92c26012802109b613ea583c2bf06960c52582c3910f612c0e2e584830b152c06374806295ff1c143f14afd88a614b256ec34f03de1a1c18b8add08a6293a57dc2ab05b12be62db87d095ef16c42934af58b9e14b2579c4850b152bc62eb870d00fd2bbe2d887d695db0afc1a3831695d70d543c94ae9888211a2573c1c904552b963af82ee95c717342964ae18b221ec256fc5f30c392b7642e801d15b70b2c164801a95b3218c42e83dd07b601fa56bc67f0f192b5636987c095a7112c28284b50c812b462208504959f22042238468959b1c143a14acb857e0d2c18b4ac9855a0e5c16a4ac785560c8416c4ac5894a018a561c42f0c392b062f9861a957f1e9455ec4dd0eb52a8e24d8aa2957718dc31a84a70dc2018a55cc6370c6a129c21b4aad898e2ab255bc24d0d692ad60f486870cbd2ace37e86b495631d943e74aaf8d72292a556c29700fd2aae3f687e09553183400d4aa7848e0e1a552c1e10c852a8e24e87be95431d841b98584953f1fac3f24a9d847a0e0a54dc3e307c201fa54cc60d0ec52a5e3038762952b1fac549c70b0fc1034e06a80d31523078c0f28a45948a001a547c0ad09f12a361f185d70fcd2a2e3f587e095131fac3f14a87870205dc2c24a8582721612541c0d105fd2a060f082fc94ff03442844a7d89521ab253dc6cd0d5929e62e985d100fd29de304876294eb1bfc3564a738ea210bc29984f694b3001c0da8a5894e3018c2d2858914df13bc276801a94db16940314a6b8762294a534c2cd059e006a533c6af0d6a09dc24e806294cb1fac3e04a6385260692530c6ff0d5d204e3f587be9013204c3fcc04f0ff220223f9c7f3000d297e30784850d65297630786110035296e0038a59809e1fcc42c880694af1fa43f04a558dca018a529c6db0db2018a528c4830ba21602527c75f146929363b883d10f9d292e1cf87ae94931dcc3204a4788fe1082522c06b0fee216c4094a43902601aa51fc11d147d2906195877c947f02b40554a3d85661d6a51dc41508221ab251cc4e909d6006a51bc0e70a5128d60f7865e9467072431b4a2b9456289a518c337130528ae5148a2b039228be4c18a2d86822532515ca29065e0cac0e4895094530c741778a27944a260c19b8966944b0c94195896a944714ec4f34a1f943e28862a3853b13a9287e4ef853113d9287609d800900c5) (q (ReplayFast.packedGroup 6 0x15b42d54c63924631863b4850898bf23bc62d811298bb1da43bb8923069623ea5ecc53717b1316e0568c4498b30144433809f0191315e037806d075a2cbc1f44c558122023c37f86cd0e81314e21784f698a30e2416a4c4f8d72186a5f1cbe3120d301626d84f697ff023c045834f17812f8e0d5891f0bea2f8c30d891f0122023c038806f0d6e312c3c286830e3a1d025f1cc050c2a2ffc0d5891f0122023c3f6878f0d06246c2238ac10d6e1d043768be2980b06ac48f85f50f121e2c602861a989b0d3c18b4c4b8d7230143f78926984314bc0568c2111de242c62583fd8ab20ff44874c4b9246247c0d5890b0bea241c3398ac2989316643d64c4786aa1e3a622c4db09f1310e1598c4189b61d6a61fc1f50cc530f60fa865e987719dc4834c3980aa01442d54c21923e17d40d58c2117f2187a61bc58f09f130be339890698433084297891f0d6e1ae44938a65125630bc3f78923186b240c3b28bd4986712242c54c31878a2be2617cc210d6e247c35c87c1124d30862978c2f124630cc17682e918623082619cc2f12460e2405681ab11ee0cf416e4c2192060d0c61087809863023c04586650cea08cc4794c2f81f606ac48f85f500a2219c5fc80cb018a0b9400a8017013e187c30a891f0122023c35b86b9124e1fbc3a28683185b184c3b14c2b878a2c5a611c4890b11305e22382098dde1902103c5bb0f99081626d859909f106ae0d38c17124606ac4818207184623cc0d988f7040a0b0417980ad0412243c614c52f185108160d38c2311e606cc47b89030a5e23fc10280ad0412243c614c90b07fb241c26d842f09f508262978559120e23bc0c2803f067e041a102c1a7011a022c17982f705520afc1c488fb064e0f0c17f82fd019a081408883fd030a23ba103c9030356305c49181a70a5e247c18e878b185223dc1aa834b06ae23cc47d88ef185623fc1e182b305fa075c1048205040e078448d8bf9120e11a40c2844107fa041c32f8389015a1d7c17a4c2b923e305c49181ab120630a447b82c106ae23bc1aa88f30f161e2418e81a70c2a14bc0478907030a00fc08380ad05ea0eb45d64c298f161e2418e81a70bea023c04581b311e60d3c1ac822d11f623bc0eb82ab06020bf406883c10796243c495890b0fca173455f8912984b0acc17f4c23811e022c3478232835706ac4814c0386960afc17741ab9846305c49181a70c2a14bc5ff890f0ab22fe448388ef12160614612868f0f1623cc0d981b1035600fc19f88f708da300c0834c25982e248c30a8bff121e156447781851216241c5fc8c23034e14bc61288fb184e23cc0d981b1035600fc19f88f708da041c1a58c0389a2300a613c08f01160d3c1194c258eea1dc448d8bf51255308e60b8923034e1854047808b0cca241c33b866911e6246c1198bf5069e24ac3b888fa983b1d9c60e4c178a5e240c0d38c21182e246c60ec6670ef5305e60b8781063a0cac1a08c1d11f5305e047808b0cca19d460b88f2984318543b287671256246c60f87830cca2fd260fc76b11f61d9c48d831d06823076479808f011607bc1144c1b8dde190a60cc3450f05305e1198c15863a1dfa606c799181910b62168618982716c42c04c1187860bfa607c2bf11f5303635c87ae9817137c2708a5a980722ac43380ad18060bcc2048c0985860b1400d4c078d061fbc3c74c058122023c35b8744980722a44318081016202dc52d4c01833e07ea5ffc76f0ee624ac48d868317e92ff63f787be97f71e9c51e4bf9920e10bc48547f790b61fda404c80900d52fde2d885e897eb0244047805500a61c145668bf38dd61cfa5f8c2ab05fd2fbe1c5840097db1d9c3c04beb866e2fa6156838b05a92b36048808f0fd62b325f3c4dd17cb163c27b4807900e013a5f1c5f50122023c35b87450e0a1994320891a8feb16c42db87f497c30e243d84bdf872e1ec25eec31d161d2f6e4778bd989b62f5e05c84f897ab0d0c3bf47f58b02244a3f9c7f50fe52f4e223850497a30e7c3d84bcf81720b5a5e6c6b9179710bc30c4b0389ce2c0a5e4c74d178f02e40d9833905b110f635c86188777104424c843c87730eec02e83b8978b064c18582f29787028c0784bc183de08c25dfc4a3093e18ca5dec70903e619725ddcaa3090d2e1622a8b849773129421b4bb789d2114c5da865b0a5a1c2438380ef00fd2ed600c84530cb6197c38481f897671c243a14bb18e0a246a5d7c039007a14b44674bad80a6015404886eb0e892eae4e98677140d2ea6332802b005a220c3388677112e224c5d3c6010c6d2e9619c803f020d2e8e5d089cb0cee25725d0c6690cd6254a5cfc4e70b16160429680a10b4e04ea536c5a714d92e7633c8b9b86821e0a5ccc3410ef92e5e29f8b4c972b1e843e84b93866e2c3a5c8c7a115bd2e3e0f38316971b1d8418a4b8b8ece2e26336877a970f1e8c3e84b858e0e196a5c1c6650ef92e0637687cc96ff14bc3c14b7d83ea0c5a5bdc76b0ef92de633c878296ef075c17e4b6d87a22c5a5b3c8990d7222425b2c27300c52d0e297877e90d319d43be485d87961f3a41bc3570f1d03f644e883710ba03f44348b4316d92d860eb831690bb20dc44e885d16c221f4332833316ed2d8618e8b6090eb15643c9485d90e220dc44e887d063a2d840668b6510ea2c1c347878501fa21a4066886310ba) (ReplayFast.packedGroup 6 0x1dc4066806d11563094078835719d130963b880cd00e2015405180a11a9e309447f4ac783662b1a6a9c799122e354635c87ac9a9f339c1c387631a9b1aac2c54d4b8f2e2f426a3c5f30cd6328261acc631216151c6a3892b186a23ec63c8a709a93307448d46539872139c5ed806f00a6219c455807100aa114c329876314d234e42c584890d9a1bf435781a1049d30d661c890f09ce2f6c61a852d1a92114c56d87630ca7192c3298c9c9a9330e42738bdb115601c422c841b082e1d8c69a858a986b243c6a380e711de242c2a38c351255351e5ed8c630fd63054694890b12361d9c6514a9790ce22ac00d8adb152d351600b80a11865350e47780e711f535063cf87ce9a7f1aac1c34d3d9a7a34ec4954d3d878233b269dc3cb120533b65ed8cec9a7301b40288d37814e04ea56dc86711562b6a69ac06d00a20b1c165813a973f139c29680ed058e0b245cf8485003534ce3008cf29a631c3c3f04d2f8ece1dea604c867115630243b14d2d8aa21e0a695c5510ef534a63f58d278e0a1f82692c459002e006420d8d2385a21d8a690c091011e1bb437787410d9a247a68fc3ad07d131b6332868f18d934762db8b949a371eb4048808f0d6e1ae439f86fd123d34660f4865c9a2f1bb43e74d1585822c4a689c67f0cb934462ab87829a1f138c2d9853b0a093436186876298db31b43214d0b85821d8a684c2c50ec5341e36e8091011e1fbc682c6890e89340e2db87cc9a0318040e486810c6d33fe1e287ce89e3005400c84f099fb0bfc06982fc902b20540354cfb8cfa18ca67cc343120533de36e8a64982b02440478665182933d6271850899e70afc3b14cf18dde1f32677c3d10fa12b36332866d159a246a676cce30fc933ae27185b30a1133a65f888f699b7336c48d4ce7802e04e46194ce5873e1eda671c05500a21fac2d74ce18dfe1f9a66fc5470efd3376319864f0841336e300891699b31e643d84cd7834e186a66ac79b0f61334e3ce8bde99a30cac58d4ccf8f3a2c12666c7690ef614fc4834ccb923e1bfc3a04cc98a862c3a663c6b70f6933160d98214998700fc10a4cc185820e0265fc08d0116039c65ec351023132ee1648762997317ec3204cb787820bf265ac2ab05a932ce1e087e29963154c2f74caf830a154c2f44cad8aa2241a655c3f70bd12f562aa8bd49953246c652c6670ef9327e0d98ac0981f106c22c4bdb80aa01445ed8c0f0b9a16aa607cc6317b6242c2d8805500a224ac2d58571181e329464f8902994306cc30e4c9f811e024436687410dfa246c64f8ca10b1a199465189230d1e1a2448388f3122e151421785f30bd218740c281b311de23dc653c5591615329664f8ca10cca1fbc4918ca38a8e1dea650c6cd0122023c64e86ed0e8a1eec48187cd0faa1e8c1e083cb11fe23ec1638380981f24ac64f84e7181e247a64fc091011e1d943b8876d124623ec48d87ef0d061e343c7874517fe15641a586dd11e623bc47b8bc9122d303e495879f0d261f3437686ef1236326c6078922993b024404787430f721cfa64dc091011e1fbc64cc6830e85303e2a3877b0efe19946078c2f122d303e048808f00e201bc36e873f0e3a240c300833706561d8c60788f6992f1e7c3e64c958d6e1862649c54918cd324605c82d8991f02e4646c54d191710bc27f4c8985561d6a643c54d09ed32160d982d499072b7c47d4c81885e188263fc1b30c4131f62f9875a98d318243564c658a9e2f52631c05500a216ba5edc07100da178402a80510b5e01b403885db0ade242c487853117b616c46318c65124631a458782bf18f723ec63cc32b120531a6491853111ee2e4c4814c6592161634046808b00da22ac02888670fd23194634801505860b2406480f918df04442ae4c698fd21e3c487853109b631e448b8c6f18f61c3c634891a98f71d7c03780530fc61ad41bb824e98f3243c33f891b120e31de3b98bd298cb1d7c485890f0a62136c3c5855d106e0d644838c6518e6245c635863698e7136c6294c6580a6219c0cb81cc98c7319403680710bb615c45ed85b118c631ca63ac10f021a02aa639c91b1216243c29885b118d131c600a80170c25318e3b1890b121e14c426d8a770c022aa448b8c21015603345fa8c6318df19945f14c6d83c223ca635c42309ed31a6630890698cf06142f44c618ee6136c5e94c298fd21994335878f11e60d641aa8c2911de02e447b4aa99156219c3058aa898bb0234045831d068604644774c158e861d1438286dd1236199c48b4bdb9216243c62e89230a6a1da45ed808d0116240c5ea88ef182a046262ec07100da01540288c5d0bc21fa42d74c5d98ba1e4262fc1b305b129fe3bb8a7e98bb2f6c485890f09b616c42c6807100da015402885e10b5e14c43f48c5f11ee2cbc62e835711f629fc4774c5f921614c4046808b17b2317a5edc90f121616c42c6807100da015402885e10b5e14c463089230fd2319c47b8bdb11ee0234045805110ce31a406f83510192046a634c0cd121e0234045806d115623ec07c87770556005404d80a10146046c18e835911e6240c037805306020bfc0f083c107960f0c48d892b11fe1f8c1c3870f04a1319e046808b00da22ac6338c6112462cbc07b8357023531860668c61121d319e066890f00da22ac04d80f9165e248c630c53509b63182632c05500a2))) (q (q (ReplayFast.packedGroup 6 0x261426e87751ab9315e6b188db11a6237c4658c5711752f9e151870d0e852f266c285590fda287453286dd0d9a1adc5fc8bc90e0a34a434187e30a2e1e3c32d86610c1a00ec149830703f12f266b18ba317ce36243f28a951aee2f245d183e71af92f9e3868be70fc536262eb85d51ac635dc5e4c07f11a622cc46f88cb115e2f2455f4d858fda287453286dd0d9a1adc3e1858d17f22cc43c686650d1e1c7c3f087e30b9a17542eb8be700fe231c46988d71ae6232a5f3c3e51afe2f9c6becd631abe35e26bdc99d133626846b9c5451ad313746294be7934626dc1c582ad1af528766ba870d0e161bfc5fc87ed0a0228745f385cd09ce16943f28baf00fe05bc0b9858b0a5a333620b848897cf28740aa8be700c216aa5f3ca1d02aa0b4c1db4a798d1218ea50ec7ed17f235d4385870d1aee1eac3bc881304ee1b74371871f14f21e3c3c6831d0a5e15646668a1d1ad22f9c46b8d72943b173427387e50b0a05bc0a38a1c9aef0aa415682ab1aed35a63bc87ab14f214bc37f8705199a36145f389ff13e635f45004be78e0a10bc6b48be713e936163bc87ab14f21c144c68d69131d300613783b68e471c8c6004d7597f21fb43f087e30baa175c6ba878f0f1a14bc2ac8d85069e0fa41448d878e7a1d0c37184d69b0b0c74169835b07ca01fc46188c71166232c457803f1b03061405c81069aeb1fb45fc87e30fc217542eb85cd07121a0c344868f0e5e360417c83e51aea01fc15688c311ae22cc6c1c333190936061c483e905121d043668d7b1aff0ab415589809af735ec4ff8a0113b226344f98d7d8eea17ec55f4d7b9af232141998321130535e64a68d6312ba25644af895518af1dd455f472f8e5e300626b84a10f7d2fe63f68501011e02443298d0718aa204c48b86b71af22fe43f087e319361d0c48d86650d1e23cc6008c9f11ed300628086530f8601bc03688ab18ae0fa43c585190a220afc18b8c010ec52fe635b891f0bea1fb45fc4d798fda140432987c310261adc683891718aa247c2fa83ad11ee35e45fcc71f0f1a2fe40d5861e9af3341c48b8091011e1fb464d8743123619943478c9f11e535de6ba8d6f007200ec6a288ba9adf01fc54d8d6e9aeb22fc4c08d7380fe35c61f38d6f8bae1f926b4c7eb10261c7c3c7831d0d6e1c1437f8d63199a19a45e54ccd87122f3c49b4a79999a276453c8d6897f71dd45fd4d6d91c601fa6b5c1730a5935a638286ff1ac60b4c386870b13aa2774465888713b601fc40985d714aa1f941d883e702e626744c3877517f61364692cd250a59359e00b80191a4529e638286ff13b2358c386870b13ba232c44389db0ee6204c3718a550762051c4ce82ad0f4e29e44eb84e30eb529e653c8d658b0a161c20e84889ac717cc2fa8a089ac31ddc5fd4d5f8366186a408c859102135764e6899b0f4a356e156875a9aa310442444d1b888e338e2d98d3c999b1fac3f68a169037204c3e1896f110e206a64bcc971999327629a877a992f246c64b892b0122023c332870519c61d0a64bcbdb1786248c48d89170ca61da42c6853b0ef6249c3cb86651a352f6e5e189230ca61da45ed8d51123633343328d29193a24ac37686fd0b76325c48f4ccd9786248c66686529ab31da46514d579a5224aa6aac06b01ae205c42988249aa32f0c32985011246287c60e89169a9f0ab416a4d4587be0c6a69ec7730a09318e2ba8762985330a45f14bc398c6242c68389170ca6136c298858d178534ee1558a829a731fb43c64d358f323542676c797040d30e63cb87ac986b246c3348906981f0b1c18d4bc398a6241a5cfc6fd0cb50df61be876295b714e46394a978a7a319a534c2c70ec51ece1c887b294bb0d5c2ae465398722f6c03688ab121e139c61a8923181e1564329852d14ba1d8c5e1830f14d2246c341865e94d330e4631890f186a248c607855909ce29743b188ab17b6194c296806d1786219c5cf891f0bf62a5c48b81ab14d12a5e6318c351a0e248a534c90717f219a430e4a5d921e2f6c61a89231872139c329852d181e241c2f88a691236297454b860515b529765ed8c39121e139c61a89230ca614b4534891b0ebe17c40668c0f120e1564477890b10ce22ac52e860301da026c48b88fb0cd234f43ba8ac3034e33b447b82ab06460bfa676c90f186a248c607855911de0bd41798389063a240c674c18508012a5e273852d14d2246c2f889070ab201b4455807100aa35140788a9715b7245c5fc866903561872534c07100aa2aa43048d448ca7243c63188ab00e229a420d865294d3318c61c890f09ce2f6c43388ab0ec62b6c47d8ce90b1634e41bc837d14d233b4229891b1a6a1b3452f4d3592561dc448f879f0dde34ec3e74ce9921e318c4558071082e194e3298458984b1e8c5264c0f986a248c6318c39121e139c5ed806f00da219c45585270a4a30943f487e50f220c241f48c0f0ec60de46748a68981f318c61a8923184a1fa461c890f17b6139c03888ab0fc214943c6864f181d309661c890f09ce2f6c61a89230a4a11042938867115624ac61280ed15b61d8c2f88a5d123e2aa469a891b0f1a1db437786650c8134d661a89230fde318a56dcd3519d22b6a612c92b186a248c631806f00da0fc43f78c2499d3105c2c54c2591f62f6c61c890f09ce30d4491852712060f2c3c8831d11f6) (ReplayFast.packedGroup 6 0x2340c541fd807607f2100c03b040107ee01d81fa887300b421c443f805a10fa0e9c02b03a5073e01581ce83a300ac0e841cd805607326a8c4991aa10eee01683ba9be30b1c6c64def830a0cd42004ded82aa16bc6f5c061077d37a61e087ce9bcf11543314de594aa1f026f1c4830d59378626484bb0e8512f639e84bd0e89377e1e08dd69bbb120c30487110d59376e24184ca9bb31e5c5584dd78f2e1f3a6eac55515b9374e2e189d69ba3071c31a4dcf8daa1ab424c86329b9b05c41c04dcb8d9e1b440314dc9848a0dfa408c81100d5371e13582509b8b129431c4cb9888e32e26e1c59f074e1ec26e0c28305020bf26dfc5c10fa136f62e18dbb89c614126dcc59113ad36be155877701a236ba6dbc68d0f2536d63cb87ae8fef1fdc0034b7396e60dfa41fc857107d216e125837e907b211c42d883c9b6706740cd837e9b631d7c301860704a20dfa6d7c323060136b63cd85910f5936ae1c182cd04a136a6126837e9b4f0b041bf4da5834e0b526d1c5cd0fcd36862738762971314fc5c44d939b2619026cfca1f0ef53676347878e9b371a343c74d998d1e1e4a6cbc4810841365627189d69b271d542854d9193b634bc33689c29b1f0e1c1bf814714cd2d663708b58908321644204d8d83de0c4a6c5c2b307a20d9a526ca4d0f9e361e1e289829b0b36143b8877713e136164c4876f132d35e63b4876b131135be507876f13d135a60fa831a87db160413b81471546018a1f5c3ed00f20faa61ec60d1879347e06885410a15335e22b84b9098e1cfa666c3dd155932de148825098af1d946324c0f80be01841db4bf982ee0fba5f3c53118092f2e3b38ca497930bcc177815101892ebe2fd875a95e3269c1c889ba95732ae455fc02d0c6d128e25184d6943b17cc5e547238fda2fe46078a1d175e1c8c01c803b00e601d443088b715961cbc55f8d1f0f86299436686e514aa054c36e88610022235c0e782f50552315a55fcc0f0e46236c01c803b143a22dc56588bb0fda1cbc45981e1118e19c43ba87e30dda1bfc46f8a9b8bf6190a51cc2b310370f0c17e472f8d1e311a391cd8917f21fb45788d890fda2fe4391870d0512361c347872305121c343f68bf91b12361c39787410d9a1adc33283e515360f04607881b1ac635bc3f68bf91b12303c1e08a9b0e461c3414483e51b0e206c39787410d9a358c35b866514721dd46664a398fda2fe46c48c0f143a2ebc1e08a9b0e461c3414483e51b0e206c39787410d9a358c3328a3912ce21dc4c8898b14aa0ed43e18987157e0aa45f34a398fda2fe46c48c0f143a2ebc1e08a9b0e461c3414483e51b0e206c39787410d9a19945e4887b12d2253c52a8a39076a0aa45f387c297931fb45fc8d89181e2ebc1e08a9b0e461c3414483e51b0e206c3978741056628e43668d7894731fb451c831d064e0cb43c88559126928e60f08cb690371a244db898d13fe268c4ad82b3064e2fea391cbf91b122a6c1e08a1d181e1fb403f85d707ce05cc3f08723179213a422c852b0ab2206c6c28a390d1226dc4c689ff134624fc6b4895a9473303c3f68a1d1b0a07fc3b0875d1b122fe403f85d716d61e3c18e835b19ae1b743728893131a27fc4e4893f12b6094c51c81e1007e19c40d281a7042936163ae868f0f1e0d54439897514721b746bbc1bd0c69206e6c48bf900fe05cc2eb87ed181e2f2427484590a5614bc26c8baf143a206c347878f06aa25b44b9896f1aeb10bc5f2481b9b122fe403f85d7181e05cc5e484e908b214ac2ac852f07ce2a6c1e0881b133a26c44ed8987127225546b4c33f1a4b0acc5fdc7751501206e5fc87ed181e28745d78d8900fe175c3f08b6b1036358c26c84f7085e272c4e6899b17f6261266bca650e8a0ecc1534be79ac61adc3de86e30b56054c66b82f490371fb42c688130f86206c38f878f06b60ed452a858f111d2f263f685d70fc21bb40b98b6b07ce2fe46c48a9b175e303c69285270a5a14bc2ac844116d2116420d87631aea299417182df14f21e3c332868f17921efc2c68d631ad235dc5f3894c9aef35dc6c58d8517ce261a6c5cbe713093616217803f08d135de5f389309ad3276c4fa8d69139535d637686b70dba1c7c3c783551792358c5d18ccd17ce35be4ed8bcb139533364c38bcb13092f9e3ba8640979326344ff89c91402256c3ba85fb0ce219025d7cd8917f21fb428085cd09ce1f943f08b6b175e1c3403f816f02e616142c5852d0b4a333250ecc0f1b121fb45fc850105a628742e684e70fca1f845d78a9b0e1a01fc1f381731a4928761698c0f0fda2f9c5e48d6f0022004c43088d70d121b743c787bf14ca05545dc8a1d075e16ac53c84a1039a08943a24d6f9b122fe43f68af1181e2f9c5e48d890fda2fe454d8d85143a14bc2ac87c314ca163436e89f313b224fc26e8bd6981f36245fc87ed0e0a34a459886830fc6175c28b8661166b00ec59a4be79b122fe43f686cd0dfe29943f18d7506da2a6c358801317752f266c487ed17f22f246ae8d6f17ce00e401d83df181d357638683e10fc52f9e6bb8c571add2f266c487ed17f2361450e8bc90a5e1f0c532868f0b1a12a43c784d7069e2f9c6ae4d898baa2a526aecd7f18ae358c169807f0bae1f940b98d2509b236246298d5c9b1335fc4ce89d713b6261c3d48d7d8eea1d6a6aec9cb138e)) (q (ReplayFast.packedGroup 6 0x17de2fb8e9b1d3a3a54750c9e30ede275274ace951d3f14c42a289c49d3b27f43b789e49d37281c3b789e69d2b1d2c74a8e998b1e13dc74bc42f13893a563a5876f0b1e13dc749c42f13a53a461a8878e8bef3a2472d85f712fe3a3e3e88e8d878a25aa744c7a30f5227f22fbc5f713b22554420ce63136117de72d85f71d12281a41dc025107621043f985ff08653a2e40788149d131f44743c3c5136d085e0eb82168bef396c74085f712ca207e3e88621878a25422fcc55d0f2117de2fb85311d0517de72d877901fa3a0a090c6210b1a1adc3df40fd89ba163c28285090bce03f42fb411f82b6047c0908187103e035a2fbc4ad09ba3a1c003c5f90bee17cc01a84f7188a10bc05980069d0f13746ad4e85830e1ff441640078866001c4214e839cc626ca740c9591cff398c4da4e7d8b2e10c427b4a718fca29c273dc9730b6625c273cc9d70b662752538ca711ce939de45688ed1ce224f273aca1913e2391c6ac89e294e3287c5388e7392c2280c4d4897b1cc626f2738c4dd0b1e179c2f48a6f101a20b40c381410ad139be1c48d4e9cdb19d46514a7194e239ae7358341066e252a735c951067625aa734ce69065e0cec4b34e6992960c944a64e6786761dfa732ce611c41398e1c58ac09cc31e8c3d089a09cbf1e8c7104e5b9cb639762db85bb13c9396e4f885b313f938866c38e209cb308fc3584e578b2227e272ac5d50bae004a729c24d1b1d288e3bf877d144619d429d89569ca3264435c898c9c9f15444a94e4d8ef61d943b589969c9705c409e4e498b2227f2723ca070cea2592722c291052a0692721c1f30cc539064c989a91c3a286271fca03181a284271ec24d1b961aba71dcdcb0d5938e603e84c11c6f1ad4473824e9c6b1e743cc89a69c6735e43bd4e31898a13042104e2f807a00e429440f782ea03da716c79b0f3227da60dc5fb0eda306a715ce211b0e38743b6898e9c530f141e889829b0f1f4470e8d869c47388c713ca150d72281a712c1710275388e50a8e1f140d30866108916887b358c21e4e2193322b7c4c04e1f8bea186255fc02b157d38763b88cee9c3701e42f04e19805600a41794e178c22177616187628bb3177403d85d89c2b01dc03985e09c271c9c39686ac9c231e743cb89ac9c1f05d40794e0d8ea214226fdcdfb0aa2155449b4dfb928a154c4e74df79bf637da705c17501f13826305865a9c0f0bc417b82c3039d011e04580469c0b38144a683291259381619f83271261380e004800b05a1380649e80d1131537fe07683149bfb1e6c3ce89a09bf714ec2aa893a9bf3164440c4df793da14f44a24df580be04ea6e7c02b00520bda6c9c03d0076198a5dbc993111e066c1894bb58c72237e0ca88de959306cc5644b89931a0d4449f4b2585e60bc413981ce95830ab46c148eb890a1082473c6ad04d61ad2471c77511b5237e13381cc91b70acc1e183271501235e24386ac91a714f453f48cf83622b02465c7671711231e3058bb6840b14c410248c38c162ed245fc53318c122ee5e18bfc916f1db4592401b9116006a459c887118522be43f88be915721dc45d48a3914622da447c89f1165219e45388ae90c3226c45548599106216242bc87310ad214e43588529097225c4254839912620e241ac86f1069208e43d88229033223c40c407f90ce01fa40bc867102d00de0138036808f009c0234045804e011200fc083003d010e0418042803f00bc00f4043805e010a03fc86100fd004e009807e8023004403f400f801e01fa00dc8cf0035230e465801a917f230c00d48bb9176006a45bc8e7003522ce471801a915f23ac00d48ab91be006a42cc8c70035215e45b801a90a722bc00d484b91b6006a41cc8d7003520d6459801a904722fc00d481991a6006a40bc8ab003501d603a801a80e701cc00d403d807a006a01dc03b003500de01b801a80ef01dc00d40398072006a027c839009d001e41c8006900b20e4402406b909601aa406c85310191ff642987fc8ff7215c3fd480f90ae208a401c85710050af642c8835057901ae40c806a901b205c035404f901e013a405c80b009d1ff6406804e800f1ff400347fb8ff6001a55bc611156d33f63ba8cfc9ad31dcc6c94c6d8eea31b250ec669143933763058cdc976f004c5db4bb580262ed2569c77315a5034e01880d2952300cc5484cd7807a335a673c4ef19cd2abe3cc8aae9a3f180c6e74ced8eee347a666c76f19d92f161648bc4975b023c5d64b6d8f462db2592c5fb1649327e3b2877c982b00f46664bbd859235a2588c2c116212e4e3358c9e956b1fac60a4ab38c1a2ef2269c53b1725036601880d8889b1824559429f810e0a7a0c3c085030d06de01181b681b700c406d40d78062035a219c0350899009601284328083183455a401f803e010205ec08909a5010e00f80428043008405e4df38f2e292a251c091094532fe2ac8cbe96d300f45b44c558fd631525dcc02d17712ffe3438bfe88af00f422b445b807a116a22cc03d08b110ee016843a808f00dc02344d78122135a063c029018d031601480c4819300a406442a7811e0a9a0c6c08d0319063e046818e808b00dc0224aad807a2ab2078c03901e103ce01c80f281ef00e407b40f5807203d20ffc03b03fd07e601d81f881f300e407c4437805a10da065c0290195075601581d48317) (ReplayFast.packedGroup 6 0xf14737ccdf137935ee53785e6903f337c4b04007855a207c737831d06420ccc19c8006997f1a2444944458a8a314a090c8fb11de32fc487400793063bec6bd878f136614bc4d785bb09b6199443e875b0a0a11142238ed5036610bc09080069cdf3bf41b18f0b103e3c147378d4f07120e2c77a87c29cdf39bc3e04f0583660d8c78285b10b763c2c7808f069e1701440298bc31e130edc3e14f018dba3c044f384e707da169c52a4f0786c61f043df8c0f0b4e0edc2dd85b10f8209bc3df85a717860e240d986ed055a0d8c16b80b91e0e1a2439e4f0780b2279c77c893e9e0b0ab41b18e210fa20f144db8f050f1e0d4449a86dd0f820e245e74f058d1226da780c6dd11253bf63e685bb1dfa3c02781c5f513d53c063e783c5055a29344d98c911df53bf63e685bb0b62207c0d98efc9dff15644354efd8f9e0f141568a4d10fe240c4db89b309ce0fb453686e90f820e245e78efa87270e4c0d78d4e9df724d42ac8d7a9deb169c43f8a54903f23cc437881f0b6216ec4ab84e707da29b42d385a506c63bd437687cb12a20e2c77c8def12593be627385590a4e149407280e10276162c25f8417091238bc5298ef78c22090c3574ef599fe2542779c4db0a113bc615683951d1302ec16b484190821e8c4f1484190823a22777c013001e00ea76fc6010d963b7a776c6030dae18e2236c03f08d93bae3008edf8cfa18d2747c67913a13a264ef8eb112a939e60d98d4e908302644f089e31216221c4aa8edf0b6216ec4ea84e707da1694536884113b21ba43e0838904de26c41e28def0f9e24e437685590e8239e429243ed8f861efc1f685849863294c3e049138982354204cce89013225fc4b985b71d1d026604c8c3112ca278c4fe89131d762862489c9e30b1e13744b28913140e103475acbd7129139de207852c881b15643c687910cfe0d442068a0e986302647448c311d6a39da76bc59b0b2e1fe275acc310676337c75a4ebb8676337a75acc311d630cec3be8679138539fe16587629cef3a2473b89fb0b6e3ad273bce891cee16dc2e085bf13ae2234468891113f239fc4f98eb11486204475d893d1dae2f5c05c83390b36165c4038393035e0b7276bc5b709be138476b4ebb8ab23aea76bc8d1111a1fdc0d48ed69d630f4c3e786ed0dea3ac44fb4ee9835206bc6054ee7819a040273fc5b71cfd3b960d98ed7855a0ce46484e779d121f441e289b51d121f441e289bd1d121f441e283d307aa3b7c7718ed70a5e156473b4ee38b1e3b8626e8bd69dbf1f4476ec3c513613b6e26f84e10fe53b6633b8ac29daf35ec70e89829dab26dc33f89b89da715144d74c3192b230c44a84ed1925a2f5e2a48bd69d9f15444b646c78d8e013c4284ecd9cd21df248cc91911b22022765c67913913b260c281049d8f0cec3be4ec581ce149a761c33b13a619e43be4beb834e2faa760c6370c6609d40e64ebf977e135a75ec0e706293aee344878c9d73078460d440d932e238c4e040999d12396c04c840d14363ad63e88bd3878a26fa206cbd3143e103450c89651cce25fa206ce5b1d123a3c7448e5b17a6287c75a840d1d121f443e683c50dda26c42c786dd1d6f1cec26685e69d6b19943e68eb50dda33c4758877b14213ad6332867d1d671dec5054eb18c061b4c35687bf1d3b1f045518eaa97a7396c7448e9d13e2278c4fe897f0a62136c1568bd31d5e28545d789f113c6136c2c78531141e1e3c18e89c1071613dc7598d4e9d3b396c7448e9d0fa20f144d94e9d8d123a9472d8e891d3a3ac2759c423034e2e9a758c7d1078a26d274eceaf1cb63a2474e8cf1185626ea757c6030da61efc3e08633094a3aae0aa85aa9d3b396c7448e9d1d553ab600c819315713aae3e88ea9878a26e2753c4db0a093a96298853913852f4e33f8a0f17a6274a751c6890c693a7e26384569d3b138c282844117023a66300867f0cb53a56735877e9d0318043194e798972135a04cc5d906c6026273ac3d507a62022736c75f062935ee3c88351126929c61a8879094471a0c3c749139cc6270241dc089010a17b22fbc6cd0f7d0506341865a81fb17d43ad409981320f040a080fd023f268c4ce89a10b1e35ea07ec0fd1cf2047c0adc9e70b6627ca08fce7b1d3e056c2d98e8081fb03f43d487a713ae25644b989fb13ca27dc298811f14ae0a5c387871513ea048c1f389b511c6262a091c9130026003c008881881fb048c50f80fd1406256c733897481fb287c07e895512de399c4ef40fd81fa27b44ab8e6712e103f607e894b1cda25ea07ec0fd081b256408fce6713f103f626d858f01fa25842f484d314462b742848569064a047a07ece6701f9048e091840d13b214c44f3440d9d3e17da091c12313b225d44f389f309b60ab4282875b0b1e179c46a8891081a12b427c84f701661174248883a8247048c2fbc955108225ba091c12302b7279426e8e988247048c4ac8e7f12e5048e091858f09b613dc217896c8283396c0ad8e8902821f4473a415b9cb626b473087d08283396c74481410fa2278a0a0ce891cb605043e889f082833a240a087d113f905060a087d1140d050629881230fa225fa091c77901f9026653887e51cb617dc4d6899f133a14c43b789a109ba39842c788fd117a141428485e70bd21f443e684ad02b60a0c40688290ad2056c04c81410245)))) (q (q (ReplayFast.packedGroup 6 0x371430186390c6a1c9c73fca3b086d0e4e10789651d862862107ce7f1d2a39fc1078f631af60e4c5c385bb0b621e8c76e8f3306423caa1c9c7a3072e0ab43e88f6106723d743d18dc3110a23241c94f63878a35ec4d84f6186722f3a799cf3313ad3d7648485990a923d7a7abc4e50a093c1e33f87929cff083c3d182ad1cfe25441e28f070b6216dc2dd895912ae139c5f4892d0ab23c9c4a68f41863e2bda783cf2112a139fe10787a3055a001c3f789bf078a0ccc5f489471e4216dc2dd89fb13de139c73f85591e0d3c861e28b86997b039c2ac8cbc9deb0b2c16488ae9d7738942c44e7f8b6216ec79389ee87a70f4c2c0420f841e39fc6bd89de9d631b2c3194e7f841e39fc19d8e959af6255273fcf4119be3ac2738c6391ccf237c3594e4189de39fa5c6c67d0c021b7431a4add942217d4501486d819a0bfa416c2c90c4318443b143d582e202aa1e9c1710b11061e0c3880d105909f60fb866284b3039c5c68ec4841f1e8c10782590fa20f541e983c504fa23c4458895912c225542a38add1ce109f613e8f211dc63c4c4fc427d8f461f441e289b10f461f441e283d307aa3aec4fc88e11242370473842598b6e25644eb8ebb13f1083e3d1820f04b21f441e2827d12a1178e36987c484fb1e8c77a42598b1a0ab42d885bb0bc625544ab84e70b0a0474458886d11e216fc2e087a30c421f3c1b4836704b209f476b8a428bc7178c2dd85b10b1a399c3d182ad13da139c2c2811d08ce26f46f2c38b06cd119e1e289bc841f1e8c1b1820f08ce3874720894d1d76261a233c46712c225542a38f5688cf119c7908f1313260f4474a44679d6216ec2df85c11d76264c1e88321184a119c1c589bc841f083c6f28f210f461f441e28f13137937966f289611e2625527adc6d30c7137966f28f219baa277a6f2c5491ebe37947898e9597d226f26f2c0b9067216fc1568f13113a23846f28bd71e420b62107c20f12c23a544aa420f8f46083c77ac7d1078a26c47ad87a30fa20f147ae420f9d6216c477a820e9ebf022404285ee9deb14bc2a38a1f128a3bc62738ec4841f399c1078ef51de1083e7338945142e16ec2d887a3055a3d741c583331cc6353c16b8a03034e1b741074f5d9cce26f27adc5471b8137961ea83d31485001e6f280071ea33d444b748cf8d8a233a7acc3c51ea93d5e734877e9d9f3b3c3bf4f55872233a27a9c8f7001e004c00888569ea316647a7cccf12d536e62cc8db89e9b15444e34edd8b22334a6f2cde51dba278a7a1c5f30cd6187276ecde5000e3b747a189549e97004c0078f49802220d27a1c3631c223d0a7a3c011111d3d1606681049e873cac19989b09e57232448488851b861f441c9c5bf0b82334c2ce83930ff23cac5214eb19d62277a7a0ce4f0efd3b766f28edc9e7f180c31c4f3d8dde282a79dc4cf0bd93ce62678a429e6f16346694f35892e135a799c98712723c9c4ea4f3181ce045a797c551120906a66a783930352296a796c15d0bd13cae3e782ad072e09f41b24f2981760b6a793c4e70ab23b12790c1a91e313a3627080b309f137966bd80068b8f171c5a94d7b8b32334a04cc5bf1af5001e04c800712fe25bc4be87a312963a544bd8e8d1bca3c844b54de58f4637943e84ef98bea25e26f2c8f710e616c42dd897109ce0fb42d3896b1df224bc0c288f710e610041c48de49df323dc43984e707da29b42d385a506c63bf477c89671e4b1bb46124f23816e041a790c33f064e24bc4b38efd162e25c278fc7c30f821ba45364e958a8e3a52786c185125d21062178468800f21040038a1b1e1a251c4df8f1d878a2fa278dced717ae3c6626f84e10fed3c5e30186349e2b180474c845315713c4e2a48adc9e23066c1274f0d92c63c3419989be9e1b1e8c4b18cdf142e26fc1e28e63140a3c34787cb1713dd3c362ac8efd0f1a265433f88e314193c1e4ca8af785fe1f440668af69ab7033428440079082026400387a30f4e28544b289c1066627041c582ad06c6356a401c80303b6007c10a4d5b914e24ac6428a0715aa1b4c3018c0f0f7e29b4134827314be103621b8638800f001c4b2840d06662702206cf07081a25244e08be9871637ba206c9651d7628644e0838b081a27c426d8be91a9e069c6ad8f0d0be2265c1b18f0f1572005c00c84ed1a453c3e33f88e3141d10362068f0d9cc6281a785c4db13e13c264e083c3132d3c1e1568f07129202e44e0838b05ad3c1e4b28ebb143227041e1899717d30d443c78be903661a245034f05979e252277ec55914e1119616482cb10cd001e00384651dfa39ac4b04f018b763bca77ec465000e3bee19d8ef5866626f2774c4e71daa07d429685cb1ddd3b560fa84551ddd3a2e77989ec9cdf020c04382189b8315144e7481f885e19dc27b84f58eaa2b0a232c0071cde001c40f8ed50b7616c42328e6306c63c0402880530ca63c22232c38b1a9e001c40f8ed50b8216fc2dd83c50f9e13d40d385b10f7e163423244f5871637bc66f8467855a0b5c05988e112420bfc6e08e8b01b111961e2838b1bde11942978a1f0a8e139c4a28ec5132511961e2838b1bde119c232877f1325119e3bf894488cb0e2c1568ef105ae083e0d9877f11c2248450189ed09ce039c2968441139e083c3ad84f70be2108c31c420f80463ba427a84d108ce083c2324ed58fa2) (q (ReplayFast.packedGroup 6 0xb7c443842f0cca0024005800d1506228c6288687109617cc7d288530172153430c86b70f7e3eae2c684fe9f4b1564701c3590f21314644188870cca0024005800d1506228c41a81b3085e0aa463f86b718a12a0e006800b00122a0c1cf88ae95073e944498e0315060aa47db4fa58d122a0a701ce03063a0b7c006800b00123e944358f3110ee0c7c4574f318052009c7984fa5801a002c0048f99866a22ba701ca8305be003400580090ab2214c19c8b298d1e21ba541c2df110e1d7c006800b00122afc4498a83063a1e4c29785591106214c21780b916512a0e441875f157e224c16f8887055200340058009150602e443585590f260d6443f883518e70e7c6424a838ebe2afc4498887085e16642a284fe8a6f1a247db889286d714dc53f42df9116015c0148027001a002c004836b0b1a3ed445182df15061e443dd88871b9e215c5ec886b02cf046c08b816703152a0e16f888b0012002c0068fb511460dac2c6852f110e3ee43f7878f18e6224c56d888285bf222c16f88a70012002c0068fb511460dac443853109b63ee42c6800d0016002454188531c062f5c42b4e03857e29fc43b4c73910e136c30a8fab11052a0e443853109b616343af800d0016016c004802b06a221dc43f8b1f0f3e218454188930da61032541c00d0016002427b842f10b10b7e4458009001600347da88a31f720dac02b805b0fd23e9416f88870b5617442e9807f07c21f8c38d884b117e220a16fc009001600347da88a30fd20b7c3f1870506d63e9402b805b1506174c2d54a8391160034004800b10961dcc1b58fb511463e943f482df0fc6132443d82a900fe1c5c44d88870f4e17ec62042df91160dac004800b001a3ed44518fa50fd20aa402c83c102ee3efc03f85db07ca21dc70182df18e63e64429831d15053efe02b805b0ba216aa7dec4570cc53e9602b805b1f4a16aa7ddc70b00fd3ee6006800b001216c42dd85b3114e20647d2c7ed1f493ed61b5805700b61eac2d74a49888e29227d2c761001a016c5558b6b0fca1c34385848900fe05bc2c5436b801a002c004888706d6228c2cc8fa5057e0b1c42b8cd310f53ece2cc87b09f5f16646674fa5910e0024005800d06d6228c445875f005a00ac43b887f1f5e3e944358fb310ae0c7c1cf8fb511261a2431b4fb58552003400580091f6e1e3c1ac8fb49f6f003400580090d1e3ed664288349f67016402b82c106ae0ef46e74fb1886210a452d4fa58eee14c406881851f493ebe004800b001a0dac451887f110e1664006800b0012333c41182c110ae2f443cb87ed114d3eb62988fa989b629fa1b5cfad06d6229c445800d001600247d78fa910ad3ebe2dd876f0582397c43d4fa986d6229c44588870a623eb443b84db0b7621fc53f886b00ae00a4013800d0016002418f8faf10323ec47d9811102261e243e183891f513ece3b08e0b01f205b42c24fb18ec2062c0b2816b0b093ebe3d08b1e9f5b222c1b588a7058e21ec3d18c2b10fd3eae006800b0012224c33f8fa798ee212a1b5c05900ae1fa43e1836b057e0b1c1db436b8fd21f0c1c4888b110e14c426d8057001a002c004887710fe3e9c16f82c106d6215c3f2831f1c1605ac7d48a7f10a53ea6154875f0052009c006800b0012044c088878b06b22afc41a864f990a224a16fc057001a002c0048e0305be3e7432788529f4f1fa43e18761001a002c00485b10b66295c3f2881906d60a5c2c2816f07d13e9619482a9001a002c004810105fe02e41e188730582208a327c87b10ee0aa4006800b001221fc1e183290c9e2a0c00d85b1001a002c00485cd1032221c441858f195d193e43b887f10f60f0c3f4878f05521d84006800b0012295c3f2829707d201ec0b98fa3003614b432784589f470ca4541c77715053e860b487e49f3b1fa43c88029004e00247ce85591c163e7e088816b82d6062a639c3571f320ed42c685a517861ef4031802b001a3864443875f081a1e44449852f0ab2220c639888a9f3b295c3f2829707d205cc0b481109f3716ec72f4f999b9e1f0c5e18a6c9f2f1b141d087b68dab1b5c36a80629f2b017c02e86ea9f271dcc2854f8b8ee63e2a7c8c44719d93e3e224844b14893e361d983b500c52b163e087bf07660ed45624b658f821efc31a815516c93e2e2238f898ce21912628cc510f813e1e0a483849f0b0e0413483869f0733041c2828f1b8d3e060e486349eff0e7c19981b30c361d5c16a4f7d87be0dfa52cc1ad14b12e7e3048b9e874b0e9436287ae9ef70d2c1894f79872e0b5a7bbc5d50e321f9a7bac16d01e13dce305860d10c1109e0f7834f045d02d61cf833505ba0b5405a80af0eae0abc30d861d0d861b142138a5a9ee318b431784aa9c6f1d7c71b4f6f8022004c01c4e79867639e27b6c6fd0cb93dae0d9842f1e853b660d98ed89ed303347794f678b86279a7b2c4dd0ad1040e05c81029ec719e464f4f61866a2f3a7aec417097e115a7a8c02f0066331446a4b018dce2c02794c0350062142a2c9c2ad072a3ca21c9c59309ed001e1c98f51000d3d6634187929d870cfc7ac43998b3e0e643d840078726001c4be87ef1d853cae790896a8bff078459141db8bfe076c3214ecf9cd61df2761c39312f639ac1c98ecf12f53a561e28ce88727083c1c98d7b13c50e4e107800714361fbc1c94dc58c06) (ReplayFast.packedGroup 6 0x21ac006800b00123fa2541cdd510d60024006800b10ee21fc18f8a8318a314bc2ac8b1b111d2a0e16f8dd510d6015c0c58cbf1fda1d8c2ea807f0012003400585cd1c9621dc169887f0052009c6288113019a148c4438a830ed61dd444f889706b20c14300883511263fcc731887a9fe70b7c02c805707c21f8c7f8c3811fd71fa41df4a83801200340058cbf0b9a2a0c2ea807f00ae392c43b887f05be3fac608882307c23f841c3861305220a3433086650d06328c4474c1185560c7c6084fef84960e1a7f5c009001a002c65f85cd103221dc1558fea9fdb00a401385110a3e044a7f5c00d001600242f886010c06212c44d87751fbb1e943ad4cbf90ee32fc7ee805703163fac1e08a9e9fd737544358877055621fc18f8029004e0034005800905fe03340898fe98a5e15645a14fdd8ed61dd444f8897060a295a65fc05703163754435887710fe0b4c02c800d0016002445183bf1fba3fa42978559197d3fa66ea886b0052009c08980cd10fe21dc155831f110e16645e8874705fd3f9e2cc8bd0860b1c641824fdd90fe21dc16f8059001a002c00483c10786208c1bf8fdd0fcd3f9614b83f09fc70a4403f4fe184960f841c34fdf84a20e1206ac77705560c7c1e480d505fd3a261ce8e8884170a6c0eb802700561994105822d10dd2fbe18f83c317dd3f76148807f0e2a09427edc8770eee1404155887f063e0b7c006800b0012033407c816d05fe05cc1e18fd98702208a7ebc6870f253f4e3cd8bd09bab003400580091fa6223c43b876b1ba93f4e43b82ab10fe0c7c006800b00123f4c45188b3179f0e7c5e74fd3801200340058fd30036220c7eb8887017221fc6f783890fde1f0c3e0858d0dba32344494fd790fe21dc16f8057001a002c00483c107860f2c41188a70fd21f8c3f285cd0baa175c725807f1fab0a441c34fd3801a002c00488b310ee034429e887f030a0c7c05c81009fa31a3c1ad4fcf8a8a21627e6c5bb1f592b1e05c8ac69f971bcc4084fc3805a00ac332866f1f850f5e3b883d7019e0bfa7e4c68b0c753f1e3408ba69f8b0c9466f4f2d8b7a3cb27e1cba7112d2a0e006800b0012137426d8a829f8338644394ca58dda1f521b8c371049d2a0e00d85cd10310c1638d807e85bf0034005800905be223c43f8ca510ee0cac1828a829f7f092c3574fb9801a002c0048df98b3222ca652c87f0012002c006830505be223c15f8857157f0cdc541ccdf11650c16182800d0016002416f888f0e8e1d943b587670ed2229c455889700361fac15f8705114621fc42b8a830fce17346fc8bd095070024006800b05be223c3b4801b0ece225c3b588ab0eca229c3b087dd07ca0f9c186852d08aa01fa182c00d0016002416f888f1506329455f87650ed6229c45583050fc503fe0bd80cd0052009c29780ff022621aa55fca83063a0034005800905be223c3af877d0cca2afc449867310b13296541831d001a002c00482df111e329445387651f763ee267fc7a319fd3296541831d001a002c00482df111e1d7c016802b0e0a212c3b38fbf0c7232944494fbf801a0024005870510960b7c44787670ebe1c7c55f88930cce1e04006800b00120b7c4478fbb8a8e221a7dcc00d0016002416f8b438efe223a541c00b001a0024459800d0016002416f888f1506215c43f833716860e2c41182c710ee1dac3bf854b10b1373e0bb817107052d0e0058009001a2a0c42b887f05be223c19b82a916862f3c4294b43801600240068a8310ae21fc5a188a71b9e0b7c447833700ae00a40138fb91f76006c7df81111f4305ac7d0818a9f7f14640728ae90fc13eee006800b00120b7c587888e9f73015c014802702cd373e006800b00120b7c2a3888e96870034005800905be223c19b87651e2621ac5a188ab1b9e14bc29a8f310035373e006800b00120b7c44787651a4b0cdc3bf4b43801a002c00482df111e1d941e58b430052009c7dc4a83801a002c00482df111e00a401382bf1b9e21dc1c48a8310fe0cac4438d250a5e153c4358fb9823605ec2004d25801a002c00482df197f33444474ba988b214b2574c70d1f752a0e15f8877058221ec006800b00120f041e888a70fc61f94382870d0e161bfc425807f1136175c2e985fb111620642718d6085bf0b7c541887305820afc43d887715d2373c65f8ba907820f4445387e30fca1c3438585d700fd32fe02c80570fde0ef25d4cae9150621cc15f8877058221ec16f800d001600243c787910e5e1a0c2ac88351096214c417c32d1a4906de76d882f036d2ba665f8883110e1d7c3c58abf112610bc006800b00122a0c4398355106a0d5c429803f175214bc15f8877058221ec43f83c3063a349444b8ae90ebe3ede32d8fb58cbe1c240fc4cbf950621cc15f8877058221ec43f83c3001a002c0048355106a0c7465f86831a4a212a7d5c77505f932fe16f878d150621cc15f8877058221ec43f83c3001a002c004831d05521d843f787ed1146229c7088af78ee22bda628c0570052009c08d811701ca062a541c00d0016002454188a30fde0024005800d1506228c16f88870ebe314455f878d0f1e224c2978559063a220c429842f017232fc437834f10fe21dc39188a7079637bc1c48fab0f8532fe1548c5e98a3314465f4eff83c21dd43214c5190fe314416f831d066a3bfc3c84c519106))) (q (q (ReplayFast.packedGroup 6 0x3cc43c888870052009c40c8057111604440668ce89e630034004800b1e621fbc4514f31801600240068cd510ae221c652887e9c972f3c3ac8bd699c70f7c3f14b0d8f422c3244fc88f005600b44498883021719cc3c1405780b60b7c02b810b031605a418a402b801a002c004802b1165225e2718ce29033392c02d402b863a0034005800919aa215c0158f9910a500ae44b88a71032227c0158f3e9c971564798402b80160024006831d19aa215c02d80570052009c43f833310de392c0154f3f863a016c16f8315019a039c674888a912f002c004800d063a206444f8cd510ae21fc199833510de21ac44b884b1eb63cfc42c4f5b80b6015c014802707ce00ac188818b022100ae013802b0d1e08ba79fc05b05be0c5406680e71116136c2238f929e0316646024e4b862204440b4818a9c331fb43c74dd58b621f92674c76f1e01335616f8e18994b16646a5489780b6009c01584278d0e109a40cc31d005a224c02d80270056307444b881910de07bc342822e98a316045f7c4c90d592d0e38a85d10fcd057e0ae815f0fa12ba6188852c8c9f1f9c39387e480b314d4587402d805a00ac327889f00b21b7453c4a5b8eda001a436c29303f501fe2a6810280b30164453800900160034451864f113e296c42b802d005629e443f86b71be5016602d864f113e0164016802b0fda1a243c78ba7069e21b41f283e7054e01fc5748de11555296e02d82df005200ac1a582f28c9f220c006800b0012193c41a8fc3103234b244dc1d7063521de3ce87ae90db016c16f800b0fc61f94574870d02ea07ec18d481985be0c7419d8fc08c9f00340058009115e002c004800d1032215c327884b0ece0cdc7dd877e9033016c16f802900560d1c179464f805a00ac7e340ff8c063d6a02dc00d0016002402d888f10ee1dac07f852f0c9e1dfa257c5ef095e02f2212c42514b5016e40c88a710fe21dc1e5800d0012002c02d887305be00a401582f306ae214c17a83890c9e33a240cc0ff05be00a4015805b10e60bcc3c4887f10ee0164006800b001220641e083c310461f8c6ae87e515d21bfc1288171070d206600680090016016c43982df005200ac179835710a60bd41c4864f19d221fa07fc87701fe1dac3ba8771113e225c45387ed166103fe004800b001a016c439887701fe0acc411881911461d4c16f802900560bd47dc8be090330b7c014802b0d3f0eb417a40ff80b621cc43f887705be00b4014800d0016002401580ff07820f0c1e58823114e0bd41c483ad11463ee43d887b70d3e1e6435b88931e7e218234fc38905be003400580090f621edc606879b0d6e218440c86ff0fce174c2e8807f1fc2092c2be86b081ff03fc327c05b10e60b7c18e8e1885ff165466a420b8fde2cc207fc05b10e621fc16f8029001a002c004802b01fe227c17982f506ae0e24674885281ff21dc17f82fd00b621cc43f82df005200ac17a838908020ffc07f820b0f05059626e859509f1016e0b2887710fe016c45383cb1fb1059602b816500523754435802710ee0aac436888b0eee21fc18f805b114e0f2c17f80cd1c9604420b2c52f10da222c43f88770eee0c7c006800b00122d0c0b2886d1116016c45385bb10fe21dc1e587771baa21ac155831f001a002c00483590f16221c41a84db05fa078444b8ca50cba17c4304875b0f3e226a0b2c86d1116016c453887f10ee0f2c3bb82ab063e2dda02dc2d3001200340058bef104631440b2886d111637544358877055621fc18f82df0052009c7d08113022214bc3c4878b06b2220c41a869f00b6228c1cf864f0fc61f941c0837f099205c47f1464f8eee0aac016802b0c9d016e3bb805700b60c143e183c107c20f8c2d582fd00fe17440f087e10e32225a34fc2d3001200340058bef104631440b280291baa21ac0138fa10222044c1ac883511061e2c3c4852f10ee21fc436888b0eee0aac18f805900ae00b40158389077e0c14327c3c10c9e0bf2182c88709b6003400580090fc61f942d8869f060a3e9a34fc2df00b2015c005805b00f2174c0b885ab070e1efc34f82509f433144004886d11160b4c02c805701f2382c0b98fdb1fd61f920b2c2df00b2015c0c5816902ca3fc47d04fd990ee21b444587771baa21ac155887f063e015c014802705fe033472581129f3b0e6c0d782d484bb0e6c16a825d07fd314643b886d11161ddc006800b0012223c29d8c5110fd392e0bd818b02d205947ec4bef801a002c00488b3001a002c0048bef1af6228a5f7c86d17de222c2988e4b113e21fc1c5887705560c7c3f485370f19392e43f887710da222c3bb8c51863e1dfa5f7cdd510d621b4445887f09a6227c1c5887707860d8c3bb82ab063e015c016800d001600240158b231af6228c7ce878b06b220d4327c1e1112e2e9c327486d9baa21ac43f8877063e0034005800918a23754435886d01ca01e443f887700ae00a4013800d00160024089817b02d605a40b28e4b114e1f9c5f7882305be016400583870dfe09427ecc87f10ee0c7c16f800d001600242008bef07123f62725cdd510d621b40728009001a002c02b80270052044c0b5852709ce206443b887f197f1e842db8ade95071a1432e486d90fe21dc54188a71baa0c7c65f887f10ee2a0c45383cb0ee2015c0c58dd510d60aac18f8029004e21b40894cbf8ee2) (ReplayFast.packedGroup 6 0x18045fa4ac5958a241c5cb8c83123618243008d53123d320e34d89230aa219946974b97920e2b14332869b1246320c5cb890e990701bc03680710b9a16440914c358a7e31da562c091011e1cfc3ec87448d371a6c48b86010c061a2456286b7123e341c49387991892242a5f9c8370ab92b16048808f00de01c439f87450fda1c7234dc90b120e2b1464185f10d3606ac561469b8d36320c3c2842f158a17c4048808f17e632543a04bf38d36320c3c28bf312362f0c37686ff0e3e1a9449587bf0eda249c3cb87f50f991a6e5f9891b158a320c297869b121e2f8c26d8447186a1bfc69e85bb125530d6048808f20111a6e5f9891b19060244047855911de30d434d90098e7e312e35b8a1c8d37320c2978bc30122023c37f869b0d4a24ac3a287f50fde249c481859918cd30d65f9891b123e312c50e4bf3958a320c2f886090d06247c0d58c4b0c352b1661a86650c2a320c047808b0c1218345f98655187623cc562878904612fce048808f00a6015464d8bf2a00f1db467f50038f7e249a641cc8312153ff638e873e99073ff45e1875d00e2400c48b87ef0fda249c481892b120e1e5c2cc90072012246c45f8a1d121e1ae448f86110c1e205c22c852901da320a804c927122e1824341891f189630e2803c75d00de01b403880550b6216ec48785250a4e16dc3fa841b024612242c286110142205a802c3cb0fa91fd63ae87f4a007180c3008ffd0122023c03780710fde1fb4344892712561c7439f86b72003166461c4fff827216227fec78d0d12245c3c686650f2217c4048808f16621a3c48d88f3120e242c2178a1d0d6e1d04376861d036623dc1a58c6d11f5332e048808f0d6e1ae46654ffb882a10e2614cffb12361c8c4878d071852245a594c41516513fee3828c9a958b014c39781d315893fde029860d0c020b4c0e9860900de094431e8c97122e1d7c1c4808f011601b47fb89270f861f143f787eb0e5a248c481892b0eca0cdc1c5886911fe23cc1bf822d03de0fc27fbc39f12052f7629d850117ba3fda7fcc0a501f13fde046808b00da3fca7fac08f011607bc1a682309fe7046c08c809b01f13fc6347834f0f1d369e1d68da69fdb26044d68eb9134d3fae18b886d06293fa63b68d409fc7005c0624fdb849a1aca7e1c2f305de05447e14fd985820bbc7e7c3a90756018a7e3c2c30c0e0bcc17786350c6e05442538fc384ee018a42ac7ff10a9298e308869d04ea298c5bd4fc1859a0b3c4554fbb87c21c5c3f34fb98d0e2baa7d3c6070c713e8627785cf026a16127ccc4ef09da22aa7c9c4a902aa018a7c6c3af0f813dbe3e187bf076229527adc801076a1f0a7abc6851e7f07b432e442d8d8610b2798c8fb0022003c00988aa9e3f181430388aa9c6f0b1430482c3174a0afc1608e37082e196c3318f1b8d0a07e2777c5311ca53ba60528e0e9dcf23bc0088013001e214a63ec2ab0eee31f276ac2ab063e0bf2729c1830b3617a2725c76106260c5c0b980f2818f027c0634ac5811e022c116878b0451102e2058f56801300245624e3d80123e3271dc0091edd2c060048b008dab002436a4c31801230c25b2c00916c90fb600483ec9c5f002478f4e1580123b526e5c0091ddd364e0048ee89b1f002471e4d1b8012394a03ac00900e933560048e1498bf002471d4073801201ca01cc009007101de00480768077002401d4bc9801238ba01ec00900792e960048d9296b300245ac4b7b8012363a55dc0091b9529b60048bc894ab002452a4a6b801229b2533c0091575018e004806294a7002453348018012294a16ec00914d5010e05c8185003a0b740838f1b1002010a5b0c15502920e0a594c4a7087129662718d1a914f1264243437184d20dc2449c1470275220e133824e90d7052409e4865864a2dea157c6090e1e198a02dc2f105ea0d540e7402d8b76179a015c43108522962013c009007600e415482ab055a22ac6a28822803b06b415782d8801b0344080400b81722062004c01d001a002c0048fcf11050076016889300b6003400580090056009c00e886b06a20d3443248738c121c4c7df401d80b6009c015802d112600340058009003a21cc1a5834710c9227e38787e2803b0024006800b003a22ca445c685168121be1538cd6803b00340058009003a22ba432c88f106a1fce33a8782803b02e4016889300560b7401580b910de1fcc00e84fa903319dc40c47f3805a224c0d9875905b1007601580b9005a224c43781b3086210a416c8865003a1d643f984f90b36201a437c86f001a002c004805b004e0d3c44f42dd873606d416e48878b9e149a441c00d00160024459487f8b1a2f420d8c29d0362084243dc7670efd217e077831a903306cc62f875715851fce42f801d05620abc3f9402780160024006802710b114de0668b6085bf06140804027801a002c0048027111e00b4449802b021500a63328782804f002c004800d005a224c443802b004e229c014886b1032222c441842f05be228c182c59917cd0b7e0058009001a335442b887f0fd21e3c16f887b055a0e2c29b42df8fd2016c1ef83048053009c453800b0012003466a885700b6221c43f802b05be02e40c280291dce0c5202bc5991c9500a602d83c107be2fa443d4027801600240068cd510ae221c43f8f310f1e009c4298859030a02e45d28b28804f)) (q (ReplayFast.packedGroup 6 0x1fd649187650fea30ec48d4c6d84be098c2034c3b8cce110a3fac9230eca205c37680810fea110a5edc5bf1e751fd60d586650cea1fd240bc081102e21a6332861500a621a4617892317b6246c33588f3069e309c80881d297b730bc4918bff187623ca434c665011e022c43489230cea199c479891b068e2f02434c9070cd219dc48d8bff11e5205e04082f90f8e01bc03688170eca1db43b78923123604845a7886907de2f6c6364b4f80de01b403882c7057e23fc78e8f5290d3020417c8121120e154c5ff88f3007e0cfc0c28f45007e01bc0368071160e0c6c7a981d71989218e2f98642902f21a41e288ff01020f0416381ab0ec601bc0368071102e243c43184e7169d205e16381ab00de01b403885bb199a1f3449387a10f3e048c48f8817049a0e1c2bf86cd0d652f6e4878121030a2f6a02bc33500ad2d3e681812290d32d3c4348080993732947a94c6d835629a2604c2bf1ef52f6e037806d00e2139c091890b0b6e1524454c58f0bd1218e0d5806f00da01c43d1886290d306ac037806d00e21f3c67f88638f4223fc09187fb89ce29a234dc92308871df43bd852f0a761a6a116c53119d1033e1a08868810323ec3b8822d11e60c9c06786f71236020422146f78ee217cc3358aa48103033c04088fb0ee20f2c64d86fd1a82247a067c0cf123602043768c9b0ded1e1635b861a8def23ec3b8822d11e60c9c221c8691245033e47d8771010208b447983271a421fbc654408191f608b4479832707961f1c048808f124e1e5c5ed8c090e7e1d0433287f10f0a1a0c3c3891b120e17cc0f08c6d0dee1be43b883cb11520234045808110c62bec1818645056a0adc066844302321fec47780cf102931b63418c6d12352f6e49388fb045a23cc19387710c2a014c02a86eb17b632a6654892297b723ec35b8df311ee0f2c3cb8c0900da01bc3e383f10122023c5ed87430d06246c4838a1d12152f6e036806f00e21adc65f81230f2e2f6c16187af07120e446d488fe98131dc468b4bdb902e1c845ed8bc30356014400b84850b021ad42c4837d1c492f6e0d58c08845b23ec30a81ab0122023c045806f00da014c038805517b61bb480789230d1e1d0c39f87ef0dd608b447b8355046240441008e37197e048c809c763102f13bc2768816845b1dc41e5822ca023023c0458233032608c2807c8fb0ee20cac654500d882e11626ecc4eb0ec532a6617877c97b7403449188fb06561dc41e5806f00da18540d58071156237643ea8d4119fe1e8449385b10b76247c47f812317b61b3448784e70b0216142428139102e093435786fd1951403647d877107962f0c6a087cf123e1e5c493900b8fde17da116c90b011e022c18f82ab1daa075c1168231034e0d6464888ee969f2d3c48750098d0e08041144ffd873e0aac16b4ff78b8631da6b4c4471ad1355e1a18b0e82c31f440b085088b470e8c2d0c5a30f6110ae2d0842b09ed354e3cb87d09a930d443c94d4387121ed264cc091011e1c1464c4d2f8cfe1e3a66dc0cd160d325e0cd8386992b13b43b14a8589de2a12641c4ef09da031440b8c7983860bd262ec79d07221eba610c3a107fd2ad62428580946b1a0451a4aa988261d8a3facb4111e51a6e1958c5d0686350c48741ab92162ad448b869b124630bc2a387830356320c48d8aa90d36248c63c88fb120631741a180df11dd06ae02a80711906246c304860b091206ac4938ab517b630842d887f51aad31ee339877a98432ad4641891b0c12308429789170d36248c046808b00de01b40388c9511de31ec64b811119b61d343b588fb069a0d244798f531fee321266dc52f192a23bc55a8c83123618246108c7b0d361dfc4914c979906246c554890b0d36248c06680df01c2243c6bc8ef298f7320c48d8aa90d3631ec4914c958d3603ec2b04bdd85e6026c5364b9782fa17a258dcc1d12452b1620d845884470c6c1118314956b1a6c491860112361d9c55a866515892ad634d89230c02246c3b38ab5158b354c3bd4ab58c02180c0d589270d36248c048808f00de01c455a86dd1ff906ae0d58d2f0c7a180464b455f82720e120d5cd53121606ac0568ac50eba01bc036807100aa157c3018605091216040b281228abf16640d580ad0d36248c48b8c2f09f21d2c3bd41ab8d36248c2af88ef19f2242c34d892303560164487487b885e241a0d5c69b12462b140d5875d1216151c293877f16361d9c47d891b01da2aa22afc08d0356242c34d89230a8e022c08d8113063a157c554887b1235157e0d5869b1246038406f8bdd121d06ae562875d00de01b403880550a5e06ac301860509121604091855f121623bc3028607102e1a6c491860112361d9c5cb877f18f70234045831d0222037c63d4b97815a05922afcb970d3603ec2af4b9780e22b140d586050d36248c300891b0ece181c40b852f172e23bc3bf86050c0e205c300869b12461d74038833111f603b45d441ab8a5e1a6c4918917035618246a44b978eba03845d441ab8f562e5c48b85f1123e06ac6274b97922e1a6c49186650cce246c3048b970fe22eb2562c69b1246241c562866d0ce6336a562c907158a32544954d53920e1a6c2a88922992b1a6c49187651a552b163d58ac5192a34be48d8c839906241a64ac05300aa182430086ea99071a6c4918bf58cda15446974b978c12) (ReplayFast.packedGroup 6 0x82264cc2cb1bfd16b6028814500c516a62d4805f0b5900ae3e380068047008c0154c83806a3e3a640c2ad1ef131ee3b78f9a98b31b2c6e2420f8f8e083a62ac79f19e130ee2aa8c66985f152c63d4187810a061a48cc7771c19225644a891898530d8c72f4a4d8f46293257dc77115f5309e3bb8d3a983f1dac7e24bcf866a2f3a5f6c3331f390e663ce839897c7132471c42098bf60822467c66b119d2ec63778fe8975b1c247ab4b4f8a6a3112586c76f16192d363068e42966b1e8c70e4b298f46362a566c6111fb52b261638f7c92570a347884927897e4032314c62916510dc60d0837091070654441492381423dd248bc6091ee5241e0288011001e004c425490386662b2247fc39f0e9a360a47dc0510022003c00988ae91770144007801300222e923fac351069a255c3b489608ca7014459a45378022372a0d5c9e1143608b44f741218a8e1e0a048c3d1164500360c2800c80a30144483408f802a070c536406d820a14dc10a4055873e014a028c12100a1014e18f8cb480a301b44938653124601445d687ed12561e5c047809100a6245c344873f0dda240c45d81ab00aa33fc3e788ff079601bc53488fa8f6f07e432f41218ca6248c0288bad0fda24ac0d58903117601543b7877111f604840378b4f0ec5194e03680510122023c3bc87b70cca194c3f887448f6f240c2a887b68ca70144048808f0cca19b45d8873e80db014402989171a0e248c2a8806d1256204c5668b4d0ca501b602989171a0e248c3b2806d0fe923ce1e5807183c23b52037c413086d01b602989171a0e248c3b289030aa201440d5806f00da01c4332867911e63e046928f5297870b343b14bad80a6245c048808f1a092e6e35f88089237144c3c6490f88ae197a45dc8bb00a6245c0d580510c6522ee029891711761a2449148ef858e0f7c18948bb8cca22ec4878053122e1a2c47788f78a721e0a477c8f30682240a45dc053122e06ac344868b0cfa248c479805111760c7419d8345065e23dc47788fb057e039c485863903263faa45dc053122e1a2433288ba92170afc0738349062d22ee696892280a3014c48b86b70dba0142434c2bf14da2f7400a8fea80a3014449347b78f06014c48b8337068223dc479877b0392307a045c797163d014648d808b10d2242c2cc805100a6245c0d5806f00da01c43d68dad0f6e1d1c09183891176337c491835719061d8a45dc053122e06ac45d491b811621a4485859900a6245c0d5806f00da01c418e8dad0f6e048c1c488bb85de070c809487b89e21d8a434c90b0b32022c16088ff0f3a1eb2045c07100de01b40458f52902f16fc5a9444386a60bca187c3cb1da90b96197877c811b06740fc4081833a1d8a029c443010224ac3f68053124e01c4037806d061e3d4c172808b92161664672890280a70204495844310f623bc62a8053161630a44854053888602044958723121e21a448d8c5500a606ac3b1887b11de0234045806d1176205c479866b17c629c47fc81129177014c0d58c590ec5205e221887b11de0ff61ac8d9c861f014c22182e510f623bc1ab883712161994483830f05e6069c640430f888621ec47783fd16150b962218bc30d6e0b9445d900285cb110c04087ed1255014e2218bc3010224ac029830f05ca205c35b87c5124e1fb445d481780a60b0447f80811256110c43d88ef102e2c2c3f4892718ba240a40bc30f07fb02b443d88ef0886242c29783fc861f21ec477844300a60d5c162830f011a022c03681110236156407c40539736110c5e1808112561fa43e187bf0d6e01c4037806d1ea60c3c30a805300a20edc16681d3102e23cc5c9886912352e6e221808112561fb449388bb120601c4037806d1ea60c3c47d82a90c2a014c18f839f18ba23fc16681d3102e32144794817888621ec477808f011601bc1ac900904650c3e221887b11de1854047808b00a60d4415f82c90596240c0e98b9b061e08a440b88f2973721ec477808d0116014406481108d3706540e744439206248c5cd869b08852c6e12686ae8d371a6c4818b9b12461d9c48d8cad0d0a2c6a34dc9031736248c43d88ef0d361dac3b388fb12363fd46568b1a8d37240c34d8b9b985e248a58dcb9b11e52b8e2738ae291af079c18948bb8102332c495487b9216152458d88d7123617cc43d892319f2199c5f6487b810224ac62a88bb18521adc43d8d389637242c46b891b0be60204495892716361fb46658bad10f7199443d8618975b020449586150122023c3a186ff17592c6e485854911ae2c6c48d4bff888e1dcc322491f802a247a46bc8d7120d247e0c98a6c86030aac18048d791ae020449588691246240c1a18d1091af02044958673124621a63f68c98902f01bc0368071057e0b1c7a98e6311fd1fd6651890a8f0b0aac64840818102240a0a0c66b10c50206048808f0102205c37687f510d205045ff891b0be61e120a0c8f31216241c3fa88170282246c377891f01020be46548121121e2d3c37681ab00e2015450e86b7184e139c27488d6984f06ac3b1414181020be43fa8ca9024221a440b8c3b0dda06ac483803f085e11a422081408f0b1a3c613873f034e1e12654c081102e1fd461d86ed1952246c0d586830cb611044858cc58ede16ec7534ca98b76242c45f8906987730ec29c890698770be40908553120d))))) (q (q (q (ReplayFast.packedGroup 6 0x4627cfce5509d214b25cec21f06920afc3b3876913d2242c4ed8b9d09d200ec0c982f3015a1d9c3b489e909ce27d43a58547186d2e763b3876913d22f941a482bf1d7a0f9c1f289070baa26e4073890b043e3b14296852f089e272c01d81e7173a257210fcbe506920afc3b38769002a037c05f8317062a0f9c7cf89e91fd613ac05590af043e0bca7cfc349057e037c18b831517ca0f9c32983e5017e1de40f78f9f2163011c2ad8116a15f04440a1818a9f3f13ac70a85d50a592f967cf8349057e1d9c3b2876913e2283c75e890b01ce07dc0fa8be5007613ac05f80ab1c6305bc1f74be58eca1d9c50781f70ed227c4073874b0c16114c27485290a5a278c29781770ca6364c7188be513f93e7e1a482bf0ece1d943b4874b215e27c45078ebd1216039c0fb81f507ba194c6c98e1513fa278c7cf88670c1613a4294852d0a5e38c45f2c42317c93e7e4858349057e3af41ee81f71c2a07bc07384eb017e14b40558047025a3e7a857c349057e0f7c47783151d7a038c06f89e903ee36340fa85370072114438c860b215a1f8c70485d1098242bc1d483ab027a0e1c7098250a15f0d245648b3f027a0174061825105ee1ab431681cea15b0f7c3f350ab858a0b0c43350a989b61dbc3ad4fcb8dea3f2a852cd5d0fc61c2c6e247bd8f7a4292853c3ad16ba429617880c314a9428e0f78316a1431e5c2cc87b100b20fd458b47378e6e1cb413c509f8b0a1604098847d00c5427627684ef109537261d78dc8a1370d3c3c950998ece1dac4c75097868e0afc7e14331866224d4195893086630d0c1988982a12b250c1a189baa1271e9c3d289a09e23163c78850918cba1f8484887ed13d942464d983410d0a255a847c3e5203d42363e187bf21171b8c71e4e9587123a52124c2490021422638d87e2a10f28843c150858f8a420e1d89081875e018a83fc7c30f7e0ec4580447188e2202283ec7eb1edd41ee1ef88ef0fce0c6c1a68e0e9d3f197474f865ea0f31d7438c87e7098a198a83bc957068226ca0ecc327056a076457d5075863a1df281bc37b206d41ce3808703001d41c6838860f0c2220d2838c6ad0d660a443808f4895c3158c6fe8ae0a0df41bc4ad866f13fd41be333867512b93e4e502867512c501460288f929f8701447e14fd980a23f627b7c0511edd3f1e0288fc6801301440044e3d80a238f271dc0511c752c060288b008dab014436a4c3180a230c25b2c05116c90fb602883ec9c5f01447174e1580a238526c9c0511b25363e0288d8e9a37014468d4c5f80a2317a008c0510021003e028800e802701440094e5580a239525acc05116b130560288c1496f701445bd4abb80a22aea463c051118d29560288a5494d701445354a6780a2299a022c05100892ab60288aac80c701440314a5380a2294a400c05110010b7602882dc90d70e141bf816f10d52a4626f84e115212d5e3b38b56a0db014429b800f0026004401e8660a0d71b343584c4f8bea313a114c051045141a61c39067828e04f2832c34d1d79418e3028607111d41860288e3d0f8209d417a4f4780a2004c7a340af815e0b5a6b6c0510ba2174c6b6505f8d72287282ec7e319d20c6a82dc05103923e0431b84a71f854166303860103f93f3e0288fcea0af09cc82ac15507793d2e02887e30fc22cec0bb83e51e95414e02888010d5d3d2602880131e91341602883170cbe341432e50518986413e273858b15c61604826c1491c19412e04d80f09b9b05dc6e64ca18be63282824c75f0cbe382414a81f8a08f14e463b5045a08213bc27688a30f2e219a821c7510b7629fa820d04114361e6c4fe50418f2e1e844fd4c5793b2280c4db8a0718ae24fa81fc6b30d5a0a44127503d80a200440078013104540e635690390d6108a60228228a077014437f8c5f0d621f8c81cc611206f0a3c127503580a216942d38e3d18613d6e0288f5b0f7d40ce0a982f0a06333344be4f8983c23e221eac75f0eba05d41ea502f897e105c243502d80321204128502b8d0e1972814c0ed0635409e0de8e44a04b0b3c1668856a047115c810c01701e5407e38d87e695b3199c2a38ad89c1b05b4706501d8cfa197280dc131070940660fa8076a02f1bbc4bc50158ed62902809c3e707ca3d4a808c2a10e81403e70f897881d703ac039500d82e602aa804c4b71e69400e50e896c9ff3001c4b44ff58f2e2b7a7f4c42f0cee18627edc1f70cb93f1626286529f3b166469a4f9b84e60dfa531c051090a11f4098813900c6298c03a4f8f8dde1bda7bec53318ed3de63cb87cc9eeb121422b4f738cee11b25a4c44716913d5e3348b489e7725a415989669e2b126c2444f118a6216cc2f34e5f863e0ccc4a64e4382e60fa271cc58b0b02052409d4e1d80ba16ba706c0a1027537fe4b58967125e25a46f9c3291b970f0c7aa4dc580a2003c71d4cfd8776162c2c08149094a16ba214c42919f936a65eb89469b3b07ac18942df81720cd416f4d8b82a20efa63ec4db18f9360e1a78387033607ea692c3e51a4934ee2ea87150fc1349638b87e29a431e9c3ad4c27863e309a683c0510022004c00788a29a0b05cc5564cf9979e24b2674c2950a6f014429b4ccb80a2175c72a8011001e3cc401d8039063500ae101802a841f0b4c1074cb58eda3152656c67f1e2910f6349843c99530c8c61342098eda) (q (ReplayFast.packedGroup 6 0x5dc22a821f12fe270419b8a3f06ce219a51fc60d00220f6c14789ad17d606921b3c3c10e9a1d1c00783db135a0e2c16b8a3f06cd43a63b28767141e274c10f897f13820cdc0f7896521b719e46964f23843e1d944bf89c1066e14bc4e98f230eca1d9c507876913e2436c22984650a2e146c10f897f138207bc851831b069a0f044a490e717d226b2873c455182a0f6c1ee864aa1b71d944e9876521b6281c297821f12fe2704872c3370215438e86c90e2a1b71d94297821f12fe270419b8767141e28d44b28b7913a5434e674865e946b180451a4b7f96fe14a2688c60d0cc61c1c3848010986f114c3314b2781da42ca570c6810aab06f455c422985121d0210fc7670eca1da410f8ae1129227c450782290aaa148c72a8b2712c9155657087650ece283c2aa901912ca087c61b4c198cf2306261bc949164f0d1486945558eca087c57089490ed227c411481771a2215541888767141e07dc6c989fd03de0c1c86d90e3057e1d2c593865b0c022c940568c3713c52c9e3b289490aaa2c9c4b24d118eca2b8411490db21c61d9c507876913e2087c4a482bf0cc61984305866510ce03b418b831d1a21438e0bb84c9052e4386007801310cd436e11487650ece2b84507876913e207d430690db1caa406429190d90cc5436e3b2876715c2283c30681f504521da44f882bf12ca37644e990db08aa148c18d817700220a3c0d281a70386281c3a48ac313c5436e30681f50cc643645de817517c943662648177052e00426ecc67913a508a63b2876715c2283c3b489f1043e376486d845513a6438411489650cf22b843b290d8845307d41a38e55037605cc6e28289045143863b2821f15c225243b489f10ece283c86d89c10686274c2ab845310ce03b472a8f2396f225920c0c1811e45436e6ec87650ece2b84507876913e2087c4a490d713820d0c86d88670c1613a42968525062214bc86fc0290cbd43765bf852aa1b71d943b38ae1141e30f433290d9843e25244e083431a2334444e94c198aae306286bc0ed09d614b26ecc7650ece2b84507876913e2087c4a482bf1bb2435c07690b30ec603b480c8965068a13a44f188670a9e00a461e50d7977a14b486ac4eb09d2219a6ecc2bf08a6435418d8bbd0cae376443350d5857e03b429090b30ec5434e86789d297cb1c1c3848dc4964f199460c42718e861cec13882a695c30afc3b38b2707ce2f9407785d706362b844dc87e71d1f175c07783e700f22ef432c8f9f0a5a13ac0394ae1964e0f9c5f285d7153e0afc0778315068e1d9c747895d12c61c145468da3129e2b844ac4e8f843e1de46fd8e8f164e0f9c5f285d7153e0afc0778315068e0c6c03c8767215a1c140fd8a0d1b66066c1c48387026e42f2747cb2707ce2f942eb87671d1e43444d24e8f8ece2c9c03c83e717ca0afc077831b062a0d1c86a8e8f21a543562738da30e0a07ec0cf8cf2a1a70f9c2eb89f521a31c143f350cf8cf23442747cbe5164e2b841f385d7153e0afc0778315063a3a3c3c150cd8e0a2a22861c485207d406615f83471b1936262298455001e00f2599c1f50c1a004438c8de6964f2ccc1f283df0782087c3b38769164e25044f489b9134a241c1a18d8921852c9e59983e507be087c3b48b27127626cc80c87050fc216c44ea90c70ba227942c78c3aa18f004c0078011003540661a18769133e0f043ee8d291eaa27ba72ac2bf068e428a593cb3307ca2c9c72a87db0fba192c22a8f9f0a5a1d7427590190cc5192e83688bb0c961d742964e559a4e2ccc1f2821f0b6217542e68e55001e23ec0088ee7024630ec862c58f11652cce15f8b270636087c3b38769218a16c4866894113d226e42ea85cd0a6e33a44fa828d030a15543b387e30fd628348638b3306fd43362d881f70a6e1c642ea85d1127627943f187eb136627bc2c88c3aa18b0afc59390c50635432e0fb8e150a5943263328679170a2712863cae1134943163f3908f8e1633a2593c21f0ece2f94076908f1282155459389b9030a43142d885cd13ea17a42c789da96670eb45998a0ca18b43048564b27a11e1d9c4dc908f17ca03b459387672182368c4fa89a50fc61fac5068ae187222b82593c767211e087c4a080cd057e0f0418489b9030a0d0c2aa8b2705e202b40804b2793720d0c59350c39eaa2832860c70d0e1638ea85fc7150fcd42be15f83471b39423e5f280ed216a42bc859866308aa148c8478dc4a17b1d1c85bcdb90f6142ce306860b007142be5f280ed062207dc7bb8e3aa12329b4062805d039d37de667899e97cb1da43b389e91bee2f944d94df7938a199415f86730cf2279c4ab8601068e416a5f2c769043e24ec1a187791bee1e0a5cec4b908ad087e15f876906922f9410f8b9d215e038c07390b5216e38ec859807703ea183432e86630cca13144e290912172275285dc1c305e542e62a58782a16742bc071821f057e0d245f28b9d216e38ec22890b2a16f07dc1f28312a1672e743058be5215e038c85a866303de42ca85ac7190e363712859cb9d215e039c70486650ed2255c4d98341210d42be5ce821f17ca0d2415f8317062a428c0fb81f507ce00ec32984511f3e42bc3bc90b0a15f2f945ce8349057e0c5c0fb821f03ea00ec18a83e70ca611447cf90af0ef2156a857cbe5173a0afc1a490a3062a0f9c02380c30316) (ReplayFast.packedGroup 6 0xc7419b83410662259c4a6868506121974330875d0ebe183478280bf01c202ac17982f1038a051c32c8d290fce0dbc1de46598bae145c0c58114861300a43b58341129a0cdc4b383310eca265c6bc909903da07a4184875d0ebe182c32b88ab017e0384055852d02e214762ea8536861300a43b58341129a42640f481ed0d0a0cdc4b383311af21d944cb87050cb6362478285d7151a039427580bf058a34a44c080ab132a0e4409a90bc843f1dac01490991af21d944cb87050c0219f432e865b08a6087c18e83370682259c4a6905b03d20b14455421f843e00a43b58d2d13090a6e35b8a4a843f00a46bc90990eca1dac4cb87050c0219f432d8453130a19e44a6829b043e259a14dc67d0c02072455c421f8ed600a43b2899721321c146bc86010cfa2e145d68f31151a26042eb8d29132a0e4432d84530e9a0b540d38ab880531da43a3821f061200a428e865912e2255c3828b3313660a6c7a587e30fd627bc47f89e70cfa197432d81f7098a431c2e989e51eff16445e848ff8ed2087c32c89710612147438289b30052255c599829b1e961f8c3f588ff13dd3d2e38283df07ca0f9c4cf90c7098a196c33e8e6313cd0a6e3b4821f0cb225c401489570a3a18044f381b30cea18244f58b3306121c1419d87490c361adc35c89ef0fd629943f1838907820f941f383ff218e0a6c25d874096670c2428e87690cb200a44ab821f12e234a44f789b31666182430089eb13ce19d435c8f7e96671da4014865912ae147418487050fce0f941f390c721922cca71dc0df06c12cce10f8b3312e1349e0b882c7070e3734134825096670cec84346598a3a00a4184821f0ed619642eb85d516661f743ec852119961d7c45d45218bae175468881f70a421d7c1648f050cc514860fb831b0a42148c5a64d118596003c0fb9028966719642ea85d7166603b4165800f07ca4172599c6590baa175c38287e31e960f7c1f290130a9e40f459988bb11f6180473188388cb319646888d268cb3005486b865907ca0f9c6c44659a1ae0b2c3f386592051344671d87e7203e34445de8f050a5a3e7c3b0803b063538ee1f283e70fb62ccc6c48e3b00ee182c85a83110cc538ee71d864aa1d30b2403950df92ee43763a38bd09bb32f444dc4beb870e0a3418d4a89867604823b3c70d151114763b3821f12ee00a44ae833b21b6272a014c767005214744ed485f8e1642b23fac1eb0635153e1f283e70025147618480290a3a153c3b489d48a9f07bc2a783670fea183459983e50e362ef43318523203d1fd60f7854f06ce14841f28d8917d61fd433186610eba182c85986650a5222bc29783370f051fd61f28d8917d61c6400988b28a9f07bc3af82cb05923c14331871b05920b2c3af81ef0cc634447cf88b28a3b087c4b780298612087c3b387690ef200a44b8897703de153c3fa860d0a3a14823fac309043e00a43b3897703de2a0a2a7c21f00521da44b8876712ee0b2c164885708a63762014c76900520c7419b833d0a9e26cc0f7893501ce0c5c6ec84531de9153e01483370ece26e2014c0290fea1d9c3b489e901ce250406687671372153c16f47f58ed21d9c01489e90612217c00b87f521be116486e85d5152a283286fd0d70bae2faa86ec76700520c243b489e910be166400b84590baa131c8568cd31349217e3b380290ed227a4184877910be0f9c2eb90dd109613a429390df20ca158286fc7690ece27a418485d707ce0b1c4d28d7b153e283286ec2c903ce0d9a42fc0290ed21d9c4f483090ef21d2c42f884b09d242d41f281eb06320d344a085610a4e17345eb858f13e942d6009844f1f3d217e16481e706360c5c4dc83c107be0d344d28be912811fd616583e503d640a228ec3e707ca2ccc6c48beb0ebe217a014c1ef0612437401483e7063603a48598a82805314743b489c521ba07bc101830900520c6c18990b50fea03cc00b86850cc2115c26287e680531da42a581ef06120f9486387190052180408589e68053152c014865ca1bb07bc184875f150542e61f38f2381c60c62541c705150530ee24286ac8a3b147461d4c818172266464089be987730ec1658dd91e0b114c01e4dd98d0a293a688c0ef216930ee0f783090ef20d9c29083e51b122fac42f86850cbd2fae86b85d5001d217e305875d03de42cc5e48317069a1582290c367063640a485a90b3186e00e228ec1ef06120b24306836716660f94832871b0cba19943c1854f0a9624da1b3c3e710bd0c2610f87670eca1da43a689f1141e25fc184876121aa278c0fa8367062e0c6c18e85210a3a439c4e089ad07162fac4b2834d1e092fae3b2876913e21d9c507830921aa07d43b08367062e0c746ec8a3f93c642e44e945218eca1d9c507876913e20c2486a81f50ec20d9c18b831d06361d7432f86630cca438c86e43678eca1d9c507876913e203bc18490d503ea148468843098eca1d9c507876913e22704791836701ce03bc4a4830903ee385429b85250b9616c44fe8c3b0b1e278a184c76513a60d9c3b28767141e1da44f880ed2166039c4a480ef043e25fc4e087790aae0c2451f845508a637142328313175a0d8251fc7650ed227c43b38a0f043e25fc4e0836701da42cc19b90de861303b48598337061a0c240148d0486cf1da43b289f11e46149c3b38a0f0a52114c23290e90636))) (q (q (ReplayFast.packedGroup 6 0x3ae44b151b78a5a14942ac8922986b136c61a4fed934a3fb44a751b5805243f450c51b39b3e4452897cd9f005726a450c802b12c1446624c8411086d2afe8d191290c4a194455f83eb07de01f48b68d51225e44643e28589028e04ec16591b19b4217828d7c27900c546b68ad89b0a23344a43449118a3572fa44a35167a2ce285a8d4c0290ef9446655f91a307de0a2414b807d230644628d3c2bf17ba0c5a897d1a3157e0fbc03e8d510ca245b42c04abfa2521a2489791290c4a1f7c8d185d10ca617348c48663230635443ee86510cca44b450f91a50ec6162405391a705a2404c1f2854f11f62afc6b651a78c4a33cc11483e8a34b13b4277877b111d468e03d8d51227d37961568de4a343278402c89eea33f278c4e089f112fe28648cec33700b1466e50d876d141946668bb877aa25f1944897919909da13bc8b6807307d146662c2858102de35448cac07d07d144be89486250ca20f9c8ca84ed09de464c897519789ce46563b185850b02029c8c94f8b83c23e2a8c9cd51082201da8c8c2bf05e5405e80b8976995332a44a3518f932e0c944bf518d8dde1f5a8c5c0290efd2f262e58013001e2f228c4c40f08ad461e50986ef141946161a982f0a307127c26b4eb38ef63acc4ef89cf18c227b28c0cbc919a945fe01c8feaa25344a41dd843b09da10542c483790ec545d68b88c9c946328c44c9831f137928c65128a30a2e7278c6518a18a2c326c41958986a2b732742a589c4a2530eec89f865122e644a41f783bb227e45f46fa91750b0d44a61dd913f22b619948949161077616242c384ed09ce13bc66a5129877645f42118df5225145f62e8858122f713b42778076a25344a42c485870026003c3298d070eba1f7c43088390cc610f26fac013001e37d421c489391261f128bcd1790f461e7c4d35179935a1e9c50a5171805245c450c51778052282c3b68a18a2eb1f743df517380f20eec328916d22c2162289cc09d227145c63b789eca2df38d44d587a7142545b627684ef00e945ae3a6876d13b625744ff8977178e25028b4ca0713c6274c50d8a0f1c4e28728b3c029194627828b2d11522c700a47675161887610fc00b8df4a2bf127c3a0515d80be01841de515b881e10ea8acca0712fe25945078e271725455e8a189970eea283a8aac1bf04f1454e3e88a18a27b145c22b50fd80521dc44c946518ca2006489e90fd0c0e18bc8a98011026e05dc2c38d5108fa10da8a9c2cd0526454612381a4a29f0f841f18010a28b27fc5d88a00a21344248a2514d92ca033c4e0513d8ca244f28a5ce110f4626aa8a4c297051e1aba8a3c7d112ca28644bf833b12ca283c5ab8a18a28b447c50d51438eda1dc44c751418a8e278a88ad115143144f600c843b086e181c317805f093244f489fc17702de161a89ec0150022194c09d828f0b121d840d2513b87ce0f940085139828a04ea89bc05d04a532ee3038cba8103020433146518032194423a8436a26b045c08c814b019144b6014912d13d944ce2738524a263267c26d899ca25f44bc2c3458380320054273912f0b05194603d865100fa0fbc328807b00320054894912f8276017c21b512d80521dcc505512b8b322762894c5d10b0d449e50a8a1b087a281a892c61d087a25e40d9895e9c47388c50d5105a20a35bc4f8511f8f2e1e7c509511594222ec45054f3d9e7a284287bca010dde27fa328c0190ca22c3e344843a8ca30b3400c866521fa181c317868b0cfa10dc0308499093e2b3489286510b96132450f90f716ba1f141b681a503ae2c3c6b78eb32206306c50851039cd61e0a587ca1f143227c47358b0ea1ef01f488d4a898ef62862328d0fd224a006421b8499159a017c33e862f0c0e0b3400a83c121ee440c2c3865106f60dbc37681a5222a447c50c8a8913c544962e8870b2206194288fcd6f223e285c891c9ef12fa448626989bea23f44243e7511d80521dea88dc2a722331fc43a051179416276c6ac89e8a22b01f403d82ef05ea03141a483f0a2270d541775111940a28344b18d4712f9443e50d85bb13dd44362dd89e89adf1db46b74d639ac628042fd89fea217278c29889f0a20f441c4f851098f2e1e6450a5107860a278a882c7731add440e30382cd1b4144062dd89eca1ff18345e150fd803210ea87dd0fb0a6214f449c50fb93aa152449d50f9a1f21ddc3ba89e8a1f326243b9898ea1ef43dc23a9084a1ef161c1b787c48ca318bc30382cd003210dc24c849f0b0e132c1bd845b0ca2069287ac02913261ddc4f650f38762018a878c49f086d43be0988151070943b6031847d18bd43ae16086af0d9e2aec80dcfcf203543860b9816d070d43260b680a101f108560d9833304292ad6014866710c52a264bf8c1f132e07d40f38a0f12ca19bc544417d89da2ad20b1c75d0c0214a429384c5158904160be85e902c60412321c1df0de2190a66fc02919bd42f600890e08d3f0b0434f50998e021c0c6e250878e821cec14282650d160a9a7a5cc0509ee13744f24d798d16416a696c70f0fcd2cce3b182c3058a00f2570c75f05e523fe3008ae08ed7071417b476981c214b210fc6010d021972014c76b0052087c4c14765852607e232cc98d0ce6261228ec5d70a390c263a58c52843f00a4184876b043e26344c286731a590c263b2876b0052265c84c87051af2) (ReplayFast.packedGroup 6 0x33be21d867d1bba1894186866522323fec35686b303361c0412481a124560f4c273917719dd48ae915926b063531462418c50a4d705d42c34bef89062fba934c5bb133d466650f9198a4cf25fc932c3371381498e15f834705dd33be50f8a89229639346775261936226fc78089b29bbb204c6ee524d828e493292fca7f128537769138ddca4bb267c9288cd2a44f174c913525b873e2662927c35d0221440e2238f889bbb10ec1868665249e139c2778a1f22062d0c8c48ddd225a496438b922d22d949663bd8f46a207139c277876109b218bc21186650cfa1a2c21b805f225a45bc50f915d22061dec4d48a111416264c2fd8a3ca4af276c4ea90471385440e8f59103142e28344f788cb13a1440e50f910324ab277c2cc91e8a49f493c21d5253930e33444d852518b322752927c625223210dc2c4805f249b34dc3b1524b9352258450589bd11c6264a920d241130d49261598992a48f22ec5a68ba4a48b026c01c524393da277c4c98fad128949061e189b0a47f0d7c5924cef935244046778992a47b1ab414886b2a477269459a898ea47328943be52378d6201f41274135826a01ca874c2cb21d1377669686091bba227c2e987d9055e1abc14688baa46b071417752338cca1dea113c2f1044e0bd2918c2c3153148be4cc83cb130148b630882490d5d48960958135244a018a915c16d026a0c6c0cd80729c770c6c1898e3b0071081e4e089b32296081a914c0071d9e26a2913c30d0c9d489677b8072a44727bc5068c7713a13cee6bf8f3aa44327ac9028b16a43f0c54189803903e2371290ec3d1130d486e0b8913897032e043a04a25944a28c44b34e879d0e268a5e9cbd3135548564d489bd078a4452902c9a7078a26ea8ebc1b312f946ee007813aa1c704844ee4af1a3921ec469a8af0861b0c3434490e2a28f0b0490243b1a42a1f6c265430da3ae0c3427691d1235e438c31783b1228e29ac1d7920d082a29948dd83f0a41b0a3c1448278a28f438c33e83b1094a0c348eb8411081e13b48e891af241a45dc884868b0c5e0f042d7813102a6162c8e085b1228d3f7e1ed82c71fbd483627683e1241a004c25d92198b1605242d751d1882a104427686b3229228ec1bd858b02ee474290bc9d913ce3274501521587c2174400952138aa22612908c2450d65483e2658012a41b0f841f180130ba21c2c26544398d1610e2905c3f1235f05dc8d74f039e06279a904c6250ec5481e5d8910ca40b0b340e852039b8a426424186b0995332a44ca4ddb8ba21c546ed5201942226f48ffc97b0f322f428fec5cd2265470616091c0a3f705cc6e251f994d60ebc717430d8762438c312830d2292475c00c865117c605dc00951f7999a267a8fac56f0fbe1ab2328c4ed0ca147ce1978b56a3871d8c70b82c500e5194600b84850ca10c3687186890619454e00389aca25f278c75aceb512fd0c368f991c302ee0c342f083f380fa0fba186d1f307e645dc8bc90e323ae103c8e183b10ada16c431283c10cca0fac186852f0ef6454a1f9d1f321c6475c20783b123861894332868123ea45c489781770ada34cc1f985e0a3eb05dc2e5865300260a5c33151f3a3ae470c0bb87dd0ba2004c8c18228a3e3278426d89eea3870ec48eb801709da470a8f7c99d13c6083c4b751eda3c216ba8f5c2f505de0d2406251e993be27b44e7853323cf277c60289eca3cb02e427f51e3a2ee1df28f0c15302aa0bd28efc9ad23bb334c4bf43f380f60fca8edc3472321476614b87e0a3af2ee41d851d586920bba8e9c349232147462648012a39f05cc0b78073059602aa8e6c397072225aa8e5ce6b1c0a26f28e4c9a3199e26da114c29704510fce03e83f2a38f26544df8a0d11c6258a8e2c11306b5470e2088650a37f0b241658076a37b14ec4f751af80f605bc6a8858aa1c70ec46fac4a5087d0c366d0830d0a512c7671e8d228ca319442c54abf93c227bc64e8a168ca305240b7813a87632afc6fa91bd0c4a19442f183af07620db403184990d6519468d781771bea2afc8de86252292470c32883c1223246fc26490e30026341c3cb86891639470e8de86251bea2afc8d787df237e1abc2bc8377162546be6fa8abf223246ba8e0cfcf05e946f66fa8abf0ca20eec89f8fff235e46f48df84c9002610ea8dfc6ad0d621d741bd8588a37b0a5c51d8074a35f16042c3875d06f61aca58ec00f1e8e00a458e4df5957e37d431291490ca246bc0bb8be300263fea5e4c4e7179146be55f8df50c4a19440be8ffaa25305bc03984ef0b093fee88c9129086d37d63288abf077644fc61a8df522f616045f184c91ff6018481c4df5877637d4009858908721d74894c061207d30d614b8e5920712c7658e8866957f44a43448651225218bc55f91af1869468e44788b3193a006a8cbca852326160261ac6650c4a465c8d18c3507e146be03e828f051245b46a88fff0b1201d41b78131086a46ba8bac00f09823ffa61ac6250cca465c8ba85b1237618943fd91191ffe223c33e8c34a3770b1c64a4fff89de3ffa61ac8b30036216461a884aa2eb2a148c9858109da139c44788b322ea006a8cbc3e107be465c2e68d6d143e43d43bd519787be0f848d18a85232e464c87a917d00263d1c8638c9d1165463e8da8a19231e1df260bca11139e282c4f685fb182d46e65098995141a)) (q (ReplayFast.packedGroup 6 0x162409884150e560a842e683d30ba2004c587840f002e0c34332870d02d6459c3428a1f0cc60a340fb90f52192485c639837f0712438c3bd8c0d142d31ce2ad90f5242e011c50f82a90582032408991cb0ef6285c4b0897b18e626f28b3cb0f0cca459c50f912d242e1dec5088a0b139e417c4ef4b0f886a018c11e862f161d4ab67e7837e85431fc415052a993260f2c4de4c4f936e2b7c4c64b838366313a5c0c1eb05310a861dd8411082a1cac276858902620f4c207830d17021a1415082c117063f3c1d4849f2552314293aca2f23470cac197895098a3004c1539146970710541bf8b83050a31425c1c01923460942150cb81077613b420883d30b1204c420a8b830d0a0c3415083730ec50a8600c81d1082a103c1508063093e29a493a92a98e124a4e3a082870cc549d600c8013241307e493a42a1882a468c1508c5104f1468e009914704ca0dfc163808d24e92e068bb83bb082213b42c483d3082a1cac5c191090b62108c33286911c46457c009918305462e028afd177255d451e25d84c90e8141c64dd8adf1321314611e829122be018a5c1c13109da1994317867d086a45dc03192af002608f4587c2a104f20dcc904472b89da0f4c628923d002515ee3f68d5c87772c3c1dd4439979e22ca1bec37d0d650eee186929317061cac83883bb0cca15ec21c8499255941c6566857d1c8934fe43288aa96e71d7c2be8d3e8af74aa4348868b0c5e18943958b83255215ec94983bb061a19948a38b73059a09346d981a496e731445b9917720e215f49138380a0e33ffc1e99071111e3b1c42b4b738dfe174c2e68b73245a44b48d151478c4a1cac5c192a90af64a4c1dd830d0cca451c8bb92b10afa39145899227859e0b1c91352b18b1246961ba86b2a28f15ec3128c5125261bfc2e98b730d5e48b403a83711625391616691a496e7174c16781391fc245d2395c57b0b02126421c92b307762e0c949857b213e09142c281370b02120c954830d0cca33848bb8e4506fe2dcc8a3872a9c8b2a1455082732562184468d8e4500214ace9498b830af6427c12286250d5e18bc959872b8e5609e2959cb83252615ec5508b12a5633b3c4474b83970610ea956cfff111e215c01492ad0ef92e0e2bd92930c4a2f0c5c152af8b62172c7594b83a52615ec8cb89131ffe223c014830d0776215c5c192ad807200ec18e8325063222aa955c137070d4aa633e843aa4ef0b3c3b15275898a13243315259859a18342d681f3002148ee12081a4a44f3b34447457b8af610ea90fca0712ca351c4bf457b8d1215ec21d51d7a3ae258a2bdc57b09ce156a8fbc9b90796263a2bdc67d09ce287c896866524ea44643b0857aa34b09341c35145931a26dc1e59144a32726dc35c89ba87772ee494982c1077610ec3128da10d12156a1ddc3bb087545462cc89dca1c728444dd895f0682438a88dc02919453e3e90f831b069247da5ccc9db12aa27747c7898687771a243178eeb07752a9e2738cf28b5b454400843bb8c5e1894949830d07763ffc5ae82c10cca1a2c21b8061093e15ec8bb8aa71732139c2c085cb0b5a1c7472280748b5b1fc4843911b0e8216b403a4b99a2ee49da553cfff159a223c4578b99106915ee186923b225a287c913862525263ffc186857b0ec516b614381a48af719948d2864f0ba215ec553925887770b0424c83bb1f9e18bc1bf8cc1238204e42d682450482464a8fbd1f701e5386e03e8e1aa54f361471052a583ee0c4a951d2451fd54a868dc8a1aa53f01ec89c529d93fe25744dc8e6312ed4a6e46d8994a533256c4db88e313194a5e15f834b23221d8c0cc8b24a52b26e41e1898ea527160c21d52918f3a49322c1c6890b054a3e75289ab133a3c044cf4ea59d4a27142a289d4a51b4a2c4ed5251a4a227ba945c59914194a2617a82ef06ae0312943c8db13254a1650c8b1713d94a0e4d58a1b13de26fc512c7a30b762d1a08ac77b0efa37ec18e8a2501ce09640b58114a4f338443d891cd135a25a46a58998a4b71df41a08c128b072ee42c1524d8f6247344b48bd1133148ee8fe8da3098e11628f4d1cd24b625a26eec77b23d1367e66789bc993b038c6e24c1392ae32744aa4583887619f46ee8c130b06367a91cccff1379367e90a8a188b07377421d85830f8a45dc31286652232367c273858907a64932609c43b1826160a677d1772471304e3df86252232384a2c1c58308761a2c33e8cef1bba199493c927f24fa49fc88c84e722ee45bc609923b19e24a064af91f3132149fe50c8a0f12ca47cc4cb527d9422305e4b08a0b1d72264a2c1cddd0876305c93c830d0c5e19f434584e722ee199421b85830b961164914805f057e49f41a4856122ba14a407691eaa4fb0afc75e88689a6f328c4f14583886e017c88c84e70b06161c7068d370a5a0c6c22c807d03f549ee4cd83c5135d49be4e989f10a7e49ba93ccddd087619f48bb866524ef287c93aceb30ef648aa759ca1f1d653aa63e88ea9240949ce29b8dc506313aa63778ea8a4e3028401c4c1799de377421d86650cfa305a784cf09135949be8bb8a88982f01ec6a891f708b2305c57ac4e715e9305e8bb8a1f15121dec60b526d935616644ce526b8e3a446a754cea9134947de0ba91f6a457440450c51f782da161a785cf0b13c53fee84386ae840f081c67f91f71355) (ReplayFast.packedGroup 6 0x3efc67891770c5e496c935d26b0ef5496e58984ed09de01ca317c4e70c5e39dc726519997de45dc332925b233149ae0088013001e431c29f88589f830b1c7e0525b8c061a2c08a92330a5e2ed42738cf114be11642924fbf8e063efa7cdcf9b0399456e493852c9a6f004c6e28ba899e3120c38086ac97df2fbc3becd3714310dce1b9877b18261df48ad833b12dd2fbe332917722122fbc2d88ca3141633c450852558df22042317c7fb0c0a181c3179219a1ae46b28cfc66522ee328a8c7c47f00ed3ace23f80129c3b018470e4e778a8e3aca6d8c6050c0e01d46d84bef9cee287c5f78a0b13be273c4f6922b18c12fbe33291770d1639dc5f75117996e421a544ca1f22ee2a248849177222e3b3c508922b19e139de34581150cca139c73b8a850b0216144938131231e467c31c91ad887e14b28cfc1cb0386018c23a8479092e01d4935518fa21245dc29685250ac2039c8c78ecd9d9e282c50889bd13261bbc42e4e7789ce1a2c3328e7705821d8c30286070c4e47842d780611bea04e421f803d0a5939de2c6910922ee3b3c50b8e0d937a2f444bd4df58b16126c7e78c5999820e1414782508f0b277c4b0897b13262514190878497df1dec92d91ac841345dc3328bef041227b25f7c6651d9d2dbe3028607007638ea5abca0d12c6285c4df834116ad2c7613983be841345dc1048ecf1416111c4e7462f924e2dbc01e462589ce162c09c8241047a00f4227830c841345dc76782091431160e1398382887f181430380388413282c1048a10861b13b400981370b15045608a84a5087e19f4089c1131bea045212ac9bd073e25ea089c11517de044c186864f022a486476685831c1a18bc00c841114d6005c2d384ed0226162c09d807904aa316452f82690f81095650f91770c5e18943328255163a33cc3bd8e76963b12946918b1d0e6e002273bd215233d383608a8ecd0b06104490c85a709da044c2c58e0d1ced493e7148f08a487011c92752199d9a160c20884ed022604542529218a453255c4f489eb1312078454d4d9f9b3e26a290bc02914161dd44c94ecd8c5e044c08a84a5223210dc276840f0b16052409b8063242e0ebc71787350e4e3b3439b5217822a129488c8113086e13b490c520f92aa07844c351b1942a25e46a589baa30747041608267255945ce37f8a3aa2cf285c66c8a10a10317ec32250118aa22732766c23d241d38ce49385249c4b19fc21f4ddd84d21aca65cc7731971305e4cd899d18c22692089c113022a2fbe2528689087d0eee4cd89531396261446d89ae82270454252843f17de377418681150ae2044c53583bb182e387c54e91790b6219f48bb8e25161e2862712cddd0cfa45dc08983bb17de0c3408a857114d6305c70f8a9d22f216c45878ddd0cfa34de8bb86651a6d2a761d78a9c982f377408a858d182d377608a811314d60eec2e885d30fd6460c009870d2021305e50f84230cca45c46ee4113822a129421f811317de17341dd8115094a16bc0aa84150ae216c418686650d1619f48bb8c17210245ca60bc5cd19821fec55fcabf1422305c50c4abfa2ee3b3208bc9cb0a96276a089c115094a16bc0aa814f02a62fbc1dd85710ada163421f85b11c4a105400b86650c5e1a2c33e855b008e44b455f811722de493467982f71c16044c1af4117808e156c50f85b123822cfc705835d022e38cc9214e25887e199433e8e24a2b3393c1979212a24b285c5088d3514052fbe1dd8415003204542b784a50cca28ec52f8bef247a1bb470f8013224a40fc02e82690b5e384c3e05125943e174c8b885b1048a29ac5448f79157d42a64d6900f999e27021ddcbb9022b0eec2768411022a160275dc9ab13de26544f082b32151387e2e585cf002531fe2cc898697fb403c70f8c7f12bd04561dd841117fa045434484ed002e10fc02f8eba98a326ac8cd800697fb04545fe81150d1210fc03083bb09da10441e991590b1204c420a872b0d061a3c186842322d231443fd8d0b0cca45146b1912522213146341868f0d12006433285e100fa09446858c50a2b317442bd8012a24f22fc4f74e3f93b242a44f34c51877e0dfc6289159222131466b182c7222244948a241158776104427681150b01224e71f8a16822b0eec20884ed002e0454628858907a6224a871d1772451328e3bd8ca31d6715444e14e25a2ee3aca628cc51077613b420885cd022a005c2c48e2500be10fc21186650cfa287c896877b24aa285a628c3bb022a13b420883d3082a1cac2c480171c4a438c02e840f224e1a143f88c5100fa1c248c19292a24f45bc2d884230cca45dc5879126a2bf0c748d450e38b62199433e868b22ee4204864ca1913c627044b28341024142068b78b0e9d5326a450b89df19df3ebc4de4b0f9d521f321b9ca0b139e0a864ef816b917e27b208ac2a120fa0eec20884ed0b1204c41508b0f16ba10541e98665022a1a143e2837302d601f48d8416b826205ac0238017019213b400985cb22e2287c2ad8a692192044c8e5877b1406273c4ef896112f6002c4a24c7392de06cc4aa411587761044276858902620a845878b5d082a1cac1e985b1002e0c3433291770d220324840837322be004c2f08c7322ee33bc08a87f4a1031f141504c73942231cc50c41158a320452639cc5514152c3e21a90810f890a861dd84ed0822)))) (q (q (ReplayFast.packedGroup 6 0x264446d89ba948300ac36e82e52429082601586dd05ca2a9c34591770cca08248bb8fed16de263c52089b896df38a45d89280954f00ac36e82e50d16199487142098ef6288429784e7154e08240b186050c0e03b48c0478581be00e23bfc2bf0c720bcc3028607254518b606182f68bfb17f432043738292162a104c52f1de237ea015c209022618b430186cb00560dcc31c81cb038640fc24290ab10ce17fe277876286e7286c3458a190d96044c4b2897f135a0e5c15686030c720cec6d2402b8c5a1b2c3018209022600ac31c81cb038640fc24283730f0a223a1b9c113005618b436586030c72072c10481c30d1645dc3328373154e304c0e1860303961b2c81f848523c60d0445784ef0c0633ca1b9d03f090a45dc33283730c561dfc2ff88350f0b13bc68445ff87a20cbc2ff477fa13a3424425462b9f32342445543738c56327a015c2090d1645dc01582090d1619941b9462d8c5a1a2c8bb86650efe286493f926f0d16199483a878495132f4c5d8477f8c5a082434591770cca1dfc54489a91416284455fc6ef24712a263458665193e1dec18e8a210f0b0afc2738cf30c0a181c31392a315c11dfe93e8e4d22b2327a315c94f065e2602089c62b022518b633282090d16438a1b9d177193e1dec7fc833b1c9d0826172862d0c461b2c34586df16b204c48bb866504120dcc7e78cc10782328c88a43738b622afc3fd917706e51ce69548a18841304c48bb866504120b047e791e1198216141e084e723650826332820907824592104c66504121fec54442098262199439c858509ce082239cc131221245dc0aa838115121d842c58e330a5e3b3450c92670efd15f632785cd143e44b42e985d10b6215b431386070c0a1d7c2f8868b0cca1e1439c8b6f0afa0e1c128828d063603343bd8e8b13bd15f609c857d00763e3a5b7c05d1f0a0ea409c91ea8e73193c2e68a1f225a19942c68ecf07121ce23c2c5cd143e44b43bd8a0b12c2273c4c9910313d91e0614c89d08e731dec8b3456d8c0e18143ae868b0cca15b41ef87810ba21ce23c0c3e307be0f8400792268e73485c03b8139150a162c2c68b57124e1ce450f92011cd61e0239cd21715c647f4070852f23961e04900456d8d16199432785d10ba618143af856d02723e141c083bf00be05542bfc4891ffd15b630386050ebe01d45b787d8853316644e141fd98c60b9408a86650c7215b40e181fd07c20f7c1f1829906eb45d45424299a31e1f620fec1150c7215b40e181cb0582318c17287851f9e0b9c14c8735095607f45da838683fb3f3c23a81c3027204dc1ba857f19e607f214cc2e505320e1c128911722da125c2c44299827204dc1ba918f03fa357493941fd8d1619940fe87d90e1a01d414c84790e723dc23ecd2171e623d1c52088fa8f0b0b045da837e8adb045431c81a718c61a2c172866511be15b40e68015059a1f6458e813121de0e1c1ef83e30ec6485c1ae84e701f2287c858877b0f091f66166811522be0e1439a81310ec6018c2bf84aa8adb1a2c46f82e50cca09b413981c10abe2b240fe918f244e193c8fc87d9053215b41ae8d3f1ad9489e1f083e3244d463e8c7917ca44f3cc44838f4723e63d228fcc8df1592485c2af86650b06193c0b891470b9a35747988f471e92287c19787809f2317445494ecf9d9e0e02631c68b05ca045431c91f90e4e318c16081cb0386489c17682e725264ab41f083df07c61d8c26c84ed09ce13bc84e917b1f32216401c801b21623e4477352ad85820e1c2b887e6a5270b045da4c638d16237c70e81cd059a37b46318384a3f3045431c858d24b6285c50891f90396070c913926b8712336292dc665248700a465152278582318c62c51f98d160b9446f8e1d039a37b48afc2cd070a0dfc09883e1229e018c153870b09aa1d02767c5710c9d0b9608a82e51d9e180c31c8ec72192180c345872711be1aba864d1f90f7d418e1ee83db002134fe03b807300ea215c9398d3e9d9f199434590c91d9e181c302875f05ca1a2c332915f20c604e492192271621490e508896114163ae44c98c1b03ae38ec913c3c12229457e76786270ebe0b943329227075a457c17752278d16489a767d2430cca0b948bb8a190d16045431c8ec71d9d490e34591770cca490c5058a1112c21bbc3cf8eb913261fec88087cca4871a2c17281150c723b1c913c66522c5157e167855e9d8f2d740e58a6a8adb0734139826d11be0dfc2c182c7026e15b26fac2c1027237d45424bef89da16142c0813108f2018a5dac25122da1d8a394c139150a0e042c581550c5f126c2d7456d83fa0a6400942e597de180c7df8cf10d16045431782e5233204dc0bb8e450e520b046608f850ad91ca60bb86390b07237c2c181cc85cb18bc5f786030d1604543328bb5058218e40e581c305ca37342b6c3ab1f9e43b423e8729095615b43b142e58c063efc67891770026003c41a926b0c061fec1728f30976b180c7df8cf122ee2ed452f86b30afa3b1c0bb8e45244e0e1a763c011001e3d4c76388348c5f2fbc3018fbf19e21a2c08a862f2332490c16086390386496a921c60319e23efc8cc8639026e180c0d388df14be1acc949847d039a018c1668e4521de43841ee816924861e12949c27303820e14167888ea333003c7a3462f97de180c08a8665233218e40e182c10c06) (q (ReplayFast.packedGroup 6 0x4212913c70d0fc5485655d8cf0a403496c75451fd8f3a3eca8fcc3e707ca3e448cc505d858e0f7c852905ca3d700440098838a3c70f7c32751cba2ce27228ddc017091146ce542919f9c3a37d28bad151142500364df899513de00344a3516793fe276463089e6a2cb26944cf899b226231da619d1bb002630ca8afc7e10e3e204a88bc4e7222d45567c89154a2b30f943f151558fc2193c899c70d07ce341a88bc5cd20223e44327870d1a6e173488ac17302de440e8ad858a98bb45bc578926d2256454435c8c5d1f3a26c2880c3e11a3601d243bd1cd10ed42ae84285d109ad38ce02f80611c65421637f87e08e57183c242872aa0771d8c6a6c75d027235342af503796e6193a806c9d10f02403281ac7e31f2244ea808c5cd0fc138ce719806291d713b44754ff993de49446fbcdf713653cae4118ccf115d3bde1f1914f00263b3e00788b29ca7038401c4e3388fa40ea695c7dd206e162a011c0b300450b7640085a705ba1f0a62ac5a521061f0255fc28d03360802552c7a30f992a7609c8076906716943df483193720cdc4bb47cb89ce0afc762890b1d7a172c2e786528efb40d47ad477b829605341784737926624d466789468c5f1d0479a86b08807172c2e784028c4b1b3c7fc400180021df2233c2cd247510f62c581530c5d100e85590bd10ce092c2af43af859a0e1214fcc4113d908ee1478380837316343da416b89b6261a09fc1a71585024e55d87031cb101ae00a80c4805731c493b40018002467c5088a0b22ee00ac2d88c54805700048cf8a11141645dc0158abf135100ae719802b0002467c5088a0b22ee31540358a11141648ac2738581124e2ec41e08739058e41942b0913280d7277c50889cf141629ac5d883c10126119c4d4806b0ae2172c2e78a9d2331024e880816a80d716948418a6b07821ce427382c720ca3e141bf85610aee18942924001805645dc000919f00d610f43668115012604fc55287350f7d04fe3668093210901ae719919f000200ac8bb843d0d9a3dc409f8a6b154e2a143ae806b111d024e535856f0ae20ebc12292110ebe0e12035c7bf049a1c9c3574001a33e44048cf8a0b005616c43668e3322ee139c000817d0b0a160423e89270bee1c9c91290ab111e028429640018b6229ac09f89a9247216c4535813f13521e8c2e085bf04ae169449088e10d9a080c37687cb0df23bdc406806b105220c4419829f137a04fc4d482570d26158c049897b055a0e2c1b2823b00020e2c6f2840303060492049c13f1352139c2b18e3d165a07149318737137a264c11a823f05660da41b2811d071e2c0c2c58125233212140498072827f0a943668f71075e06e2015d177027e00ac3bd8ecf142d1dee015813f0cca45dc695866522ee44243e686ef20221dea625cd351411235e16488d690c73cac4b443a7943e3af46fd402b827e00ac8bb919f1416280c50b89df0f2e0e9c4bd87cd0fa21bb44318d7b135130ee0f5853690c70f044ef89cf0a8a287463086b713da3a2c61d43a793be0e9c21ec9a91e4226f21d3ca170f2e273c3e687d10dda0f046e486cf0a8a30ec6308e8b13d904fe0158665233e273c09f89df1422280c50b842f08790e962ce86c3187104fe8cf813f1352277c50b89cf0056280c505892111c222748bb8665073317cc2008a1d0d8a0e6209fd19f13be285c0158a0314162484470889d22ee199409f897b0be616fc2e084010f2e0e941d3880710221be4431827f0f9d302e27f84f70176302a09fd19f13be273c0158a031416312c8cf89cf0056280c4ef8a17141617cc8bb866508022874362813e98c71b4472943998f2e16fc2e0839918c6201c92a87ce837309142af81b9111d04fe2d88f71245616fc2e084e7027e11f4726ce4d0b1543ce4d7854b136143be03b8488a157184467890ab0021430e00c860f2185438e21789b0a1571c0c91641b98372090c13c50978c1e12144735075934a406e66789b8a01b266c66789ae9de33bc44ec4ff988fa2b327f6c47d1f1f054c0314d2b9a56272a394c2cf0e5240340074f718c1e12146788fbf06193d26098858a9e8f0b0480d80629de3152c3bd4e5387520a9412281c504f117ae72985e70ff212b442385ea9d9f282c5088ecd8dde3de261dcd1b111e183c61d4e8b89ce04e4167872916060e1c2e7824b001d346e30882cd1a3539d616787289c9f0f741ed91988bd7290c05e817f0bd539365668139111d37a666789a8827f285c3cb8dc91bd22484470889d0dda1be452187f9027e018c2d78ef7150a223a719c02b0d2108661219154803f007c10c4dc985823f3c6104405810a021c2024da5801e3d2269fcc211b9243ca651ce3d0f89318e1cc8e74908b211405e4c2187020dfc0988bb491d7183c4754c138f2e16fc2e08a430ff2167c1d187b083bf077c37c8862976b09140314645806a00cc3224aa794d6427a552c47d0955168614e8c20874f0e9c2d0469b84ce1a6a200c4310d8618621cec39d08012a264ad8aa51319290684b915d24c528fe1a083431259178e5448a12805700ac51f8a1885cb0b942f14a3f8d1625944e083410cca28fa2f1c1cb14d6178a320cc830c810b9613986d30c06070c71e847d207d08261e08bb0805700ac08986dd05ca2a9c10486030c72072c0e18a6b207e178c23e8e3c841308245204b6f92be) (ReplayFast.packedGroup 6 0x496c92e322ae4b5c96792290b1a14bc2ac92e1a5ca4b8496e4bc792fe25945e38948a5b3000434792d725b24a72973c9b7134625d45038f1d127d479621791e4a5cb001c4d252e380021a3c96b929d25b2000479384e725ae178c91487ef07da16342d38a550f820e249718a070eda4b72971c52f14b64b843a6876d12ca27044a4833f19094b860038a5b133a253c4cd8933085e2f1c3ac84f6a5b34b5c96c52df972625b296cd10525b14b764d18975041e281a96dc9d31e16314a96cd153000e4ae296bc0010bc64b563f78b2d14d64232845d08b0f85188e346834b0c4633ca969ca0d134a4a346694cdb8782336a52dc96914b625fa968cb9312a94b3e27385850b02249c8db52cd82fa139c2c08763124e184429690d700714b2e4d58a1b2593251c4df897d246f2f4c5f446278c22139c826852d158a131c91b45dd8c0e1772311c6270c461dfa963c8e313294b1626d8ceca5870b0c04752c180722b2a95bd245164947ae136826f05e93c3e1f38ce91b8a2b2a780c00f23d5178e78780010d12178c5b58a0f134a1a3c78092b72452001c2ac916aa56f2694000868f220a001a94ed29d13493c067878a0d0bc6000434786892582276c00089cb0a8a1a244ff842f1e0227a2787c0010d12178c5b58f0f140e274c4f1842f143626b434789650b324adc4bf82ad072e2f1c6428be712920c844f88f27132d4ade00085e316d63c3c50d8689135a274c34789c113c616642a28a07085e2594184910709fe236c27380ad252e265a787d2b700021a2450285f31356178c5b5914b0eda1a3c0038bd31e1e3dec75d92c1a4521e2c4754f0f89ce3c3a761c95713663b0c49d52bf9e761d6a560c95713662b044b8413f827e0bba95ec19300754ade00092b72572178c5b5914b23fb47f414cc9af0532333a8fed2bb07220f1458b91fd13a94aee4d892b113654ae64cf899d2562266a95bc0010d121db42f18b6b0d1e48a43c588eb000e2b96936927891d7139c70b8f7b11d6249c2c585810292387455d83bd039e2b9481f522989ce48a42934f7b86963dea703c5f3158523ae2738e1719fa14b48db88eb209a1614922847d1c3a16bc0aa8e06a56b44ac8e44f7b9c2e0afc94b87631fd6183c9224b499356286c8cd918719fe26fa103d2210dde081a417c2bf18362ec40eb83c11ef5178e00086890bc627fc50489db1f3a28322f1c0010d122d248b485e300021a2462e43d187a220ba958c5bb117d4a6e88b8ccc96df2dbc4d3527793624ac44ce521da43a2672914c525124e41328aad01712fd44c64e686ef13a543de87b8a06a22f277437789e2979b26ac4b1929b137d2d2600087ed0fc21c343f28f91222e1a3c34486651692455493b83e72276153c81e800f072247f44594b498dda48a45e690f91ac645bc8988b49134e26744d5899b20be268a5a4c2b3131a2d244c24bcd9ac628245e68a0ca45343e43769228a26343e43ad84db22624ace4d892b1930e236c4aa48338dce20ca957ca9523312f364ff89db179a272a93bd2770c9e3e44956c3e711f54aa6190897aa09b1604826858a804702ec01152a3a25a0a7a949c4c309114a1e5b78a08a3b707248ed4d2380321814691528193760cac4c841b783c606da93fc0591365465603d9194a4fb0f943f3520184e6051c0315133930e259c5eb8930a0a3328c23e86ac9f7725d42f9897691cf1d74535857311cd378e47d83c31e6134860e2926294fb0d2407947d98e2a378a2bec4c720a115b624188e6885344cc3f242a194a609a41de411982d205cc08c41fd88fa29f2000c00124b6282c4e781fd0b62173415041fd800210a490087d924b615b42be81fd0fb2180c37f86cb1a4115f6214925b000248047c8856d80021f6439687270ada15f43018d219f763dc43579199049a43222b6c72d00021f64690856ca403496c50580012402173450f89ed0b62273c63089dea403496c4d484290d162584505800124021fac88b8a95137a44b493e928699df277c67789a8a15742ac505527da4ee193c1f39198a4ef0f9432750aba42e4a1a3ecc6dd215507f63ec81fd0e3e1f823ecc57d0002478c33286050c0e357486487d88afb00048f186650e5a07f430286070afa43241f087d9801e1f622b6c0010e5a07f43ae86050c0e15b48d98076a1930f8c0398e7589de39d2855c7eb219133c63018cf09ff728848f34e338c061bfc3658e3321563fea937c9db251641d292aca21223948ee2cc89daa473051c1de52338936162a916c99d241e2c8c4c350378dfe1b2c81b51e7805248ca81bc60322921abc441863888530004214903720fb1fac83e8f8d94d61b947c65037a4b6000421491e71ada40dc5088a17245a280a81bd0370e5a357281bc24b0e1a0f847df90370d61479e00091e70c9d48b67ce89dea3cf496c000842907c20f8c8cc91e71f210dce241921506e629428f3c00124b610a41f083e32332285c501872d13be3484726cf9d14213486678875d09063dc47264429a4b6000490084290c9e1d9c6b64429a4b6000490087eb222e27b44ef84db225a26a45058a030be647e44c982b3085235b43ef8ad31a422842569c28f20d615bc2fb442980021fac8fc89930782445c332915f0b1a29ac596897b1462287c50585f313da277c26d89a905662484470889d23ce2b4c21450858fd6))) (q (q (ReplayFast.packedGroup 6 0xe7c0dc8603251e108c31b81a700a506e68b78bd0818f06dc06391cd0f3a178c5b58aab0fda1c3438587e50f1e0fa41ac816f1a461d7427784ed1d7e01cc55c81c1054e1d1435b86df03723592958c1c315714a0e88c9279a47a220c3594c7b9a9231ec2c252418b32333c5b6c9b313062db44e04c2b933a27544d88c2b13c548e62cc9278a26f46543f34439a482261c4d88939065248b2063c7ed0fca2aac385870d0bc6031c900913b0a9e0f9c80988fb1dce003c1568438818f1fb43f281b70bc61e3c555870b0e1a2dac1f4816902de031c1dcc7ed0fca178c3c78aab0e161c345b5872f03fe0ee43ae876109de13b403981c314ce44dc0d243b982de46bc2c2858b09361224302876305c218da063d16f077247341ad8d230eba13bc27680c700e606f4533863502ae1adc0dc4d238b0a162c24d848925b2348a916c9b11eaa24e2900c34b0f1d466e3ce875aa22b0ab47b050c392ee25044e5895d00170ce40054fa387863e8a191c31f064624d2819c9b1127249044c389d51f470acc7d14c7b8b16387424d9055206616ba621c9a513b626e44bb92f7128106de0db87ed0fca3e44555870d16ea2dac6b1916f18f626ac4f0842913de43e4621899498f706dc5b58c5c96eb139c88a8d3685330f9c86341b791d631ec14c81b70e9a466c8ab876d1e4e0d2c91c41b7853206dc4d58a1b137e2f4c5ba897d18a23aee5f48359128d2dd64d5834b06aa265446d8962836f31ec2738299036e384475d91c516ea278a75dc34b259d31ee14c910511d64a0c75d90c30b3231ec00392ee98f70d3c1ac8c7a9d770c741a5835506ae31ec936859924590a66475920105323aec3a6919b22ae1db4793923993c63d064e092f312fd3aee90084e705323aec4d58a1b137e2f4c4be82ad22962fa44a38f270ab23d044ca4ebb8532384475d8e112402139c14c81b7238a2dd6708899d136225bc15683c50b0a04745ba5201a20a4a0c14c8e11218647162cc924ca187430c708899d13aa30ac4d850c39c223aee4f189c11fce25fa512ca2525e10a6614c88eba4de283214cc1b711d60a62725c9af20be26ea6a4c39905e20bcc8ae920091d7178c3c9855909ce23ac9674299a20a4a0c14c926d0b32289688289e31362289492842998bc60a643c948eb857e16143b1839915c20bc494b81c52471189e15f84ef09da392c95e8a6c853314bc14c92db13590a6614c92b8873302740a280c4836f163470e9055036e1d1c882919b22ae3c9c926834b256106de0db858d203506de6a492291a92387475d90550b1a1e242ac81b7133a26ac4d1899b20be28744d386b707324bb44b44399a186139c70b8823058a0bc43b1924522b6189a0dbcd490ab216340db92ed1e9d06de8e292e90b1a06dc8e48a04836f3aec70e90551a921e242ac92b1238a0b4c297858d0be60e6445088e5137e27444a38995085e19a4159832909ee23ac101861915862bec13081b691d71e2447591b887333aec70e90551a921e242ac92b1229647142c68ccf0731361e154875925e90e6643e8901118226bc33483991b0d4ac615f82f102a6031400b90d701da326422c8acb052601ec1f751c58b1a4b8a6a4d1c50b1a4bc42f18d4918f61e4c1a5834f000e296c972899e98f74ac487d92f118f64b6a6a4d1c50bc64be44cf89ad0b76452c6a48e2aa5f34be41ab8359000d4be62f18792a5ef0ab45e74f4f9e9e25f28e2d1c50a5e163414c52f5951e0bc2979cbcf12914bc6971899ca5db4bb4977c9ad1356452c92652eda4f246ae50d89bf17a646aa970c9af191e24d214cd2e325764b8c14c91ed93de443c761c8bf13a13aee2c685e30f1e3aec3c6855920363b0c3a6876d2336455c4f189c112920d2c1a78bcf14b53b0e2c6878f1d761e3429785591d86139c70e92e1133a26b44d589a31332266c499905f143a269c35b90c323da0d5479d8bcf12d147b64c089a31c3a253c1ad86f71c2e1bb40e788230e760b1425091eca5c33b0c18e92e106aa4bb44e08f0912922fa44bf52ed9c5249e4975c947137e2fa44be52e1a45a4b84974d15f14354b86970899512c60f444a352e1999e260c4a883d1126948b6920922c9d870d2c1a792e09d77441480d92e92562441480d8ec306b243ec75d4ec3800e0d5c76152e99d220d2c1a7800714b6267c4ce92e597b224ca96dd00f143531ee63d899513de443c7d4894698f731ec6678b6d136531ee63d89889d774b8c75d92bba5b6281a75dd01b25c6452c14c8a050be63aea14cc2991f5e4aea971c9e125af333c4d8501b934a406c50652b1933e26b44d5898101162662761d2b11d86281450d899513de17cc8a58c429d87403c7088e29162e3b0a958c9e313aa28944d851c5a57226b28afcfaf1381400e4cb898525622622721c4a909421d12637c55d0f1930ce338895a8eff443c91145e380021a24000868f0bc51c7e4bb896f200625d22f1d2d70bc600043bf8a570fd21f9414b8723210a1c7c54a804722be29942d285a7071230cc1f48e4302d205bc96c80c918de1e2c8e24c6f98de1e4296cc01709de4a4c2c54c33a0260f9c2a7913b1866371481e800f0ec23fac1568839106a0c74642477f80021a2496c462381da3faa089ce2f106638f2047c68d02260d2c15f862309de13b48bf82bf0386023c85d877f01862c0296cc0010d1e) (ReplayFast.packedGroup 6 0x40d44d988fb09b61c343b383e515a6260c6b089baa06b43ec2ae8d390d1e472c1c582ad1ec2398c4965033937e251c683838b1bde1c346594ecf815e26c44f08b6513b23b3c4d88b6513b21fbc73189551fe240ca5b2c68916c93b3e76783fd8fde0ff2767ce6312a9305e4ce85310b62305a669c01700320b42057c0af133e2674272c5b1117e266a057c2ad0f3a02bc2728c410b3b1eac9288ccf136513962d889b103533c844f140af815e17442e98d7b0fda1bfc3f181a907d20a24251868f24ed128e39e84a30e8506a637f8d25206a153c76740af8f5602bc7fc81a90f561e74169924d22ea16c465a89e2815f1fb497980af24ba06a63ce82ad188102be344878f063a1e7415689d509ca02bc7488359256502be464888512120b4c8e6893908723fc466989550b3e167405781a889cb13943ad52f38f5631728a6c0bb0b3613e214fc0c713be26a46bd80c705a6285c06389a925e6277c842829e8bd700d42f543b188fe0ec2313c4e70c4d188e00a86229793173c5e4452187ca1482693c1771a4d077e3b681de9a3b00a468e5029859640a2808c70f2022182444f8b3b0fc2175c45d828f0d6a452424e8653205e198a021c335008517ae41d85ea9c6b1ddc62044038b9a100a5e6c77317991ca609c872887630f8c1d84af19c6a2bc2311c2cb0c453bc60148ef098b30b0462c50a7805245326abc53b1aad148638d852081031834040464b9b8a192a693c0791a4d298e16090a68d471a8c531506180c24182665c5d519953e0e1608f82a3071db497a43738ba20dca787c2971e1d077e33581dea25301848c1504f82ee44a22d6c2cd0b5923fe00c88fe8c8717ec3214f898eea3e2216fc54905bd412600c90488563173482740af856202ba821c53d208530be0148c2e9b2707dc6c94bd580522f523e5c3490f95024e02e8092a2031c5c88052198eba48628d6c75d23591946328817c9a1f00a46874f1380523c4a61fc60d187d409e303902694b314e452c40cf8052033a70ac1f71c29363e3088d8e98cb00a4632524f86c6493a518c2d3146144f6262913ca1770b0c85d502d80fa40b28a5c7c7229535be3e38d6ea04b0b048124ee98a3e3ba2453c411114d014613b8050880f021404384069e2f1b4c78b45bd8b7a05fc2f452f5879a1be43ea52f3a25a26f450c922b1e414bbe37881e51535404e54a9013153d0a7e063897b141628442fd87a7225a0ab414f51f98fd647e454f52e58dba1efa678c6cb19e14b6e2cc9290a5b327544d884d312dd49fe93f89bca59349ec4d7896d17d224da950c60325071b4c31992830c69401e4f889ad129227047d18996978f10bc1dd43ed978e281a063c0c70bc61fbc80383eca1e31fbc803d28f0bed0fb606387ef0bc6401c273928f07d92d963f78e2f0dba2d943df860514d609cc1378a7921e21d12803c0c70fde178c8038e911c51401e06387ef0bc6401c94787ef0f7e0fb43e18a550dc613b40a3878f0b0e35941ac929300fa12dc138528f8b4a169c5358a550f824a1e137926ea00f031c96a87ef0bc6401c273878f07da0d6c2d285a714d60a9452a926f8e8a12f426b5007818e178c714c7ef18dd30464d8896f17d224e25b2c8330dba2d925a4ca01190a257a0dbc96717d224c2063cb49018e401c06381b70bc62d24608835506964a3c5ba8e29141a2744950867112c538a62f181b718222d241a580c7251e2dd49438357063a38a49375287a50e2662714ce29247327044a48f091ea9401e3c4922898232d2480387891821401e2f181b7037a031c3c6855916ea3aee63d92c91c3331ec6219239133a4b644d84b758fc21f947c8870d16e930463f68c11135626fc4be8a1b18a22f4c75d4c119692031c47584e70a4e03346088f27069e31ec52d876d041e2b92608d157247226744d8896f1822261a63dd2e513c52d2670c92db036e178c9478b490bc606dc06387930ab24b6c70c928f09ce401c4cc8c7b250f269c4d689a51302457e1e58bb0a00f178c0db92db1c324a3c80385992036178c0db80c70f26156496d928f09ce457c7148c7b857e31ea714c76d008a399c9438e291761457e2f181b725b63864947915f200f26744ed89b113c6445c80352db818e178c3c9855925b63864972923925934b244d552e5938225fc50d89ad25ee2522971c45915c54b6e0db85e3133a276c4d88e1913c606f496cc3c51762277270cc5e31c314ae60e492629f8f070c7e35115894a18ca807c5bb196906f60de87949ccf07241aa8d239f8e0806119822f054608023cac6030d9618cc31a91191ccd0ee61ac8794840f0c8c194892e818f031c4d58a0d13de26fc3b98d23018e06dc1038aab0fda1c3438584290772341a103c0c713de28343b989bf1356081c691ca1b221e3c82103c0c7137e06dc2f18206944b0e2c88a4207935625f41c58b6b15561fb4386870b08521f943c78d07063a05bc6a78d23034e1d742768ab8818f49bc51280c7220a38440db85e3251e403c10389aca01f178c0db8a25251e031c95c8599220a3844103900ea5734414708820713c54a3e30186cb0c6618d488c81cb038640fa512c0c715ca48e451241bd8c061b2c31986352232071c0de903e818f178c0638d390fda3a442ae40c78bc6031c221cd390fda2fca0dcc1c90885031e0db85e3018e49b44cc89691302)) (q (ReplayFast.packedGroup 6 0x1de4057836307b13256241870114e62adc03b43d98f2e16646ec85310b321e5c1ec8f2d162d31f661482d50f2e078c3bc80af13b626c494d8d2309061c041638ab714e601dc43f8ffe83c730a43bc80af192a178470d817102ea05dc6c181e312ce25c44b5897d011625fa0f1c779015e30a464a8e1b0bc205c40ba81771b0605642d8910518fa27bc50d8a0d13c226fc4508925140a17cc71a8995223e078c722858d208a0f4c2428cd51b170b3c6e68f851b1602aa6c1c2c7062a360c18d4c7d85aa1e5c7a78797235649043cb921506c60f663cb8ca50b8e23044808b17199a0a0c63e83d8a357276c8d58e451a460b1c18a831b069e07ea64acc290ef202bc64a897112d625f44bf879701162c5c666896707821bb480b82c71cea346c5398856992b30a464a8fba83c70f2c29884db1d1a035476a850503ca078a7ddc9e123da283264acc2905aa1e5c7a78c9518520b543cb8fbb248326dc8958bd09f771e5c3bc80af1f7648564dc928d17a147f63e887cd07821bb468d4fbb8f2e3eec6528b17199a0f043768c7d1cea346c4c188af058e29ca64acc2905aa1de405789d513b64a6c69182c714e61e5c58b8ccd07821bb473a8d1b116529ce3078c9485ab278c4f889c1140e16648fe8a7313a5008e4f1910b0b3227c4622892911d2441c01182d4a3fb3f9c4f14c298ef202bc2bd87ed1f2230a42d885d3120e40cc97a90c698531fb42bd87e507c630a468351aba5363eee6528fbaa337352c4f75151a21e32d45094aaf955e45427a4c4831e924852857d10917a142ae88489e31436389c624508ba30e443c3e6501b996a28027ddd00f13753e8e68385371b8a431c3cb831b0b762dc271ac9ef13c226541558e349e9f4944761cbd113653ac668388fb218e022c7984e3380f204dc2c2858b093637b470e85af070a054c3948df9091200641284df9890a09340394d2393aa33be4d889e1130e022c4f14c298fda15ec3f28b6b229e0f8c0078013107221846fc8d34982f0c9c57d41a98f3a1e8c50d40af835226a405789bd14321e8c1e292848e93072469140af835202bc4bd874915ca285a5e6d0ab12c12dbe7d1894496db282c71989ec95cb1fac5968a6b0efb422c4094749835233ba14fc6031d6106a606385b1015e06a43a4829f13b626944dc8ae512ee1df4569d28b20350a7e14f81a9015e2b4a3bec7e90efa044c6b14ad38be617c406385b116de386c5fc8ad325aa42bc5e6868916da0d2c15f8c091f8e416c0fd4b6d96da1d249208ec2979b28147d789b695a725bc5698b651f752dbe2fd80c70b6217442e98bcd23fa1fb439785fb0be2305c61489eb16de431a614c7ed0d1234e441b852f0eaa17c46148b6f24be2642614cf3114fe3b9a60bc5f325312f362f88fbb12f22dbc7a941a9815e06a44bb89b9134a276c96a8faf141906a60d4829e90c70334116429f933e305c06341ab9c2238aa0d4c0af0352031c2d8829f220a06ac96a859d90c625fa0d5ce1b17f244142d88ad3179a2c1c06681ab160e0334882859d09b63a942844bcd8b622f346148a1a979b2f348cd859c979b0acc4c18c7f199d2b4e4be85991e9d0a7e06385d10ba61fb414f92d512e23d4c913870d24ee2b4c79d8967235625e214fc7ed018e174c2e8829f0e5e47f45e687ed0e5e110c3449298a56726fc9638962a3fb49dc6e2853715952f363f691fd179a27ba8fec79d23fa1bfc3f183e905120a3c31786b718914a463ce8c48a3fb185462e429fa5b625f20d4c0c70b6202bc4d889d512de1dcc14f81a8a3eb07ec0e48bdca15f26c44f180c70b6227543b98f20853f031c2e985d1053e40ca641d0af1ef50a7e4ea87730fda489c39783e52565078e0f18c82815f02bc4ef89ed053e282c2d88e33917e273a615cad30ecd1d3e4e08f61129113964db8f61127d02be14f85b1015e1d2427289a50e9e26e48fa8ae59e42283a3a7c4e525a506f634481bc89cb13942f982d30e9e268c5b28ae51355309e44186ae8e9f13942fd85f30e921d3c1698c2716ca358c96e868f21e1309e1698c2b000e1a3c61381bd1af6284a613ca0523fa281a272cc270ba617448fa8e3309ca267a719c7ed0bf617cc719870d244e0a2497b929114094bde34484a2a523166416992909c671fb40078013002221847198838a3eb1fb42f88b651ac61bfc2fb86cd23ea1f8a613c7550b62495a5b7cb6f244d02be14f80af134a16c44dc8c27141e44147904c2793d2174c2e88907134a26e41c582ad13b635ec506922707820f944c78c27063e25045b283fd13fe32144ae52f5917e49728cdc4db233540ce0078013206502be14f80af220a43e43b985d10ba6431c93bc3e5244f1fb4913525d801e004c0088858a3571e9c71a503586b2366a819c011116502be14f85b1015e401e4cf899d0a624592767c38b1ec135863018b6f8d964522057c29f015e16c41698b6f000e35841fe89bf1d873c8450d4d6185a646ac00387ef1fe21a3c87891791c56401a5b7c29f015e17442e987ed16de1a245b2878f13de40cc1ac835117992dbe14f80af1d9e16c41698d611d860ff45b789b313ce2b061c58ac096df16c405782ad1d9e17442e987ed1d86136c81a88fb0e1a1d9c1f28ad30eb61e9c5b750359d4a472c45f8e6312a52ff62178bfc9d873b0c4f74d618fda174c2e885b12066) (ReplayFast.packedGroup 6 0x20ce2e990c88c7f0bb47b480aa811f1de4057800d011e0b0431f868902b2215487d8a3b10661d74302860710a604e46b48f850dc2072c70e83a9209e48341ba48538c0e181478f886710a616ec7d488b29ad30b046fa813901ee316417480aa90670b046a288330032070c533805f23c20eac0988f471982091c1f8807b091244fa419cd45221220cc6954d4580ba072c5334d2b9f9e018c0988c5894772154344855d0f2520ce36f863314761b7c4194855801a18fc0ac8779015e023c88488551362278c644cb1f130d21563bc80af001a1b5c36f868906ae3f1c31f815910aa283c50a89970bf628ec31d81c912ca3e2c4e94a3b893210d42528fff10cd21563bc80af001a1a241ab863f02b2023c88487930a5e16ec42a8a3b163e26e251dc5bb163e31844d74855931e31844c248338c66126421a84a51ffe22ac58f88ae82b31a243bc80af06961e4c2ae868906963f1c41986050eba0b0442a81c902b23faa42ac6d70dbe1a241a58fc723a629e405f84a519aa465a419c34b0582190c5348e411fd613b401c463f8ef202bc006808f0582180c089868919e21e543658fbf0c6a070c0e5863f1b923f3c03191d107e2373403984ef01821ca231fc47d086a12947ff88a3115e18fc45546d786ae1902321c68d06aa416a320c2c11f9e3f6417881cb0186018a31fc08b10cd044e301834b1c8229cc34486cb1f8e3e048bf408f8582044c1d688330962023c31f87b90b4a169c5358ec725123f6427781390abe1e1c588823d241618ea31fc3ad16ba2c0437386e902623d1c5888f83048e0fc40bb807b1ac9023e25883ad05820d2c0478fc705de3b1c58081311f0512c630186d31d8e078e31c81150c6900363bc80af03c600344d98971096220cc92889ef073e19043018c7d0c7e0f8c86385d10fb2120c38a87e10dae3222320ccd913d518fe63e8b431e5a431a258c00d12e226cc4f884b124a2466a258cb6503c50a062bb838281ab0f345d8400d83c61de4057800d137225dc06a8833141a4a341cf828119b22822140c60318fa0a041f189070ba21c542b684830fc21ad455b909d1a550a0663e8b431e5a241a06ac9b9141e2d94506928d1a9500363bc80af03c600345b291ed01aa26fc6b489c10dde26ec320879481ab1de405781e3001a2d94376877323da190c51d924110aa0a0406a85b115550a0614182811da9035615585990a621f1c3b984db01aa3ca4282863f0eb61e642584855955617442e9857b0df714dc0098dc51e623f046a244b19076179c25888550df528ee376857b0fda2aac7c885d31a0d190e8f68779015e078c0068e7f1476190c4bf4a3b8dda329480b86030d9633c43ca8fbf0d5a1abc7a98a3b1bf240942778b129cff078c0068b650dda286c34491871a3e1e543658e7e9ad315ec3f68f911dee440447d4c89956e1ad48bd8d2a96133e14128477f9436015c4a4464188460c122fed28f1edd1126163831281a7286c8879004801b47b40f18779015e0034069844912a219c44d744498cca26bc45f85bb138234e43f681dba06a1572069c4db01a627042dd9047135d034e298896b106626fc930859908462f6449a864103b614c4480887d0ee60d644d78447117e35a432385b903ae034c477898283b71dcc22485fc82b3037c21f400d83c60034818800d0efe47b2006c00d23da078c3bc80af10664904644815912c619c44e84159a4821dcc26d8057060a108c58486651a721fb43ca8f910f1e05642f8875d0ebe18143038cb90f321d6c0ed802699732734338895e961315ec3f68f91242a3b9a006c1e3001a40c48f6800d0eff136c0f185310c862d943bf46438b320c1421186430f2b1a2414f46438f5642ba006c779015e49043bc80af03c620cc92f91ed001a190c344879513a232e45094643860a108c320c6891a721fb47c8878f02b217c43ae875f0c0a181c524885903b704e463a41598c6e18cc76088df16b2453c1668131070d00363bc80af03c6497c8f690fb161220cc0ac89470af61fb405c833505be3e4400680cd1a0e0f7c09b8d8282b31dcc2cc8057060a3a34476892d08461a242bd87ed03b60a7c7c889431dce17ec32181590c81497e0f1925f250a40c64bf8b6520614a1692f81e323da2d9429884db0efe1a342cc830508460a7c857525fa3da078c3bc80af10663224920c57b0fda3e447a992158ba644ce1f187e4991332243f69034991343ec64489470fda02e419a8ff100193226346877309b6166402b830508461fb414f8ff1128644cc2fd8799191147b63bc80af03c647b44ed4e2f92aa0ccc4c3920f05562bea2cfc1830b3e17a2419c7e91c5e20cc84151ed92de26c41ec8b6513c20e7c34491ed0dda445c30186cb19e23efc31a86ad0d5e40cc0d38df900a613bc5348986a3db0f644f18b65235733344f043d98af61fb47c883d9206644062e987e4989b0b1c6264f8d98e239026eac3c11ba9315662a87be9e9f0f8c7964c7d98fa0b3c09c8fe09e5b04dc72280790ba638d48644ef787c20f8c47d4e35890a0c3263ec717049644043078c29890a1ad21ecc3e11ded078e3bc80af03c60b563f78f8d1edd078e3bc80af1852078c16a897112d625f44bf879701162c5c66689670782405c1638483192a3ffc09c8ded07010b566148fbb18520b543cb8f4f18520b543cb8c7d2482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c428d900f1792139c29680cd1c9626c44ec89dd13c225bc35c8aaf19c9392e83889bf1c9626da838d0710b32422e61c8d4b23621ae44ba4043918a2414440896d00862722838c94705be25f2807c7ef1fe12f261a782c7171e2f2221ec68f001a2d9421e8fd9201e278c50d89971e8201147334f419e8225fa827c5b11b6336c4818d1f70fa136064a38d8112f9403e006868f1fb22d9421e80451cce403c80bc9db1372263c4a08977179e2832807c00d0d1e3f645b2843d008a399c6d54e1f9c3e270c2a489369c3f15142a989389b93139c6e44dab801a0df46d54dc98a4a149c4938dc886fb139c30187950d9644647df837d0b16162470f8bb89b572d948848db10b6236aa5e7c2ab179d36c665a90709b57455c5b2800d09ce4b3c2c68e1d1bda403c1e08e751b6236ac3b1852d22b60b3401e858b081e04c45ac8632a01f44243e78bb12362461a66dc99517a2259a21ec4e7058e0d3c3fd8d9d0c0a181c1ec813901da326405583dd19b60dd42e5843ca00b253c4d186f713013ffe1ab88749fb30d6443a4fc18d1a399a7d1d2c913351f2e3e580e706a2188c89a4f8f95da194c5834c3b935a278c4bf82ad07d930a628c8c3b062e0c643af82c905960fbc1478297185201d27b4c00d09ce467c9674dab924610fc078876300f205cc6d54f4584a20e0a6cdc34f1b353c562c58f150b093d061558f409e5b3d142964c4d8b96173c28c85371899146e28d8ac5083631340f380769e4f15240214d9d858e0f6c6ce4eb994121bdc4af4eb1863e0c9c4a54bf1863e2fc2065c13909ce315407683db01560e040a880ca9c83254475c89ba9ba3169c5358b011ba13726491858a9ad309d40ea4cf98efe270266dc2cf01da0f6c1ee8537062d320e13b83be971f039c5c74bc98ab23c9c75e83db179131561638f2701ce0d4475e85cb20c63faa16ec2dd18a92dce3dd908308fa3ffa444c2c70ff60d3c539861107b2326409c80ed07ba2c0c429c653062d0f6601c803b062d0a0667c895082b30a04908413f8be619a409f40dd890645ec2c4408f9d7e1d1200dc1310b5d00363bc80af011e00342bd87ed1f224854863400d811e275400d89eb07b227bc0068f9d13cd003604789f1003627ac4f489b3001a056406e45ff8392444a1ecd2d5001903768af89888037023c4f891051366003496a89ef003603741ec45eb8df2110e3cb8c1315bd0f664c489e913ce2754466890d1112400436186c501ef0f2c3cb87cf15be1be460940dd8ef202bc31282c108861d746418f7a8037023c3bc80af001a4b54160860302261a2467887950d9618947208d450c6a431c09b83d9003613bc42980dd05d603da1ecc43523a23722047c779015e17fc04789db13ba0f6480789e2811f003496a808f0bfe1de405785eb0af61fb47c89215001e004468380131e023e7443045eb96e6023c00692d50bfe17ac62d8cdb13fe283c6b48a0898b7286c8c38ec68bd7003496a85ff2212023c2f58c5a8f0f16c465a45eba21214c42f5878696e7003496a85ff1cfe2dcc4ed89e3222e46aa73fc7ed0e5d2dce047800d25aa17fc5b989ff141e28245068d69a51a33be35c8c3896e7003496a85ff16e6023c66dd10919b6312488489bf14362c7c4ca4cdb8a6217aa5b9c00d25aa17fc7f887ed22122dcc62dca0f045a336c58b4b73801a023c2ff92d51fe21fb43478aeb0a5e17ac88487879892454450d45eba20a1e1c26d8b731c4e1ae436186c50b3216ec4dd8899117e460c2f5850496e74424882908b14351e1e5038a0521ee3332102c205140918fe17683848bff1de4057800d058218942ff8c7d07b21fb45b58a731f2216c42e9800f120e22fc42c4625858218441268e4121d61c040088137070a18947e745ff801a4b540478779015e0b042ff875d0c7e3dec6b48a3b1c361de4057800d0582023c96a85ff0eba18fc7bd8d6916e641cc51d813907e2003c1ba8f85070212ec2c68051054e1d0439f8cef0f0e3a9462d8b2496e728ec09c875d058203740bb83d521f62dcc0568eb11ffd28ee09c875d1a9a21542c5463f8bfe1d7400692d5011e1de405782c118c6320c6b481390c7e386c125858b08fa3d1a31fc779015e0034160808f25aa17fc6418d6902720d5434787930a5e441473f83f106ea39d41c0858d0b6233bc51d875d0c7d034e3e6879701a539fe3bc80af001a0b0404792d50bfe320c6b4813906aa1a3c3c9875d01ba1572641c60f0eba4b543bc80af058239fc79683db19053cb6794907306aa183c160800f06ea120c796911315c2014492286b106da2c1a796cf29001e04e43ae84830b1612ec839868f06aa183c1608f2d0abe0bc435092450e7e086c5654f2d9e52003c09c84830b1612ec1ba90730d1e0b0417680510156480c39f836d04363022794c3dd01d22c1a73fd105192a219c03a80731f4517fe0068779015e0b042ff8e7e9d8f28345028a1b12c61bdc4ca4eb18b1a31146774853827213bc160807b01ba03dc176855f1b9a214a07bc13909de02ac07b872881bb02fc06e80aa9cff1de4057800d0582110c96a8d68991332244d84e418e06092c87540d3937e034c4ca4d6994e63254433807500e63ac251dcc5b15c1215623e8fce90a704e427782c1213e39d42c5836d08fa3e3c17844439c8229cc01d92c0811f003404786890885) (q (ReplayFast.packedGroup 6 0x47bc2cc92ec8bfb173c2e5868f069e30a43c9451b8fde1b342fb87c114d615bc13480930d660fbc29b8dc50ebe0c6a0dec00d00861a245b281bd06fa010c628800d008e3864216c5590f950df67ec8eba85032e644ec423b8b321862065c607178502d611d838480af078457d40438086003427382d500ae0b043b180b501960a0421689e31382286c4a491690b32387c0c28bf706f910b616a82812212032c006804300ae02d48ab84e705821d8c216904f001a139c01580b505821d8c16a92cf1b92387428d86130332068c5368f470f121e2c25484a10bd71d1439d828b054d146e20f841b147510b6827837d8c0e18140068f69007a46b2140c00d0086015c05a915709ce0b0416a837d01ee29cc43885b10b96173c140842d141e278c4e98867140e146c85e442d8f2e222421689b9135e26dc457851b11f510b63cb842d20621e5c56f898d11563cc428dca1d20e6092c35b855f10aa1ac2216cadf13090a0676388a31a0e1bb4125855f1f9e1b3c23e86b0819700340218057016a139c16087630be20b542ac83570f26199434480cb18b645a48a28b9905020b764dc8e4113050a068a2851b228a0a042168a1d08021ae4362889911ba24742f58eb88503272c89889530dee2612065c2c109ce03dc5398871164a02fc8c040b589ce0b043b18c550696188c434819907b2181494b869b073218fa02bc2d50086003402b8a1b13c627044b2897f0b3202d462a877e816b286c1cf8333132e0aac6428a0706fa336450a405785aa010c05a82dd01960a0457b804300ae26e431086891b55015e8ab8057079632948aa8d4112f1032e16e80b505aa4424021800d058e1fec2fe89db136227744b78bb107822cac42b813901da032c6c14b2b93c20e7c55748578c0a181c45945fd8086003427385fd137226fc4d789bb20be26dc3028607115e2fbc5d045fda212010c00684e70bfa3f9c4bb896d12f2417c4ba86050c0e215c5958ba1827203b488145fd92fa258c4e889471c3e0ccc01f8d8085bb02d4021800d18aa17f416e8af793b627744aa89870806270a2fec9b9130626bc4a889bb08071bbc2fd86711dfd0b7602182d5016a003462a91572212413c02182d5016a003462a82810b32156427392cf0a4a149c70e892701c2162c0988063095212948458689087e18ca140ca0d12c6274433891b8816b010c006837d05ba100c21e80b5001a0df416e8af7087a139c31085fd0b624b3c6f682808c43260c49a8951136e2b1c4b542819c0a2f3c02b828112ee25b43108a1d0d6e3dc2140c2ab073e32141404af7887a2bdc05ac9db110a242446489b113b224e44e1896f18e62e8405a4af7801a0b1c53984e701ee2bdc5958ca517df173c2e582c711f6032c4574b2b8b9e172c1638f530196215a57bc00d058e29cc3fd84e701ee4b342c68ded1a9a18846a588ae887b27844a3897d140a258c00589d088070b74006837d09ce03dc0218c5508061e5c21e85b10bfa22264d88adf130d17f62fe89b9135e1be64a889b712d62e840d98e068bfb1e5c56f859919b510f6006855909ce4b3c29285271c3a249c07080e5213200e42c5860f026243b2201c9e1140a2744217911085bb1fbc16e439b8d7225e2062c0ef1b89015e2cc8d4b12cd010e21e868f001a139c2fe8043141e278c8b48a0713a6287435b805705822bac1aa8e171fb222244388a730a3201144338403040204e417680aa80af1a3c2fe80431436278c21e9169001a3f644448f41132d010e34785fd087a0034273805700860b0457583551fb20e6c884802b14da07140dd8d2b00be031417883890df22abe3d88db522ea1ae48954a3b89ce46dc2c546f9941a26fc4ca915f14250e6e02284e705821d8c70b8a730402069c1cd88710b62172c2e78519155e2bdc37c88b3147640ca57bc2c1109628ec48346f99fea1be2557c2c1115e23ec51dc1390156092c31f4871858229cc2738e170ec628ec64a807500e634da37cc5f1131a2abc4c2439b91463a2c09c8a3b1606173c3298d07054608c2021c05722ae10f434785fd001a0e6c7ec80428d8f0aac1e5831f15ed10b64c689851ca22872021d017008626c44ee915f130d010e8ab8e1f2212080c00680430b1a45d496786ef1655010e8849157008610b230cd1b11f3a422c4db442d937e26548c3885c87371a3c2fe800d1fb2405c34785fd001a3f641cd8885121223244d889d91272261c4e189e112de17cc1e586690f2e1f3c05a86f9036a10b4221439b801a1a3c7ec85fd1c3e1a4c101839b0b32010a1cdc8a1128e25f450289bf132a27444928bef0be60f2c334842f0b2e166c6f7839b0d8e1862310c0f7204a40ec42b4043808626dc970896a81ef0b343104043979e17cc62580430cd2287420086c51a9623d445a887101ee259a625cd4b125d2f3e4c6893f179e25d25f7c94712fa281464789d08bfb1fbc2fe4bc993fe283428dcf9d1411015e21e900f001a2f241a782c70d1e139c3fd88890f2617c463891090a363134296805717ba069c0e281bb1a5600e402f8bef018a1634178838919ca27fc6258a0c99cb36743d88ce49b3b27644ee89c30cd220ba672ca0513a22abe3348ac280af00348078bc9155e276c4dc894112ee015c5064aaf801a1a3c1a78793155e31361a78d9d18992abe00687fb0d1e0d3c3c98889087a) (ReplayFast.packedGroup 6 0x1e403982cf161107ce559801082d71a6c1c240d3804616c4006868305aa323c0b58019059a2acc00885cf026e05dc0ba8dcd070e39140f98bbd03361bb432f844107a613646c280d313e2442c28240d39b0a034a298c53118850f4e6858ded1732308a0b5c00d00461a0c64782d50b623134685890f0dfa2e7c2d7844121da04c455785cf174230a424283d31d4a37b46e682c71b0a320c6918d8502d61d443cb8c4282d705ac56f8cc5136505ae4c4816b0a092abe5f78aaf20d9243e0068683189a342c16a8023121e01e409b8ba118522f3c20b83d31c3a37b41288dce979f0034011890f00f204dc0bb85cf1a4e361416a8683189a342c5d08c8f0b62196c32f8bcf0dda07e42c489131912034c855490f8d06323c5f78c551852003c487885898ab1a0c647801718a9323e26284c90cb5320e4f88f0b0a0931862538e2498ab17847828b48974305d40bb8d8a96132c241c34aaf8e26092c35a8859090a00f254ec28b050e1972487c28d05221972272c9d9174213922d7c2450da21aba011c00d05aa008c3ae860d0c1230cc09c8a850f5e162c70e807d08ea16ba3d7c13918c22a12011c00d0d062abc54e8ab3004601ec57b81f507e1008e011800d0d062a74166801905aa2abc1e08bef20c604dc62a84e7121e115c88482cd0d06196c32f86ed0326066c1c283890756299c6418a1b1c4e1eba641cd8522121f3a487ca9d155e0b54166800d0d062fbc62a84e7026e008c00c8c5b121e0e12298c53113c1316e6f68d651733017c6f54023953a0b3416a800d0d062abc31286fd173e09346c78c830cba1104357813120c607a435b86cb070a316c1c484d909ce2e644e0897f132e286c5038eb10556008a5cccb991a46323c61c85318a6227ba647cc3918852e669288db513c214c46c2910f0a092a760068683189a2e643838b2b0cb6162c2288a9c97330b54557800d0d062fbc0b983dd026e2e6488483c118aa46bc2c582cf00e6105c32d90490cbe2bd43768d8519121f3c8554c898d062e9c319821d0e421e3a5ccc2d5001a1a0c5cc917b1e912e660068b9917dd16be2d7825102aa157a641c4830e222ada638c4c3097e30fa120c241070931869198ce698b70b340068d0b18aa004492c8d6910e531566858e32989b13b42778c28973304dc30c807309de2e625f7cb490ca62ab432e4b99801a342c2c2858b1bda126c24285af1852054c16780b50e512abe006868305aa39d455784e717462e1487f8b98955f0b5473a800d0d0630cc5f7807d0e0e2bdc32d845100ee0b3468d81e903ea066c6d9838702620e2422086831012335c5ac876309b22abc625c9e313a62594503842f1756388a557d1091d4a2abc621478199122752102cea5040a13e427d842f0f01310e6c2910f0a0a27ba102c20513cd30ce305860d0c02245c45988a31f3a20e25f7c00d0d062e6400c82cd1566004409b8387121f066c48740f581ea063c0bc4b9985aa39d40068683173230a42768bef179e105c186858b0e1204c432e85af050e12a4250873e985300ec01e865e97df16042c2813716922e9620b803c973339d43108b990dfa2aec45d8ba5026245b45794bcf85aa387400686830cbe196c01d870919d213b412881371a1637b41c14a4788a2291a5e1c0130022107a5d1c60b0c1a107a5d0c97505562632536c9e313a629b44bf4b999cea18844398013002200f45bad0d3248d07ce32e81f303364aac83641598b4a420c53585a7100209140ac4b6592e22a865eb893a8db71b6c3b08d3f0db211f43e291a50b0d1b6e3b18aa715421b6c3e24b5b869e37c25a4c65f19d2196a595c4c3097e196a57bc65d098e197a539c58b02720de4438876294db281c4b2800b1291296e89889ca9477320c1bf491d84d6157a44cc4790955224605a855f059a01d2444c6050c0e01d2438c6050c0e01da42cc2cf16b521565d189c9186627fa429ce2f12dd212e95d89e2906b09bc1c24809854e0994137837e8f970064760478b8d96180c7df477f98c21bde86189fe8c7f1d4c3cf8b4912f105ae0b589888c43186409b8e751c8a01ca30cc07900f638d2006c00d008617343f68b7485b702e416d4613a22e276a201c86710b220d4430884b080622aa2fec89911ba2474404451b9122235448a8808883f00f401c852c86fb069c7a142d181ce0d444298ebc837b317496541ab87de49ca089c2a303d608c2063d2391359024e95989aa8087044c8ab809325aa010c06385b10356452c71041ab935a4ba44f1411381264b540068043018e173c2e585b10356044c8bc81bd11d645a43b68b0e837b0afc1a586891f8e1e4c28c8fea8227003402180c70b96173c0d582bf09ce044c7bd41ab8d1e2bac28c8f8e8127003402180c70b9616c40de81ab16ca1fbc04982d10b4a169c535928f09ae295434787c104de1d04376915722a6001c80289a485a3139c3e187bf181e29540a385890912005c00c841f05a236820d5d15706fa10b462881ab22a510b63478fd886fb31ec8a58e2a812706f48ab800d0086031c2e785cb0fde43c42fb868f14d615bc0498007207906f6021800d037a10b428d837d18ba31421bec68f06f9146e21681bd0086031c2d8800d0fde403c77e8c3b22f245ac587442d837a003402180c70b9e172c28d85fd008631440068047085a31ec621916b14b6))) (q (q (ReplayFast.packedGroup 6 0x28c2e689170019222633f8601169117362e985d10146173486390331ada226468388890df640f47d788fa91132224819489981462262569cf5315da369244cc5d30ba235b447d85d30ba21734863903315ca46747a9488991f615fe1958058864b0c9402c40a39112028c2bf92268e27182434387128aff003430487170ba217342bf48898b9a287c0518c7d113202bc444800115ce2db44cc89bf13722b4c615cd7b12d52db62e68a1f113222240518c7d015e0004475911d231619b419b8e4b12d92b9e2e680a318fa36440574ad39c964472444c889014522662e68a1f014631f444488991d5128be7d78a169133028c3048bad0e2e44748c58665234619740fb8a2e91131c5c3f58c2a8aff0a4c14782af1eea1ad2051c5d10e1a028c00692270fda1a0c0f5c289094505367ce8a028287276c60e89d8814717340f58ae501463fe42e6814303d62b9405180af029a3564569866d135e266c7d789d08147050c2e685b10afe2db40a185cd143e028c4f48b8b1389028e2bf81eb05820f842e681430002287c2e985d11566016418e8fc7014621641bf8387111201d47e785711d7e1b7c21a889881470f8450f828d050a23bc6c58ae701452ace88e88cb9c32272c3b3c67313fd15fe2e68143119507ae2e6814303d602bc96c857f22461664719457f8286000438685d10fd6128c144876683d7050c2e685b111962db42e68a1f0ba22acc2bf81ea956725c46da89b283d717340a188cb143e1c346b48059144e0b1c0f5907a9197277c0a6c9d513b6232c4e141438b9a053433e870d0c0219740fb85d10ba62fbc3b38b49156645b45d68a1f0b62462471d8763174e0b0417081430872362c4f689931f52251221cc439133938ee2e885cd0ba6053433e8601169246245598bad1d8110e621c89e09b0326cc673ccd1131105360a68ae50ba217346738d811406256c4e486791de1360650f8e0b1b0234dc88e4e0b93be26c44aa8341231536067268a16921f3e7450b457f802e0f8409c82cf0ece15fc05a414d8b9a287c2e985d1121e45b4673814d1b012b0656089708287011c2e6855b0ba617447f9818b0286052c02f814f216216248dd8e0a86bb0e2c73c414d87c21d9c0a682c703ee29a43058e3a829b287c21d835d014610f42cc8f3f2249028e023855b1fe6062c0a1814b029a42c4051838099cf1a14673443b93be26c46da896e8147028c70540538712014a20ac41508753fd603c807d1a5a18245f747338e660a143574fbf82de11e623c858a9f4f09445644f9187c61f9a7c7d06f235107c61f281f105920c6a5c0c2a317013dc694c89fe9ed301ec2418e389e8f28c4513897a8feb0f943fa4479897e105c78a413b80be11e4039813a9e8b070c7d34f438c021d8a79fce6923153cb60d187629ddb284c2fa8a049d8f182c30680749d7718d439f828511053ae67a791989d6705f42c0858508fa04ac55d92249d17072c7764b69958a2da43194e758aa2462a739cebf0e7d392e70c866d0cde180c3658f8112a539061a4831488c311042308f2c9c6b0a940e282329c6745bc92691229c57011c0884e259c3244720e0c607038218d270cc6670cda2722703c70d07c21f9a6f5cc1d223a19cc4e54de3854a08cc13a873e9b9f283460e8a049b930d4c82d4db5866e462a638c5cd00fa115467790d718e136ae18e918a9b3b1c3c3048d9d090a115c1578653051a227c39686ae9b3b18241028e13051e227a6c5c331231522be3f38cef115e182c5f74d819ce635a6735918a915f1f9c1f48cef052622ba6b2c60b0c1a01ca673c71b03da19746738660948f182c5238012923b01dc09c858b096e12fc33081f9054a1cfc13b891c85ab182c16a4d4d9422280c35c8a169a7f289c8c54d378ce619d44a94c5598aa26fa695c2c123820ea413383849a471f9c0b78f150b16105c7044cef8e3244da673c60b08ad33963f68a2299b71c145554cd787ca422266ac2c9153131c671c8eb318e243ba662c3331259326e2fd8f889913003c00980369907378c81e4c55935626541e18c5498c301147e04c55a5d626aa621cf8b088e1d5467649178d06245a389c7131e7d308e22b8b48981b2ae476081cd00c210da5e7c1ef069e34146c64b4d9656105c5a44115801a318408a4aafa1222c92102c7130d6903d600680d3155e01ec2e983e3026e485469687e91cea20cc00c860d059a2a641c0838709b2139c1c48c5b032a066c1d58c0901ea0d5c22b82f30cbe02b433f820513ba278460689d8906704dc1f185d300f201ec4198b0909da0b042c28c5b1c3a3d12557c0d3001a1a0c3f6857b1f22245e382906c921f006400884570e362d32272c4e512e922be22b866090cf1dec0c5437587c2407a16ac71908a2196a069c00d0046034c305860d0c120b5409b817707a50b5648782d5001a1a0c06986090c1a182c3af802306ea172c01d800f07b6344201dc60d0c1642cc01d8867116601d445788a31596326a1bac5e11c36335426284bb099204e41ba8661161238740f782a71fbe014439f490f85aa003434180d30c121834305875f0eba008c48b8139155e01f43848e1b016a15fc5e786610ca6243a5e7c5230a2e02ac17487928aff2e646f6857e922f1804306860b122e219c4598839114616646774ba194d637b2557c3f11611243e146885887a7) (ReplayFast.packedGroup 6 0x309c31a4373814617340a6837308770a640ac8ce10ca244ec1f38d072066003c2cc8f2a86e70a640ac8373143e35a21b9c159029a17340518d2d0e1e1f84328837308ae2e7a1b9c6090e1e1a1439684570d5e0abc181c19b03f10b56051908484a734b4387860907ce22ea0d2d13f11ce162a0acc14d0b9a028c12981591d721c542418ab722f645f42c58e1d026204e40318303111d05660d291990c320f8c0ac8f9084a705342e680a305320b5412943038c1e07f216ac2f907be2d0c31086fa84a7053405182530e2a120c55b917b06e6162c3af81391929094e12983e30b9a287c7988cd11ded094e0518ce10299069638a81a50fc1056609b8e4502b201cc353885882b3056436d41a589062adc8bd917d154e1ee412286b0829b0a642e680a3034a094c057814d132642b4163870b23320b5409b8c5b15c9053650f8253225a06944ef829913da26f4505844b1422285c49088e1113a053430a85fb0f3216643d887ad0b4616f41d086bf078e4bbc0f286f10ff21924423884d088e02f433d85e7064e140c18142d58582285c50889df0b3217348cc926b15c9094e14c81a5137a285c4ef85991bd2094c051829921a206944ef85cd07c6466448e814c84a70a640d289bd13be285c2cc91ff142106960d288af01460b542f1843b0b720a6450f85cd2316447418e825300f6134c4758c1d0cde2f2463289b7173625425e4c66f057e01ec05185e318ba3f1c8bd8cf310e22e6c7f580df12592e6e5e481c91c3a41549314a7d817e476a269c4d318562662269d18b066e25a44bc91cd0b323362129ca1f23160c748b78c5d238a0afc7e3825314fa38cc18991f50629094e1f3854f001e0f620d2c8af01460b542f1843b0b720a6450f85cd13de26fc5068b9b0e161f9c8c58c1d18ca134c1a08a05128e25f44b181a523b602fc43841a5857e33cc6a2917b04a6070c7e3830703492f2615f834720b6476c3ae8c7c97370a644df89ef087616e42e68d0707ce319426989471c6625f216ac43b053222bc2dc8a1f05aa479c2cc85cd0e0a028c3f383e720da45bc62e8d9d03ea45ec699924c90af183459242d5853216e450f85cd014626fc38291e70fce0f9c68382d523160d0c19b8341128e25f44b18e551b221e1221dc299115e16e450f80a313aa26c421d85e31322462c1a18337068224e44b78955057e215a4c8cc5d13c1215e0e48dc923a602fc42b443b93621c146ab8939132210ec7058e551682037c85949918d0a382a457c5b905f20a6450f85cd014642b41ef82c70e161bec4198137070e066c6d588ee8b730a642dc800113223fe450f925309b62f245cd916f19de260c2cc88af0d6e49fc27b924d2346108c0e4863a99df334463f8c89999e26025cdcd6d13c1264650f89911b012b9609b83e3070126462dc8a1f05320004051925315ca2e6c4ca8983132231fc3cc8bd112ce0b04644918b1b1637245164c898eba3c7c30391b29737287c14c85b90002494c57285cd0146016418e8a270662468c7e38749058237244198c890c821d7423a8ef095cb2b942bf899513223e744c64ae5937e3e644dd45bd8f3233643d685bd07422e6a2dcca1f0b9a028c2dc8cef0e0a1f9c1f4918b223a1994691875d189a19740f492748b73287c2dc8d80923b19f47ba45b981461c143f383e30532287c2e692531f52199483682d50b722b9473c45b99fe616e448e8f999f3a26da48ec7990b9a1c1405187e707c6199483682d519a231fc4c68bd10cea259c4a68d911f3201dc48e8df49fe7281433989d09f53287c88e4f7585aa2b963008d0b1572070c62645b9937633444c84299853216e405191f8853316e42e680a31eea2b9454f8a9505313dd654f8a9525592b962dc80a315ca134c80945978b2e201a778c7631de2162a726c26704a116e672685b920fa02ba79fd215255d3bc609c88709d5307241a982ee8b7316e44ea89890ba626ca2dcca1f0b7139e651380588b73494c02c8ae5144d112e22585b89c9b028c6944a7d801e14dc53e4e33857e38ca720c1ef043d38ce0718e408b7316e47534e07815a1a7a6c8c60d03d22bda573c9cf085e280a2e6c0a30b9a003438d8aaa915f31244df45cd8b9a26f457389df142e166405188af07c237a25b6c5450bdd17362e680a316da2b9c6c8871724fa3fe46d187e11c0e3584719854713b626c44c389d91c97199c80a4e3b8a8e2672719cd910e2e17345b68ae7014649f47fc8da31ac21f846b48e078c123fd439691489b232b9c5b680a31cee1c3493e8e071b2135a66b488ea9c0f17345b68ae71ff21c346d182931cee367488e8c5d201a19cc5024d9d8c024072673c1c505e92db62e680a307c21c3493e8da31366287c67345cd814614042e68b6d1c0e02ba0a6ca17029a28425b6c5010b9a2b9c50f80a316da1c3493e8d9191d6447433689af19a226126b6c9950afe26fa5e4cbc91ad330748c5898d065626da63ed1390b092db60518e06915f1c343f3489994ce071c03145cd95ce140450f807900fa028c80f83750e360f9414988990b9a2db48b788af13be285c6a68c4896db01e403e8d9d1fe922be88e8665115d28b61958a2c95cf028c3868a8a94fb0afc1898a7d06350e361c687f89133005c30585d10cc51e9e3d380fc8ba70cac66f45d189da105c71c45cd8c023ef2051c5d10ba6)) (q (ReplayFast.packedGroup 6 0xb145b1834b0aba0bc44758f290779157e341860100be157c078872110c310dc319455f8fde1a0c3008c29058a1d8c277871b0b52223c3f68e5b208a02a4052809f09b2190c45d88eb031a43ec0ab83ab11ce0bcc1a58861254e157a475c35710ce38aa473c5a9031a055c173855d1e0d157e4f8855f129122ee447807b08ad22be03e82a6911303c43838888911f1a0c3008c2909d63422430c9831912265242fc7710f9d216630086830c661c243838f811a8a103c21a80130cbe011c03181f916c60d2c15f877b10b2157446380ef02ee2c1a42cc0e310b10626071818910b3030c088484d8e5e1c847c048438cba1cfc54e81f890671a3c57547ff8b6e262a2dcca4d245e1f3a2d1c79f0f4227da120c2cd0481165e91a806285b703443bb853d19d506d650389e3036a30bc50c41b588f2278c50385b905b606cc0d681b512ca206c4f1892911d2229478584dd1db627f42d18559129202e4646859b0b2d0b6e50389e308f216e43ff8ac3175619a44b28a0f10361d6478584dd13fa03d42d189ad0ab2252464882db063a0e5c6038a1a903713ec27b80b90b3225241fe8a1a8fff1d542fa84f7142a16342cc900b14351f6652c89fc8f5f039c89a47a78396018a3a7c1931d3d1cc63b084e9257a0bba38dcdb913f6163c4f046fb92ea3b8c4f946f18d0e1e3a370c6090db71a1c5e746d596561222219c1750bb5000e3ff884309b63bcc2828d55000610ca2f0c75f0ec210822edc5db00361782353c7c1095216aa33dc5d50a4918ae328862b09f1194626e84db13c919263cd8c488c5736e42c789fa8bc70a9c142828906fd1736047807d05163afc39d408f897a023a2dec4dd13f916e62a289e28b47168c7eb800c8b470d3c2d180d313820d544bf89970556278c1ac89491d9e26b22d1c35506b215f64fe897f12923b8c4f1456d8e9e278a2afc5011cb629fa281c6030daa18e40e581c3207e126c031447f936614d44d8447993c63a4c503447595ce277a22dc3291289112e0e58634883f371429b8ad287631a047c043798d7e1b04405437387be1f921b7c013001e0044430436792a20d1449a42d58e361f8214cc4230cca18ea129c60116650696386915883332f5c49a40a389b61e9a00dc0a30036336c00641598026308a0a6c687188d04ee8f09288815f105c22b402b801e3c5471c800f0276122200dc01b13be02bc50b85990056367a057c0a3210a028c54a801b015e17340519199083e2a7a040ce8f06cd00ae00d85cd029a02040158cf11d7100ae040814d015e00ac0cc4081829a006c05785cd02b23ae438a848316062d0c55b813102720dec040888e82b3006c50181591421066600d80af09ce173405181a52331056600d89df121e053600d85cd01461fac79f401b815e139c051814d04a6006c2be8da30332056414c8ae324323432158c6e10e7d0a66051857d1b46139c22582b10bc601ec2e684bf089e12e471c85810b1641348df8e1d177204bc5ac873f0c760a9c112821b062d056600d80a3015e05342be8da30332094c273844b05620a6457180e702b10a662be8da309ce112c158807b097e0a62158c07b09ce115463884750561066605180af029a0b5400dc14d0146217c0a6801b19e202bc00d8253029a00ae01584e7014629cc065847f06e503c6300867d0cb5006e0a680af00361c542418b0316862adc098813906f601dc040cabb14bd00ae3858da28037053438580af0146139c1b7852515c6053403d8081005603c4084810d0a5e094c6d187e100360b343b1819905e634fa00dc077231e11fc1d8858b09aa006a1b7c253029a02bc27380a3098e12fc2278da30b160de41b783731cee1d8c0cc8a292315020605784e704a6028c67e814d00f6173422a8719148e02041b9c5cd014601dc5428e1d04a237d45d0855e85ab15f48ca8da285333e3471c425381462a540a641598ac248a20a6c253029a028c2e680af09ce0a640ac8f4f05aa3382129c14d0146173405784e7053205647a78d2d0c12094c3288e77238634fa16ac65102e64b8a0acc2d5029b028c2e680af09ce0a640ac841f1b461f9422d85e30e420dcc0778ae316d202bc05185cd09ce0a641b980ef0a4e107c22d814d02b239dc4c885611c6638944188cde86e702bc05185cd09ce0a6473b8373014602bc2e684e70532107c0a687e51b46116c0ac8e770e42178c5b488eb223a199c95a8a0488b7028c05785cd09ce0a64868841f89ce05cc0b7847915c50dce57a80e51b150a660078bc282b302bc27385cd01461ebc0ac814d1786069609b883300323c520acc3e3229e004c20f414d81462a7a057c0a3029a056414c80af0e1e1f8421d814d02b2028c14c80af1352277c2e689bd145e18244de8253132634b48cc816f02d2194438789a913da069423e845b06e625ea22dd1c31c7a239c828880102ae030c5b74373932626f487a860914620acc40d81d71f790a660ac814d01460a641b9871516861f84328843b08961d743ec873108b6376a225c4830e2a3da4528858b1c3a04bc55d90388877120c304844d0ada384c495865c86e7028c2e6814d087605341b986030532056450f80a324a6112c2f188eb19c219442818983183e47cc4b589510d963e02281d18b063a289c1958fc70c55134e6688994889705340ac83730c061734387867d0d96) (ReplayFast.packedGroup 6 0x2c405b812509ee1d6478c823906d128a6289864b065202840118af08653139c341832891d70284667464b980e3394224910f0142144c32585bb2151192e6038ce50892443c0508df70a2711246038ce51eb2028401180f51cb6144c820864b0f5a216650d85b713f5192e17085b7031111263418f590a5e028442c8449136227547ff8c671271112634180a11eb2339442c852f089227044f88fff0c95144e3418b9f0c12144c6854449804602847ac8c0710b214bc22489e71ff203d474b8f4a88931a0c01180a11eb2301c42c88eb0f2e14bc7ff8449145210bc4db8c67127d28a64d78c67126d11267ff84f709fe1d2c26e80ad0fa20f042248e21057e2c1c6c68c0919322f14557444987820b0407a82f105e604441d48d8d0892073a475c52f137e27bc7ff8c67128d21660118c07014221644f0817b17cd2166280802319ca21643b78683004602847ac852f11d62bc45cf84411452333c75389b09453268c4cd8adb133923ae34187970142008c60387b107123d642978a2905820bc405680c3017e30cc5178c4511d528be5cf86fd1b1e2e9462f4a298a0215747ac44498c1a07d468284488c4f189c4a348bb8ede1432325cc671291189e4df8a29132914663068d651d8e01dc83642319c92286a050c2310696301c67282bf0d062d8c2c680230e3614642ac877d0c4e2f3c851864b014242ca3bec75d09da31340fa8e9e8c4f1c6c07a82bf06962d8c94b8109062e2c1c31381f71c61189e38d80f5057e0d2c2c68317160e07dc5fc85848a3308c41a58c070e3603d467282bf0d062d8c2c680231a92189c32588bb0efa14642e78d93062d22ee2c6823106960afc603871b01ea3524313858481372c9404d8aae8efb0afc1a58e1b17f2302458381f5256e005c707464ba14616142c48519098210ca118c0230d061df41aa8c07148e1c6c27380f504623174194cb9f08a622ea118c77d06aa301c3418a47145e1c6c07a926d056639fc0d4855f1fb201142c68947137e286c194877115be1f3c2d886ed16ee301c3418231205619841518c3308aa3e843254a478efa0d546038e7f0e3603d49368a2f148e293650d910f1669291e3be8e7f06aa301c38d80f524da06a42cc878113c528be63f89949453286c887904315bd289e50d859913c526462d88cda923b26544fd82db13dd1ede305840f1f6d1df62c685ef08c21fbc84645ef8b1a006c3f6877d0e35133e3db8461041614bc603831d004605ac96a86831ffe133c4db89b1132226d2267c4cf126224744a444cf83ba0f5e4c385ef13c507762af84cf13fa2344446898b13e624444d08959138e1dc41598677085e13dc59181d907ae11b478c81dd1e71133e26e8185099e16dc2f444cf88f213da230c7b70046133c38d9041121e11844e08ccf0f5a26b435b82e10c121bf468586af049a4352230c71b00461a0c7ff8461126a26dc4d889b50a92264626e8c53135d11863418fff08c224c448eccbf127911863418fff1c0a1c6c011818508c2261c3ff85490bd1118623085ef997e275a230c1850a9232fc56f89f312b217bc2d88549030a271c01f8677085e13dc23484d908c1243e4df8995143632fc4fd44cf8d06008c3db8fff1186139c07a88bb2212317449288a111ca251c4b189bf132a278450d8a0513563bb42a4832903b21dc4159875b0c860f5c78c81dd148627440bd84cf1ee522ee3418b9f0c12385c684803c911f387c27b47b78f6e03d4011816b2082396c45d888f13e22b7c4c4488f80461edc07a816b117641044878b1f130e26344ca888f1309243e0118a1b13c611e418248eb93b234d44ee48bb937e26dc4d889b3135e223e217830482d70b043f78f6f075a1f0452a91e1029205aa3dbc7b70ba24b5442187510f02136c7fc47b780461edc1ab8c07111e216450d488f9ff2452c2af8b168f6f008c341855d04163fe42af87b708822e7c8848b1718951ede2af87b71c222c5c42cc479220d21364f38957138a3c0c7f448439e16006c2e847b793a2251c4ca8ced13dd1b5e2178f4a8ca30e141bf816f1fc903e622b8b9d00fa03e22e8c8eb0ca227522afcf09249e48ba21cce5113290b867138a1a831327cc4fd86b913ed05ee4e8842f140905662fa8fe88223262c1e589b481f31c1c13840238046070c34180190c022ae2011c6010d06157c0118b6306960afc5e780f91d323674229840f08a207dc2ae80470c6605640c48b5881f30b842af872110b1008e2af811108a6157c088840f1a020b8430086830c661c846ce81f90d6e1fbc3f6844101f23d641ab8e1b02f6008c4478439132a210c4f74439a00210e20bdcea51b0a223c45d89b3131232fc4f241118c021a0c078884d0f6d03e617086830abe15743c48ea50fda1fbc00b86011a0218cc3db804716b21b7c39080c30dae36740fc80791c3603e4088817b0ba21c6c72d85e891d719446ca42e18abe18043419201188e1e3c3db840f08322e9c170876291cf24ec63389b2917736f44c589d7138e24f43288cec911f274c4cb89f11e1633b44a4484393a2251c96289e08c87493c591455f8c021a0c61482c50c86223c2af92010f6e2e7422b884303f22bda421ca9d17651ede3008fb501e1157e44786010d0630a416286431a8a1fbc3b1809f014a157c5ac80630c66127c45d88430e0e1c2422b87b69177)))) (q (q (ReplayFast.packedGroup 6 0x1a7432d403d96de1bf4342803d0e76182480486ac807b1a1437e86090fe21b3435786ad1552196c59581e9082e00f4593806112560b3c3b190d508ad2c9e34287f10d9a182437e86af0d5a2aa432d81e9175a2cac0158b7303ae2d0c4cb8a1913820cac0148063164e28e44d64b73882e00f4304805f00ba049c817892b189a169c5b98585059e37325b7c6cb140e286441189d296d31bf402f86cf0e7e125c47d412b825616225a1c1ef0d0a2aa2599c7090e0e00aa577c5c313f52aa63048f6c954b1f1c72d8e64920f24ec4ab89c513aa002c4f348fb8c12317a459ca171ef22862455c5911fa5228e1a48ebc911314bc8c5486b8dba2d2a314c0090c5233ca41cc9c1003626d2062ce41018a07bc51a8aad02e60c5c22990e8904719cc57a400f8bae175400747d59b361a347208601179e0b1c390875f1dea0b244cc868d0c6a18cc0e3840f082240fc51a800d137626e44da86ef0eda16dc5524301806200cc18088b885071f3414187d08fa70f9c01545dfa32a1f8c26487e48a6f01f41f8449f885e24da20fc34b05e104ee3f7813a84d72aa4319413b84d603d409d426b875a1f043e184a906d60b0400a826b1862018c7c1809d20c109ae02e815300b504ee1d687c10f8612a41b582c110d609ac031813b02a6065402d440387820dbe3ea87470fa50dae16083ad0f821f0c56a8b010dd205248f081c318b106ae4e2893713860dac4c24123830a32c201bc5b71e41004e33a8b82801f003c6d28027233219bc01b40118da6180c738400f804e466447d82031686004c008800f024622ac6da841e8247009c8cc88fb16863342029c3ad257100de5a1911c8057009c8cc8b431665009e92e80110026003c459802b0d06003409180371072241c0138f310eea1a3c6d288fb00a6228c3f781ab0b1a3dbc46d8822835713745a18c5280a71374029402b805606ac091402b8022004c00780271e6200f429b801b001a034c85e8661173e197c64191790ee21bb43ae8aef005506ae0098011001e00dc0d5883880a710bc5a1859509ed00de0088013001e009c798803d006e2224344890700a63d4c733849f0f2a0dbc20185fb1b4a19c428986ed1dfd100e01380130022003c3f68402893f0044009800f116600f4444800d0246014c7a98689006e009c733849f1a0e165426e8b4318d5127e34487ef0dba177c21b849f00c217aa2efc63b0f1e0b9c3e040538022004c007803d1112003409188b300a616342ca88a30fde4b92029c0110026003c459803d1112003409184dd004e3cc434488fb1686177c45187ef0dba13dc211863b034e014c3e045df8022004c007803d11120034091879b17a223ea0d5c8b309ba2d0c6ba403b8d062e7a013c8fb1b8a14dc5658f530026004400788b3004e42f401d87ef194a341a01dc0110026003c459802703560d3c6e2853715963d4c5b48ee7017223ec19a803b218e2dbc00680110026003c4598da51b8a14dc5658f53007a497440c8f010d1230342ef91ac96df36947a98ee70022004c00788b3017200f444488391032497201dc0110026003c459802716d23b9c6e2853715963d4c01e8b6f0d062dd43af803b06360fbc5ec858d1edd2dbe0088013001e22cc5b780b9168631125b7c00d02460044009800f2189009e6e2853715963d4c47d8b691dce004c008800f0fda41740138ecf10452da60098011001e0d440d5801b122e1fb409189071dfa497445990c707b316cc45f41ab8026004400783d9058e06aa5a4c31f1ff92d0e0088013001e22cc2a2925c966723ec0098011001e462c6688341066e107c45548138dba204a593c05d048a414a57ac551223911862308ae586aa08e2571c90f001a034c9658fb9121e034c965846100192b6e1ac8d988c4f189c4f74ad3857e416a289c4a30a2609c2070c0e501c207cc01c47698cb61d743b48ba294e725b45988559126e29fc00d8a72955f323c5a481750a5129fe4e9896d126e3e8c0698a739dc6271a433c23901420d2c267416986ae0afc65e8ebd02d2219a52fc687057e39545938bce94a32ec44fb4a478c023ed474c40c5946a114c0f786810c022bdc720902918520b245de9027018928be4cb89f113c60dac4a44a29869e36da450c05102aa183c45048eb80a205543078639114312942088ddd00c5209e488801b12511cde3cd87368f6716ec2d98737932e006c4c5464b9d32114c300867f195a064c10e8c0c88931eac11c8355069611242d88cdb08c1144e26b8061054d112622480a10c96144c4e081850bd2154c4e945138a260284011801b0fda1cdc4f289f3202234d44fb47378d06028469c852f0e0a1fb46d686b71d6d144e289864b84720d5c22489490d0634e4011893f0f56028469a873712860b045b58b9f14ee106489e4513889208e41a5853d0a2627044c1801b0eee034467589b48a2714f40508c66889308e41a583550f561f1c230438f8c12342a194c9b713e632fc4c642398142339460384490a2608e442c90a90b6e26d447589a08473008c0508ce5180e144c32583290472442417089c114361ecc4d642398c960ca434180a1180e008c2898f5908923ffc9788a29140a27440bd8a13047226ac4df852f061233fa11cc8e5124a16fc2e0852f0dea290c11c84fe871b0e3c1c64239904e251c4d58bd311ca22848a585630a5e) (q (ReplayFast.packedGroup 6 0x4347488c6e81d31efc36686e500a229540a487ef0f1e04341678e9103ba1e3414a855c807303a401c492d9d423ad43b78b64860f3a6c96e42958dca29ac2e686cd0b1a1adc3f7872305290b3e163838107ba0e147ef83071666068c32e42958a5e1764973814f852a186c167814e8c3725444a5894f1e3a24b22ecca731385053e0a78464859f1d542fa82cf13b911964b9892f07db16dc5dc414f8cee357a086c1dd0fde1e3c3df8a55029e05243728a6b0b9a1b342c6810d06b50b3e1678979129605644b642cf9da22f5c4a18159126d0a561f689e2821b1e34297878f0ab20434232875f0ec20a5487f82cf1f6e01cc22884a30dda1c145998e5b1b0a17640bc83c11096168c3eb446588ca0064305876308323eda232c4650c361d743068c7500e5186e3b184f11f6d0a563af8cd308ca3a7c32d8295011907763f7878d0f1e0c743df86e514d617343668a550d6e0d2c09d872f106e31ec0ee4329a126269c3d489f683bb14bc2c6886703ba349415491e1034e0ca44d682b3132d0ca642a8d630c360ca20eec5bd050213744da81dd127916f62de89e29a4b455c6b191790eb5348e3cf918c9a1b32fc4fa4a799ece27ca3dfc7ef0f7e1f040aa8a79250e018a53cc7ef02aa018425085eb154e1cbc1db45cd8fde1a2436e85cd0f1e1efc3e0815504de018c25284a114f208942f545cd8dba1a243f787bf1c8649ba047c08f0b9a18d24afc95f0d72256a24fc49f127121de16188768c5b0d4c31646a78d4e1f0a54ccd3b1a4a35c4015427392e239ec2dd801b12fd00460088272833b067454c4d099a36307a129c45304a522a60c288a89a0f006430392b084d710d431c40df81be10fc135807299fb05dc2ed4cfb876a2c02677c68d188d33b672d88be99c31efc75587c08b9b173413682a699b3180467d4cbd983e29a2658c2a70e7d325616182c500e5322e385802a9913030c641c34905e11e0e00d85aa8dd337ec3c1450386d61b4c7ad8ad50012055428140c1818201ca225c6e9089531f65df85ea98f71c8c2ae4c718c023b045238c0d08a2462262dc601183e13a49584c4d8b6e275a625c52f1a7a111c4e14be58992176a5cec955130e483c60b4b3d93ae27544ed8a5913852a8e344920091d716dc65a47a78f4e0bba448cc1f0ec521de16082c5207e1044039440d8c061b2c75142738c061b4c56a87bf02aa018c13988eb08191b663438fd880231b643df8aa3094a00422abc891016a06842a0c2cf00e5119622b8b9d1679042e2a0846510ee2d6c1a68949069e286418e8a0713a6155c0854b5b83de1a146c690a302e634145f290b30c1a198407680df173a01146f181d3045d21de2a0846503de1a141a38e55203208e46828a19216603b406f89f11292355c4e0454183de1a143058541068e0afc68290188a831a140f7860b0cbe114c4f889d3140e25fc4e08541143214fc62545418d0a07bc305865d1666281c2a083dd135a2d0c8078a1b05c221da2a0c9c112fe1a140f7860b0cbe114c4f889d30cba2ccc62489490a82312c5ad900f18f5312e8728a1898930d3479147cb95ee197c74f91890f95202e38087030055200e335880b10063ec2619cc1f1e8514de03d853698570b041c24c298e361eb2611c4dd13c114ae3ae86af09861aca07bc7111bcd027616080f7013a18243b18c1f075e09341cc82f1069614aa07bc2c100fa092c1bf829718460bd461380f70ec6073c5c1860f00c2396407a8486984f1d7427484e7093b1abc35a849d090d308e160839901690276160809d18460bba04ec2c1069614ac34d824d05ea307c3b1860f00e6491404e8381184e00ac5628076984f01ec1f885d51a76248e3c485268a570dfc1c28ba502de248c01585d50e2a34ec3c485270a561d7425f86b498471a6c17883990709307e27584e900e5301e3f087e31aba05dc0154be78a0a142c2d98e0097bb0f6c7f74bd397a227021f9c07b07e52f262c789fc978b0b6c4fe4a4f949e428a5e1ccbf130d2a9e07a85a90fde2a9a5dccc6712d52e961c2837f02de0fc2553c0f50b1a16a409d8aa707ae1a3c5d28c6e976726cc4c18fad12692e9607a83fd0b510f5e8078723174a0f5c4d84ba58e463e948078ba512d626d47718934974b2ee45d28cbf15be1d445d94bb99316259c77089308df71bec49f4a9989e22a625d9c97317ae24f25d2c9fd09ba44ba5d1c3e307c200aa579c5d700552a9e07a85a9154e275c2db85b313c61c8c4ea4aa78b6203d42d48aa70fc21f9414b83e3152a00aa553c0f50b5204ec72d8aa713fa25fc7d28ee312912a9e07a85a9027616342db8a859cb625cc4e38545150a3bf46cd893d23ca2dd2542c9c70a8a26d408883fd127a02e46f783890f821b74645832882fb05f454280728f170e7c17f462b8ba23a943159256894f0afc1a58feb00f205cc0fd8c0882133f1c15f9191084a3fac0848bdc884b18045d38635094e3f0a058c4dd0a9a059427b842b016e02c4212472989da2bca1d7c24d075d13be3018cf10d961e2c2d786ad0d5e00ac8768df909de2a1455381530e512e866cf8a16973748240154b8384ea073a03ac68100e907a6304849d205e07a25bbc5b713a52dd650385b713e52dce782866300ee194a5b7c4ef09da01ca593c5610a4d01de0bb8d6a80eb180482d407380e601dc03a802a83d3) (ReplayFast.packedGroup 6 0x487a02bc959131627d44fe89b500ae25ca1fec3d100861a0c34787590ba21c8c2de84650a320ff427a84dd1316078460b89b489eb0ff4021868307a214642e887230d1e26c42de875917390ff6021868307a2142c2e684e50d1e174439185bd0e9619943f78efd07fa04341a5813b10d2069c27a89d70adb26c401b899c87fb0f44021850b0b9a139434784650eaa19940d98ac300861a3c1e887ef0ba23bf41fe87230b7a1d2c4eb856593620b4c70f85b7030a47bc7b7858d0bd114664fa84dd13b5142e4e384dd138513964f984dd13b111964ac84dd12a90ff649c84dd1279068690e89e28167010c341868f0b9a02cc3919157034225d44ad898d136e27fc4798a068343010c34180b30e46068416ec98f1372283c021868307a234320d0c0430d1e1a0c059872305b20b740d0895121c6351a0d0c0b30e460b74021868f0d060b641fe89970342010c34783d113161fbc7b7858d1ae638ba1fec0430d1e397c34180b30e46455c2e683fd08f2487a1fec2ab07962a041e880430d1e2e444ac42dd87a225fc4b98967197e25aa16cc96d12a626bc4c289cb13a6015e155832100ad06864c18967129a398c4c040b380861a0c1e885d124ae010c16e80fb0d061a3c2e681a1118a22044e4896d12a624144d7898513960aac1908d47086206cc5f68e8905b202cc40141a180863a9434185cd23961fbc0d08f6f0b1a3a941e886d68343010c341868f0b9a401c0d083d507ae4a7445f8ac113650f5e7b889a283bb07744f343d587aa27220d0c1a113b10f4602183bb8d06003216ec0430d1e0d6c3f785f8836f27f44ac893d1342262c1e889f4834325bc4d882dd12a904364b984dd12dd03a6483897080871fbc3c6878f03421efc074908d1ede1b342e68043036e15641a88843021a25fc50389ad1382398c4b241b78aba17343918c3a80871fbc3c681a10f7e03a48468f6f0d9a1adc2e687c7008615647d192e70c3606dc49a896b13623b944cc41b78c3619dc5fe82dd12dd010e02187ef0f1e0c7407487c3071242340d087bf0d9a173431f87c71ede1adc7148351060e36141dd81b707ab25b44cd89531cc626ba1ddc4650bea083c4d341b7836e3fa43c042dd9cc62672021c7c70fde1e340d087bf14aa03a43e18147211a3dbc37186cd0b9a157c7488e8724f61f1c2ae861b05ba0a0402184e70b12161426084890b9e182c5a642dd85ba24d44b5800b13610b761e28969133a3b8c49941dd92e207744ab4281936a0f144d041dd9d06267a0dbcb1712ad06860db84d90f7e29543f780e90f863dbc7f881a10abe1b341fe908d028e0e2437181dd0b7a0a041dd8565136a25cc6f7893c85031fbc0748f6f211a1efc52a87c31fe206842af81b70d9a1b8c0a384d903ba45e42de874b0fa102ae055807284170f546b241dd808616242c284c10912182c6b341b78f7e1fbc07487c31ede3fc40d0855f0d9a45e41fe908d1e760e242e681dd036e1dc495f846509ca17d44dd89431ec227720dbc983036e26020eec56d12fd06863f780e9211a3dbc7f887bf0d9a1f1c3918843021b006c3f785df0b9a053c0d087051ac643e479d851881d31efc37287ef01d21c9408687230fc61f840d082890bb60a9c5538ff10bbd04363df86e514d61fbc140810d154e3fc41fe82dc821b17343df86cd0dca29ac14080e900a2082c08681dd07ae142a28cc3290eb5142e8828d630ba2142c4fe8fdd1429142e6b185d10b461d6a1ebc2a90bc63cea086c10d04171efc3728a6b05021744074872514aa054c0a4858d0fde288c10588671d4a0a9c1438a9d0cc21d743af860b0a3211040558c75019a24b428583d688cb3be44ba43d792e22a844ea42818fde1e342ac81dd0f7e1b94535858d0afa119414083d688cb1fbc3c6855903ba1e3c07487bf0dca0a9c1ad807d00f20a240868d111d8e2a72140c58d077503a63df86e514d617342c687ef0f1e1e3429781dd01d20ff4553834f05020b741eb83bb12fe278c2de847910350eee3f785b7150a275a16ec5d11cb636145528a2e85031efc36686e514d617340748aa7065207743f7878f069e3cec3e3872305ba210c0a781a10e0a358c87c875a83431f8c0bb87e0829f00ac2ed870d155503a63f7814f05ba1c8c07481dd0f1a14bc3c787bf0dca1b340288a550d6e15741a884a30e1a00ac39185cd0e3e29ac3f781a113b64b444ec41a1a1f21f1c421858d03421f941f1828109ee2f1c0ad41a18b6205dc0d0828085bb378454a4281a1f221341dd88bf253906860a48b6107020684128414f8f7e1b342e680e903ba1fbc3c6852f0dca29ac2c686b7021a455c42a814f0ab2174472d884b0e3e0a042d185d9055611941e582dc8bb3400c4c744659ac61f5c71f84f7085e296a0a7c35b0f1d04363df86cd0b9a07743f7878d0dca29540a48a6b00a2163435b8e91021a45ac536410d8a5e043426c87590b7a0a54232861b029e4b7c4e54465858e0e041c28a6903463f7a086c52f14da0434163838107820a542ec85b708c917664fa89c7143a275a232c46513b6348c4ee446594fe287423282cf97ae250214ac6fb13b1043696e8007134a266c50e899c81d307743f7878d0a5e1e3c3df8a5502921b9453585cd0d9a01442c6810d1d220b3c074874d052a1c8c53692dd0bb2186c23282ad133a002c49942958fde))) (q (q (ReplayFast.packedGroup 6 0x28944de43d180360be41ef8bb707a117be4f0879b13ad009e4fd85b313dd003e0079133004d178e702893512a20cb44c145d993c248b44ce412f825e01ca0d4c1a91c2226aa2e6ce4521b22ada2a0cb13059b0b342a045c781be3faa2e1c0e706a2011c3118169226916d633f8e91206a19fc300883718e23ab43e544278032114c52342d186a2039c168876116fa307a168c3510ab23b1451b8455084e05dc2da875f05a1109e64c84268b6b156451b84551d8a05dc1688aad05920b2c5b945a397de2bdc64783112195159619f8ec8884f3c142918bbc87df05dc5f741a1834224c44b38335130507b63d98988837b0d647eb40d3837a0d6400686870036034c2b281ed0b46109c5a083ef0ebe36320f6c68700fa07b481586610c161b6422b45a38036034c00681bd001611cc36c90ab1b0a388462e910e8acb06f4006801b01a6002c23986ed0e122ccc21385650afb139c2ac80e5110d15966c285b92155109e1ac8687003607bc19c80e31892293c5fc8fbe83a71a1c1a78cd5008a109c5e0826d03a5155632e82210e8506f628c800b0036034c0de451995ca0032059c2c3016514461a78fd68a17114c70444f58b7617b2239c4730036002c884449f93761e7c4e0447380160b62238c3590de10b563f28b3905aa0ff61f1802a85b338b416c8a1283ff0a4c0ff43ed8d1234e2162c2c5183e1d841a883ed171e011a1f6c55909d60d443d741ab8d1a06aa1ebcdb917a10b1616284e709b2002c1eb871b20820fb44d88bd113c10fb600583d70e3636a400583d70e3641045e8819887af1c6c497897312de25fc2a483ec87ab387c5eb84f7093e24fa1e8c38720ce0dfa19cc7610eba1b6a16fc2df126a331449742df85be0ce419a895085bf25ac19f894a858b002c60f84e7058a1fb41be913b229e0f442888b6b05bd0f463c68fd10f210df62ea8a9286470e8405842d98f4a27ea0ccc19913610b1616c85d505890b7e38d8329249a315216cc2d905890b764d88935190225aa16cc5d7244e00aa124cc1f0492309a162c7ed0fc90a7638a871700550a5689d8455187d081e6fe924c8083307c343891b008107765e489e2836f1a347e0835515a506ae30385548343081c191896a82d71a347ec8c608277033416f40e98b6a159a059c2bf058a3c147db405788e611c2021c9c10ede26ca00fc609113e1c3c69881770bb6177c5f184c5187d002e00583d100861a0c02b8723003e04ec4f189d713b626c44ce8c4d0f421db45a3401f8fde007c02b8efd0e46002c1e880430d061a3c2e689d713c624e44b7916b0ac9015e00583d100861a0c59e401f80ae007c00580430d1e17343f789d9138625544c389b10be63e2c4ea8723194e214c4f1401f803e015e02186830016276a00fc01f0276002c021868f0b9a27644e18955130e24e44ce920f0be61dd41968f8b1646275439181a0803f002c02186830d1e199400f89c312aa276c49c896f18e6483c19c8cc2803f002c2e689d880170ff402186830d1e1734005801f00ae02cc07482950bde387c0d540e98016010c3f781a501d2193c54a87d281d3002c3f78057003e1c8c1fe80430d061a3c2e685b10aba2cbc16e80e88167015c00f800b0e46010c341868f0b9a1fbc0b58e1f0aba03a43c8835b06e616c43bf405780161c8c021868f0b9a1fbc0db816b00ae02cc2d8864f152a0f8c0a741b7803e002c39183fd00861a0c34785cd0fde06dc16c829d03b90b661e880430d0617343f785f11ac617dc36686ff1d3a1ab214ed29d053a1bb43f085b11ef90a763328a48852b1c8c02186830d1e19942e680b30b622aac5b586ed1ac60774524929c836f007c005872307fa010c341868f0b9a17bc0db8ea50357314c1eb401f80161c8c02186830d1e17344a989af139627143b9801f0356266c1ea81b711b626120dbc7ef165a42341ab872307a2010c34782bf034a1ef41538ce109421d04385814f1e1e38ca0d5c0430e4627141e889c70d1e17343f7816b0b6602cc02bc37306a20b1c1ef831502ea429200fc0430b9a002c39183d1138e1a3c49b801f02d63b8c4b6401f808627141e889c707fa1a3c2e687ef07aa15742d98b2f0355002e1e8800b135e271c00f89371c3e2ddc454401f81f6010c1e8800b138e274c3d08683139617344e489af120a1a3c4a9888107fa19943f78b770b1e015c0b582d912da3bf40d989c51d4a13dc2e38eef0862007c05e8f10803f0ccc42388490ff2201414e801e80af26bc4e5876d1e42266a005c3d10fde002c09d8057052a27f41408e61036e329c183cb1713c906de1e8813b00861a0c4fa868f12b210bc0db834b06fa21a214ac00b08ca015e2e689b7140e173409d89a307a227cc021868313fe1db401b400b87a217343f78057060e3bf414a87ef00ae0c1c77e83d100861a3c232895912e6002c49e44658b1e35ca183c3d100861a0c34786650b9a1194183897f140e25945078479194111964f9895913ea3dac4b9430780861a0c1fe83d10b9a1fbc1838f6f1d4a396c2c691671d4a314a183c0430d060ff434785cd03ba170c1838f7d12ee26e44ae8e6313490b767be86f680af010c34182dd00861a3c2e686f90b9a010c347868307a2015c0598b7507a211943ff899688cb11942db897e88cb010c347842f0b9a11942db896488cb0aac75881e115f6) (ReplayFast.packedGroup 6 0x307c29486f90a5a01dc3d588710f66257c3e185a30cc609f4341851d0ffe353237ccc3f01da0c4430586628a5321344389193187e307c35b87ab10f2353439986830736142c32d8661072e04b40768e6d0df207dc29488090f121cf243cc7ab109a21c43d9895f21b61f0a438c68503de1982433c7c30f5621c242acf631a9921363d5870505c221546a68b33109a1fbc07787c32326219c1cd8e5510e3257c3d98f6290cf1f0c3d588551a9a15446da48558f561c1417087330736464c429cca50fad21363d5870505c21bb4666484b92be1ecc5bc453ba3261eac6a6853b108f1c1c3d587b306860cdc6c8888b0f5e0e6c30587851ca920f61ee83d290372ccc32986608a7714ec8c547bf97a216440c447679c321d9a3c8c5cf0b9600aa25ec73d097a1c721cbc39706c60ca47d987d68d7327fc35c8a0881f31adc300800b01f210e4399820b05c211863b7800684171a0c3f68cd70e0a336c57f873b07ce12ec48b40f98a02002c17c877701f21fb4230800681f318043c887af0c160d8c341883714462cc4003810f01f21c1466d8aff0bbe198410586528f23180400584391be6464a272c75b056a02c212cc45f0bcd056e3bc87ab09ca056c21c87911c0626dc3f6800d05c232fc0c4415b8f7e13941a8800d04b20d440ad42598f560b8487b8f791bae16c453c83c104b11e464af87ab13fe10e40f087908f7f27fc07d87ab0eea1db45c487be8f2327fc07d87ab1a9a206c5c487750f21206e3d58d4d09ca27fc500800d1036380c3f682e116ea32d240dc9ff0f563534500885518361efe0ad82e08f2327fc6b180fb06b20d445c48357136e2154544839b0dda43dc76a87ed196513962978559001a1efa0adc7ed001a13944ff87910a5e15640ad87ef18ee1f0a402c01b001a10fc07a80d31007001c08f47ff9ec60b823f9c45308aa03bc0f980ec8b930d342e440e188a6115407045c981ce293c8518453025905862e481608fdf27ac35c89e68faf277435c89d88f87273435c89c88f7f056c8e547b7819a27bc8de8cea8f671ecc18e87b712c626fc1a083270666353421c897d0472283402389d113c200343df87ed05c205a472e91268f7f278465389ef004e22fa3dbc7b3063a257c3db89b706820c9c1998d4d08720e6c11c89ff008e21544e4800d09ca1efc3c88ca70a5e279c0ad8c768f7f27fc6b187ed21ee05a452489e68f6f257c3d9831d0d7226ec1a083270666353421c839b0472282465c8047139a1edc1e089dd0d72282400681890f7e1fb41708169161a27aa3dfcca707b227aa3dbca091ac6302416581d717fe27aa3d9c7b312be1ebc19f919287370e6c4ba47b392c6251c19f89be8f5f250c35c893e8f030cbc3f9477f8efe05b400a477fa4e205b400b477d9a0a0c4a2e2c5c5079e1f420e9ca5f03a503161a780c48b87130467e411f823e25a42e18999001626ac3928bd0823f047c005844913551cce1a582388e47064c0e645c3801649b2191c5590b85047e00689a1133a047c34483231336151439992010fda26b42db87228e67267400689a1001626ac2ca87328647267400689a10b1e0c8c005873313550c8e3be89ad1332266c4ce8545001a26842c789a513021dd426e811f10f223f445e800b0d121fb44d58725106e24cc39185b116d6269c2fd875b05fe0ad4191477d933226040068cbf13411d563f68ff08e671c9492647318d1e426a08fc00d023d1be64cd8601134618244d386b90652292c4b48449104626a2194c6f906511c964d581a9003637f2391c4dd0b1e13dc00589ab0892266c21789a30d1245947ff893318ce266205ec025107a02f238fc67522391c5e2e08b968df730744d146f9803645e237bcc1d13491bc6305860d2489049e09380aa88bf117422f84f68dcb1fa43f145c385a2170a298c7c70a6108ee3e3823a8db716ec45d443b8dfa10ea36cd1431b61022e0458bc48c870be432146d780321eda267cae5099d18fe64a92b6835700640d5462389ce1df2145c28b0e650b261648b8e87a704cc1e9461b857e32222fcc6fd11f510fe572886687a30b1c5ee42cb857e228a09ec70f18d104b6164813c80e704b40394127824e01ca099c13300e503b60768072817f02fc0394139827201ca053c0a700e502a60548072813f027c039413d859601ca052c0a500e5005e00b813c802b005409e40f3802a03ca064c2bf01920f442eb85d50ca610fa1e8c2bf01920f442ec843f862a326421f8cf28bbb26a46678a168bb30f9c32943d181920f44076887119e513ae4a38963183227421e8c18b00f64b0c15f80c90a4e432c7f58e7f0ac1062e15f80c91146039c48583e707ca42d428e90cb0bba07ec53e807281931d743b084eb183e13a41e88317062a07c495e83df2276147406487310bb22a548ae40c9983e1d841e88317062a17e41f384eb03ce0b14064818b1c56006c30d89f913be25ec77189448c3737ec16f918a8bf31d841e8831509d60c5c60f913b09d24af43ae805f0bb32ae421b86390e5a0df21e8cc1f09d61d8400d80ef07a20f7c477819b20d236ca1e8c3d1183e039c96180ef09d6039c77485d921821f9a2eccc1f078244ec2ec892f126a0cdc66f89388bb317647898c6512d517664b789b1066e2a542ec43d1983e039c96182c501de13a42758761128a277c4bd83d11352)) (q (ReplayFast.packedGroup 6 0x441c30084230c6e1f2a0c0c9f1141e00343ec40b38166278a063c00b143502ce063800b1436289c05989c1030203d48208bd112fe1a247ff41819382002c5138a1b0247333c08f40b3940e002c51389d30166003409140b392ca2eac0058a2708f2388c5038a1b13a602cc091cd7313f902ce07a80b323ba047a083cd73140d041608f81a917bd031e4f189d3129214044b28929114a23a44e0800b1436289c06382f9020e281c5d584790209041e4b2833f030a278c4e9803f0aa61a242b28107019a02e44bf873306960afc6838fea818f25940058a27143625244e0833f13c6274c4cb8f41087e283c00685bd018e0b040c086891a0e307c5898a150bf6321c091845d1f1106064f1884d13a5041619f8185007e154c0c08565020e0414234846d0bd2025406d84b309a2208441287f9101a06c413f85a0909b11e4643484b82de0052423ca53075d20f635786b30986121a41cc37f07ba0f6c015480380c212a42f547ff81ea41023fdc9af197e26123f9c3551b6d0dd603e80790bb60dd2372ca5707de1b923ebc0bf015517b62d985ec8c6f18dc0c98ec08dab131452b464b8c96197217dc3c305660bea32bc2c10cae3d0a1fec77507f91ae65478b24884f19fc21345e18cfe3a02050cdb9001a02842ac85e101ea047c3eb87ab144e1ae463f45e19b7203d408f84e7001a1eac513858d0d0e074c63f811501a618040d58b851d7e3c9408a80d30c022eb43438b8500561e446ce850b195a04d410d85870e7e1b7c36a41158d0e139c30487130dfa2e143c88eb3005502ce3048da1192a02cc2428453022a17823ebcdb90ab21f5c3f7c73300191f5e2cc89390f56289c6dc80f5023e25bc78e89b08f871bf435741d3818a074a01ec6150ef2391c333803d141d1efe3df80b50b0a1624260802a8f7f04dc54347af8b6616ec41c47899d8218dc31981930e42344a32bc67f18b5107e15f841e8c471f843f183e10a450d6e086896b125e25ec4b38eb11296433c4b6410d86b6259c0868ce512fe1dc4311865712e51ae63b880068caf001c11d462392d60d6c086896719ca188a086c96b12ce0434006897306b61a243c787ed0c4732fc4bf410d801a04344b9896f125e25d44b6854d1ae905160a2877e8a7f02a461644e5852e47ea223c6010cfe1c145418e99043a46245d340118a060042058c595016110e649e80b913ad0ff60f08a3887371a1c5a043978e160b861fe87e481f303e43e1415b879e36fa07cc7ab01f2056c6a6876715e9003e3f6857b06fa003a0adc7ab0c4606243eb8595072e195c21c877508e62d9c26e815b0f5e14fc48a80f91ac6235450086c109c9056e3d586570872188c0c484470fde464c2ac815b07360b84585415b81f2056c3d586570872464c35c861700a91ae68c9839701f2056c33484470fde15643d586570872188c0c48d630c3a06cc4af8e0305c31fb465f82e08caf1ae432b839b0f56188c0c484731efe464a35cc7ab0c46062422387ef08e6464c29785590f5e36e40c283d7073617a42d885b705c21fb490091e325e5195e3d586230312111c3f79193165e20cc3f6804705c205a42db8591195e1eba223c397088e1eac29c8623112e0622311c0f90019168e2ca8d728a7f153462945298cce406a291c5d515e50f9e000873a872f03e435c427d8f6646a211dc0f5023d03e68c987ab01f210e411d870505c21dc4376827d1a9a11cc42e423b8f5609f46a6839705c21f5c21f823a872f1eac13e8d4d0d061adc3f6873b05aa047c1cb839b19ca20dc1f387ae85ab1fb416a84bb180d0f9e18e87ab01f210e46e5919284fb464c3d580f9087233442a887c281f31eac1f382e10f86148c4af87b310aa1eac29183e705c209f43f7876f0e66200c2948683109a09f43f7852301f2182c704841914d103e63418457187e196c33080f903ee047c41e802a8a531ccc1cd86830a46464c1f387ab05c209f43f7884d0a52196c07c811f01ea062429dc5911a9514a639986830a4609f43f787ab07ce0b843b787c30882114426284bf0b76001c29c8dbb023e0624311858b21fe04e2291c27d0fde2134342888b10e21d7c30584570a761ccc1a78b5a87cf09f43f787c30d6e1eac29183e707ca464c015820b1a9a14fc2948685108e462a294c53f0f56212a291c6b704161eac00d818905b209f43f787c31a9a14fc8c9859117a20e6c80c884a84fb21343d5827d08a604b4291852905c2006c0c485910b4642b457845a385f21484665452984fa114c09685230b4603bc18d81ef12be195c3cb87c30f5614a4399839b23260e5c08f87fb0f7d14a609680ef062a0c7429445a38a4609f4229812d0f861eac70a831b06261fcc18e86830d0a35347b1895e8a531eac42a452384fa11543d5852300560f9c170878904fa1eac22a852300560f9c1ee884d0b4607bc28985290fe1168e13e84550a4600ac1ee80ef08a604b42d1452384fa114c096884d0d6e1eac0fb83e505120b8429187890cba1fcc39e875d062e248c3f847898f561a1443386831a99148e13e83db03ee114c09685230b470c5c18e87c30f5639d46a685298e66047c1cb839a84fb21343d588710f6609f433086650d0646a46a6427d84fa1adc4268c3f183e14a437c852d00ee464c3d581f70c9a194c28e84bb05c21cec3f8873310a60e6a13ec84d187e) (ReplayFast.packedGroup 6 0x2144f2898b1b5e2b944b9408580ce1c3c304839b0e26012404281ed130626242c88a96810b019c38980490b220b6c042899111cd02162a989c480cf1a1c38786090736196c2208713009201a400d8067126a24ec49e89470b2202145e8892e810b24c43bb893d09c611047dc852f17cd019e033893d0f36251a033c06713de009c4ca80d10a7a2462034c65b0daa1b92033c7510e8e1e6c4f2893d0a7a2f9a024c52319b5004e00980491242242400689110b1e019c482401380d21f1c00988f1009224843438087124a021447a834515d502160248921002623c404288f90a2201a404389250f8e0d12042c90100d2021c492808507960c7c5a840878092002c4904069802623c402489210d0e24a44138069124a1fa42388c4711da042447a4069920224a4024892119ca0124490801311e20c741aa821711e9019e042808916d901963ae8c1f032618d2024c9050aa20122026c07300c501268c58f2f12020cac47c80491252006c19b88f5068623b4026890d0596242c1f285d90a3a2a5438d8f5e809b01244138085011217b2024c0850112012427a890c80971e7c3e8404992020cdc47a832b11f20d0c476801311e201a40338065009a0124025890b03de225488e866d1209004e043892100ca019c02580690092013400988950cde112a043c0870b4104267718908810f240400984b111ea0424484800d12220bfc19388f9067e23b418e801304060e241fa8391180623f404383df12522c3448681e30326242a084c4b111ea0194033804b00d201240268013112a080c203840507120e441e088fd0582021c47c83cb1252003c3f687e50fc637345f240878582300c604819303f601f4146883881070d2c0848b628027004c47a89010106248400584b11249004e009808312420d5c11c401383aa24840ee80130dd1020e0ee91a90027004c28c88f50106248418e823881070cec19788f5057e23e2009c13f00262484025804d00ca019c03480490301004e025804d00ca019c0348049027e146c00981a7010608c473740838d060c74025804d00ca019c0348049027e146c041820d04ea08e447a4083863a04fc00981a70406021c041821303ae1094306860b03a22c9431f80bf159623b419688f8884b0c743c9852f0106022432f844108d6241209fc13f1242109401188f50a330ccc4804425804623d400589251202085e1cf8406827f241433c8013034e39bc1a089008027012c034804d00ce0124032813f0bfa109447a8519124216f44928013122a146449081dd0a32248421288f5067619f430080870106327c4948705042e19722dec42511ea1464490833b009601a40268067009201945c6851b036619d473745198a32168600589248a33109447a890109630e7c1998406884b109449081d580160752212c04b009a01940338069009210940c0c1810a35109679791e71b561092257c0f90f59112e797911c868b14bc494883b1ebe16ec050890c827f240409f8921068246a40eec679120907562248924827f0774492844903aa23d4034806700ca0134024804b1dbe146c09f827503ae2aa213ac1b3010e020c10982318cee24120eac6090406237c11881d504ea1f0a172c6cb068908c610188df027e0a7c318860922321aca0eec90103ba2454304813f0da618cc78b800b12420d04118844b10ee0b9494183ad16ba129448485ab00b2054c48684791e850b9625882e48463080c09f81dd122a18243698f1711be1f0a0eec00b1242060633a8901068246a209fc13f1e5e479a09fc6831241041e25785e8818f281c01e911a8167031c059800b13c6041c67c883312fd041e0598adb018f041c2d080c6820f274c4bf8107030204fc2ae410792fe274c08381818ab210fc0c0410792fe274c05980450a3202cc4bf835513c627f40ee868f087e1d24083413f92fe278c0598a5f057e283c006800b027e0e24118413f816625fc1aa813f0bfe281a2d0c7ab036a289c5e9445d88ba134620b8721081e3372254c8e1113a2912236c60314c10fbe64783ee868b18243e141e3857e242c4368ebc8003006c0f1800113c6003466f8a1883c7006c00081e31432337c4f141e3803602cc300868d1ba2286c011858d0b41071e16683848003006c000897f068a0c740e3846d143200343008d2f0e4227041cd831f132d071e00d800112fe0d142c684a903c6071c5358a1b0b42134450c45a1803603d48ef44a980361804236800d143111b600d800124cd0d16059896506762862000c31d003611b485d84a90396072453580b312ca28641978345000216842de89971292014417184a50c6618042e344a995c20bdc02881e288db0c7400d846d143208e4006446d82a6006c3bc87cb0386072c0e4806312ca12a425283450002252423686328f97054c18e87cb05de1d7c5ac81e28f97006c02881e30c0a181c05f863792920d0c4e045bd863a006c2d08fcf00a2415c57081e28b430c7417882f7057e07244cb832f12c9134600d9264800319f400044b38d0a000223cc76118f2307a236c605017d08c682082310f62286a095cb6f02aa05440958485015511a69528c9d06291176096876285f3410407a81a8824f374c4ea40eb81d6049a13fc2cd0ec506c672d8c76816702cc4e9800b03021a0c21f81b1143506d63ff8e10836325fc05989d3036a))))) (q (q (q (ReplayFast.packedGroup 6 0x1de4043801113ae02cc4da89fb194a11244b945b58c9616d44fa464ba06a25644da8011016607ac1e5877103c23b544b98689106d07ae0f58541801627ea0f5c1eb131502960528540835f06bc10a41eb8d1248044b98011016626d465289d6802326d4008847303d6002c4fd83970722191a1cbc11f0af60e5c3f045b595ae15642da41eb83d6180433f83ef15fd191e38d87b083d727d42d886890c8e148c2ea870d03d6489a323c6891a72271c322c9e50a5e174463b45c387be1f8c264927720ba05d40b88d828023180c36580111532170c5b540118c8a1b2c301898b00221bfc11846458c0619fc3228d30802326d400889fb13ea191c3f087e50e2a14ec1f1811f1be6238c49e903512b1191e36586030b871bfc3f185c30d5919161f7889e8c7f1de4043463180fa01e42ed461d89e2385a2fec49b20721f8a1dac153076a0bc22f6c6010e9e18d22ecca171cae159a2e3c7ed154516f61c3828d1611168609680ed1fd515963f68aab0a2612ec138455585822adc7e7805a8aa701f43858cb08a9b07247e4454b86a61daa29ec7110d6914ee2ed802b23b21f92298c5eb24de22bc26b44478c0233943f68705088e03c425c8554861704b418580aa84db0174158826d14cd147630087888a370f943e94519970a2ccc7ed802a8a231844359450f8c0a181c05f44b1858e12c4015450da4ea462a283ce4b141913d6302876289630f74584412b826e01e47c28381161204ac1df44a99432281c55a8a0e88f7032c2a083d288d72dbc09c858888971b0435f8214888727b491585b3003627e2212ce6912c24aa44c9408b811626d2008ceaf0d1a0042203c2c90429004e00984a880af004c742402f802600bc02b438d80260e32058c02f002602c2001c02f0026000a1bcc01306f11016017801308850fd601780131e4d0ee6009802f18250e6e009802f18150d1601780131f950cee0098a90865f00bc78c432d805e3b6a190c0131dad061e0178186860300bc3fb42fb805e004c52142db805e004c40a42c9802600bc40842a1805e004c406427580261ff2027c013009d08a600987f8842b004c40342139016317a0eec7af1365074669b8ecb12b506864f08eed02f618720c9d0d9029905ae51691a8829b1d0411482a6824327ec4e8894713c213740bd8c86822b1f8c1c3817117c904264c6894d1fd22612082c3ad1f0e1a9a081d249135101fe35a84c1093901066848d0a806b042439240338ef2287c8c540318f2e1cda017c0311162232401788e10206236434288c50a96462c88e831d0ce6235430088c1066e0cac45a8ad3117100c601788e1006219e44624031805e238401888c9005e0484470403186822302017c8c5005e233401880350a7200cc474801b11a2138c2d98506806700bc4668539006200d436d402f805e00d408288d5118a04544568033116219dc0b588c880670454456810311b200cc462802f0062053402081d3116a068403f88c8822b040c46c8033118a041446a82d10ab2329c45c88b5032622c4190811483271a1c1dc41158cee3d42019c00b020a239408188d90fda112447488c1116a1e5c29d88d1006622c4069887f022900ce08288d5006619dc46240339182041446a810311b2112445a8033005e08520b5c54d1081041608288c10206236416888ad018a22c4462802f0062154c2b241059172041418e816b116a064c47487710601064e45c816b020a040c46c867f0c021c14325416b820a0c7408188d9006600c4460865705f622f2082c10311b205ac0c988d101ea006c464800b11ca166408241938206236433f8875115a232408188d91dc605ae01188b48207084c0b58193119a077446281030eea22e46cd88b11dfa22b42a9802f006207420eec8d502061db4474801b11a223242c78d731189040e13a810303ba2352081c193119a084c0b582750cca232401780310f1e1e34462831d0a5e156433888ad116233bc08188b484eb084c0b58033006a19142f885fb0be6237446a86cb0c8e1bb4344840d0e7a1e3c112808e84631f8c3f091490a45085e0d28522842723845fa88c4841b0d34164416b82d62384106866d118908360b588e1223a1544462416b8fda23a43b6816b11aa00cc01a8b4503bb19a446241d594a60934150416b83aa22d40b588e900361fa446888e5115623020b5c1d502d61db43e38193119a00cc01a8689000e047c45b88dd0d960a7c20688df0c061abc35987010822229c273854083ab2324344816b1162064c466802f00623ffc456854903a31594460416b8326233431e800b0d1a23940e888e90eda075445a816b06aa2b4c301800d11ba23442db8ecc83ab002c47281d111d218f4464800d11a21654460800b1a9623920e8c193119a002c472863d00362344460879b0b2203245e888b481931a347ec816b06aa072406491a680130724004863a8327064c46884e30ee600c401a85b30a1d064e00d88e90b761dcc01880350a1a14e44624181a342285a09fcb6f025e02aa094c2bf03de40641a38e551a0a1bc417841099bfa1ea44fd40d1849a0914099812908f6018a044c07900f620e45d24087801627e2042caef13dd01a661281ed0f99019e8f88530809301241ac8ce480931a1c304870f00d21c4c1cd80490036019c48e80670d0e1c3c304839b0cba075c38980490036) (q (ReplayFast.packedGroup 6 0x8ce01380c5128e0a1c011897d0466022a062c287018a009c50d82d1132a26fc1818cbf01150c0e16884270d1218045c280230afa07cc60642878d12009c50d828710ea0d444df8995197e00344fd4287928e26fc006802710b20a1a062c027085a251c4df80c513c2003438d885919250316013842d0046031462a80f5121d0b6e07a9237023d0b0e8ed8fea850f1c6c64989e081930a34181409387be346a013c9d1012627bc29c801b0022138c0139223019239fc4be809313de1fb457f83c10eaa11c465440c98192274404989ef0a72006c00884e3004e488c140c70519b618c42b240c993a2024c4f785390036004427180270d06488a049c7ed0476024c385870d0056148c3f2842907c6047c064868f238d032608f823b141a26fc3f6801b0022308c3c6878f0e3627842978559128e0a044b180c902f613da140c31d09f202e44be834b07fa2652090c71b0241024e11d8a0d0fda2aac1be87e30c46148c28d828909461a3c049423b8fda1a0c3828b3104722aac1be85d70a2e206a11cc7ed15fd03260648239004625f211cc68d04723f644a3801b00223b8c4f040c98d1a08e47ec894713c2006c00880c91dc625f211cc01b0022278426e89d10a8a009c911868d088d08ce38d8ee113c108be31887e6840301e41f18b0883d718142748d0a83bf1814208863283b70b0c63c41d58dbe44520dbc60904fe121429e8205061901a603480910fda396a0dac1470efd05161c48391083e047c1ef8b3f028a2c1a0d9c4cd095501a60ee801b01661e5c07a811f036607b46c281b50d1e00342248273061e01a40eb86ed1552087c06941b581ea047c0d981ed003636140ee80b303aa001c22481de836703d408f80910b6206cc0db800d0d061ccc21d86fd0c122aa41398fdb03ea00ac5b78f371d6506ce0ee801b016603d408f83c5240e06cc39981da8367077400d80b301ea047c1e280910d1e003419c8b4303de034c0d9902b08ba197a0d9c1b7003602cc0d9910d0c02034a0d9c01b176202ca048c5b1036a06dc5b58e5b047606d40db81b303ba02442d88b6b01660f1490082731fe20754003833316a2179486e409183ba16c40da81b716d602cc72d81b303da36140f581d50e5e09cc18f8091001907ae2d881b5036e2dac6c281ed03ba02cc0d983270122077e471910c81232aa40eb8090836b16c41008e5b0362047c0f581ed03ba06d40ea8cdb11c6077a100c1eb03da077400d80b3079608041398449240d08060da82d303b507ae0d99201036a1e642d881db1cb636e41b9924c83b7006c07a80b3023e001c3b78ea11af625c20dacff1036a006c3498d85001a20140ed8ad6836b16c472d81b50362047a0dacff103da06cc0ee83c30f1e0c741ac81b51eaa24ea0efc1b513d107560da8956836f27ac0dac5bb0b6602cc00d8010836706cc1dd8e5a836716c400d80110f3616443448b6b095d06c63f287e107c61c2c29d41ab889e365a0c4c785062d044640782da807f18440ea40118022002c4fd811112e626d401f84730312292a01fc03f12b204444b989b5002227cc0d9800b13f6022c3f686ff0fc6240c08f83df00aa262a088c9b50222047c00589fb0e36333a088c9c7022227d404587ed007e25641b18d5d072e16c429185c313ca262c6218645161624f2088c00b089227ea050c14707a1022e4eb80878ef2021c045409d8ee2056a045c0b313f61c6c045898b002227cc01f8959111a26d46a58973099e27d42f9866b119e077c20084048117028431f89fb022224f42a480b3036a1c6c4da808b199e25cc08f834b047200fc4ac801113e627d4335882f13ee2f8404e4111807e0c8a050c77913ca271c043801113e610bc18289fa807f1de4043871b13ae00fc49e80a11f4a00444f989c7085e15147a540a18c7e27ec3f689b5016602844fa8ae51a9625ca050c7ed016626d4347863f13f600fc49e89c71a9625cc7ff8ced13c900fe2a089c70f5600fc4b98549002227cc4468e7f15ca26d4059904113ea287436286690be610040c2876d085e1c5c5ed84ff016e085416483cd166d022e05c89b5066a0e7c27c875905ad00fe05c801113e632344e34011936a004401f87ed016501b62ac8a29064500fe00887c70c7e41044fd808b007e1a24050806d004625cc28e84230222262c16889d7060a2792088c77101061f3c0eb86ed1b3901b6344803f011625644fa81111ffe21d44b9835100d904463e3863f208200fc344830701430f04088828106a20b1c43a89d7062a218c4f240838ee23b52038c8df1f3501b63b6898b022201c201fc08b12b224f419f863f0f8e06144eb871b0a9227ec6528973087e27d404181a7199e047c1608689138e341c01f867101420d2c03640a18c7e27ec6528973199e047c160898b02223f344f28bb1183e195a041c6890116020c206811114a1022e31f89fb0f8e1a340d5808b12e60d540e480a1008a08bc1198287087e103471a89f5040206dc4fb876d23b60afc93186050dde0e6406083bd1bae0f0458440a1811625cc3f9852f138e1a343e38fd9004627942e881b113e9022e4eb863f194a27ea008c779010e16d449e81eb002227ec050808b13c9028634489b5002202cc0f585b513f610e44b9878d0c9627d41e580a11a0e333c60f811f05822ec432bcb1313ed10e621c8b488c97) (ReplayFast.packedGroup 6 0x39fc3f68ca700da178c70f8145023e006c00884dd0b3201542f8808b130624c40c28f551baa17a2045c01b00221e6c1598d7c80ab1a2400780430fda051473f808f00931adc948811e801f01b40218049001e01541f681450ab237fa02ac08d021a003c024804307da1a242ac808b0556010c00d80110f3613742cc875b1dc6066402a85fb034e20ac4a1410d8046010c00d80110f3616646ec8775011701b4021801b00221e6c2cc814a801f010c02481450046022c2cc801b00220464036800f021a13740bd83d50eea10b494e41458fda04866ae837d0a460b82007c2ab1afe003c4c741198fda006c008879b0be2358c37f8623046247a4663410d8086006c008879b1579022e021801b002213742cc8975088a25b2024c043003600443cd859900923b0c4b840498092022c046c0230086006c008879b07ae26e2045c0490086006c0088a590086006c008879b0b322f444d740498046010c00d801112ee29644b640238d06008c024816900da010c00d80110f361664257801b0e1e1824046815f0cb9008e0118049028a05a4034806d0086006c008879b0b3204840864049828a05a4034806d0086006c008879b0b3201240118bb317a20462024c0430092022a0b4c23b0085023600d822f0cba07e4046887a82bf06743b2414580861fb423880430d0634e42ac828081a7148429140878df214b2036c06d0086166400d80110f361eb435b820a80db021c069855d00d9034e02180d302d226bc00d8145073e25b2069c06d0a5e021c034804302be034c8e541698086006c17f801082bf010c00d85a30021034e1a887ed16bd01b60218057010e010c3f68b2f00d2006c00887ab0eaa29c416f90fb00da0b72043c0430fda021c0218a990117006c008879b0b3212ba043c0430036171c02b8599040d01b62cc878b1e1a17a202bc7ed0b860dca021c5990166015c3b6806d0086437c4dc404380da166405987ab05f2010c06985b70116021a021c169008601b42cc87ab05f20b149268303095d034e0b4804305a21a0c069806d0b3202cc02b874b0c0214645c2807901de387c63586010d0614747608513177a1bb4201404380da166405980570ede010c6a5897081a701b42cc80b302d2015c3d582f90d1e3fc40698b43050e12ba091c33905a2074a069c76d0e9635bc4bb8fd9059d01b605980570eda05a4399800d13ea16dc2cc89b91ade034c036812281a702cc02b876d02d21ccc2cc874b01a627fa091cc931281034e39984451395015e0b487ab05f202cc02b80d30022048c29785450a921cc449b83231d49048e2db85990fa217a41fb82fe80772d4c01d40d38b3203d4091405782d202cc02b8087001a03d421f811f000e1f5406940578ac6137402b836302d21eac17c85990f62081c1c482bf02bd015e26e81690f560be42cc811f058e1ec41c4805712d6057e1a582f1015a3b4c27c40578b3202cc61c87ab05f21ec413185b709ba21f47718dc3135e151421585e902be015a0b4c169010e03d400687ab05f2166421f924c82d302cc2db84dd02d21eac17c8599037a063c27b84230f2a1b620dec169016613742cc86490d6e178421184f7031f15143fd417b930a35cc4c641698b3205ec0b4808682f702cc3d582f90b3216dc6278d730ff505a63d582f90f62003407a843f23d1052e4b38bd1130504865e88bb2823324bc4b88fad12cd031621f87ed19ca08ec52e8b30811703d49264085997e02ca033c14b031d00ee2e2828305f5009e033803b057e06f402380c502f627444f08027087e28340b48859224d00ee045806700762d0c090403b80ce021416380c500760b44119408580ce03141a881bd008e00ec162855901ce3af451b8ec5062e04647e2403b811605ec4f089d1004e286c4f780850ede14cc45f8ea7141a110401d41bd80ce022c3708121941a03140bd89d113c2009c42c88bf085a27ba062c17b018a0482045c9d113c2022c4f78533004e05ec186408b8116258c0bd80c5085a04820d0cfe31859022e03380c5140a080c0d081a723ae0d2c04589ef06660c8c434408b93c2009c0bd808b09ba019c4e88a1b0a663fdc3998a0c8343031450289d10cee06820bdc00d004e031403380d302f603d408f8a1b087a0b4423089ee81a700345a180d282f71fbc033c027132a06f4033855902f603d4526811e80cf031450289e1132a019c4b18947158e0c7a033c027121e019c183802701ea10fc62a4307801a05ee013890e80cf06f44e889e1004e15644f7910f00ce22fc5064067837a156429780c513c205ec34391f1004e286c1838b9f0882019a183c9e1018a034c38d84f6837b0c1c1878355037a258a1aac027143626541aa80f5011632fc4df4355863e080c0138a1b132a1dc408f82d3000d0cce013843e863f25f4013843f061f27844e8854513c2009c006830d811613740628a0513a21c6c6294307804e2b8a182ca6f05922112181c60914d10b6e02788488467009c62840c5804e03141198627128e1a244f789e10aba2d8c4be8bd905b61c6a119c0c513de274429c80270d12286c3b78233132a3a444f08303087e0a1c28e8007084626ac07a871b18090c0e01380c51f750a1e3008bcf168228d419c84d1025908ce01380c5221e26fc50d82f915bd03161438023018a251c4be823305b726fc01382db1435))) (q (q (ReplayFast.packedGroup 6 0x1a6059800b004e003c01d811f0f3a00344b789b1078a3b746088f1d1e422c5c00885b100d2139c79985590d8d003601d811f018a002c013800f001a1c6c96b42398036004207ac58f19250246005803b023e006c013871b001e4b5a021c75f0085007e808801e810b002c013800f0076047c4d8800d1b72333a02bc1951c9900ee07a803b0c2a0a6c239800b004e1c6c257403b84721de401d823300ae021400d85d100161fb40138091001e27644ea8c4b07d9015e13889da8077015c11c803b010a0a6c23980690db1051600d8dad0021021613889b101ea004401d815f028a0212159c67118350a7607c8dac847308e4138c00f00ad08e611c86830e0a336c3f6857b180e0b541388ce50e8613141108660840b1824125887303d2081214dc29b028a002c013800f136203d4008879b0e360a745e8896e853b002c01380f50e3600443cd8be10016009c00780f50ba201a401d815f13aa234c49c83570c3a0b0417880bf0c1e342c20e829b0016009c07a80111b5a1adc53a429b8016009c0078239936203d4008803b010a057a0cec75f0565049e14e8fe4814b2c243bf805d028e3e9a04dc155077d016e0cd81b51b65015e0058026807703d40058027001e016c01d829b12dd00ee093805701ea08e416782c500760b1c1a584a7033a4084052809a8537009c008871b1fa5049e005802700b603d411c800f007600443cd860908921bf42d7868312de3f6c32d82a716d240bc14d86ac80af015c059800b004e03d411c82cf001e3a844ea812700220d4416e8f590d0614bc5cf84411b750b761a8800b004e016c07a8239059e0b14007803b00221e6c1638feb01c61e143078763083a104c40585af0f2a1ab40e786b70d9e292c7e1896e80b7002c02d8026859f002c013800f1362002c01380570166003c07a871b05ba002c013823900760b1c1a58449059e15640ce851516263dea167c00b004e00ec224834b04720b1c5b18b2f06461a243968727033a063c04d4239859e015e1ef823900ad0b3e00580f5059d0b766a5896e859f009c00780b313ba004438d805b1a9625bc22488eb13b50b16278882c8567183c3508073070900ee005834f058e0acc347803b0e662d6c3058bce8077009c00780f50e360acc4ec8885136200443cd805713b602cc62683a50f623e5c1d182290eda00ea159c027001e26c407a80110f360b1c323800f07120e7c2ff896e851f277465a89da84f3047c4d44233816628620d7c2a504f1067615f8317123e3faa0c9c6cb1695063e3088b1a82f70f340ad85e901320fec16481af042104ce1638a6914ee183430583d301da432c18d410f81ce0b1c762852d08a6439c75e831b177a043c18581331c29004600889f9136a063c4b9817b063a0cac1a083431316256449e819d057e064c00889f9223a1994119808b1b9106764da801113f2063c4b981c903390a1e15f8e3d0c36165a140c349057e38f430d87a684d707d45928c1f15fa02fa120c6070c02143c3c28349058508ee3af8c9505c609aa0a6c6011a52053486641198dfe1fac08c87e2833b06744f94233938e27cc00889f9185e275a117cc1f049a14aa105cac9215a092c2914203828e0052100c17104010626101818882f700440bd89f88407182c2a784510cc503de15f8609071e307c0fa824d01ee20e20f2c89b156904a61d6812883a70d2458883990d3d06f61638839036b06d41c341b1976a20f2068c29702ee1324015404d84960914068802b08ee40b4026419d833a19cc4e3419d802227e488d89d6833306d41bf419380223d344fc418f802227e419b817b9e9a462a0b4ca9f152a146a08ac3df058e1c2c5f2843302e204520afc987001e002c4ca414f857e29da0a6c67d07dd052e8a38a9482330f8c1f0802b0e161b3454a84c10d620db43e041159a4e325c18d410d9a521c1457f8871098a146a082d08d00360dac1d682c114ca1a9c3de810523c20d4c34d4109863a0cc456980af947e0d9a047c95900362592046c1e5078e0bf2045c50f15c1020e061850f14cd01b6312817c80b7003c4d840558796020a024cb2b015d010e306860b017e215a011c49309ed003e02187ed001e012401183ed0d122fca011c04900da008c87c8043001e39fc00d801100aa358c07c81090116016c08f408b8f36137451e405b80aa012402187ed001e006c16081b11aba016c08a87e317ca05c458484f11e59016e02480430fda06c400782c11cfe006c02a80f900221e6c2cc87ab0fbe301c25d805b09e21d8c0d1808b03263e544258d430709022e02e83a91096090202dc04900861fb40d887df180e12ec00782c11cfe006c008805b00c2022c05691c123d62e0c3a0408b9d4a059202dc04900860154034802300361eac046800f0582010c07c801b00221e6c2cc8d4300b5015602480690086003c3f6802300da006c3d58b6b0dfe1f8c0bb814f098201543688abb0d9e022c30e8be30aaa0236056862a8117184430780c10aaa465202acb6b097613043f686ff0fc639fc358914704ca0532024c0430fda051402a8b6b0dfe34ec29187e305120a3c024862e80ab003c0218145023e39fc011806d003600443cd84dd00aa358c07c8109056635f44ff895d1fd2272a02ac043028a047c3f6800f194e39fc011806d0bc601544a092951eaa26e202ac043001e) (ReplayFast.packedGroup 6 0x21418d85bd058e0f7c042831b00f642b40188a13003600d4146837f028e005c054800b142e0b1c3fa896307be0c6c0fb8a0d0cde075c014863101221104840409180160b1c1ef8315063a2dfc50b408f8036004400089e10e363d9201ac2c707be021403d90ad006200ac26284bb011e0dfc0a380f116b200d2047c07b215a00c401584bb058e0f7c042801b04a2371c02e8035002e02a47a1408587be0b1c00d80a507be006c03e81bd051a23bc18e813e80f700c41ef82c700f602140478fd51611023e00d877f00ba051c65b8ac8810b0f7c163908f063501ee01883df058e006c03d807f86fe080c1c3407b80620a44645403187be006c03d8079006205d40b681bd215a10a4258805703461c84393863480630f7c163831b006242b46938171192d00c600582c707be0c6c0eb8a170052284c376803107a6079c5de8963141a19bc54d40318e0a01ec1638019040210a41ef8315063601e40fd87210c9e0d3410e80270c76103c7cf400180020b6400d91088003000482086ff006100f600586ed03ca285a018c00b000200443cd8a17006200f450240518d5e01343564035862a0c6c0fd822304421cfa018c00b00a200c400080110f36285c01a90410c061abc356824b137e01fc85689950656021460f8a8d005612fc444867a810b002c000803500fe00443cd89ef137e285c82090ad132a0cac02c85ee80ff000401a80510c061abc35684c1114e01fc16086390c661a2c46f407f80160004820803500a2180c357824b0a461ab426085db07c6229c21980110f3626fc018804d142e0e0403f897d0c72072417682e717aa42c44a3407f801600443cd89ef2242285a028c6cb00160004008879b140a285c01ec82313a100c600080110f3600d48208093132a2adc00c824d0c22127403f818f0d96002c00080110f36285c4df8a0500621cb40f485068063002c00080110f36285c820837d1a6228840484001803606a4000813700620b3409c824d0c2200f435a8b7b031e1a8c241906307e100f600d81a9024e0002018c01b0352000409b80311016425a018c4ed090a183c00d81a9000204dc09880630062160440581fc8063006c0d48001026215c40af4001803600c40598797046613b424280010b1100c6005801b03520b3404d80310aae0e041c283af048a2dbc3df803f00562c0c50f803d024500fe5b7817702e6162c7f680aa807b006c0d482cd00620ebc5b787bf0f2e08cc000c0010073031c4f140318016026c00d81a900623f3c1d5847d007e11ac02884a103fa1fc430483e68063006c0d4809b00721e5c119897f010a063c08f86cb0062281c01e8864810b006c0d4809b00722e6404282cd011e05f406e818107a200ac0bb81750255060606e817d16de006c3cb897f13820b343a380310302018c0a880ab019a05d4015824b070e0f045f8418180361e5c119824504ee1abc3018212811f00e43cb823d010b006c01c87970466499c00d80390f2e08cc04d81a90ac63f3c1d589c108fa00fc1a08343065611ac0478949132e12840fe8785010900e6005809b003606a41668a17137e04fc1a183370656251c4be8995023e00e45b787d6827f002c50b813f231500e6005801b0352026c08f83d1142e1e1401c80ed128e00ac4f780dd0a86048a08fcab71c8a120c831409b8016006c0d482cd0ea61bb408f847d09061a94354869d070e0e148a484e501a20e247e7802b07ba3d1c0c0858502aa026c58e81b7015602b411e879705ae25f211ec01b04660004109ca07007a46a20dbc00b0302006c0d4846703ae084c3cb8001036e12a2109c00b03ae3d1c3a98a1b137e2bec4ca418180163d1c00d84e703021e5c018823313c627c42bf89c0823f006c0d4811f0b16161c5b7824d0a2201441d7411f8016006c0d482cd0dda1d1c2d884c90b9a2dbc235858d01a20e1c1c0824b0f2222cc51084330156047c3cb8ded1382462c05f8343129102ce24284ed0b1202cc09fc00b142e151c4f04127826e202a091c0b3003606a409181390aee2ada091c00b003606a405982cd142e048c02f815502a602d461083af027e00ac29b89bf0f0a2f544a34123803606a4091824d0c22211a091c00b003606a405982cd0b1a1d4450b802916de048c2418b030b1627bc2d8811f1ab602aa091c00b137e006c0d48a1700560f4426940b3803606a430784850426002c09389ef09da1214307801b03521d4450b80290e5216c4059817713c2048c1c088a115a21082059c729003202cc2ed4127890a183c00d81a9047a1ca42e7879104960f4491e86b500a2049c1c1423d890a183c00d81a9042704c409b821282bf2aec39541238016285c16082c712fa0c944ca40b3803602ca08fc00b13c2285c4f780ad169d02ce00590410352286c88f8a1700fa33c403480b3018b3e4c92a40b38016286c88f90410966285c0d4807d00d22dbc241858b144213146788a050016285c5cf8091983a2832042c00b20822dbc0d482c70966183c05587f102a62aec39d406996de1e445818f490c1e04e201dc24b07b62e02013c00b142e251c4df8343199227ba007c70510e100361d4823d1855002e048800b004e003c01d800d00d247bc05980850016009c007800d0076047c3b8815f13623a841e282d1182101a605980850016009c00780690ede1dc40af812313a9)) (q (ReplayFast.packedGroup 6 0x1bfc00d809b031e21cc0248a8d0a46362405290ad1e360aba024c01f027a11bc048807b0dfe007c09e86091ff6012432d409b8016007c09e846f0dfe182435780910036026c495828d033601848178b9f0cca1a140fc80a9143e447403d40a98a46307c57487e68137002c048805d00362aa43329243142e26a472b8cce803f006c368809b0152007c39681e9155224ac22640a980161adc0488035003600440548e77003600446d68dce8167002c50b89a91eaa251204dcabb00ba00d437f801b0166031c546812101361cb40528e7701e5029630480a4818f002c05986cf15762884063875f0c22183c350819d00e60e1c7e783df1e8e462a079ccd101bb263460e898e818f031c35b80910036037404880b3144200d46e740dd800230a2063c6ff00360dd4063865b088202cc35b8091000200446148d0f13dd031e37f86850e5a338c3f08c070fc605dc2608ab7173502ce00586b70122006c00880a99b5a285a052c205170a00aa050c5230fba216a04dd0ad04160284291405d801601744de409393da138c2219047139d02463668a650fd617dc04886cd02321bfc00d8155076e09bc134814b20a6183c5dd906a81231b343f581190dfe2cb43e08f5b0bfa38f2042c9b70ce626ba02ec03500b726dc41189ae809b199c88d403d80160cc44c9845b137900d602e803d006a016c510804d07be0db41bb807f9456462a026c00b00ba01fc01e86ff0d96063c30186ad009a016c042829f0c721a2c023858319820b9c1d582ed0ab6059a042c6ff0d96180c356801b114e130485f407f8dfe180c36586ad00ba046401e818f009a092c00d85a900fe1f9c1f1836d06ee00ac0c68b13090211dc04f8157036101fe02e811900361c6c3e3805b1086000430186ff0d961ab423780110b62159a02ec6030dfe1b2c356803d20123aec33292430069016e01a86030dfe1b2c356823100b6402402e828b24b61cfa02ec5230dfe1f9c365803d0c061ab402e9119206d0176546818f049600ac60f852300b9016e36586ff0c0608c43f586ad007a006c02d87e71ac201fc1ef83e3031e0dec1b6802b031a307c24084bf08ee14b42d481b12096055a03fc6ff00b61f9c6b086cb0c061ab401e8883223218e202dc6cb0dfe180c11880350d5a148c145800b1bf640248f3873e806b002c30186ff0d96006c01a894500fe08c44de87eb030a285c72b8dfb17ee002c37f807f006a1b2c30182310fd6285c00d8e570d5a016c042873f0cfa249c3f391190ac240dc29283e3045e0922042c00b0d961bfc30182310fd6285c000803d050a099415381931c19016e00d8497096e1cd402d407f8c061bfc36586ad2012180c37f86cb0d5a11bc03f807a80b7077c24340358c061bfc36586ad006a002c4e7801b002227b422184e300b6411c505407f807a1b2c37f87eb210d01ee005801b002227b427184430002176202dc0f10cfa012201ac00b0c061bfc365803d046a006c01a8231132626f43f58001142e395c02d8523049626a408183c307220d9202dc6030dfe1b2c35687e700b6358413c83e3031e00ac60f805d890212fc729852c80b7002c37f8a8b142e26f41c880010f6100f6365846c806b002c4de86ff00362a643f58001142e395c01a90ad160a26a201ac00b15321fac50b80010fba0b2c706403180620f7c163801b006a01e401e831b03e20a340fb837f070e14fc0a38016807b00c400d8001007a039c02d871b095e251c5ea89be80b7002c018801b0022285c6a68dac807b00d400d807d07be06f4148809a806b0b1c1ef809107020e24018807f058e006c1ef8035007a016c477831d00f6068c3b1805d0062024c042802a812741e47c74091858e006c1ef8035007a016c03d81a30ec606540b685ad0e1642b429184f080bb0f7c46b834d1dd242b4163801b00b601ec0d1819500ba021607784f080ff002c449405d8e1616b201ecb09010a066201ac035058e0f7c0188315068e0c6c0f3805d0442088c01e8d270a46045404885da80bb3e546e38a3a807b0b1c1ef831b03de00c400d8011215a0a74502803d141900d616383df0636006c01a805d033601fc1c38171215a1c841b9405d858e0f7c18d801b00221f1c0008b0903f6047438290ad0b62148c421871b0ad100d616383df063600d43b1819f03f61934305865507a642b483684bb10121cfa01ac00b058e0f7c18a831d063600c401a81fb1b660e247c78892806b0b1c1ef801b177a2c24054805d04a20dfc0a3803480bb0f7c5de82c70036017401ac01704021c148564031806a0b1c1ef831b006236cc564828d1b8e0944030805d04ca0b1c1ef831b0126088c44c875d0c0a11ec015870b215a024625d873e80630244018409b8c6242b2049c1fb0e0a03c433e90ad098a349c83640918712000400d90b6806b0f7c163801b006a06d41bf4035806a0f7c163801b010a0a44856863101da147c3028a68810b2c24128805d0efd00d61ef82c7003601ec123803480f7438403f4035806200d4856807b01de322a03dc00b006200d485687051d4a44b4163801b07be016c477831d019a462c005801b002227b42218cf4806b002c163801b07be016c477831d000205d429180f3069200cc72b8e0c8063002c1ef82c70036004450b8029006201ec856803500fe091c0cd85230f6e0c6a01ac3df058e) (ReplayFast.packedGroup 6 0xc9c06340438c02010a176c60d03ea1df2149c90b05260b2a173cc1d13710b8e194922080a3063c028410d8fd6043210fc605043d0b862b185aa802b158c00a40178ac6005a16fc5630b510b762b184f085b3158c24542d58ac61232008c58900210b462c08010859f16140084135826a004209cc139002104be0978010858b15bc008429f8b4e004214ec57700210a6e2b88010826304c40084137826e0042145c57900210a262ba8010850f15cc00842858b4a004213bc5cf002109ce241801084e3172c008426f890a0042134c47d002109965b7801084ab139c00842518f5600045e84249803217b20b0c76f02c1091e1948b0e82971fac0a5424189d6023a11ec1670b7108d60b38e2084631a2c44c40bd892202f2046c7750119078e1a481e2845f128440142278f421712112c0611a55088e853823284430d24143421f992a090210ec60b186d084e1a38ad281a30d34068420d8e0a3672105c6010761081e23f80a4840b38ec13c420390620122100d281013107f684a809883e33e4c04740d181ce083460f80d081c706a473580e3066e07c44dc81ef067a24d4014831d16861a140f285c90e0a2ccc0ee9267093e2dc462441f181c60cdc5fa89ae83cf161c00840e392da079c4b881f101c5079e18e81a91cd625ac1a1892f01ce083460f80d103ce20c2068c1ef21460c643af812d08a630dc068852c81c725ac73581a90a0209cc0718bf512ee208c4ba8b331c8107c62808a211cd606a40f78831171625b2071c1a9066e0d0c49780e3063a42e418c8337005206a41ee859c83d3162c00841e797ea25b20f2c68503de21c410f8b4108361d7c5ad41bd898e33a438e8297063506de29684b908b106c63af860d03ee182c0d841b58c0a181c07641b181da0c6a0d5cb350125002e0058f3c8353002c7a341a3801610920cfc00b08850676005923e8207002c081419b80162c9a009c00b002506660058adc8327002c23a418d80162b9a0c0c00b1a9905f60058e4e82ef002c951417580160e9a0b8c00b242d05b6005873882d7002c12a4167801643f20afc00b2369055e0058a30827f002c8bb412b801645c2093c00b2161048e0058efa823f002c2ad411980160d7a08bc00b06c1031e00589608167002c44e40a5801626f204cc00b1421024e00589928123002c3f8408f8016285a03ec00b139d01ee00589ec80ef002c2b0406d8016277a034c00b12f5017600589448093002c505403f8016280a01ac00b13be37040058035142e277c2cc801b0466000402485b10b6e004402e803f0dda202c5d08ddf0c4100fe0058001142e00d4024800b003608cc2db80110b6200d450b89df0b3222740008bd1199e1ec44bd827907420b04036862509de387450183a5077209ec034802b0c4204dc30c803e80bb002c2cc89cf0016006c8bb874b061213dc50184230cfa0a7a024c00b13be166402487b10016006c8da9177071209541c880f704f1012600589df0b32006c1198ccf04f22b7c3e891fd13260f0460f82c7013200ec024848f1f660e2412a8c2105963454008805d18ad01260058077113a08541d087b0806b002c50b89df003600048b88a1f088600d201dc15b05060b2201ac599003608cc3e88cab0f61007e8c58c1d066e25d200dc01b002200d4024801f00763a94712800b012501de0c185e880bb1b0c6d6403b8016282c510800b1416272c3b3911c803f00ec37f801f00fa063c60f8121012201dc02e860f22e606aa03bc01b0e360b045468001174600ac3f38fe10b62047403b808e80bb002c37f801f00fa063c60f85d500ba12e4292852d1ca6158202ec01b012216a402e807d0076318c37f801f031e307c01a827f00f6018c0608fcf058247041788227044a1cfa03dc477082a12aa01dc00b00fa00ec03d80351e8e46a470c800b009201ec03e803b1e8e028608b918a80fb00d4048804900fa01ea04dc823130901f600d871b00fa472473b8dea80fb2814506804d13c100ee02e86ff215a00ec291407b8016273c005801b0122285c72b8035140600446b989de80ef2f84050405d803e024400086ff0036004403b807b0fce16c402e824b0d5e1ac43af846f1fc2047438d856a80bb002c03d801b006a024402e804900fa026c05982cb014a1772059c00b016625ec83791628167081c0058a17135628141ae89628137024400d871a80fb01f493a8f8e80fb002c5e689a880f7002c03b807d003e1bfc024803500360f848a48289186a183c24384970d221cfa03bc04900ba1bfc29187e700ee01ec5d1851b013619940b5800b2495026e37f807700f6007c00d809b205e018424b8cb081371bfc024801f158a1ab203dc00b0092007c01a86ff097e12e434886b10e7e09942a9407780161bfc29187e70092007c048805d000200d404d8077031e2a348568ba3183e14b403d875f0c1e49c49228e53031a48fc1ad8b5701661ac4265836d048a1354031887f02ad02ce03d875f003e1bfc25b86ab0e7e20d42a9407b803e1bfc35685af016501de04d86ff0a461f9c00f807b07d2465403b8c270eba307c12186ad054e3cd439f407b8dfe1f9c024809100ba00d428d80c700f614b2063c01f0dfe1d7460f852b0d5a090c059c4b70aa501ee1e080e700f6029651f8f8e8137002c02480350d2101ee0058961128a0cfc0594049803e)))) (q (q (ReplayFast.packedGroup 6 0x67c03d80a50ea6026405986c10d7e167c2258275103a3f9c2cc859f01f600ec04982b70042311201dcfaf04f21eac3a68753013200c41198ccd0de600ea062c12700d9028e0cf8cb4810f1d343a98d0280f304e414484f4802f021c3a6806d0132031411986bd0d76036c00b82d3176205fc02440178d6e026435e86150302031403680a3010e036c13c806916ba005c03c869f015a1adc5ae858d0eb218540c684fc81131e7c6a086f5022101e613c8069075a0aa430a809904661e7c175807900ae05240ad8089068e073c03082e1051204e43b1860b03c902260ad8149014a08cc049808900c632fc1424089814a08cc89481c507e209ec044415b829200540df8141850a018a044c093056e0ad40a4874d0c2a02cc0e7806105c2050409c4017814609e430a81810d6e2d741d680990d7a0314036808701b60aa411982ef05e20ed403c8057073202240ad8063050a005c00a80be80af30ac05a805682b7024c15b82b505520bc417780a50e9a08cc3cf80b304ce06fc5d280bf04f6050620483010223056c25a82fa81130aa41da83ad05de16343cf8089050a018c13381bf1856099414d8d8701fb14bc7628ea481131d3457c407980f2015c04440db8466026405283cf079a1d343ac879f01b602cc17d8321060d036e37985bf0f9902761d68da716220e6417882f5068e1a6a043c6150302028c13c806d01320314119879f0d6e0274024813f001603f427084db00f607c41e080a502da0f2c1e683cf058e050402e8e1f01b601a41d68da7010e1a6c080c1d310d1036e0c283350172040440b811101b5050607390650636031c0eb814083e302640628233013a079207ec0c50466027409f80fd01310276036830f00da026406282330f3e17d418886150302028c13c80c50d6e003404e83c104aa060c0b6400d84aa2d7416092310ec60a7c142860b00c604e4112800d017e1bc418c819a813b01b40628099013a01a20d5c2c7175a0f6c0fb81170625043e0af8255021e0c641ed818282ff0294034879f01661f3c25a80d90dda1bd40bf821502ea0e720c9c74b060d03663cf815b068a1f3a04ec1270d7a1aec059809d00ba029405c83351d12324400e82150c2e0cb427d409d824e08cc3cf85f5016601f404e859b042a03640688ed9018d055e12a810f06320f6c38481b11fb503660af81570eb613cc00e832c813b18540c9807d01f614043cf80b31d1a0c241cd84ff035a02ec40f8275018e20940688093014a2fc404e80d8824b017409d819a814718540368099018a08cc3cf81810d7a1aec2fa80b303e2028c0cf85b70b8216fc0d5806904fa0c3411482fb046e04943ad830b02bd0496270829504ea20a40928368852b0e541b24229864208a415d8593035a0cba13ec233043b04fc005827c835708cc04c80a5078a079411980a5078a067c2db85bf0b8216c43cf86150356057c14a8c951a2e114c0498e09043a1a140eb82f916450a5604982552462029405987630c1606740cd852d017e02ac08e81351b1209ec17d838d1651067612a87630c1648c472992710de20b3c0ce829f050a38f4673806283570afc14a40a3813218540c080c500da07c41b185f5057206ac0518069062e0c7c0f9d0191caa1a140f783f301de13940f9821d01d90c7e052823306c61adc063826b00ba0cfc649858d1d2a1f1218cc27704e200aa135c2bf06920b2c149890b01ce2fe41354317846601ec09584db0f3e1d6a188c07b02563102051c1ab0466028c186830a861f13742c78306861b0f1405240a380f604ac051430b814a2fa4731805d01a2031a183c44500f90aee05d84fd0c2e164a0d5c1ab04650ae604c80c5009232d411942a78f3e2af20f8c09903e208cc005874d04fb33fc05241f1855a01a415c836302060aec3a682a9046602940f8827c852b16c40cf82550ec648c4120c60b048109f61e2879f1e4233fc0ad84b50b62067c37a801304aa10243b192310483010c076819a83e31d3401b40fd8f3e03f20f2cbb1009106ee58b807a83430b4490d80108313244c6a8929f059d060e53481330c1a06c43058271027212c20bfc18302fe101a0bac069063a055c09181e5018d052e15683c50f3e0dbc34c8364818b01b406281278a8a01f207cc1030eb5031611c84dd0189034e02488bf00f9031611c858f18a601f2054cd590cca1cec3858be5013f146c7194087868e0afc3e2926305e20ed40dd8c1f0341009e38c80d2801f1adc181800f004e146c1f28081821a1fac0a58b21054d009e866800f8036009c57f851b0e322cec59c84c501e2060407c800f0189009e00d86b7060602043ed80870152009c04f818101f2222c4f789d103e21ecc47b409f86921f6c28d82bf047234cc10582dd03120c44093809f08a203c2013c7db010e02a428d86b7004e034e07884b9041619f46a2855281530f9428d8455052a02a433140878fb61f7428d875d0c02010c0138455010d009e07c80268087183430582bf06921e1485180428103006c18182bf203202040ba8601048102060698f770fce407c040802a82eb0c0c00d870502ea1f9a120c18101f207c413e4175a0320afc0ba82410cb6323c3b1841908ad090633e80f9048105d615f834908d2323c0ba86650cfa44740c0430392da01a42a882fd81c6462a10bc7eb042e05a217cca2d0126) (q (ReplayFast.packedGroup 6 0x5ea035c7c700da1e7c03d819f0256136c3e686950eb500ee059859900762fb405240558046005c01f802100da1f1c04c80b3041e04ac0af806b00aa166424a859b0075015600b803f004219f40118055002e008400280990f8e083c095803f02be01ac063860100da02cc28c8277118e0294091838b05ae02ec0378251007501be01f86b7091e2182035c2d30c02095c12f86c104c6023c5c6867d0a320734077819705da2ef418e83c107fe029202ac0990b6e02941c5814a8047008400b803f0d6e082c03486810c02026405280551116024c011865c80ab00fc105806900da1e7c3e386ed16661c1c01280a503de015413c82c702fa312418d813b00b901561e28be9162e0174068807a804b057c0b68d408047075c02a402180da1f1c0028017007e026435b804900d601bc01280a30156023c048859900420a8c93580b0804301b43e3813f0016026402480a3007e01bc055808f004616643cf8dd7078205b4163906516120e648ed8020804700fc345802281631a2c3a284bd0e7a0a5c148838306fe04c43af8bbf046102ae12a87870d16008c04b8131027218140ef86330462129416840978d160b3c0f4829f050a077c244929300c612dc15282b0804b009413c40878f561adc2c684950b361f141c4836504b600ea037c099009217ec3e3813f054e01b2035c00b009202643cf8017007e009413c80a300d623ac12a82c714d2032c30281b50b4204e403782cf04e20c640be8bea80df09540658a690c0a04e416381b5015601e4174806f1bd901ae3e3816d00d501e612a82c714d2032c03c80b50632486449381e880e741fc3e0806f850a420a035c85f012500963e3821c8047181c6bb402182d61ec200ac2510149001600a805d014a008c063833f0042061400b806d1c3e001403480b918da009424a849309fd009611980a5194a1d64059803b0b362f5a002c017007e005470f806d0eb21adc03581c3000a180433e863308460094037808e804b1d6427b858d0b1e2d741328d33020500160108233013201245d880210466002c0248017007e01ac0e582d3002a387c0368023018e029402e809901661adc1e083c504f20094002808e804b2d745888149010e0502002c3cb078a1d6435f859900de13e405b809708960de415e883f000a0644159802480d7005c01f80151c3e01b4011802104661d643ab80990d6e3bac024800b0162199403e8077176205b4039808f00de2924211807b00d618e2058c04900da08cc35b863b084601bc0478bb100e708cc05283c1078a05b4080827880df166427b4023804208cc00a80a50eb2005c01f86b700461a2c0368e1f194a166403481c918d618ea035c1b502c5008e00b808f014a005402e8759007e1adc036802300d20ab419a80b904f201ac0d3806f162a1f12038c29f028101ae034806d00ba01ac84187c500df16345eb406b97ae16342c7868b0c7618d421a84990eba181c09c80108047005470f806d002e023c0108233014a1d343ac803f0d6e082c0e4800b004633fc13c402396ba1a7c2c68a8e804300541548017007e1adc010809302060aac0348023039201bc0478b5d075a1a7c8f08783073201ac0308c5880df008404982ab00d2005c01f8023039208e400a87590d6e1644345863b0846223c03640238042024c155806902060ad400a8239014a0aa404c81190046023c2c886bf0d8201740c280b300da387c0b280b1016e0b6c0834023875a0bc4177839900ad008611c8021014a01b42c780230f5600b60188ccf04f1008e10b808e804308e400a805d014a067c07a806c802b01b409380a50552005c01f80990042005411980230b1e09547a1804917620f041e2816d20ca09e40738a6919760c6c30281fb051a04e41c34023802e00b400a8233004200fc04c86b7004601bc12b825f04c201c403940bd84aa3d0a039c7590d6e13dc2118cd903c901c63ac82a9078205b475e906501ce0b2c18e80c70636075c39184f705320842011c759004501be11980a500de1d3436480d9109d01be05983c102da0b2c0348759229a00ea016c0150042029400b86b70b3209443d5809104661d3401f809900d200b4024800b00de05b46eb406f84120b2a016c20b0c0219f46a28b851d7e17aa00ac021002e00fc03880bd00d200b400b8071017a01a411c87ab05be163c01087590eae0aa401f86b70062059427b80ad084606e47a281eb1ca6307c05580730ec6024c09080c7002a0834024806f0fba14b42208f8900f901be7a28c1f03d6394c11c912900c601bc2d885d50bce0b540d9406f8fce14b43858ac4802b048411c90590192342c60f80651e8a19f4393806f03fe2a3402f8015070d02f63d58d7b055609e4018809280e3008400b803f011e01c403482ab042e024a038c0db005b040c1a4818a80431d343ac82a9002e00fc35b807b033e0084047807100d200b411982390b1e13e427b8509015a108c0668f45017a040c06dc3ad19ed02f61a4800f058500b6010807100d2005c047819f00f61d343ac86b701b62d7405e858d0059036e0cf80a50e9a3c8413c40bd8a0a12b45ae858d09ee117c20580bc80e3005c047819f0e9a0aa43a9803f0d6e0b4c15682ab04f2024c027823300f62c5c3e683c10dda002c720867d1dd60924038404f8fd605a408a8ce28077013c42886c88043) (ReplayFast.packedGroup 6 0x1f34790804b0506110437686f304f20f04150817510e20b1c0668825018e03ec06b8003012a206207cc23300b60292006c04d007e08cc2d8819f04aa00340b387c9026204cc0f58068801b01340cf82550b6200fc04c806d046602940068069013a04cc13c83c5061502760348233014a05b404981a90556097473e817e801b01340cf82550b6208cc04c879f033204c400680f880b71e7c56f80931e42012c13c83c10139013602689c113c6281c2a382230ba630744cb810b141d013602d8129009a00a40f881fb13b107c6026812903e200a40fdc54703ab337c0e6c58f0f421f441fc85e88253013409481cd137632d44dc41cd82520134014828f03aa31942a3911b039a41bc294894104421b8c1428b5d048d075614781d503ed04a602d804d025207ec500879f189e2f5466f911b127e0c74071866500860afc3b182ed04c907ee09481fb17aa208c66f911b063a038c33282bf05da09943b18043126d045e12a82bf02621d8c0d88318819b08b475380cd08820c54438811683f7208c2e98984839f0f040c1412983e2276204ec2c7075a027208ece77183901362db804c813739dc8c5404d813604744d889b7009a26e208ec09b023a038c66f80e3039e276208ec09b02520474465911a83ab151c60e81d483f3080466f41d58ba6263a08ec9dd13b2276c3339015130e2ec41e083c5023a267204dc05b025216c404d89d903aa276412a813103ef174c4c6409b825216c404d80e303ed026e12a8131013607de66f81f19046270a094c5bb1442279c0948c1d221904a62dd89d503aa16ec4ea81dd005204a49348cff03ba16ec3768cdf0686045483b81ed127504a62dd89d519be045483b8685025104c691882bf04821d8a006c255246200341d68a5502623e0a02cc0e300b107b6021888a80e342345968070811b0a1404641eb861609e20f0c6d30d5e1ab446f911901fd075e7ad829f050a38f461841d581c6337a0e9c3ad0f8101ce83f8073053e2c020e7cbcb13b507368c5801f0405072e1958996837f0cac32c4061900202d40308ca283230f040b6811d8582064204ecda72032027434d91d481ef04746f240418c120b041d680f71a16010460f824d0ca106e664a8f45186503de1d680f68083342c0208c1f0a6e093461341b389ba10c41c940b5900202d20d1c26519e5046661988ff03b6070c061811905dd0646165809c830f072c703402f84ca00ba0c2c2c721c20c6a0c0ca0f23ee2e520bdc7eb1a521c140bb86851676148c15184a282ef1fac57f8d290bbe33f20b5c0d100b904ce534860d026504de65f8092826729a4099860b07b60f740768d890a590046134801101d303a409b880a82cb0f14934824682c7481c123415d84720b6426084c3226d056e0088913059d05662db824682af281c60e8a0e829723ac024414193820d044b2413b8766152a08ac19f03ba0cac0f6409b8656026c4c6405b80b60292088c2f924ea0292083c15900f90406557852481e31dec5ac40e98262036c6c7813881b709bc30786ac81b3183468c40bb88aa02ea065c75f0c1e04e41c240bb89761da2058c6090e2202c205ac0b50d5902de35685af016b09a403140b184e61ab2055c6011709023613482d0810f04c4008403ba1060e02017c139059d00b633e86011666222c0788fdb23121144437402386921902010c0190c16114c60f8420802f180433e8518802b01b42c7800999260292002c0a50132008c02485fb004208cc11c87a5000a005c01f86b7002a023c3f5881319ee05541708027042e04840498279181e238c063868b0011009e0bb806c802b005c00280210466008c04c8015047201b42c784dd014a012401f802d0d1600ec063807d0b621514013809304b2326a016c06901321eac0108233047201b42c780a50046001400b803f005a00ba035c3491f8e078a017c6c100da163c26e80a5009202cc35b82ff07120e441d1827908960b0401781c91d5218ec70f8c6a805f024c036858f09ba1e9405980c705f207847d5808d07920b2401780e880770294024868b018e009c04982f903c23eac1e0864e804f01b43d582390b1e00b200ac23900da163c00a4023802e00fc300802104661adc011867d1dd6083438280f1004e12e475f402784da1cfc10d87228047005c01f802104661adc169800f0416180433e8eeb041a1c140e181f9004e2a747394021802e00fc35b8021007601a4011806b03863baa011c017004200ec034803f00461adc15f8c9500df180433e86d70c6501ae00b800501321e7c036802100d609e403786b7007e0314300867d0c66108c6198c0500f501be0598599011e02941e2808680d7005c01d8069004201b401f86b705823bac0e1806f00d616342cc8b5d011d01be26d8c3300f501ae00b803f0042180435b867d0c66108c06284f700d9015616083ad16ba015c0ea814905c100ee00b803f0f8e015413c80210c020264002867d00d62e1401d815f0a320b1c0be80ef177a224201dc021002e00fc33e860101320014011805504f201ac036803b09b2137413f88c3118e09dc28c403b807e19f4300806b007616c42db88c704aa09fa01dc06b007e19f416980c70c0201b43cf80b30f9a1f4414186ed0d2e1bcc285865d00fa01bc0eb8545229a00ec27b8bd70bd2179c2b3805d02ba118c0ab81870346))) (q (q (ReplayFast.packedGroup 6 0x16c40cf82550119014e0eb86cd1c7a328c14f8063054a04ec0e2821905de06bc05f875f157e09bc709822a8073005c1198003002a09e43d1816d02be1f4400b82330006005413c87a3007e002c02485f30206024c0af806d016616fc2e0801f8eb60cec3214017800600a400b804d003e26dc4cc90f300a60b9a00fc0030072000c00b804d003e0f14743820505fa01341e2820500c21bda00fc0550a8e019c00f806700aa151c001801719be0d041a180710f4630744ad805f127d01c602686fa80cf01542a382fd00aa151c0018017009a01844d287a323160d041a1895d1282017e1108b5504d20a14366805f03ce202c0b78e3280c31b3437e8609029e1ab4145828700bf328c02f808d0eba018202ac003002e013401489d9133a014c08e89da80a71b3437e860916861ab40038269029e0a1c651404d8d9a03a40268011850a09a40088acd04c901361e882c721060ebc1c0838504ca0f74122802b00c609cc14f8086805f0234167802d853e018a00bce77002e0bf2012c0030d9a1bf430486ad04d2036c0748873031e02dc166908307022c6414f802e802f002c00b801d85ce26da00bc00b01e5005636680e9075a2d74615829f050a2ed2005c0030d9a1bf430480b114f6036c3578269192a38f4651829f058a0a7405a80b70486099c11f83eb05ea00ac05f924500ce05e2001c015018a005404c82330016052c00a806d0016163c26e80030dba31ac66c400b802a0264119879f014a000c005801d04f20f140f28233002e06ea00ec00b002a02641198003003a012403980a2803b005c016400b802a024c04c82330f3e02940018025163e2b7c005807b0b62007200ace77009a000c00a89c113c644748c58c650cca038c0a0805512910056029804d002a00a40018071223a462c071807902b20afc18e8075135e19e44a84079805216dc0e64071805215b202ac21f0425014e026800300aa462c07180530281015600a807100aa01e44dd807f8b1e16dc68e85e907f2462a03cc5b7005223ac0ea89b880e300543d080290b6e015430987cc80ab005400186dd171a19f4300805505f9013673b8015009a01c402dc9c100b6278a038c55f1a390136026800280b32f0c4d8404d8dba462c6c5831d01c604445318641094a153200ace770029012e3378954802b00a400a8a15009a012c19489a7240a0b8c3e880890b6201e4003404b8096013600a81f913b9012e03f82fc805b1b740168b8c803b095436e867d19b202f40558d510099005617e80150006012c00e801700e601c404a401d802a012c00e800313e2025c04a807100b102560a0918a80e301c436e8b4b2572476c2a6875d0f76025204bc015003a27c400182fd0dba2d742c6829f050a2d3c0c38062802b012c00a808905f901e612a80030dba1a2c03c875f025a18cc21a81df04620a7c168407984aa000c36e80970d16005c0398cbb0ec618140da9219036e04bc09a81bd0e7e0a946008063050a1f12039c25519760b1c5348605036a04e4039802f06320f6c5f5407380e61eec03c40898006005c01486dd011202742d88246813b095467981b5043e066a044c3ad00f22d7200bc255017a005c096827701de2bf200ac2fd0006012c00a802900fe02240ee82468113012c001801500fe00a4044409583120682044c16502c501fe00186dd00a62d74142802300df02bc8c5402d99b2180433e8a6904ca07d40e08195187a19740168c150309012e00e804b1382016e2e9899680970bf4025879f00b626e4377823d00060b041d6807e80b7012c00e85d3131e2fd44c2404b8006012c17e404d971a065c30086dd05a207a414f8285014e08c4037404b8dba082c286401da4a626c44f18003002a184c17e879f00521f342dd89d504aa33cc10f8bd5127100565c6860105fa070c0d14003809a00340014013846616dc00a805d00860344485826b03ea32f2006c06d061e00fa001c04d046602640018049001600347528255004a387c3c380fc801b013411980030016012409f803f013201b4052805b09b2137c27080a3001a012c034808901aa32d42df85c101720cd400e801280b7013411980030016012409f803f0132001403680a5014609540258069001a016c044c05d0f0e039c29684411eae01f202dc0b301722e4c27d842f07e9012e02682330132000c09f80490016028c11980a519fe35040c88278801b00941194003809a01b4093804d03320264002806d014a000c26c874b09b601ec006804b00b609e4099827102fa060a02dc06904660f140038be902d5012e034816d00da00fc11980a5031a012c0d6861e80971d2c059832f01110036026806d0006136c03d874b033202640028233014a003402d809302da136403684db00f648c43a58233007e029405985b1004a0224376832f03b2031c342850b192a06740cd8353031a012c0d3861e8097325405f82f28007013401f8099000a01b411980a50006059c095800d00d2012c068810f018e398c13c404b80d20954052805d024a3c74138831904f205f40d881aa801b095401f806d0262045c15f92310ec609c413b860b0ca603b45768107018d000e006804d007e02640368233014a000c12a8095013a3c8402581cf04f102560268099001a03e2001c63d04661e7c01f806d014a01ec07c8069013a2b7c0b0822d1d4e) (ReplayFast.packedGroup 6 0x19e44ae404fa47641d2010c2d30015007e00f80208097028466f804b235100462ca8010809b19bc3368952806b387c6c5401f97ea007a000c01b0001000e00180348063000c0184001800212ba024c0030f6501060019054807f000c520403b8006457201cc001046900de0008ab08067000c048402f80062652016c003011d009e00189be8047000c4a340218006283200fc00313a1005e00186ea802700043d6401180021ed2006c00312c5002e001800b014a023c034806d0b320942005c0e30135002633989c28003000c00040079196490a001c00300160312001c00d0006001c18182390012006c67b8813002202640aa80930f4a0aac1708c0f029a005c02485fb004d0046006800319ee204c0aa801b000e08e410b82e1009e303a006c003001a002e73b800985fa001e004800701890026001800b042e001c0528093003e09e408183c300120124008811117f6031a008c0070006004c008823900da163c26e81c918d603fa009c007001201240b880030472007c13c87a9020601b426e8baf01310026008800300121b4c0094009800e000c008823900da163c004800a803f000c00580178fd60482008c0070006003600682388017001c0368003047201ec00b801f0016004200fc00700da01ec0cf80d3000e0044001819f014a043411c806d0b1e0afc26e80f500ba0d240218cf305ba1ae200bc04907b201f2008c00700fa001c001823900da1374049807b033e234c02e88bf00921fac0828176800f39dc00b8011057e000c003918b223a0c743328fc7003e02bc7f582810dce037a00fc665057e476c95c905b02a21d7452a87eb0c52153200bc011000e002e36e800a802b0afc1a380748027180c387813d04161abc06482af082e44640dc8f5c8023001c8c58d8b223a0c7408886650392020c570886a80130024001823909ba13dc27c8423015a00446198c9500420574373849b04761f12008c1db19f63d12004c60100060eb4160836b0ec6002461984790f72054c7a284a50f0500261d682c116ba046458040078006006c0018239000e0afc0b487eb042e423400489b713b2279c5ea893f06921ef41da82e1094202a2005c0030fd6069486680810a3500260038009185e26bc00187eb211a085c0b482bf047231948c5911d183a0c7433283b514aa0b84250822f0e7604343858be5013e2502004c0031362033c60e8955021a276a003c007136e07dc4ec400780061fac00380030012260c3c08951223a05ec33389b88013000c8c58c1d02220cac0bd898e800f42341d682c103a629548f0814900ad000e00180070016002400a80a500da049c0368233002e00fc008813f171a2d0c46f82e480231e842db803704f2180c36687cd0fa21bb41e080110025005e2c78193046611942c787a10b6e089c14185e703660c1200ace7700120bf2009c2c700a200ea008c6031a3e1a2c0f04009802201b4093800b057e000c3668013001204fc0958b130cfa019400b4013800e00440058009027e004c0954009800e004411980a5001200dc13c4009800e004403684dd0b1e08cc2db800b057e0eb427c8009015a320c02e40118016000c0089141013605045678b4302ad004600580030d9a00444d890f32236462c3328015136e180c950863302122d742528022802b2b6438f89b916862542008ce7701360d040058007000601fc4aa8acf1686050a005c0070022005400380111cee000c0058acf0a19002e0af8007003e002c01680a5006e08ca016d24f1a3a016a012d213065643ca00fc011002b06a404d400b800e002c008c0a5026e08ca005c0070016157c68e89ac8017016c00582c100061b345ae8007002a0c741da82e1093617e400840158016000c0038033008200463d0815f00b2313c56c81808017016c2db80078006002c008804d002a007c01680250256001c0178278804b0134012402f8006002c008804d002a038c00f8033005b0954589401f809a180c366812d01b609bc38186b324f20dc478b872715a90046001800b02be004400a801f00d206a4052823304f20e2c107868b1e2e069c6a7401f8006002c008801502be007c00380258d164a8200fc9811332174c4ce40178dfa367200ac6030d9a140c9508e1304d244646518e8b0059002e0018017014a08cc01f800b009a09e41e2801500d2009400f8123018e2d0c017401f809a09e41c58233078a007c017c13f170d009600b8233014a000c005804d04f20f1400a806917d201743d1803f0b62067c12a80e70a5a00bc09180c716860092017c04d04f20e2c11983c50f46007c012c92701ee07a200fc04d04f20ab45a18c85018d005600b80030016018409f8233014a013413c83c5170e018415f86cd0b62067c02a82551c7a328c3b18e17053e183c07680630a4e34840f180768017005c119815f02da002c0088b8704f1004600186cd0022000c36680e921060ebc1328025002a2c6412580cb229100568418383048a00b43e2400b802e024c0058069055606a40af803f00da08cc05980030b62067c2df85c100aa095400a80490be6009413c87a3003d009636680e9210600bc0f4824504de071a00ac15f00061b3437e8609004a1abc35682792012001c3428bad01b21cfc152824e8017005c0b6815f0466000c005801504f21e8c01c831d022200f402987d100ab)) (q (ReplayFast.packedGroup 5 0x6400e801702260e64584918b078218dc00f8bb103f900360008011003600c400c800d001e49d400a867d00b10056000800d0022006400d8031001e49d4025400b802a002a011cacf00150086683800a803b476c00540198582002a00bc34700150046005800d00020b040079243009a1804332805300ae1b7c320831d0135003e00583530392022c028400d801a0102004c00913b100360068e77223a00648c5400d9cee4474005835300020b0433288cb1be207bc0218d048003026c00680af007a000400591db257205447f1803b039200fc21b854c80030004006809b004e0d0c011400d8042026c008801724ea003411c801d009a003c6d6401d8022026c18e802524ea005c00e818b00150046005802501360c740e4808b002e08e402d868b169600bc53386b70c5a0e2400891610135009604d8025002e006c02481450019009604d8025000200ba012c0171cee2acc005870503d9000600b82390b22000200ec05d223900660df8084802f026c00e805f0abe006401980290016026c93a8685005e00f418e801700ea34047e38761192a103c01c80250a59005e00b86ed006d005e00586850a16036464a80bf002e00ec8c240178d0a011c3a1873b054a00ac00b40478176135a020c1d1248500e607280e11ca62ccc704401d8016006404d831d003a00e40578043057e010433e8053008e015c5ac80f10186047c08d4041803a288404d831d003200e400690770282013c1a0871f136d00e600582bf0d0a07bc80c8e5507e634140b9881b0086408a00ec00b057e006404d831d003a02bc75e829312160fcc5fc81f5183e039c57e8054803b07cc0054019813600642af805f003a026c02f8029822a00e2012c5b100510076012801c805f009c195802e804b002c04d803d24ea0c743458acf0392022c6838a331a8a020c53382f7183e051c0208d1d02b5007604d8025003a0cac06e405f8396270202ed0770a6a081c1a0895480b7002c15f821f00a1007e4a083431371006604d801f0032003601383410019006604d801f0282006483b9255009e0d0433789b8809f254485089548033002c04d80af03c60a4c165801907e62fe4027805d00b6479c035405b80b601762c88205199e43ca027c0e704aa2ea200fc01f00160afc04d831d1cee4474332804f00a24ae40e48605007600fc21b863a809f013c33392b4805300a46a9405ba0de447202cd18b0016341c300852f1442307c129810080af00cc63e85308057002c55d86fd0c121a145d68b8501b2142c71b802b183e0304075405580160b2c48581f50ca602fc8e74053801618046a240519af2002a026c04d1396) (ReplayFast.packedGroup 2 0x70002029403680030b3200140094007805a00060068e1f00de001c000800d001600d2003d243010a00246329243001a24fc33989368003001c000800d003600c401a4007801a001c057804a800f003470f8d8b248619940038021001a387c02280230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  intro h48 h58 h64 h96 h100 h106 h112 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z4148,Z950,Z950⟩,(R (R Z1610 u64 64) u160 160),(R u121 Z2516 121)⟩,⟨⟨Z315,(R Z3915 u100 100),Z315,Z315⟩,(R u7 Z1129 7),Z1890,Z2677⟩,⟨⟨(R Z550 u140 140),(R Z3989 u96 96),(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1346 u155 155),Z2170,(R u120 Z2835 120)⟩,⟨⟨Z751,Z4063,Z751,Z751⟩,(R Z1477 u125 125),(R Z2323 u125 125),(R (R Z3076 u58 58) u188 188)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3424,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z982,Z1687,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z405 65),Z3935,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1193 120),(R u70 Z1946 70),Z2733⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,Z1377,Z2211,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z835 65),Z4081,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1496,Z2346,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z163,Z3642,Z163,Z163⟩,Z1035,Z1746,(R Z2615 u179 179)⟩,⟨⟨Z453,(R Z3953 u96 96),Z453,Z453⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2762⟩,⟨⟨(R u6 Z635 6),Z4026,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2232,(R u120 Z2909 120)⟩,⟨⟨Z878,(R Z4101 u96 96),Z878,Z878⟩,Z1534,(R u48 Z2392 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3898,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1806,(R Z2645 u123 123)⟩,⟨⟨Z504,Z3973,Z504,Z504⟩,Z1297,(R u57 Z2074 57),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z703 7),Z4045,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1427 u96 96),(R (R (R Z2275 u100 100) u106 106) u112 112),(R u121 Z2944 121)⟩,⟨⟨Z907,(R Z4121 u106 106),Z907,Z907⟩,Z1575,(R Z2433 u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z955,Z4153,Z955,Z955⟩,Z1640,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3919,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1144 71),(R Z1901 u69 69),(R u120 Z2684 120)⟩,⟨⟨Z557,(R Z3993 u106 106),Z557,Z557⟩,Z1354,(R Z2193 u171 171),(R u120 Z2839 120)⟩,⟨⟨Z766,Z4067,Z766,Z766⟩,Z1481,(R Z2327 u125 125),Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3446,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,Z1701,Z2573⟩,⟨⟨(R u65 Z412 65),Z3940,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1216,(R u70 Z1951 70),Z2742⟩,⟨⟨Z609,Z4013,Z609,Z609⟩,Z1381,(R Z2220 u123 123),(R u120 Z2891 120)⟩,⟨⟨Z847,Z4087,Z847,Z847⟩,Z1512,(R (R Z2376 u106 106) u112 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3696,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1043,Z1760,(R Z2620 u179 179)⟩,⟨⟨(R Z472 u106 106),(R Z3957 u106 106),(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 Z1257 121),(R u71 Z2004 71),(R Z2779 u56 56)⟩,⟨⟨(R u70 Z668 70),Z4031,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,(R u48 Z2236 48),(R u57 Z2920 57)⟩,⟨⟨Z886,(R Z4106 u100 100),Z886,Z886⟩,Z1540,Z2401,Z3230⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3903,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),(R Z1823 u164 164),Z2650⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1307,(R u121 Z2104 121),Z2797⟩,⟨⟨(R u71 Z720 71),Z4049,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u157 157),(R Z2299 u173 173),(R u57 Z3002 57)⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,(R Z1581 u96 96),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z973 u148 148),Z4159,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3925,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u6 Z1918 6),(R Z2697 u100 100)⟩,⟨⟨Z574,Z3997,Z574,Z574⟩,Z1365,Z2197,Z2844⟩,⟨⟨(R u1 Z806 1),Z4072,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R u48 Z2332 48),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1710,Z2586⟩,⟨⟨Z425,Z3945,Z425,Z425⟩,(R u57 Z1226 57),(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z616,Z4017,Z616,Z616⟩,Z1385,(R u48 Z2224 48),(R u120 Z2899 120)⟩,⟨⟨Z858,(R (R Z4091 u96 96) u106 106),Z858,Z858⟩,Z1517,Z2382,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3817,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1784,Z2630⟩,⟨⟨Z484,Z3961,Z484,Z484⟩,Z1263,(R u48 Z2022 48),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z676 70),(R Z4035 u96 96),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R u48 Z2240 48),(R u57 Z2924 57)⟩,⟨⟨Z895,(R Z4111 u100 100),Z895,Z895⟩,Z1547,Z2422,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3907,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),Z1860,Z2657⟩,⟨⟨Z521,Z3981,Z521,Z521⟩,(R Z1318 u122 122),(R Z2112 u106 106),Z2819⟩,⟨⟨(R u71 Z727 71),Z4053,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2306,(R u57 Z3012 57)⟩,⟨⟨Z935,Z4131,Z935,Z935⟩,(R Z1585 u96 96),Z2488,(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z977 u148 148),Z4166,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1681 65),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),Z3929,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u70 Z1938 70),Z2704⟩,⟨⟨Z578,Z4003,Z578,Z578⟩,(R Z1373 u123 123),Z2203,Z2849⟩,⟨⟨(R u65 Z828 65),(R Z4077 u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1491,(R u48 Z2341 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,(R Z1742 u100 100),(R Z2592 u122 122)⟩,⟨⟨Z437,Z3949,Z437,Z437⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2758⟩,⟨⟨Z625,(R Z4021 u106 106),Z625,Z625⟩,Z1389,(R u48 Z2228 48),(R u120 Z2904 120)⟩,⟨⟨Z872,(R Z4096 u96 96),Z872,Z872⟩,(R Z1529 u96 96),(R u48 Z2387 48),Z3198⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3866,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1065 6),(R Z1795 u100 100),Z2639⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,(R (R Z1293 u58 58) u154 154),Z2064,Z2787⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,Z1421,Z2259,(R u57 Z2928 57)⟩,⟨⟨Z900,(R Z4116 u106 106),Z900,Z900⟩,Z1555,(R Z2429 u112 112),Z3245⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3911,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1883,Z2667⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1322,(R (R Z2140 u58 58) u170 170),Z2824⟩,⟨⟨Z735,Z4058,Z735,Z735⟩,Z1466,Z2313,Z3052⟩,⟨⟨Z945,Z4137,Z945,Z945⟩,Z1593,(R u57 Z2497 57),Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z4150,Z951,Z951⟩,(R (R Z1611 u64 64) u160 160),(R u121 Z2519 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3916 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),Z1892,(R u120 Z2678 120)⟩,⟨⟨(R Z551 u140 140),(R Z3990 u96 96),(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1347 u155 155),Z2188,(R u120 Z2836 120)⟩,⟨⟨(R u48 Z755 48),(R Z4064 u96 96),(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1478 u125 125),Z2324,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z986,Z1693,Z2568⟩,⟨⟨(R u65 Z408 65),Z3936,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u120 Z1196 120),(R u70 Z1947 70),Z2736⟩,⟨⟨(R Z601 u5 5),Z4010,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,Z2214,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z837 65),Z4083,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1497,Z2348,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z164,Z3651,Z164,Z164⟩,Z1037,Z1749,(R Z2616 u179 179)⟩,⟨⟨Z459,(R Z3954 u96 96),Z459,Z459⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2770⟩,⟨⟨(R u70 Z661 70),Z4027,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,Z2233,(R u120 Z2910 120)⟩,⟨⟨Z880,(R (R Z4102 u100 100) u106 106),Z880,Z880⟩,Z1535,Z2394,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3900,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),Z1811,(R Z2646 u123 123)⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,Z1300,(R u57 Z2076 57),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2276,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z913,(R Z4122 u106 106),Z913,Z913⟩,Z1576,(R u48 Z2436 48),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z4155,Z958,Z958⟩,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3920,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),(R Z1902 u69 69),(R u120 Z2686 120)⟩,⟨⟨Z560,(R Z3994 u106 106),Z560,Z560⟩,Z1356,(R Z2194 u171 171),(R u120 Z2840 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4068,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1482,(R Z2328 u125 125),Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3469,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,Z1704,Z2579⟩,⟨⟨Z417,Z3942,Z417,Z417⟩,(R u57 Z1220 57),Z1952,Z2745⟩,⟨⟨Z610,Z4014,Z610,Z610⟩,Z1382,(R Z2221 u123 123),(R u120 Z2892 120)⟩,⟨⟨Z849,Z4088,Z849,Z849⟩,Z1513,(R (R Z2377 u106 106) u112 112),Z3158⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3756,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,Z1763,Z2623⟩,⟨⟨(R Z473 u106 106),(R Z3958 u106 106),(R Z473 u106 106),(R Z473 u106 106)⟩,(R u121 Z1258 121),Z2005,(R u120 Z2780 120)⟩,⟨⟨(R u70 Z670 70),Z4032,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,Z2237,(R u57 Z2921 57)⟩,⟨⟨Z889,(R Z4107 u100 100),Z889,Z889⟩,Z1541,Z2419,Z3231⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3904,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R Z1824 u164 164),Z2651⟩,⟨⟨Z513,Z3978,Z513,Z513⟩,Z1309,(R u121 Z2106 121),Z2804⟩,⟨⟨(R u71 Z721 71),(R Z4050 u96 96),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1455,(R Z2300 u173 173),(R u57 Z3003 57)⟩,⟨⟨Z929,Z4127,Z929,Z929⟩,(R Z1582 u96 96),(R (R (R u48 Z2459 48) u64 64) u176 176),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z974 u148 148),Z4160,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u65 Z1675 65),Z2537⟩,⟨⟨Z368,Z3926,Z368,Z368⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2700⟩,⟨⟨Z575,Z3998,Z575,Z575⟩,(R Z1370 u123 123),Z2198,Z2845⟩,⟨⟨(R u65 Z821 65),Z4074,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,Z2334,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,Z1716,(R Z2588 u122 122)⟩,⟨⟨Z431,Z3946,Z431,Z431⟩,(R u57 Z1229 57),(R u7 Z1976 7),(R Z2751 u125 125)⟩,⟨⟨Z618,Z4018,Z618,Z618⟩,Z1386,Z2225,(R u120 Z2900 120)⟩,⟨⟨Z860,(R Z4092 u96 96),Z860,Z860⟩,Z1525,(R u48 Z2383 48),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3823,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1054 u69 69),Z1786,Z2632⟩,⟨⟨Z490,Z3962,Z490,Z490⟩,Z1269,(R Z2034 u56 56),Z2784⟩,⟨⟨(R u70 Z677 70),(R Z4036 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u48 Z2241 48),(R u57 Z2925 57)⟩,⟨⟨Z896,(R Z4112 u100 100),Z896,Z896⟩,Z1549,Z2424,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3908,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),Z1866,Z2661⟩,⟨⟨Z522,Z3982,Z522,Z522⟩,(R Z1319 u122 122),Z2124,Z2820⟩,⟨⟨(R u71 Z729 71),Z4054,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2307,(R u57 Z3013 57)⟩,⟨⟨Z937,Z4133,Z937,Z937⟩,Z1586,(R u57 Z2490 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,Z4167,Z978,Z978⟩,(R u65 Z1682 65),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u70 Z1940 70),Z2727⟩,⟨⟨Z579,Z4004,Z579,Z579⟩,(R Z1374 u123 123),Z2205,Z2850⟩,⟨⟨(R u65 Z830 65),(R Z4078 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R u48 Z2342 48),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1027 u5 5),(R (R Z1743 u100 100) u106 106),(R Z2593 u122 122)⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2759⟩,⟨⟨(R Z627 u69 69),Z4022,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u48 Z2229 48),(R u120 Z2906 120)⟩,⟨⟨Z873,(R Z4097 u96 96),Z873,Z873⟩,(R Z1530 u96 96),(R u48 Z2388 48),Z3200⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3868,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1067 6),(R Z1796 u100 100),(R Z2641 u123 123)⟩,⟨⟨Z500,Z3968,Z500,Z500⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2067 57),Z2788⟩,⟨⟨(R u7 Z691 7),Z4041,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1422 u96 96),(R (R (R Z2270 u100 100) u106 106) u112 112),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z902,(R Z4117 u106 106),Z902,Z902⟩,Z1571,(R Z2430 u112 112),Z3246⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3912,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1884,(R Z2673 u56 56)⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,(R Z1343 u155 155),(R (R Z2141 u58 58) u170 170),(R Z2830 u56 56)⟩,⟨⟨Z739,Z4060,Z739,Z739⟩,Z1468,Z2315,(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨Z947,Z4138,Z947,Z947⟩,Z1595,(R u57 Z2499 57),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3359,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z4151,Z952,Z952⟩,(R (R Z1612 u64 64) u160 160),(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3917 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1139 71),Z1895,(R u120 Z2680 120)⟩,⟨⟨(R Z552 u140 140),(R Z3991 u100 100),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1349,(R Z2191 u171 171),(R u120 Z2837 120)⟩,⟨⟨(R u48 Z758 48),(R Z4065 u100 100),(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1479 u125 125),(R Z2325 u125 125),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z988,Z1695,Z2570⟩,⟨⟨(R u65 Z409 65),Z3937,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u120 Z1202 120),(R u70 Z1949 70),Z2738⟩,⟨⟨(R Z602 u5 5),Z4011,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R Z2217 u123 123),(R u120 Z2889 120)⟩,⟨⟨Z840,Z4084,Z840,Z840⟩,Z1499,Z2363,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3689,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1039,Z1751,(R Z2618 u179 179)⟩,⟨⟨(R Z469 u106 106),(R Z3955 u100 100),(R Z469 u106 106),(R Z469 u106 106)⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2771⟩,⟨⟨(R u70 Z664 70),Z4029,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u48 Z2234 48),(R u120 Z2911 120)⟩,⟨⟨Z882,(R Z4103 u100 100),Z882,Z882⟩,Z1538,Z2398,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3901,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),(R Z1820 u164 164),Z2647⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,Z1301,(R u57 Z2078 57),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z714 71),Z4047,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u157 157),Z2277,(R u57 Z3000 57)⟩,⟨⟨Z916,Z4123,Z916,Z916⟩,Z1578,(R u48 Z2439 48),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z4156,Z960,Z960⟩,(R u1 Z1656 1),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3921,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R Z1904 u69 69),Z2688⟩,⟨⟨Z563,Z3995,Z563,Z563⟩,Z1360,(R Z2195 u171 171),(R u120 Z2841 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4070,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1483,Z2329,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3472,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,Z1705,Z2580⟩,⟨⟨Z421,Z3943,Z421,Z421⟩,(R u57 Z1223 57),(R u7 Z1965 7),(R Z2747 u125 125)⟩,⟨⟨Z612,Z4015,Z612,Z612⟩,Z1383,(R Z2222 u123 123),(R u120 Z2896 120)⟩,⟨⟨Z854,Z4089,Z854,Z854⟩,Z1514,(R (R Z2378 u106 106) u112 112),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3794,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1048,Z1769,Z2624⟩,⟨⟨Z474,Z3959,Z474,Z474⟩,(R u121 Z1260 121),Z2011,(R u120 Z2781 120)⟩,⟨⟨(R u70 Z673 70),Z4033,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,Z2238,(R u57 Z2922 57)⟩,⟨⟨Z892,(R Z4108 u100 100),Z892,Z892⟩,Z1543,Z2420,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3905,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R Z1825 u164 164),Z2655⟩,⟨⟨Z516,Z3979,Z516,Z516⟩,Z1312,(R u121 Z2107 121),Z2806⟩,⟨⟨(R u71 Z723 71),(R Z4051 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,Z2303,(R u57 Z3010 57)⟩,⟨⟨Z931,Z4129,Z931,Z931⟩,(R Z1583 u96 96),(R (R (R u48 Z2460 48) u64 64) u176 176),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z975 u148 148),Z4161,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2701⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,(R Z1371 u123 123),Z2200,Z2846⟩,⟨⟨(R u65 Z824 65),Z4075,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,Z2335,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3553,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,Z1725,(R Z2589 u122 122)⟩,⟨⟨Z433,Z3947,Z433,Z433⟩,(R u57 Z1231 57),(R u7 Z1978 7),(R Z2752 u125 125)⟩,⟨⟨Z619,(R Z4019 u96 96),Z619,Z619⟩,Z1387,Z2226,(R u120 Z2902 120)⟩,⟨⟨Z863,(R Z4093 u96 96),Z863,Z863⟩,Z1526,(R u48 Z2384 48),(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3825,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1056 u69 69),Z1789,Z2633⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,(R (R Z1291 u58 58) u154 154),(R u120 Z2040 120),Z2785⟩,⟨⟨(R u70 Z679 70),(R Z4037 u106 106),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u48 Z2242 48),(R u57 Z2926 57)⟩,⟨⟨Z897,(R Z4113 u106 106),Z897,Z897⟩,Z1550,Z2425,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3909,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),Z1880,Z2662⟩,⟨⟨Z524,Z3983,Z524,Z524⟩,(R Z1320 u122 122),Z2126,Z2821⟩,⟨⟨(R u71 Z730 71),Z4056,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2309,(R u57 Z3014 57)⟩,⟨⟨Z939,Z4134,Z939,Z939⟩,Z1588,(R u57 Z2493 57),Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,Z979,(R u65 Z1684 65),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3933,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R u70 Z1941 70),Z2729⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,Z1375,Z2207,Z2858⟩,⟨⟨(R u65 Z832 65),(R Z4079 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1493,(R u48 Z2343 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R Z1744 u106 106),Z2594⟩,⟨⟨Z442,Z3951,Z442,Z442⟩,Z1237,(R u71 Z1994 71),Z2760⟩,⟨⟨(R Z628 u69 69),Z4023,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u48 Z2230 48),(R u120 Z2907 120)⟩,⟨⟨Z875,(R Z4099 u96 96),Z875,Z875⟩,(R Z1531 u96 96),(R u48 Z2389 48),Z3204⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3896,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1800,(R Z2642 u123 123)⟩,⟨⟨Z501,Z3969,Z501,Z501⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2070 57),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z694 7),Z4042,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u96 96),(R (R (R Z2271 u100 100) u106 106) u112 112),(R u121 Z2942 121)⟩,⟨⟨Z903,(R Z4118 u106 106),Z903,Z903⟩,Z1572,(R Z2431 u112 112),Z3247⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3913 u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),Z1886,(R u120 Z2674 120)⟩,⟨⟨Z533,Z3987,Z533,Z533⟩,(R Z1344 u155 155),(R (R Z2142 u58 58) u170 170),(R u120 Z2833 120)⟩,⟨⟨(R u48 Z746 48),Z4061,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1471,Z2317,(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨Z948,Z4139,Z948,Z948⟩,(R Z1608 u160 160),(R u57 Z2502 57),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4152,Z954,Z954⟩,(R (R Z1613 u64 64) u160 160),(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3918 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2682⟩,⟨⟨(R Z553 u140 140),(R Z3992 u100 100),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1353,(R Z2192 u171 171),(R u120 Z2838 120)⟩,⟨⟨Z760,(R Z4066 u106 106),Z760,Z760⟩,(R Z1480 u125 125),(R Z2326 u125 125),Z3096⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3443,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z992,Z1696,Z2571⟩,⟨⟨(R u65 Z411 65),Z3938,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1210 u96 96),(R u70 Z1950 70),Z2739⟩,⟨⟨Z607,Z4012,Z607,Z607⟩,Z1380,(R Z2219 u123 123),(R u120 Z2890 120)⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,Z1500,Z2365,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3690,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1041,Z1754,(R Z2619 u179 179)⟩,⟨⟨(R Z471 u106 106),(R Z3956 u100 100),(R Z471 u106 106),(R Z471 u106 106)⟩,(R u121 Z1255 121),(R u71 Z2003 71),(R Z2777 u56 56)⟩,⟨⟨(R u70 Z667 70),Z4030,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u48 Z2235 48),(R u57 Z2919 57)⟩,⟨⟨Z884,(R Z4104 u100 100),Z884,Z884⟩,Z1539,Z2399,Z3211⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3902,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),(R Z1821 u164 164),Z2649⟩,⟨⟨Z510,Z3976,Z510,Z510⟩,Z1306,(R u121 Z2102 121),Z2796⟩,⟨⟨(R u71 Z717 71),Z4048,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u157 157),(R Z2297 u173 173),(R u57 Z3001 57)⟩,⟨⟨Z926,Z4125,Z926,Z926⟩,Z1579,(R (R (R u48 Z2456 48) u64 64) u176 176),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z4157,Z967,Z967⟩,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3922,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),Z1905,(R u120 Z2691 120)⟩,⟨⟨Z569,Z3996,Z569,Z569⟩,Z1362,(R Z2196 u171 171),Z2843⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4071,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1484,(R u48 Z2330 48),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1707,Z2583⟩,⟨⟨Z424,Z3944,Z424,Z424⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R Z2748 u125 125)⟩,⟨⟨Z613,Z4016,Z613,Z613⟩,Z1384,Z2223,(R u120 Z2897 120)⟩,⟨⟨Z856,(R (R Z4090 u96 96) u100 100),Z856,Z856⟩,Z1516,(R (R Z2381 u106 106) u112 112),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3810,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),Z1783,Z2626⟩,⟨⟨Z480,Z3960,Z480,Z480⟩,(R u121 Z1261 121),(R u48 Z2016 48),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z674 70),Z4034,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,Z2239,(R u57 Z2923 57)⟩,⟨⟨Z894,(R Z4110 u100 100),Z894,Z894⟩,Z1544,Z2421,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3906,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),Z1852,Z2656⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,(R Z1317 u122 122),(R u121 Z2109 121),Z2817⟩,⟨⟨(R u71 Z726 71),(R Z4052 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2304,(R u57 Z3011 57)⟩,⟨⟨Z933,Z4130,Z933,Z933⟩,(R Z1584 u96 96),(R (R (R u48 Z2461 48) u64 64) u176 176),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z976 u148 148),Z4165,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1679 65),Z2560⟩,⟨⟨(R u1 Z376 1),Z3928,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2703⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,(R Z1372 u123 123),Z2201,Z2847⟩,⟨⟨(R u65 Z826 65),Z4076,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,(R u48 Z2340 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R (R Z1741 u100 100) u106 106),(R Z2591 u122 122)⟩,⟨⟨Z434,Z3948,Z434,Z434⟩,(R u57 Z1232 57),(R u71 Z1988 71),Z2753⟩,⟨⟨Z622,(R Z4020 u100 100),Z622,Z622⟩,Z1388,Z2227,(R u120 Z2903 120)⟩,⟨⟨Z866,(R Z4095 u96 96),Z866,Z866⟩,(R Z1528 u96 96),(R u48 Z2385 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3854,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1057,(R Z1794 u100 100),Z2636⟩,⟨⟨Z495,Z3966,Z495,Z495⟩,(R (R Z1292 u58 58) u154 154),(R (R Z2059 u100 100) u112 112),Z2786⟩,⟨⟨Z682,Z4038,Z682,Z682⟩,Z1417,Z2243,(R u57 Z2927 57)⟩,⟨⟨Z898,(R Z4114 u106 106),Z898,Z898⟩,Z1553,Z2427,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),Z1881,Z2663⟩,⟨⟨Z525,Z3984,Z525,Z525⟩,(R Z1321 u122 122),(R (R Z2138 u58 58) u170 170),Z2823⟩,⟨⟨(R u71 Z732 71),Z4057,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,Z2311,(R u57 Z3015 57)⟩,⟨⟨Z942,Z4135,Z942,Z942⟩,Z1590,(R u57 Z2496 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3422,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z980,(R u65 Z1685 65),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u65 Z403 65),Z3934,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1186 u56 56),(R u70 Z1944 70),Z2730⟩,⟨⟨Z590,Z4006,Z590,Z590⟩,Z1376,Z2209,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z834 65),Z4080,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1494,(R u48 Z2345 48),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,Z1034,(R (R Z1745 u100 100) u106 106),Z2606⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u121 Z1246 121),(R u71 Z1997 71),Z2761⟩,⟨⟨Z633,Z4025,Z633,Z633⟩,Z1392,Z2231,(R u120 Z2908 120)⟩,⟨⟨Z876,(R Z4100 u96 96),Z876,Z876⟩,(R Z1533 u96 96),(R u48 Z2390 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3897,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),Z1804,(R Z2644 u123 123)⟩,⟨⟨Z503,Z3970,Z503,Z503⟩,Z1296,(R u57 Z2072 57),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z695 7),Z4043,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u96 96),(R (R Z2273 u100 100) u106 106),(R u121 Z2943 121)⟩,⟨⟨Z905,(R Z4120 u106 106),Z905,Z905⟩,Z1573,(R Z2432 u112 112),Z3257⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3914 u96 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),Z1889,Z2675⟩,⟨⟨Z534,Z3988,Z534,Z534⟩,(R Z1345 u155 155),(R (R Z2143 u58 58) u170 170),(R u120 Z2834 120)⟩,⟨⟨(R u48 Z749 48),Z4062,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1476 u125 125),Z2320,(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨Z949,Z4147,Z949,Z949⟩,(R (R Z1609 u64 64) u160 160),(R u57 Z2503 57),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
