import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1085498367650955440) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 3244399) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644359235) (lf 68725987057755)) (node (node (lf 117108525670547) (lf 140203773386943) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 140202833862871)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 131956025983066) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448523) (lf 13208364209916567142438)) (node (node (lf 123705863954589) (lf 3227975) (lf 123705863954589) (lf 123705863954589)) (lf 4094124085) (lf 1540282755446358086) (lf 8389484589))) (node (node (node (lf 13423149193) (lf 25233924152) (lf 13423149193) (lf 13423149193)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289283) (lf 105181121517887267174711324)) (node (node (lf 10268893331) (lf 1157564759124410608) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 138550545711156) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443753096) (lf 9371950412022486253726)) (node (node (lf 6241394717) (lf 3195173) (lf 6241394717) (lf 6241394717)) (node (lf 101167016493206) (lf 2080894) (lf 101167016493206) (lf 101167016493206)) (lf 62128917192777) (lf 1071983720075411622)) (node (node (lf 11208532131) (lf 3342673) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 136903762043093) (lf 61030076833871))) (node (node (node (lf 1204243) (lf 8389615675) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 3539325) (lf 102815948431523) (lf 102815948431523)) (lf 12027736546106405347394) (lf 139103053717661)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131953275027624) (lf 119860189937736) (lf 131953275027624) (lf 131953275027624)) (lf 981897982156300482) (lf 141302345490593)) (node (node (lf 1302559) (lf 3309867) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 1080987069898670280) (lf 136904835915945)) (node (node (lf 99517145063587) (lf 3440987) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 136904298930329) (lf 132507192058031))) (node (node (node (lf 12013756563) (lf 16980345020) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 1245208) (lf 3288703013) (lf 3288703013)) (lf 1035945575865442498) (lf 69825498701855)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 136353669906516) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 6913024035)) (node (node (lf 10671579287) (lf 3277117) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550600218) (lf 1531274456545771588) (lf 7181459499)) (node (node (lf 11745435815) (lf 3514795) (lf 11745435815) (lf 11745435815)) (lf 4228325409) (lf 104576584825608357357961242) (lf 1974385)))) (node (node (node (node (lf 1335443) (lf 1007715) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 3375473) (lf 101716705222823) (lf 101716705222823)) (lf 15235326147) (lf 51133398294557)) (node (node (lf 117110136316053) (lf 1153061708313116862) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 122610245099727)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 1835104) (lf 846777897163456660) (lf 846777897163456660)) (lf 13893198023) (lf 128108608643239)) (node (node (lf 123156108132508) (lf 3408201) (lf 123156108132508) (lf 123156108132508)) (lf 33539064504365) (lf 1540282755446259734) (lf 1639378441197944876))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 116561655931074) (lf 123709890977949)) (node (node (lf 14429659287) (lf 1157563659344281824) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 117660227125306) (lf 3288719401) (lf 3288719401)) (lf 58829979607107) (lf 53332689952801)) (node (node (lf 85837127663781805736280084) (lf 3211559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3825639465) (lf 138553901154406) (lf 3825639465) (lf 3825639465)) (lf 114912858317001) (lf 62129454243881)) (node (node (lf 11476983971) (lf 3424597) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 123709622509721) (lf 69826438291535))) (node (node (node (lf 5570207763) (lf 8255266907) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 3441023) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 9298167940976811278492)) (node (node (lf 101715094462613) (lf 3383707) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 128656283091016) (lf 3557187619) (lf 3557187619)) (lf 5436448843) (lf 141302345474209)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 5704933443) (lf 132506789159081)) (node (node (lf 98967322140834) (lf 3277149) (lf 98967322140834) (lf 98967322140834)) (lf 69823216705567) (lf 9150593986187843240088) (lf 131407411994831))) (node (node (node (lf 46730922074131) (lf 69827243663423) (lf 46730922074131) (lf 46730922074131)) (node (lf 499757) (lf 136349643374616) (lf 499757) (lf 499757)) (lf 44535120453641) (lf 69825364451407)) (node (node (lf 1269787) (lf 3490067) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 123159664394326) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 15772475619)) (node (node (lf 14966579351) (lf 3375425) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 121510599237829) (lf 131407411962027)) (node (node (lf 127005338427555) (lf 3359079) (lf 127005338427555) (lf 127005338427555)) (lf 11806195463340117327904) (lf 122610379350219) (lf 62129856716849)))) (node (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 3482023) (lf 128105521160359) (lf 128105521160359)) (lf 1017924579749298371) (lf 68725987057749)) (node (node (lf 954862087519248530) (lf 141304359002337) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (lf 119310502109321) (lf 140202699612319)) (node (node (lf 981886983952629915) (lf 3440925) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819308711) (lf 136354475212896) (lf 12819308711) (lf 12819308711)) (lf 16040714439) (lf 131407143526599)) (node (node (lf 2617548835) (lf 3162443) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 122609976533143) (lf 62129856929871))) (node (node (node (lf 385055) (lf 140754200363192) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 139103053766861)) (node (node (lf 963857191877664914) (lf 3219847) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7583703081) (lf 126456320278586) (lf 7583703081) (lf 7583703081)) (lf 129206509478091) (lf 12986944728738600452128)) (node (node (lf 14832345243) (lf 3375401) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119913) (lf 138554169589866) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353743) (lf 66528037642313)) (node (node (lf 15235113123) (lf 3359063) (lf 15235113123) (lf 15235113123)) (lf 851282596235411612) (lf 123709622493385) (lf 110621361578709332299202606))) (node (node (node (lf 3422773267) (lf 8389615709) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 92369177608216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393151171) (lf 53332690034775)) (node (node (lf 119307280507017) (lf 3178765) (lf 119307280507017) (lf 119307280507017)) (node (lf 11289668610479358230546) (lf 139651399532616) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6241787981) (lf 8302034753247350751392)) (node (node (lf 4228112407) (lf 3424565) (lf 4228112407) (lf 4228112407)) (lf 1116994424494424216) (lf 5839151123) (lf 1080992019110232232)) (node (node (lf 56627600613411) (lf 3244383) (lf 56627600613411) (lf 56627600613411)) (lf 17114325179) (lf 52233044189267) (lf 140203773452495))) (node (node (node (lf 46732801155093) (lf 1720444884832075838) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 12101532530700077023240) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 3227925) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 131955757547606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449747535) (lf 15772442787)) (node (node (lf 2214846489) (lf 3522881) (lf 2214846489) (lf 2214846489)) (lf 105015911211163) (lf 120960776315076) (lf 130857656139946)) (node (node (lf 1384489) (lf 3506535) (lf 1384489) (lf 1384489)) (lf 1441185969377509408) (lf 122060556427466) (lf 132507192074449)))) (node (node (node (node (lf 145140367032329) (lf 1851570) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160357) (lf 3424627) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 47830836387863) (lf 141304224751857) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 8265145767599913156766)) (node (node (lf 4093878299) (lf 3211553) (lf 4093878299) (lf 4093878299)) (node (lf 12013854871) (lf 1917034) (lf 12013854871) (lf 12013854871)) (lf 53331750412361) (lf 1071984270166999238)) (node (node (lf 3422871587) (lf 3342667) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 999917878962077846) (lf 62129856897071))) (node (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687899719) (lf 123709890928797)) (node (node (lf 31337759301641) (lf 3293443) (lf 31337759301641) (lf 31337759301641)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (lf 120410416439491) (lf 141302345490653)) (node (node (lf 12684861589) (lf 3162411) (lf 12684861589) (lf 12684861589)) (node (lf 8120639513) (lf 139654083887216) (lf 8120639513) (lf 8120639513)) (lf 132506252353737) (lf 136905372803303)) (node (node (lf 29140078370853) (lf 3490135) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 119311307448473) (lf 132507192090831))) (node (node (node (lf 10403094675) (lf 141304224522429) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 116558433779736) (lf 3288703019) (lf 3288703019)) (lf 963883583378350274) (lf 53332690001999)) (node (node (lf 119307280490633) (lf 3293453) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170899) (lf 1736788) (lf 12148170899) (lf 12148170899)) (lf 761933) (lf 9445746396616225063072)) (node (node (lf 10805829787) (lf 3359035) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 1744981) (lf 7449960547)) (node (node (lf 1324114368627269666) (lf 3408225) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 17114325151) (lf 51133398212635) (lf 8855513644349823500462))) (node (node (node (lf 10182981059645553156114) (lf 14093884496544365527102) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 123710025195727)) (node (node (lf 10404369013426501148690) (lf 3211543) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103915996995733) (lf 123159932829786) (lf 103915996995733) (lf 103915996995733)) (lf 6375989319) (lf 61029808136231)) (node (node (lf 53328528777241) (lf 3227973) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844155546) (lf 120960574849172) (lf 8389533803)) (node (node (lf 57727649128485) (lf 3195245) (lf 57727649128485) (lf 57727649128485)) (lf 5033730115) (lf 122060489179290) (lf 141303419314385))))) (node (node (node (node (node (lf 548883) (lf 1153054011731607728) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 3285391) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 53332555816989)) (node (node (lf 117110136283283) (lf 140754603065566) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (lf 128107668906183) (lf 123710025162911)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 136354072559706) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448519) (lf 13208364209366475784230)) (node (node (lf 123705863954585) (lf 3293511) (lf 123705863954585) (lf 123705863954585)) (lf 4094124077) (lf 12617996332616565440534) (lf 8389533773))) (node (node (node (lf 368669) (lf 206716307046456) (lf 368669) (lf 368669)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747322053) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 1157564759124410592) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 1843297)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (node (lf 104465954029718) (lf 128658296356966) (lf 104465954029718) (lf 104465954029718)) (lf 12396644407632502292552) (lf 1908841)) (node (node (lf 11476967587) (lf 3227987) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 119311441764505) (lf 61030076833839))) (node (node (node (lf 1543675923) (lf 8523833451) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 3359103) (lf 129204227498147) (lf 129204227498147)) (lf 12027736550504854511682) (lf 9298167940976811344076)) (node (node (lf 10330428900450345582600) (lf 3482023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131953275011240) (lf 123158724870216) (lf 131953275011240) (lf 131953275011240)) (lf 1053955576194228418) (lf 123709890961617)) (node (node (lf 2214846491) (lf 3440943) (lf 2214846491) (lf 2214846491)) (lf 12416524441) (lf 1080987069898653896) (lf 128108608430249)) (node (node (lf 99517413499043) (lf 3490139) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 136903761928345) (lf 140203907735759))) (node (node (node (lf 801725406134829203) (lf 140754468700348) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 401453) (lf 126454038577176) (lf 401453) (lf 401453)) (lf 1646665) (lf 52232909938767)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 138552693194836) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 7181459523)) (node (node (lf 12819095707) (lf 3162431) (lf 12819095707) (lf 12819095707)) (lf 94905178115550791936065562) (lf 1531274456545771540) (lf 61030076801067)) (node (node (lf 127005338443943) (lf 3539297) (lf 127005338443943) (lf 127005338443943)) (lf 4228259873) (lf 104576584825608357357895706) (lf 7584211049)))) (node (node (node (node (lf 1597587) (lf 1007699) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 3408241) (lf 97318121824393) (lf 97318121824393)) (lf 13624729795) (lf 68725718605901)) (node (node (lf 117110136348821) (lf 140203706269886) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 140202699612375)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308723) (lf 126458870415456) (lf 12819308723) (lf 12819308723)) (lf 14966972619) (lf 131407277777095)) (node (node (lf 123156108132504) (lf 3424585) (lf 123156108132504) (lf 123156108132504)) (lf 33539064504349) (lf 122610110881991) (lf 1957999))) (node (node (node (lf 1679517) (lf 141303956054201) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 116561924366530) (lf 121510733455565)) (node (node (lf 10671546515) (lf 3162371) (lf 10671546515) (lf 10671546515)) (node (lf 7583703087) (lf 119859250413626) (lf 7583703087) (lf 7583703087)) (lf 12175256455500821782594) (lf 53332555735073)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (node (lf 3825639449) (lf 139653412798566) (lf 3825639449) (lf 3825639449)) (lf 132505178595533) (lf 66527500755017)) (node (node (lf 12013854883) (lf 3473749) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 136903762043081) (lf 69826438291503))) (node (node (node (lf 1812127763) (lf 8255266875) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 3473791) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 9298154428528259072156)) (node (node (lf 119307280507029) (lf 3178761) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557187603) (lf 131954818023496) (lf 3557187603) (lf 3557187603)) (lf 5167996997) (lf 141302345441489)) (node (node (lf 2080595991) (lf 3195187) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 5704933395) (lf 136904835670185)) (node (node (lf 98967590576290) (lf 3342685) (lf 98967590576290) (lf 98967590576290)) (lf 11732696719070832476190) (lf 9150593986187843141784) (lf 131407411994799))) (node (node (node (lf 46732801122323) (lf 69827243532351) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 57729796874309) (lf 69825364451359)) (node (node (lf 50031738724379) (lf 3522835) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638464533) (lf 1753174) (lf 31339638464533) (lf 31339638464533)) (lf 5436465227) (lf 15504007363)) (node (node (lf 14966841503) (lf 3408193) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 121510599237781) (lf 131407411765419)) (node (node (lf 15503515811) (lf 3408231) (lf 15503515811) (lf 15503515811)) (lf 1441185969646010416) (lf 122610379350171) (lf 7583965233)))) (node (node (node (node (lf 40134926082057) (lf 679987) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 3539313) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 53332555767837)) (node (node (lf 954862087519273109) (lf 141304358969585) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 140202699579599)) (node (node (lf 981886983818403986) (lf 3522845) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819308695) (lf 138553498501216) (lf 12819308695) (lf 12819308695)) (lf 16040845519) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3195211) (lf 2885984291) (lf 2885984291)) (lf 4094074925) (lf 122060287959238) (lf 62129856929839))) (node (node (node (lf 647199) (lf 140754200232120) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359235) (lf 139103053766813)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 128655343566906) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 120410282221763) (lf 1585320401457250336)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119897) (lf 139653681234026) (lf 66524279119897) (lf 66524279119897)) (lf 123709085556937) (lf 66528037642281)) (node (node (lf 8338730055520019054755) (lf 3408215) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913260) (lf 136904298930389) (lf 110621361574202983892762670))) (node (node (node (lf 5570256915) (lf 8389615677) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 98966247473176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007486173379) (lf 53332690034767)) (node (node (lf 119309428007063) (lf 3195149) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482931) (lf 117661971955796) (lf 1482931) (lf 1482931)) (lf 663629) (lf 9445746397716005191840)) (node (node (lf 6375596055) (lf 3473717) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 6107586627) (lf 1117020816129196200)) (node (node (lf 56628003282983) (lf 3318163) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 52233044189211) (lf 140203773452463))) (node (node (node (lf 46732801187861) (lf 1720444884831944766) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 109962437656616) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077006856) (lf 105785658228184424664121374)) (node (node (lf 10404224882845128286226) (lf 3277077) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 136353804124246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5302214727) (lf 1053968771877191842)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (lf 102816351084699) (lf 990910679573102740) (lf 130857655943338)) (node (node (lf 22542605918217) (lf 3539303) (lf 22542605918217) (lf 22542605918217)) (lf 1441184869865881632) (lf 122060556427418) (lf 132507192074417)))) (node (node (node (node (lf 110512261243017) (lf 2039929) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447385737) (lf 3473779) (lf 128104447385737) (lf 128104447385737)) (lf 1459208065542299714) (lf 68725718556701)) (node (node (lf 1252017190694215698) (lf 141304224751841) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819226795) (lf 128654940913716) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 9371954918371161194654)) (node (node (lf 6241361947) (lf 3277089) (lf 6241361947) (lf 6241361947)) (node (lf 12819161239) (lf 1966192) (lf 12819161239) (lf 12819161239)) (lf 62128917192783) (lf 1071984270166999206)) (node (node (lf 3422904355) (lf 3359055) (lf 3422904355) (lf 3422904355)) (lf 8389107741) (lf 122060220711062) (lf 69826572574799))) (node (node (node (lf 1695903) (lf 8523849851) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 3441021) (lf 96218878664867) (lf 96218878664867)) (lf 56630687883331) (lf 139103322218701)) (node (node (lf 18143619751945) (lf 3326211) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 139650460008506) (lf 132503030833321) (lf 132503030833321)) (lf 129206509461699) (lf 123710025179345)) (node (node (lf 14832345237) (lf 3195179) (lf 14832345237) (lf 14832345237)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (lf 1008921229322191048) (lf 132506789404873)) (node (node (lf 1315075283132653602) (lf 3539287) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1564735) (lf 136903762026649) (lf 132507192090799))) (node (node (node (lf 12013707411) (lf 17181941980) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 117657945423896) (lf 3020251173) (lf 3020251173)) (lf 1035941177416278210) (lf 69825498701911)) (node (node (lf 119309428007061) (lf 3326221) (lf 119309428007061) (lf 119309428007061)) (node (lf 1532083) (lf 126458065109076) (lf 1532083) (lf 1532083)) (lf 14027432139) (lf 1859683)) (node (node (lf 10805829783) (lf 3391803) (lf 10805829783) (lf 10805829783)) (lf 94902964506261946789871642) (lf 51132995624981) (lf 7449960523)) (node (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 52232909905947) (lf 9372026984762365821102))) (node (node (node (lf 99516071190675) (lf 141304358887647) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 110514274869385) (lf 140202833862875)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 1785946) (lf 99517816152213) (lf 99517816152213)) (lf 7449731143) (lf 13208364209916567371846)) (node (node (lf 6509830173) (lf 3342661) (lf 6509830173) (lf 6509830173)) (lf 846779546229620890) (lf 990910679573102740) (lf 7584178253)) (node (node (lf 89464347826477860678582308) (lf 3309933) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644342851) (lf 1810525) (lf 141303419314353))))) (node (node (node (node (node (lf 548899) (lf 9445818464106941382832) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 3309935) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 99516339658901) (lf 140754603065534) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 119310502125705) (lf 140202833862863)) (node (node (lf 102815008776339) (lf 3490073) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 138553095848026) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966989007) (lf 131407277777123)) (node (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (lf 4094124061) (lf 1540282755446358038) (lf 8389533741))) (node (node (node (lf 630813) (lf 206716307046456) (lf 630813) (lf 630813)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 954875284611965122) (lf 123709890977997)) (node (node (lf 10671562903) (lf 1157564759124345056) (lf 10671562903) (lf 10671562903)) (node (lf 8781505959783715651750) (lf 109963645616186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 53332690051153)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (node (lf 104465551376534) (lf 131956831289446) (lf 104465551376534) (lf 104465551376534)) (lf 12396716465226540220488) (lf 66528037642343)) (node (node (lf 12013838499) (lf 3375445) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 123709622509769) (lf 69826438324303))) (node (node (node (lf 1812111379) (lf 8523833435) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 3383707) (lf 129205167038635) (lf 129205167038635)) (lf 113812943986883) (lf 8265136760400524181660)) (node (node (lf 88520954929301) (lf 3514795) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 1638472) (lf 1466419) (lf 1466419)) (lf 1053962173398221003) (lf 141302345474265)) (node (node (lf 2214846487) (lf 3457327) (lf 2214846487) (lf 2214846487)) (lf 16711622825) (lf 5839167571) (lf 136905372803273)) (node (node (lf 99517413531813) (lf 3178845) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 9150593986187843240136) (lf 140203907735727))) (node (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 128653061865496) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 69825364451415)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 7181459491)) (node (node (lf 14966579355) (lf 3277119) (lf 14966579355) (lf 14966579355)) (lf 94905178124557991190806554) (lf 1531270608053633044) (lf 109412288176132714901618730)) (node (node (lf 15503532199) (lf 3260771) (lf 15503532199) (lf 15503532199)) (lf 4094107681) (lf 104576584816600607743361050) (lf 7584211025)))) (node (node (node (node (lf 1597603) (lf 1007667) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 3441009) (lf 128104984289447) (lf 128104984289447)) (lf 15235342531) (lf 68725718605853)) (node (node (lf 810733705035423890) (lf 141304359002361) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 114912455598217) (lf 122610245099679)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416606375) (lf 128657893703776) (lf 12416606375) (lf 12416606375)) (lf 16040714443) (lf 131407277777063)) (node (node (lf 123156108116120) (lf 3457353) (lf 123156108116120) (lf 123156108116120)) (lf 68723570860085) (lf 122610110881943) (lf 62129856929895))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 116561924391109) (lf 139103053766869)) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 3288703017) (lf 123157785346106) (lf 3288703017) (lf 3288703017)) (lf 12175328513094859710530) (lf 1585320401457348688)) (node (node (lf 10537361557) (lf 3309863) (lf 10537361557) (lf 10537361557)) (node (lf 8120639541) (lf 131957099724906) (lf 8120639541) (lf 8120639541)) (lf 123709085573321) (lf 66527500754985)) (node (node (lf 15235080355) (lf 3490133) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 119311441666201) (lf 110620845065368920025317422))) (node (node (node (lf 3422740499) (lf 8255135803) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 3506559) (lf 129205167022243) (lf 129205167022243)) (lf 127007486189767) (lf 9298167940976408625308)) (node (node (lf 101715631349911) (lf 3227913) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 136352864600136) (lf 3959840803) (lf 3959840803)) (lf 630859) (lf 141302345441441)) (node (node (lf 4228112411) (lf 3375413) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 6107619411) (lf 1117024664621465800)) (node (node (lf 98967590600869) (lf 3162463) (lf 98967590600869) (lf 98967590600869)) (lf 12819325103) (lf 9150593986187708924056) (lf 140203773485263))) (node (node (node (lf 29139004497941) (lf 69826438225983) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077023300) (lf 69825364418639)) (node (node (lf 32437673615379) (lf 3178773) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661720085) (lf 126458199326806) (lf 33538661720085) (lf 33538661720085)) (lf 5436465223) (lf 15504007331)) (node (node (lf 8191210140627843104918) (lf 3440961) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 119311307415701) (lf 129207851638955)) (node (node (lf 15503581351) (lf 3424615) (lf 15503581351) (lf 15503581351)) (lf 1441185969646010400) (lf 121510733373595) (lf 13577312605488242360368)))) (node (node (node (node (lf 145138219417609) (lf 1666398938913718322) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121808009) (lf 3359091) (lf 97318121808009) (lf 97318121808009)) (lf 46734143692867) (lf 68725987057741)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 123157382692916) (lf 12819243183) (lf 12819243183)) (lf 119311039013001) (lf 140202699579551)) (node (node (lf 2214830107) (lf 3408159) (lf 2214830107) (lf 2214830107)) (node (lf 12416508055) (lf 139653010145376) (lf 12416508055) (lf 12416508055)) (lf 8781650092566125297862) (lf 127008828350631)) (node (node (lf 6644080675) (lf 3244363) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 122060287959190) (lf 69826572574823))) (node (node (node (lf 647215) (lf 136904768684216) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 123709890928845)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 131953878499386) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243971) (lf 1585320401323032608)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 3825541145) (lf 136355548954736) (lf 3825541145) (lf 3825541145)) (lf 132505178579145) (lf 62129453998121)) (node (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (lf 1135011022429913244) (lf 123709622493337) (lf 132507192090855))) (node (node (node (lf 82814444134824463330082835) (lf 8389369917) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 102264782405656) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127008023044291) (lf 69825498701915)) (node (node (lf 101715631349909) (lf 3244301) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (lf 6241755205) (lf 9445746397716005126304)) (node (node (lf 6375858207) (lf 3506485) (lf 6375858207) (lf 6375858207)) (lf 34638710399027) (lf 6107586579) (lf 1117024664621220008)) (node (node (lf 56628003266595) (lf 3342687) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 51133398278219) (lf 9372026984762366017742))) (node (node (node (lf 10182836931263069331474) (lf 14093884496544365527102) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 105785658223678075989245982)) (node (node (lf 10404368998033204142098) (lf 3293461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 138552827412566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989323) (lf 1892455)) (node (node (lf 6509830175) (lf 3178821) (lf 6509830175) (lf 6509830175)) (lf 855787295844221098) (lf 120960776315028) (lf 129207784521898)) (node (node (lf 26940786663433) (lf 3391851) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 999920078253801626) (lf 141303419363537)))) (node (node (node (node (lf 11275534473) (lf 25233924200) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222793) (lf 3506547) (lf 101716705222793) (lf 101716705222793)) (lf 1459212463857246274) (lf 105180088500219139439820828)) (node (node (lf 1252047977422446610) (lf 141304224686305) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16040452267) (lf 131953475846196) (lf 16040452267) (lf 16040452267)) (lf 8560262138234951729288) (lf 9371954918371161129118)) (node (node (lf 2214830101) (lf 3359011) (lf 2214830101) (lf 2214830101)) (node (lf 104465954128038) (lf 2031736) (lf 104465954128038) (lf 104465954128038)) (lf 53331750395977) (lf 1044962122311188646)) (node (node (lf 6644129827) (lf 3178833) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 123709622509781) (lf 69826572574767))) (node (node (node (lf 1695919) (lf 8389615723) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3473789) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 139103322218653)) (node (node (lf 10330428900450345598996) (lf 3350935) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318457409704) (lf 116561655005256) (lf 97318457409704) (lf 97318457409704)) (lf 129207314800843) (lf 141302345490649)) (node (node (lf 14832607389) (lf 3244331) (lf 14832607389) (lf 14832607389)) (node (lf 12416622761) (lf 139654620758136) (lf 12416622761) (lf 12416622761)) (lf 1080978823360118984) (lf 132506789404841)) (node (node (lf 1315079681447600162) (lf 3359067) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 4228341807) (lf 136904298930377) (lf 140203907735783))) (node (node (node (lf 10403111059) (lf 17181941948) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 119856968712216) (lf 4094009387) (lf 4094009387)) (lf 1035945575462789314) (lf 53332690001951)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466531) (lf 128657088397396) (lf 1466531) (lf 1466531)) (lf 13758980293) (lf 7181492323)) (node (node (lf 12819112095) (lf 3440955) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665770) (lf 46734814781461) (lf 7449960491)) (node (node (lf 11342766243) (lf 3473761) (lf 11342766243) (lf 11342766243)) (lf 4228358201) (lf 104576584825608357357961290) (lf 9372026984762097385646))) (node (node (node (lf 117108257235091) (lf 141304358887615) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 1376296) (lf 3288719399) (lf 3288719399)) (lf 119311039013063) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 126458467762266) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 13208364209916567371814)) (node (node (lf 6509830169) (lf 3162439) (lf 6509830169) (lf 6509830169)) (lf 855786745484361882) (lf 1761367) (lf 7584178221)) (node (node (lf 89464347826474012186542088) (lf 3342701) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 53332555817045) (lf 1153054011731804368))))) (node (node (node (node (node (lf 141841429446674) (lf 1153054011328954544) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104447402149) (lf 3342703) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 140754602934462) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 128106595147913) (lf 140202833862815)) (node (node (lf 120407194820755) (lf 3522841) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 139652607492186) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040730831) (lf 128108608643271)) (node (node (lf 88521290514584) (lf 3375433) (lf 88521290514584) (lf 88521290514584)) (lf 8389107771) (lf 1540278906820018198) (lf 1639371844128178220))) (node (node (node (lf 147339658756124) (lf 141303956185305) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112163609419970) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 1157564758855909600) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 53332690051105)) (node (node (lf 6241624093) (lf 3162407) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 12396716473473078771788) (lf 62129454243913)) (node (node (lf 15235063971) (lf 3391829) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 136904298930391) (lf 69826438324271))) (node (node (node (lf 3422724115) (lf 8523833403) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 3408255) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 9298167940976811344028)) (node (node (lf 84122774184073) (lf 3547567) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (lf 1679437) (lf 141302345474257)) (node (node (lf 4228128799) (lf 3211569) (lf 4228128799) (lf 4228128799)) (lf 16711622809) (lf 6107603027) (lf 136905372803241)) (node (node (lf 94569275629730) (lf 3195229) (lf 94569275629730) (lf 94569275629730)) (lf 69823216705583) (lf 8265118743802991411352) (lf 140203773485287))) (node (node (node (lf 29138736029715) (lf 69827243663455) (lf 29138736029715) (lf 29138736029715)) (node (lf 368677) (lf 131951596797976) (lf 368677) (lf 368677)) (lf 57729796874311) (lf 52232909938719)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834773) (lf 119861129461846) (lf 33538661834773) (lf 33538661834773)) (lf 990906280989769924) (lf 13060772241828601151522)) (node (node (lf 12819095703) (lf 3350935) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 1531274456545656852) (lf 131407411962059)) (node (node (lf 11745419427) (lf 3309923) (lf 11745419427) (lf 11745419427)) (lf 4094042145) (lf 104576584825607806998102042) (lf 7584210993)))) (node (node (node (node (lf 13020446866) (lf 811091) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335497) (lf 3457393) (lf 101716168335497) (lf 101716168335497)) (lf 15235375299) (lf 53332555767885)) (node (node (lf 954848893111279762) (lf 141304359002353) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107668906181) (lf 140202699612367)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416606359) (lf 131956428636256) (lf 12416606359) (lf 12416606359)) (lf 14966972615) (lf 128108608413863)) (node (node (lf 1335331) (lf 3490121) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 119311441649815) (lf 69826572574827))) (node (node (node (lf 13691617436) (lf 140754200363224) (lf 13691617436) (lf 13691617436)) (node (lf 25841543503907) (lf 3539321) (lf 25841543503907) (lf 25841543503907)) (lf 1630279) (lf 121510733455517)) (node (node (lf 14429708439) (lf 3195139) (lf 14429708439) (lf 14429708439)) (node (lf 7583703085) (lf 1523770) (lf 7583703085) (lf 7583703085)) (lf 120410416455883) (lf 1585320401457348640)) (node (node (lf 12684861595) (lf 3326247) (lf 12684861595) (lf 12684861595)) (node (lf 31339638497305) (lf 136355146301546) (lf 31339638497305) (lf 31339638497305)) (lf 132505178595529) (lf 57731273269289)) (node (node (lf 12013887651) (lf 3539285) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 136903762043033) (lf 110621361578709332567638062))) (node (node (node (lf 5570224147) (lf 2072701) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 3539327) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023060679) (lf 1826911)) (node (node (lf 101715094462601) (lf 3326217) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 138551887888456) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 9445746397716005191888)) (node (node (lf 6375596059) (lf 3391797) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 5839151171) (lf 1117024664621465768)) (node (node (lf 1368103) (lf 3211615) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 1794139) (lf 140203773485231))) (node (node (node (lf 46731190542357) (lf 1720444884832075870) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 12101532526851584983048) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 3195157) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 128657222615126) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6376005711) (lf 15772442819)) (node (node (lf 1318945) (lf 3506497) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 121510330671253) (lf 130857656139978)) (node (node (lf 1035923583082487970) (lf 3457383) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1441185969645944864) (lf 122610245001371) (lf 141303419363561)))) (node (node (node (node (lf 145140366901257) (lf 1859763) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289445) (lf 3391859) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 68725987057693)) (node (node (lf 47830433718291) (lf 141304358904033) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 1474612) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769540) (lf 9371954918371161194702)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (node (lf 12819259543) (lf 1884262) (lf 12819259543) (lf 12819259543)) (lf 1712209) (lf 131407143297191)) (node (node (lf 2886000675) (lf 3260747) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 118761685827734) (lf 62129856897103))) (node (node (node (lf 148439304618014) (lf 1153058409375531192) (lf 148439304618014) (lf 148439304618014)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151028807) (lf 139103322218709)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (lf 129207314784459) (lf 123710025212121)) (node (node (lf 14832378013) (lf 3522857) (lf 14832378013) (lf 14832378013)) (node (lf 8120639529) (lf 138554572243056) (lf 8120639529) (lf 8120639529)) (lf 132506252353741) (lf 66527500509225)) (node (node (lf 29139809902627) (lf 3473751) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429847708) (lf 136903762026697) (lf 140203907735787))) (node (node (node (lf 10134659219) (lf 1711436586065559612) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 53332690034719)) (node (node (lf 101715094446217) (lf 3260685) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (lf 630853) (lf 9445746397715736690848)) (node (node (lf 86441664369572614550798358) (lf 3522869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064487979) (lf 102157552558725185994768402) (lf 1925227)) (node (node (lf 1324083581899038754) (lf 3375457) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 17114325167) (lf 51133398278171) (lf 9372026984762366017710))) (node (node (node (lf 10182981046451145187346) (lf 1720444884026638398) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 846773498580123812) (lf 117659019165736) (lf 846773498580123812) (lf 846773498580123812)) (lf 119310502125765) (lf 123710025195735)) (node (node (lf 10404369013426501156891) (lf 3162391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608667668) (lf 139652339056726) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 61029942616135)) (node (node (lf 2214830105) (lf 3195205) (lf 2214830105) (lf 2214830105)) (lf 855787295844221082) (lf 118761551593620) (lf 1071985919098699946)) (node (node (lf 26940786647049) (lf 3178861) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 120960977551514) (lf 141303419363505)))) (node (node (node (node (lf 13423018121) (lf 206716307046456) (lf 13423018121) (lf 13423018121)) (node (lf 128105521225897) (lf 3539315) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 105181121531399715726917660)) (node (node (lf 87421443301523) (lf 141303956250849) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 136351522422836) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443769480) (lf 9371954918370892693662)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (node (lf 104465954128022) (lf 2064508) (lf 104465954128022) (lf 104465954128022)) (lf 62128917192781) (lf 1071984270166769830)) (node (node (lf 87650737709102135901454371) (lf 3211601) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 119311441764553) (lf 69826438324327))) (node (node (node (lf 13825851550) (lf 8389615707) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 3506557) (lf 129204361732267) (lf 129204361732267)) (lf 12027664488512367419458) (lf 139103053717709)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131953275027628) (lf 117661166649416) (lf 131953275027628) (lf 131953275027628)) (lf 129207314768067) (lf 141302345490641)) (node (node (lf 8117414157133615939732) (lf 3260715) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622745) (lf 139654889193596) (lf 12416622745) (lf 12416622745)) (lf 1080987069898670284) (lf 136904835915977)) (node (node (lf 95119098552483) (lf 3391835) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 123709622395033) (lf 132507192058063))) (node (node (node (lf 12013723795) (lf 140754468700348) (lf 12013723795) (lf 12013723795)) (node (lf 368683) (lf 123155503644696) (lf 368683) (lf 368683)) (lf 1035945575865450695) (lf 69825498701903)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466515) (lf 131955623329876) (lf 1466515) (lf 1466515)) (lf 14832738507) (lf 6913024067)) (node (node (lf 14966595743) (lf 3522875) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665754) (lf 51132995510293) (lf 7181459531)) (node (node (lf 127004935774371) (lf 3490145) (lf 127004935774371) (lf 127004935774371)) (lf 4228358177) (lf 104575551798932480008470554) (lf 9372022478413690945710))) (node (node (node (lf 99516339626131) (lf 141304358756543) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 128107132035271) (lf 123710025162959)) (node (node (lf 102814874558611) (lf 3326231) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 100949364644900102929465414) (lf 13208337187768711561254)) (node (node (lf 10625756950164884652056) (lf 3211591) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1548349) (lf 52232641470535) (lf 8389484621)) (node (node (lf 89464347826477860678582280) (lf 3162479) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570617411) (lf 53332555817037) (lf 1153054011731804336))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc03680bc9aaf0eec1924d55800e24a4457ca33115d354e0be83f296ff05ec5b6cb7f006d249e0138b6d124d24ae132826107e522d601b88e1116a24ac0eb4d518eca133425549e993d2353e4648a231039353603682f098af01c462b4d4b82fa1aca6a4c1cf0df9351e19682c707020bba6a2c1e506492346468802698930e5c1968c489a8730fc4104d418a8a34fe038856296f70ccc41048ad915a2dea69ec4390b0134ee40e80711a7328b460d85629a6f0e5c42b4d35858e34ce03882f09a6300dc3d688e513a62812697c231046a17842ee80eb01e234b625484a516dd34ae1e08874932328c44c843b5880e137421543b3876a00a41d94d2983420c541824d2783ca08a2692c1e90e39348e3e081e90e3534865e784c0884b13942124d1f9612169c5754d1d8b5616f45744d1b89ca10aa68ccb1b158a1cd453e4d178026030a68acaf70b422b92689c59508fa166a5c9c6331725344622687189a1f168c2cb4d0d8e761c6a685ca251a130cb44104d07900e0a5c3fe4d05917e27643574d03949231e440e498d94222632680c1c519ff0b4c1824cfd85aa2e72360c6c101c933ee32886ae99f330545124cf7903e23145164cf5868e20ca679c34d106533c61a6883099df1ba438c4ced982a159a675c1cf064133a66068a3499cf16bc41a4c258f2a3092672c7b71781338e32d8ca519c32fb42c04cdf945226d2498c6ff126207f25d3cba70b01337652289b099b72e5c4374cd991821ab266bc30304ea0c124b2c8e31406259266ac3ad10b9334e36e872519a310e437d4ccf8c5a2182647c4ef191d333631b8862939b28c44e648e793aa22f601b88bd11cd332e1c6835e999314843594cc793d229144c34cc58a9a19442f04cc3902e1dc2660c10b0bf132fe1938832997b0eec62a4cbb934e28e44ec4cb9880a116a65bc7a910dd32d61a0883499670e9c4304cb182160df249bc8c7126d24ce5148932995f05ac656c29f07b532ae42b8b5996b22542654cb591351329e0f2871a975f0b6c5d74ca58cb621ca651c69319431f444414c9f889e1c6264ec1e51839326e4378c99981a275a614c8851852221a64bc29f007d230646089da972f2e5c5214c95868220ca649c94f12d5324632f86b3191f13c4437494f9472253a646c72b1045322e33b8594991314e4643c749100d3216516890593c22412608cb4f0f2a3042641c79510e1320663b881e98ff1d144174c7d8f3e1c0a63dc4230ae131e64608a26921328c44844c77944e28a44b64c758e96304a639c87309fa21c2638c2d506ed31be01b80f511be242e519890a98db0fc43f586b298d72084607887298d3160427d886e98cf1e6c4374c659192290c4394c63874e0dda630c2db063d317e3f383ea98bb0dfc42e4c5b8a62200a62cc89d10b5315e2a2856498ab0b4c1a0831e98a70e1c42b493592a607f4461c8c312693146448885a989f1a2425e85f8989b10842b84c4b8f7a2212624cc411041311e22a859a988b18fc42d4c439046310642b8c3f944a28de51c8a36987b22fc51b8856987716844194c398caa21ca61bc59d0d02165261ac68d0b3530ce1d3885c9863308c1774c2f8c4617ca4abc8c712ad30b62d38bdc98570eac4304c298d2a309e3e2803e984330844d34c259192290c4384c23929e308645f8c1f944a208260ec2d3067a0c8260dc8c5135930664d68c1793c2255260aca39134d304e1a58834982321c4607ca23181b29145214c0b8df630265ea8a22980f289c5148a0c980b1a2c2cd4c038c02215a600c4370df52ffe4c68a1114552ff64388bfb94862324511882097f328844954bf786ba2566464895897eb1cec3de871e97e7113c5f2498f918a263a5f8c63710b52fbe21e858109fa1bea5f6c9b5145229225f5c44f0e392606510898097d31b7440a4be78a9a198c21e858097cb167c2cb4bb39766253a5f1c2d306820c825f0c5a717bf1ce45eec89f105d2f6e22785ab0b2d2f66487893f940624fa5ebc2c7071a0bba5eaca4513d12f4e09e864909be1dd25e8c8950b8220ca5e7c4df10b52f362d08594979714445e14bc98fa6144401f4bc7849a1dda5e2c7b50eed2f0e151803e9783224c4414bbf848e0df2498c9e9148a24c25dec36b0be52eee11e837897730f545dbc3d3007d2ed63e1888f11052ece51c8a2493df28444f74bb180ca158a5d7c3d106ed2eb61ea869511152eae09e83769753042c2f94ba7972e26c25d2c3d111152e8e16d837697431a445cfc68f007d2e763748818973722fc4d38562973301ac2b14b97919226925cac8c9136216025c9c631005d2e461d58b8f875200ba5c6c2e117170b8c0074b8985b60dd25c3c88d110d2e1625b802e97071f3c5c0c7cd007d2466013817f11a628cc48c4b7f91be22c601388b111a52df63c686fc96f722ac0034b798dde12fc3ba4b778dde2dd6378800e96e701ac5b8c07316df001c01388ab16db28c44684b6996d223725b5c99116d328c44ce4b67875221825b2c4bd16c71a3c2f84b4d902e2d325b0c44f0b252d7e25c841096bb001c01b88af1466237a5adc8df006d2d664608a3a96af28545228a2296ab1024203876e96a70d0c0724b518152165a5a7c725103d2d360f2871c96971c541924b49811215da5a3c72510392d1656d872515bd2d0e58e8b170e4a2c6a5a0c12d005d) (ReplayFast.packedGroup 6 0x3562694c2dd1a5134ae4238d2a99a71e346694c7d8dba31f2768c34f1da13a9616e8ea49d930d3c7644c6385aa318a691c6ed1a4534963768d24978b1ba45e24f17907621c2767c26d1d9d398e26e8e629e2b07040e2825091571b7c3708007037622ac518891e9e2709ac15f4f1185b63a9a787c17d06560fb2786c13d0c9a3c2e01683b89e1312f42f84be988ae1c8250bca39142e2fa2783c4bd0edd3c163ff8507100d3c0e25e86e90f921dba780c01b093d3bfe25e85149dfb31e44104efb8036039a4facbfb1af52546514895091bf28e44fa48d390763bac3d2803711be28cc46987810efe009a77cc16506ed3bde2a68ad29deb09141ba4ef3824a215a46ec8dd006d3bc634088869bab10e46ea4eef84ce0bba776c47108e60fdc20e4eeb8c2e3ba61cf88569dcf19844394ee5824a0bc26b6cd6d0d69236601389d311b13b8e3328ee18a9a160276fc60115a9283e5078a1113b93b7642b8edb946e26ca76cc77915c525964b28036915f22bc0034cc399860dd24bcca2112f13b5e2278cee9dab267c4bbca3312ed3b4e3a588309da31d2c41bc5c3106d3b3e0d181ca9d9b006c06e4ecb835606a41ba4ec98036170c0724ec78bf61aba762c5c310693b0e13683749d831e2c4454ebf8f3e21ba75ec52516d32da401b4e318caa38c275dc24d06e93ae622385929d6f1a2c4454eb58e963712759c74b10693ac625d841099b3153456a4a278a6a20024d8ca23148a26c45138a29149233644374eaf812a0c8a756c03711ba232a755c6e90ee13aa614c877092fb28c44be4ea783ca0c72752c1eb06493a8e0b3816b17993a863958439103a36a42c44e459476276c30b8e4510ad3a7e33788729b1b1bb46c64e43901a204472188709d3b02fc05e817d14f6004c5614e9b88b2140c28888009d330f3c5e54c31901a30c274bc6410c7e00ba74ac63b0c7a00ba749c6590d6613b42c04e91805600b41d84e8d868e02a474680e51d1f121c2cb4e8d826606240af85949d1705ac1ed4e89860a0c0409c808e9d070e1c5594e79858a2062734c7471b2530a673c889318523a0c14a87c51126220c3408e791cee39a44014e87942e2052742c4650d593a0e73c8e8187b200fa73fcc970e3d39f63e28e7b87a6221273cc6931769201615c87c5100939de2d58c7e9ceb0f644434e7384e60ec2738c2950ffd39be44288830d260f5c7334e6d852a200a735c5a10ae939a629d84e310b5399e01f83d90d2a221a732c1670b35237651888dc9cc7101c2614d05902a34142c04e619152220a4ffca3113fd353e6a789b09cbf0b1c1774e5d87a20c9272dc0b51b21396644688829caf224c4174d7b907635ea462c071118a28fa72ac2db0649394e12687749ca31ed440049a9945226a2727c4bf0edd240e51489029c87390c5254e4d8eda17e2725c8130ac5262e514898a9c93167c5b04e478fde1dba722c11f0d5d390e4f786fa9c830c6440c4e3f885e02542cd4e3d908621c271dc76d06f91fa63f483f09c730b7c0864e378f8e220a71ac2db103138ce44787bd110538c64228dde9c5f10e4716c5810df638ae4f789b69c53303c4374e219c4221ca713cdbf10dd38963c588709c47153469e4e21981e207a70fc4131c2d3876251876e9c3728445074e1985aa206270bc81d1c2b33e42b04c17887237046f58580935b26b460b82f09c270f044384e11944a208a707c79508723836670886e9c170e0416382f091c3238401b4e098872161a605cc0b1039381e61f881c9bef1cc46fb8dc09c0b00dc4718a0311fa026a701c5211c0305f435a4dff9b3612b26fec2d3103137ee64c86ae9bf305f43578df7918220924efc9e113bd37d6005810b1b1137ce3db888a9be3205c3b74cd9901616124dac52119b226d2629c84118a537be4208d369bdb0f444424deb99ba275a6f4c79510dd290e5218a451411379e3ee876e9bcb02240734de399d2215a6f0c7950e4a377e681886e9bbb1abc42b8ddb946e27626ecc34701c9375e3c68dd58dba1bea6e9c3bb1109343e0548d0e9ba30f7c3574dcf9b6a20626e6c76906f9372e2d78cf29b37210c6cd4dc98e623704460881c9b8f113c39f85ab093d37162d588349b8701c41794dc18a421ab26dfca4913db28a44f64dbd949a306c2b04c219842158a6ddc6e90edd36e605480e49b6f0ce44104db58012002c3794d05936628e450b49a79a0a269a6d9c33902fa208435788c19182289a6d8c37f10ad231646289ad1b212e9e5d38d909b5f0ac40ff48c9936223244eb86ae917f01c46c889a7117e27646d6c17d0d5d36ae19d8da69b5333745114da78e6e208a67bccf71371369606f831301cd368e04a8c549b4315142b04d9f8a42367632886ac9b371e3c4374d99885e126a6cbc345064136561bf88609b270d2c4184d918a8a158a5abc81516ae208a6c7c1eb0e4136360f5871c9b1705f46644d89898617e26c3c3c118713616447885c9b07223c42d4d818672208a6bfc6f3103125c652783ed118f231c4b84d7d8f3e1bea6bdc65b10dd35e60be8013066a030a6b7c3411add35de21c86fe9aeb1c8c40e4d738f3e1bf26b8c54f115935be16983009adb17ec4304d6b85a60c1a6b4c5490a962dba6b3c06519fd359639c88991061358e17c88609ac3226442d4d5f911a216a6aec62d10b5356e3c588009ab3)) (q (ReplayFast.packedGroup 6 0x3027f9c5a31fe302a42ca4fef8dc63fb62a989729fd7074c0e88b5c9fd30e041784fe782f61aba7f2c5a30ae138a6714881e9fc723447f0c5ff1fb93f7e196881e9fbb14743564fdb9a8e07e60fc83ea9fb339245f98c9f0a2605a434e4fd785620faa7cdcf9b0ae93f56054831e9fa70e247e8c1b905dd076610081ff032207627e7c2b113713f3674b885a9f972cb42908ac89f3701947cd82f09f0f15145248a4d1352337c7c38912972b2e545114fc993be1ab27e3c85d179e3f1264dc795193637027e2c13d0c893f0e5f6886e9f8301c42fe85629f7f32947878fbd918e293a7ddc51916d93ee6158832907d53ede5248a47149e25444ad88c71f6b0bc41af8f0f07da045402281431f6703d403b88f112193ec636e879f12e63ebe523886e9f5b144422c4fab8a0614ea4cacf570d2e3de41a9899516122a5c5908fa7163a3d6c52788c707820e047878a610b763ea64fc88329f4f29f47ae8fa09f4b0f241e38b6c9f47205c18f4fa1866220827cfc0b50d5d3e7639c88309f370dfc4314f998b7633d27cbc095063d3e560788b6e9f27128c3ba4f9191f2026a7bfc5b71eef1cfc41749959eee0eec7bf8aaf132a3e3e5848aeb0ca22bea4cac995109a2bea7c6c2a31f131f347404995932a2b6458e8a7d16122a5c5758afb06620b1c2a285fd104228945118a2d182a25cc66e8f8793be16047be86ac932b2b6458f8b09152e2bac57d8e590bfa0b1c2a28f87182a257c4b985630ac21774201806b09963e242c08cdd13ae1ab42758f8d132a2c5a7c6ce330f8e2c6c58c8dc10dca3e2e20d800712f53e262fe85610996158c035840309e6265458b87c70ebe2c627c3c545058e17f44d989d90b02161435686af028a3e1c48889a50ac61584038806b07ee1194267841b12ea23dc04d4f878bfa1ab427684011efa26944a585e10bba03c42648f87132b1b8436e89949f0f100458b8e330f8e2c6c58c8dc10dca3dca7bec40109da158c2b0806b08ca133c7be4f858b8633d27bfcf7f155d3d9e7b38a7c9f070b1c4b94f679ece20827bfcad91eae2bac7bc8afb0a8a2c2454b8b210bfa0b1c4398a49148e29344d48cdf1226257c4ef85611b22160420085dd0d5a132c232806b1efd3dde4438f77155d3da67b480f29f030514025811501e53dee1a388309eef3de47bb8a969ef3211c4268b069eef2b641638f5716122c845758afb0bfa15347bb8c1512be25cc2b08d910bc217741fd807100d603bc2658f7b0b023de47bfc4f31efb106c4ba897d115a1b842204f7b923a29347ad4f798b02161427984650d5a275c6068873078e38127bbca471eb53dd616e81ee9ee713cc220800713093dc62fd885a932b12b445989949edf19445544f6d952619445484f6b95ae2b543288ad29ed3242c5ad4f6786622a5a7b2cb5b11de01d27b1c54d0b093d8619b8f5f865a29ba7aeca23181a3d6e1e088729557211c4228aaa9eaf3d5c7ac8af90cca2ba27acc6550cb62b9a7abcb1515ee19445834f55847e1dca7a9c577080a165a7a8cb110c022c0a7a7c6931e9b1a5401f4f4b8a0a143c24f4f49801e10342cb4f478a3e146c5b64f458912123c4004f43962a18045834f41853a0a840d94f3f83d21c8279ec24d0ee13cee285876e9e731cec38c4f37908220f45594f358ef2299a2a0c5050a813cce28784609e6320fc41e8afe9ae71b746b94f2f82ca0432796ca4516353cae290801308e13ca634b85130d3a00e40b487dd0e16165a793c5130fba3c9601c869e8d371bc416b88188d2f1a6c01d86969e4705a42cb4f21908220ec55d4f1f8dde206278ec16901613c6e37587189e331ccc58e4f1385ae20640d383009d0f0c0c18482d7038d29163bc8b1894732c24519c60115f528c651486490ae128a62bb813b0ae1288616c8818943f02b418f4a1d907e21045554a1b84d61dc24f2c00905b2279250ccdef152d285638d872109061d52508c02b0219280e399881e93f30d1c53049e78bd21dba4f2c08313c30c1418189d384ea071a4e3c4bf096e17a42138570938716dc4dfc73f106926f625f8410937305f419a83f292cf0a44789402792ce009a003c967000d23fe4b388fe925f259c49748cf92ce233a01bc9d3006d22e64e988b89307274c4c148f593a623d2373ca030dcd235e50188d69177280c45d48b7940622da4cbca03132d155e51085569167288445949239442248a47dca2111f523c651088f0919b288446642d194660b424d1ca3313f1266e51989c6932728cc4c9493b946624ea490ca33124123be51988ee92c728c44b14939946224e247bca3111ed244e514891292e728e4743495f947226fa4adca3912b52446522891089ff291427f419f948a067a4a5ca45137904a64b9812880ab25cc02a494592e6257a483c973120d236e4f088da928727844e1491d93c226e2147ca11051d205650f8814922b287440a491394322052488ca15102923ae50d88148dcf279437348e993ce1b9a2abc9a30aad13fe4cd84fe85a3252c168428f928a0a3a472c943051d067e48e819e82af24540ab4129922604a2471c91102510156475805491b723a402a403791ca00da46bc8e3006d009e46d802691ab235401348bb91ae009a003c8bb000d22e645c8006916f22dc00348b39166001a5e3c6f1178d34be4258d2e9b9f01846e74d598656) (ReplayFast.packedGroup 6 0x2cec1e0900515ea32945248a47149e256c4638fe7207d417e2d78ff0a0bb211c4108a25129e0f041fdc3fb1a8d028e7d581f90146211c5904e1f8bf6387a051c0a31641416e1c09036a0b3151457b505791ba0ab44685055935a3642829c2dd05d30b7c00740a381460ba48298f6115094136054904ca0a70ca41745051a096166c827c689007d41362d6844f0b2d412e22b803ea08f0a1c5b64d699042289460a904687f720845118c0d10e6197c3308871144a253c819895b182a06dc163904b12b630540dc81b7058e183c80a8d6911b22d6c4b987a70f560a1c47483fb06ba0bb42b2504ba086412c2a4856107f625ca825c8b71166243c47080f5050e0d92823c8dd11c22d6c4689015082e22cc821c54b00d6308220bc549082e158280dcc7912b90ba62e780a305d2410c330865f0782406c438904b12ae28bc823504b87020f0416385cf20660bc4035904912ba0d7c637835ca09331e4823c8211639410e2e7901b1eb540f664786aca03729244a88fd320660b1c52788c7148e256c1e083811fce0fac1af835d1cbe0bc4154819320790e2681d823885d30b1c2e78a8507820e041c4882110e221cc51286610cbe253c4ad903305e20d7c1ae806b18dd028e17483292036028c174500b8b563dda051d00b1eb60d4c42e885b1d2218cc1d8885d10b618cc1bf886d0cb6193c3c583532086253c4b58f0f0145410e42e885b0c660dfc3c582c706a60bc403880a297b303d45ec823881472bac0518a60a017410c1e4900aa08b2c6c3c78b18a087173c821501b9c260ba480d865f0cc20f0452489512066291c4ad82c70b9e21741bf82f106be01ac07a890b149e231c1f582a916b5406e80d85cf05d221bc821ca49148e256c52788c7207d41062e18f76a07f254481982c707820e041f58e5f05e20d7c1ae82a9055a06dc81ec06b01ea24fe486890f127e08e4459903b8a923e46371891285d30ba432d8a771f220c9c41985af20730cac5284f9185d2193c32d8a7710b62e4c3198631058e0d4c7c8878b10da0e040518a51206f01c47878c9305e1028e2d785950b26029c051810d0bf2142420584c3205f003c809c6f104861dc27c8c2e910b62e4c12b86610b9e0f047c8887085d30b1c17483c1070221cc5248a47149e337c4ad88c706be0d74787828714a20e241939037106616bc53b8545122616042c2819d09f610048094389949e231c523895b149225441c083c10b9e397c7f383891f210ba64378a4919be291c4ad82e9079240bc81bc327058e0e04195835f14a2052c41985af14ee40d62a28584a05f0ba480dc3c910de402e52788c71fcf0e040ba83ec85d30ba412b8b9310b50e261c482c704b60f041ae4f91949225448198a4712b60b1c1e0838106be0d7472f82f1008a406a174c86f149a277c17488f58c263f9a175c54512250ba6805886f0b9e0ba41938a4d13be291c4ad8a4912a20b1c1e0838106560d7c17a8a51008a03d4419890f0b8622ec47a8a7285d3402c193886f148e256c5248cdf13520b1c17582e907820cac1af8a51106616bc53b85451b22161480a804b1f21402e4378a4912a240cc817900aa0670b1c1c5903180e60bc2817ca4712b629244a882c70b9e0f041c082f106be0d74035901b832603d44868fb7924606ea7d5c1f91f56211c80d8b3e9f5707e47d58fb7167e173c811ca8720462cea816c2f1022e0d7a815c01303fd40a62668764a04f242c49d823906c6011407a5025802611ca811c33115c60f047da8ca510e221cc57a84fd0c9e198480f881f0e5a1cdc5948e49159d3ede80d8d5d15c229d41988fb70cc2197c810c821203f2894517894f12b6231c16383c10702407a7d5c1f91f562c7a7daca4f118e291c4ad8a4912a20b1c1e083811f693eae7d5901b9aba2b927d5c2c70b9e357453a8fb70c9e198432f865b15a6216c3188b9320360f041c090211f5621c44b6896b12a2256c178835f06ba011408b8c6f850e31ba810c381058e29245238a4f12a2256c463901f85e20d7c1f58f0f07da011408a82a9203b01dc47888e0a0370c9c19788330b5e29627d5c85d06fe09cc1e083eb1e1e21c41588a590f162b7c2d78e7710063eac2c94fb7858e173c1e0838106523edc4394fb3808a3eca80cc50b1cc507e654b81f91611405e3da87189f4f255460d8f710ac526564a28a4e88072c2c3ca8b0e83f32c840fc89951ef229f42018ff91f4d4056309860f116140461988fd3858e3f4a201cf7908063fe48084d69836e06e46b4501396b6012c45750119ef23d6a201c4031639403e27584ac88073fe42018afa9f5315242a588ac91eb183c7ee44039f52293c4638a4712be256c5248951058e0f041c083291e1e0d7c72f82f106ba0fac07580f1036e06e41548239128224f447a88d900ee17fc2a385dd1226100c459500d9b82299a7d4ca4f118e291c4af895b058e0f041c08f0f06ba3ea42d78a590a8e17f4697500b98ba397a804cdc11579401e52890058b5e33d20fccb0903f22a5a801cfef12e640062aa88b29c430f0419b8e2083f32c844ca8f79058e29f4800833115f619541e0838110e62924527895118f2231c17781f9103d40067bc8afb163a19542d08f5b1066293c46383c107023c3c4fc4fff87ee110a7feccf514a13fee2d0882e9ff3195457d4ff78e6e2b127fac01302fa))) (q (q (ReplayFast.packedGroup 6 0x40545ad50cb89b222c2864c93b0471431e353864f0bf6211c16385f301d20f041c0835f12b225a419483ec87f70f041fd505b87020d7a1fdc3311f4228944a7884707f54086423902120b63d6a862c1b705e5416e53e865f0cc2211c197905b15c2407c5bd4d4d858e0e2c6a6505b865e0f04824c2c720b540864239021150a29d47ad8847058e198432f83c110e23d841c090431042289460a894f12b6351c819835d0326096c1438416a043211c7ad88470cc2197c8248ae106624082824c847078221c48628329209143163c5865b0c9e211c163895d218e0e2c862835d06be2cec5348af3045a03a405485f30bf216542cd8631081614242d6845b1d56130a863c96d12ba197c33085cf108e0b1c1c0832907d60d7c1548b5b121603d48408c19173143161988821176640ca845c33121150e3e1c7825f06b9430e1e483c716b543061e090a88147028c54b50bf810204fa85ec873078e0f2442b86ad207a0e3c2698b6c86c30d741b082cf01e942ee16e831ea15f136c29d50a9870e254e0be83ec8297184462940a39642254c1a980a31e4242a4194814a9dbf184476f414b92a6028c1a98f21029642a653d8a79078242d20a5cb0912a60d4c0518f21078242d48548821160642d4816814b0ab242ec52e90af10e6291c51b90aaa17742d485d8a35181a32948028ae6a17742d42ac90aaa17304dc07350b794c22bac562904d162d052e163838d029642d456a86111bde28d44ac8c0d06ba21c44398c73050e198484250b58c0219546f78ce910e5052e0a58ad8a0e72b6c3ca8ade82970b1c1c686111bde28ec4a88e5f20663f4c17881b700d618446f78a3f13be28d46068a3b13520f1c1e490728097052c02580f4a163350c6f7495392a62c820d2c1a51031428e0a88147018142360aa865916b541fe0a6908c92a7254c5845047858e0e346f784d917ee272408d812506be40e6178895112b9272630e895791762722373cc2305e1014e26c82c7071a18744e289cb139224240138fd304be1e044a6895706c628bc07a881f0002000c029872d0dce24424a9d07f0b9e0b1c051838d06a63c841e090b114ea254c193904710e629245238951146e256c6f78eeb06be0d7430a825f11aa23c449190a3150a40e4859c5bb1065428e199825f214601dc17a81930375428e000804503760bd2823c3270cb629dc8238c3b1509411e19990a314a1254e163838d205a254c4398a49148e254451b895b1cbe37bc1ae825b032618547dbcfb711a9254e81682c7071a198432f8953147628d44a88959181a0bc41af835d10e2011463749538cb629dc32f86610c9e40b4163838d1bde17ec30a86a5208e208454285a11cd63fec2b8859300ca1c8c209842f08f20bc45398953131a11b2823c2c7144a288c4a7895b181a397c1ae887104ce411a858c3531e420ca4858509da13a29a2858d02d216142ae855902d858e0e3481650b18b9e0b1c1c690b1147628d44a88959181a0bc41af8873008a198407a890d11e242bc03b50b18b9e42ae163838d1bde18545fb90ab10e629245238a4d120625444ad89df1cbe0bc41af835d1162234445d81b7008a42344cf893911e600c4019814b028601dc11c87790d6603040098524a05b3bac51d8a3512a2256481650af8cbe1984163838d215628ec51a895112b23034178835f06ba21c4856c06718dd42ae32f8661058e0e346f7861517ee22c446c8b5b13f642ac4388a49148e25444ad908d06bd42ae3d3879d0f0d2fde1638bf6a1530b1c1c68a25144628dc4a7895b181a37bc775835f10e61854330908ca14f28fc4ef86ae9fbb18547ee50a58b121604027809aa147193c32d8ff314ed428602185510b09427e28c86b2a13b193c32d8ff315e5426e2d085bb14b542663b08238a12f205c38d509594b2417c56950939cbe3f4c848c1b716dd423e2a8804b0b0942361638fd305e222ec022890f01e9422e6119010a0ff2c8405183531e420f0483f8b08a1130b1c51d8a3512a2244c4ac835f06ba06743b18239004606e407a806b05e9421e48488d0a10b0b1c1c688d711ba243c8428def0c32186c4688bf79fa6097c5fb894ca10b0b1c51d8a3512a22564840835ea0ff0b1c1c686111bde28d44ac8c0d06be0d744388873050e41fa841c07305e941fe32f866114fa173c83f5081858e40cc178806b01e941fe3088def147625444d482c7071a2d6c4858b9901ea01cc17a8563036e41825ccc54b173123ae4f788ea98d319b4634507d89f6160283dc78511a141e63368ce1196d41de19882c7071a28945118a37129e256c6f790111cbe40cc17884d9036e01ac2ad88d111aa22cc488890912721b8c07a907584720d8a839c417207b197c81e441791ba105c5ad40a381462a5a838ca9d0f2a2a62837c06f018541b60be8a52a0d71cec64f5069a0c2385a833c5ad1fe1419646e8b5b202a41948308c20a0cb01bc034841791a2105c45750638cb640d2051c0a3161140fe3cf8b0c9f570ca41c083c1108e0b1c4a68955129e25646068c1b12d60d7c1ae887110e60fb41f5814f050e13f408a82ad11ba2d6c45e891711a2242c4ea817f01ea19c403885511b2213542b241f9961e1e3c58640a3858e07e47d580a3150e2cfc81f8a6b065e0f0482d50618a92152c457505d8352093a81fca870652211c54385cf20ba) (ReplayFast.packedGroup 6 0x18dc2ba5145865245127edc3291fb6451c59a4fdb8652451c1948847078238844398a49149e25447ed51538c4e216a8a8c523229f009c4d0514d8bce177407880eb0c0a2dba8a5c8c722930f048a15147908e0f048a18fbd10e5451658d83c1228a280c58e425d92da25ac4b4895112b630347e98e5f06be09741ae5145945e231c8a1c3811fad3f6e4638fda96c316945b04fdb9fb62cd28a0c439227f1bec4078580a27b1ce441a513b866a430289cc6170722215a84ec2dd213944de20e913592f22352899c9db1c8a3f744684e5b99be26a472d9034a263292452689a919be277c6c88f9f206944be140828b03fd44b65fd8f16a2570cd4894c17d07e1449e37081d10df944962b89123880e448626e84268147028c54b511f8be644766378578a2370f044a951198bf6365288bc6e30f0d429e8538deea22b10e42365113919a2352888c3bd077e2d72887c5470ac1440e11680e906c5028e0518b20a16b10c488650a982f6049435750998b3e15c2844c5a30ae9420e31685748147028c5845039833a4262816c2c70bf6174c735835f00ca40e27dac95105e13ece46c8941071a0b1c816425d98e621c40db814f050e2d6c3c790c8814729f4051838d04ba211c1638fb3078242d47da86111bde28d44ac8c0d06be21cc6398871029e420a7dad089108e42d41948fb510e64256652864f212942261c682c722060cbc42390b52151420e1638a3512b20d74143835f1476254401b88d716b6250448790890a96418407a81b72105440e30890ab16b32d646f750e78e8a20d2855c32f1a6541fe5ac82f0a05b2f5c83f91029f67028c1c68847058e156487386550cc20f048878329205a42ac51d8a3512a225641788fb306bd443e32a8559108e0cbc854d0ab065e290446390a8a1cf156442383c1216a439c439510d8a9e1602885cdef1bb61ab2884c6011bdd441e3ce823911b22502882ccdd130d440e1b181b7047142ee6e08ac4a0931e5458b501f86564122051c0a314f924fe870800e81470974051901f127e2c7a813c34719cd3e4e04a90349b0f15142c04bd981560c7a49fc847058e226449f8bd907820e0419482b107d625b44b5896912a2256c60682f11cbe3f4c1af887310e231cc08b81b7029e19543ce8d2f8f1e409c5ad4bd9908e0b1c56f8b011b0e19542a385fd07820e04523897312b6257c36d835d1a5e17741168f93165924fe2e790bb17b229245238a4f12b6231c87e893e937f170c4df510186fe0d7a6ecc0a90b5e376287fc5c30e7e42061a38834927f254442382c715be0f041c083291fce0fac1788e5f06be0d747e982a9008a06dc49f908097b3173c42382c721fe3d6c33083c107020ca4158887107d61e743c7896d12d625444ad8fd305e2397c1af835d008a045c0db8bd8a1ff211c53383c110e63294327905f15e142ee19783c120922b6284dc5ab16c1407e42382c70ab2426c80f8b050caa0f041c0832910e629245238a4f12a2256c4638e5f05e23f4c1ae835f21d60fac0db80eb01e20aa485d50fb9296275a810c32f1a9a3f4c458501f8ab209740518899203e40845248a47149e254446390fb21fb0f047dcc3811f7143ee4ad8847058e2c041e0838106520fb41f582f11cbe0d7c1ae8fd302f60aa402281b7217701dc4768939115a3fbc11c5021a03e211c1e088730c9e19548104d87908e361c580501f81460974876901ea15b140c29f501f865e22641e08847058e21cc4388c730caa1984580838121d6407c3ce896d11ae25444878d4d05e2019c07a509b8ab2173c1e0909b21ce211c4398ca50c9e2bd487d884710e6198463988710b9e0b1c197838121d6407c4b6896b12a2256c6a682f1215a0d7284dc3c104ba43f42e78559108e0d4c873862d10e63294327909b0be217cc2ba857118de021c03e8407068e0434007816302c242ea87ec62d0b9e156442390e7203e21cc074864f0be543ee7f98a6aa1f3101423c8426a1ef39ac63785f2a1a343442f8425d8146097442788a2a163184485850f58c2601cc6c850f38a3e1ab2878c2df1031436629090d884bb097458e50ef93f61e2286dc60321b543b652788c721d70f04874c3811e1d097612e8a7ca1c7143c34e425da1c609727edc3811fb5439e42383291f6943962908dc102421aca871ca4906623bf212ec25d1611438616e90df8de2206286ec7c90f9600fa7adc8471eb5436e07585e084bb211c12e8f5aa1b31cd481250d7802611ba86ac16500c5434e63785f6a1a305942fb50cf8d66134435750cd83da1c82863c4010b0142760f3831ca0472c5c6778b1898df04b402c808c84bb0974423864f0caa31bc59d8b030c5a17cc07483c1213a407e16383811e1e0d7c772c95b12d531be32a825d0ab2211c811901f06662084512895b0caa193c12e8847058e3b9453c862d0be603a41e08c6e9dcb407c19988210cbe1984772825c9fff004c2388fff08e5407e80f825c87170b1c1c550219eae3fcc52e501f8cb6193c80f8a771fe6294280fc3311f42197c3308ee58ab2211c80f4c6f9b2a0d7a12ec25d16110fee16382f106be0d74035814f18dd0976423825d1eb6195453c8ad507f62c0a12ec847204209747ad438b87163b9212ec5fb058e193c8638a8514ea17cc074865f0cc2211c1e0887104ba257463c8f6684bb0d941af825d050e)) (q (ReplayFast.packedGroup 6 0x47f641091fb98ee0fb28fcc66d086a16028fbc78f1c7947d63a08834a3e70e5c038861105e225544a88c1b1476158c4058d36a13f196484f49ad80e226b46a051f18f4a23728f7c04501e547b641091eb9b52161a8f4c62d0af1479e32a884510e617841dd80e906ed258645d896085070a0c46e51778a8e45da8f2c59b0b3e116a8f1c019017d45de0389176a3c324445114fe7877e3f9a8efc84707923b9a8eec5470ac5476e4488882a3b3133c2688da0a3af47541f68121023a36428eac127024636428e9c5ad0b2936566ca83eaa3a328b44ef8a2b1c361fb41f186b4a39f1e2c43b4e0d8cda38328e6c67b110d472e12587709c27211c70951c98f6a41aa8e3c83b1a6d47163428bb4a38705f41f6896d18f236da8e0c98f12dd46fe2d791bd869e20ca8ddc2b103f546e636a88270da146de21c8dd6a36b039c071815b0311305e2a28c16a3670c3438d50ad893a42b425051b1947e277c6d651af8f8a46b61eb8884a357193c44351a9922228d28d3c50b0bed46960af8188a34716742ba51a1869a467e04483029c5738ac37f519d88721cbc00986ff198f331c238519b8e8a12828ccc43b087a2d728cbc3ad075e00ba7e6c3a91f9946562a38fc0a327151403889ad0ac9464629c849ea31f1014230518d86ee09bc1be518b82b21b4211bc283032e08da8c4c2b10e661fb28c3c39b02ee0fca8c2c81105dd460e0af8186a3030d045f1831d00ae0f3c058517f87a20dd280bc6e9202d45f61648972a2f70d0418e5179916245a28bbc38d0c0e30661788c190ac545d634987d1111545ce37591718dda003a8b4c4f9229705545ad514983ca0d14113514780ce0b2c1784b7d8dba2df28a2c4232131450e3348cb6a20f1ed438d50c98a9e22ba845c597210b143c65c50778cd221ba83ac66515d5411e2a385e0a077015c046502d913a2fc2666c89d1999401e44e915280a7014c53e500384b60d727d9c07116f62ece5d982f084b7064c12d82389c1b1e6c21a8e0c9f4306540dd4f918e6220721c4c095050f15142c2819d9b522082029c19d0146014c7d9828707820ca41c44945823627221c4c94507123e444b491489f2337bc3038fa097ef337c2c343898d460e244a2d14b14810e264238945208d0a1e7d983c1071217042d98a6715be0cbc14343899f220ca4143c38d108e0b1c5fb8a3b146a25444ac8c0d17ae0bc47e9835d06be21c463981b700d6053c14388e1006e22cc4a0838897ef0e344238def0c32186c5fb88d913f61e1c42382c712ba254481d82f11fb701ac849495d908e257452490069f230ca456f838d108e0b1c3518fdb147628d44a88959181a2f5c1788fd306ba0d7c4388c73036e0194022814f050e238401b88b322d6250458082390bb63e427edcadf071a211c6f790470cca40b45784fb3a28e0e3442382c70d460f044398a49148e28dc4ad8def071e0d741af83290236136446c89fb11aa25441c682c717ae0bc43c381b7008a1d84459900320762722029c19d0146014c7ed49458cd619a41c68847058e37bc3c285d30c1618341af88b1128a2d6c527915a9f430e3442382c712b230341af915b18e6053c8424a038ef22cba029c053163a0e3442382c70662280c5128a23146e253c4ad8c0d1bde1e14177915b07161e0c3bc81b71f420d7488388709f430e2c163838d108e23447d989390ba641d2029c38d108e0b1c3518b3506623e848458a25144628dc4a7895b181a37bc1c584d911b227ec3c38053200f0d743ae887080a7289451b8def108e13644a783310716256c1e483c71f4a19a483b80529ffb182c3068fa49f3728d44a585dc9a5f15145ca4cbf928a290212ec0f101d601da0cec0a3228a09745438a83113634bc0ce85a714ee19948a98a78833b193c44d8847058e454c1e08381197e29e4334866b0cca29dc8a18a750a8e3e6c4a6894f12b23034488896b06ba456c438819d07d62d6c3c782af21913e6e53b8381058e3e6c1784fab85560faa697c847058e0f041c088731492254469785c10b66294453a8d33865634ca697c89b197e34ba7cdc071200d34be1c083c1108e0b1c4398a4f118e29244a8889b05e20fb4032816f1a5e29d40388ffc9a5f226c31b857b0db21b4c28284e1105e122c29e425da28a211c16380a322d234bc59b83c107020ca412e4d2f858e3e6c7d585c10b66169c6978ad314b60e041949149192642aa7d5cf9b06523eac4a7896b2291450e44d863722aa2f348a180c50da5450e44d863722aa2f343698057026602327d5cd2f11360b1c7d58ad9070242ac575900514c13eae163838105e201948aa4d2f908e0b1c337866d0cca0f041c08329228625b44b5896912a2256c6068e5f05e23f4c1af915b10e206dc08b8d2e9f370b1c35183811f3617042d985a714ce2b7c57890ab0cca3eaa7cdc32907020f0444d8847058e454c58086690cd619945788f9b129a253c4ac8c0d12d60d741af887107d6176c14382ad12222d6c3b1819d21913e6e44d832907020b1c7cd8adf21564014533516f9cd615dc31a90f8a2db1014213516b8c4615d2473c8e70ce145a68a38b1aa2cf102c2848458a28f0ca48a34f9b8c6e3e6a8b2c9ed22c7337c8a0516188722af28a2d14514f9457e4ce8522a2bb1a0c33f803e84bb09748a1515b908e0f1c8acc79d10e1455e20c846ca2ab) (ReplayFast.packedGroup 6 0x190e321802b0c8d45362a3914c80a70b94029438f90820e3a7d8c8431f61334e3958cd2a2ef0b1c8bb518185b646026fcc3391bf147ce19591f29fa30ca47e85139908244e286dc84d21b53dce1fe8f729fdf21247f74f3b8a263cea6bec6dd1af94ee639391b6a28721148a14f3f8dda3cfa729c6f11ca54ede3e3929ca76b16748aa517f85b645fa81cc25f2071417614c905ca76714249ad52a383464a8a9d8c77916494ebe24e850309413446688803ea50f017494353ad80fa018a9d4c611104a289460a8a3727514eae5718b3f20c62bd29d4c857101615829d3c3bb10e107f64818933018233ac0fe53a586820c0a9d1c2e110312dfe0ba8b7ea743490c963539f8caa1804356539d859601da9cdc06705e54d668ac9358a7330cb41cb8c311a6d4e5e009833504014e5632d8d9aa7270b6c1e8831ca72316245f68ca4a71f0b4c054833f06414e36004808c926b004c49a8dc2a7170b4c744932b00124baa9c4c65f18cd4e1e32f8cb6a70b02249c1c34906094e062dd937f869e20d24b0c1a3038d0e864b083a09d5b3ab400a537d8b7215d29bdc1dd063936a66d4924ea6f30d242dc80891df509fe1f683f304fe0aca9bbc74b09414b8600481a11d111ece97087b29aab35540eb537580ca4dce1bf83029a1b1ef46865371801602329b7cde310e14db6415831ea6d716ec89e536984c609a41f9536789b2134c35a5365867e0c0292bc32b24ad4d8e169917aa6c306840e3535f9492337c81a535d845608a40d081caa6b7102c22d53598f3a1fb29abc12107d94d562a686651a794d4e09289c8a6a3183430588b0a69f21cc9a6c1510b094d2e2a28e16a6930e6c9a3c61b10ad4d1630c84190ac14abe15592aea0f722b483d4f75863e3dd41914c6187a231829a1c09501bd4d0670e85dca67f01c417b533d813219bc2c2507d89fa41f2634ccdd181a31a299dc3f70b0d4ce66549220a66f009c4ea5335836a07f2999c39907d54cc63c78e12a65f12fc2f84f5d908e3d72996c2b107e51fae3f586b2a6570c1402b8e88a65305cc3575327881a116a992c05d0be54c8e2068460a643098c1f5531f8fce365298ec32504220c7a669c9e919a54c6e0b883eca633042c1bd4ef3929e28dc1cf82f718623bca98bc07d0b954c5608e914fa29e1492989c9ef149635ea717c5451c5d4c462e185b701254c3e0be8dfaa61b1024215530b821617da984c9df1b814c1e2048426a18b0b24862530599ba30348fc879b2607202c437530186da218297fc4590e314bf65aa8426a5f7196c6d952f9811215d297bc49f231e128297ac92d03ad4bce3a392f1868a20c2977c3a705aa0dd2890cb5522414bb646383eaa5d70c8491b831ea5d3002c04752e79dca0d72972c2d506024b8e1d183a5005d4b8645e8a06a5bf196c437858109f6110296ec3d30f9e222a8acc27f22b14b6e3a08c12a5b3215c3c1839111a144fe5ea8cdd227d4b5e1a5834d00394b5634681070be54b4e2d08570a003154c80052d185aa467a967c7bf0cfe1452966c85b1d2a3da61d4885c829b179c2ee814d02363da2965c5390b621b3a964c1e30e354b1e7ee86ad0d5e146408f8b6ca58b350c42b92c38d4e47f2960c87118e6490c1408b5a90a3253c51b832d1a6e0e5c406883d186221448188267257f135c95ec02713fa1e1a8d3d1a70be54aee03988f5197636424cbc4ad132e243a95cc51f0c1e4a6295bc16701614ad609c808ca5672a3454e8a910e4e10e471692b18f1a2a6a212c48f08494abe1578b6ca21b0fdc88652ad908a199443752ab8b720232954c4dd09814a9e13982bea3870ce48e152a5825e0432951c26d049d4a86098810ea29713bc8a5529f86060c1c1a581c6a53b1ba4390529b8cde0f1443b52998cb61ab294bc5390e76126a94ac58709f21612949c745250133e667c8564a52302bc18f4b5996b22f5a947c6e9251b1f2c8e5528b8f8e2212944c88f11094a1e0b080b0a50b19946cd52838e7a329a940c5bd105d49fe21c927d8a9a19442c0527b8d1a16524b2c965079549e604c8667206949de1cd860d10ad49d60578324a4e719b465b527183de0a8475452658a9a4992937c79f1c7949b628b926b854e2002934c2a707d5499e3e283cd111533ae04a8ceaa4cb19942c252638a621ff2930c17d0179497e6478526a4bb0f0c8bc48519016214470b525b9196005292cc5bf0931495e30891f3102634fa92ac3c516d9494e422866510e549464478886a49f15343288584a49b18446d051498e824522925c6e1116549262f892478a261dba922c7cd0d1e222a921c147029221ca920c31b0b3548fe14a82bea47b222c3f78886a47702a42d48c8aa473061c36b5237853e07ba91ac2a103dd48ce51b896aa4630b2c4b9522f82d207bc192522d907a215a13ec28904f948ae0cc819105dd249e49381d684fb09f41f55229882a2dba3f5c7eb07e5489e1d38306a44b181c911c83f10ad48862a386070ac5487e158921d8a421fb27e8c3931fa1486e1e9837484c30e4c177826107d501560358054a433223442e52178db61c6a90ac6111bdd484e3db88a8a423168c2bb520f84960df2889d1130029483627c86faa41725ac51b8d36a413092c3bb520784960f4c1be52058bf61b4a901c89b22a548061cb83eaa12306e48485031872a40c28ffc8971105)))) (q (q (q (ReplayFast.packedGroup 6 0xe147a3550b8c023772a84c8a9110d32063998c812971541e09d808eaa0b1f14a6e55038452089c13882beaa031f3444554ff85a60cf49ea54fd9d1232160478029038d02fe19d8013104a321405f54fb8ef22b2aa7cc71b03da3442a7bc7430e3d53d62818458a9e716d4a208574a9e330fc62954bda97a2bbaa77c1ed29db0f5c18e54eb8fa21f4c01f54e98042171407154e79e9e166aa72c0e301ba04ac0c486cd1105538e3dd82b9100153863b9876f0362093a8f8c7a723e1455e8ec9156a3d715148f5881ca9bf39f444294dd8f8600fa6fdc1e50641374632d883b0c22537442b8dfb1042288c5168c0d13be37446524dfb8cb60f741f28dfb19495376308883b0cb628ec51a8a3f18f230344ef8821194a0f8435754db8c0e1792a6cc03d005e5354a6bc2c104ed53563fd8276a9a7151c2fe8c20a9a3073c9c74b858be617c40818b84a1970e5c41d896d1476292490083ed1a6e098c9608121219548161cb896d14760fb469b816f240933c66788cf30b861d42649c3eb19260bbaa67c347068a0072a66c5a10b253bd61d48ef4a9971d2c2db94c9868a20d2a63c33914c9460e36c91830d9d53160ee800ea98716dc3a28e56a9830dfc1c08baf156152fe42e885b0c7e465aa5ec77915e152ee1eb94209c4f1e7c7138d72a9730ac48954fad8e363eb438e5351909a0e1c1e08c5307da0fac305860d264222c49604ffd909a28945118a37181a456c9a88ffd0f3641da7fec3c90f0a21347fe88dd25b14d465118c0d22b6289451b8785109a21cc639866b11ba2d6c9a892d8a96f007424c54b587d60aac15887e703ae08e437e881106b952ce15187d11d0152c6a58888711060a8c3e18e80a9631a1434394afa35e00faa56c6871ce90926124803ea8df1b74a3754ab8fa62212a54c6dd28e1529e3fc86d2a94b0dec0b1810ea9470f3401f54a197222182252c4a516d9527e4478d83293b21741d48e96a9370f449c9888b064a0d0c78e5499913a4b32a4bc33714ed52564388c731a614c861349320a927043c0178163075252461208374a91f0dc4a1b548d8f72522e3dd803e9807173c50e8c02a91301f49be548794fa1cb458b548586f60dd4950c1632541520e2a291e11041520639d87bf28ff113438f547d960a494c59f4db9868636e2a3dc62f0c5600baa3cc1c1001d51de0449475826e15d2a39c32d169d51c6163832d28df47845a75457867e0224a2b546d85b630dc340859d015a02bc44585930a2200fca23829d06fa04bc087546b86863f52a34c32b228d519e44b8ef0a8cb1a4401f5463915e22c41648fd0a8c32214a2fd3bb0649517636986d709c614f2a2dc89f1ced51665fd9252a8af467c182945584ea514e09e83b6a8a322144418ca302d6502a9dfc3210e3a4efc38d544f96862072a26c50d289717e460285f1289304c49f3544787a60dd414e888a9df305ac77c5445886e146423854438aea15e42d88426a88318d431c802ea87f0b7c0048be30682015c4f0543d8c5617da7c4cf89167e20fc5834f89907621145824f799ef2216ca19885d075a465c1d384df15562aec7c4869b286a205c3778887110a003c28987cf007e43540b482fd063d50d63ba876f053a093a7c4cf7910ba0e9c42d943315562aec1d6919709be50f27bcc85b286617ec17283531ef2213442e83ad232e3a5c74a84df15aa2be47c48b03286a50f67c694398ede50e43b954359ef222144268f7925162bf41a9880b0f6e1f3c3e69435007e2d1c5128a23145a305466e89df0ac6221c0a087251016193c34a8df921522b9c2c290a1013601d447788f89f13216ca198f7910ba0eb48cb84df1f12221c44285130f9e00fc0b48c549f1350f43ba876f053a3e22a1ec3530de250dc7c68772a8771edc3b78773110a50e637894378536093aa1acab5109a2c02a19c631232e2172981c9ef149627c448e87950cb64c0c69e54318cb6383a86ac81702d24352a17c5090816130225dc00d09760942a16c0fd0be550ae3a0871a97d71d0c5f55429815a0c92a13c2e1001d509622c9423801602c2a10c7d311154f9e0b093e6a59f115c29892cea83f04cc0c3541d82d6506e0b185f2a833040c1bd5417848a1dc2a0ac2951001504e2258592a8231e7c54d53bd8e924ef2a07c387244950361ec940b87ae00faa04c779153547be2f285dd029e47baa03c7c3110550161168276a8070adc401540182ce018a9ffc21d00394ff628090ae813f027c00753fb81462a2a9fcc26b05794fde2d38592a7eb07b438d487992e6291c43c53f399d23d6a9f8cc0d129621cc43785dd051a13dc69853ef897a12fc22c53ed89be130a9f5c5f90be204c408653e9805219329f3c05d02194f9644393bf11054f8e56d8a991616495c53152b1953a4ac454c53e19dbe2b5c3038af8a7bf140426d853ea7bb0ed42fc85f10262139432653db82de3b229ecc8eb1bad4f5e0be89a71a7d4f560f0831ca4c301c41959260a7a706240c581330036038a9e8c13907714f3e1a2837d035207ba9e6c29b0ee14f1e1eb93c6a7971a4c9e4c7cd11054f1e3e78884a78b0a8c3ec53c3893a127c270842aa7831dbc79653bf82ce2f2a9dec01b04514eee150803ea29b02bc2ca4fb3a3e6296a7bec84d2299287e4078f7c8faf0ccc7d9405390ca014a3eac2df143d191e3ea803d0fad) (ReplayFast.packedGroup 6 0x280c59d55f38072284414a82a32c6a200c39d8745077621fcaf9563d80ba02c4b0b80e6ac77165c34f5639807200f4b16858d0d3d58de58e8f611642207c5118c0d2be221c2508c429085a002c50856358916138421655fb805600b41db54a388f210142145129abf644a4a0e94a2ac670e5c54b4f1390523c4aafdd129283a57ec01f56318b161162b17cacf16622ca457a8cd3166d58b618988a5106558ae0fe8a48abbb0a5415195dcabf757ecb14c6f1279957ee01c95fb001a0024ac8810d2c2e00acb13d60f084d589612381b2ac470f5401f55fbabf644a41da962302d6528ab11c5f50212528ab0ed5c12c39588679088471571587e43988712b9e1e54ae853cd85464f32afdc00d08560ed401595faabe71c8caf98f212c3b536459f561b90e62c82af9d5f3164157eeafd961182d6058c2fa55fb801204342fb5129a25257ecb08848f007600248d396170ae958660518aaeac2f04b4086561595322a4454a8aa3153a2a34981960cac27028c55c5611807644a40068009084e00ac08691a69aef2bdc5958d7715a1583e247857499970b1c665560d95322a4454d93b915193b6656e8ed915bd582e3bc8b3a99f333e440e409181c603940998090ac131b7437e560796162ac454c90e914c5581655a8a9d161e407c533560395be1514578560195ba1b7456d55ff9552151455355fd891e11e42c955fba25200f401d800d001210ac1da802b021a57ec1ed55b1ab622b62afdc68f0be9578632795bbabc22c82894d5bb001a44a43a2842709ba2d8c2f886890c9e394c8d3836910c21ce43a283bb0e462c84a6c8873149257e64f695f796322bac58b8ac5087235f2894d1a706d221841dd872307a244a4327850b1ca62c84a6c95e1ab722c72a6cc83b10862cc2894d5bb2bc2469c1b4886107a2040c1b8800d07761c8c2f884af097a14342808427005e123c39d874922521b3ca6c81c32beb57d459055e3abe2578a894c02f001a109ca098861077615d44518803054e09c45908b1d225257d658e95ed14463034afa8b3124de2ca2afad5c12be544a604492e5064e20945118a2f181a231c894884324de57444395129961a44a453255f3abd257c658c879f162d57be44b86ceabc356ec00695e10e8a10a2af6cf61104956fe59e8b3f15ca56fc58a55e1ab76003421583b5085200b427087492bc157ae5118a2f181a231c439884316122a6c7878a64abd321c4af3ca4918f2579640e8b1cabc7570443855e18bee17c41b486790d1e144c01e88612bbf0af4aeec8a31005576e56d8dd115d957661808307067e023aae6cf2d159e573459b55d786960c02aeacb3f15ea196c58955d3ab6a2baaae8cb0b0cb62bb2ae7cb3915e2196c58755cd967e2bd45988b131652572e98193b8ab932c9421c8acaab8f2c84ae2cb19162e210c71355c396321b7458b55c1907620f45994a0394062cd2adfc6111c2d56ee8d383692b7612f4ad955bd95e6196c58855bba34e0da443095a6ab73340c43955b7914e216aadac65b161156ce43095a4ab63184458455af86d22182ad6c74d2b571bb440c55a995425026a048a9cab4f394cad2cf2d163d568e1d5802eab43188c2d8853922d6507c368559f805e12dc3b75419a5c65062acec16702c20df2acdc2e306f932361998c8cab33143c993559782e61abc0a980c0ab2b074c3d186fcab27138427286d8a7b31b749ec522785aa489aac8d1a71cc617da373c57900ca1b9aac7d1210edd56366d085610a8e2b9aac5c2430ee956263e3888aab0f205c18255858b464be2ac1c5a32afe02242ba84e51d2e465cac0c1c50611444e0bd817d222555fe0449210aafb1d5438f4f9581d63e52abdc3371fad53de22794f6aaf304bc0885577876a126aabacf4f1c9155ce8b98720aae3223ca5f556f81420d42ab6c3d90d0e222aab5d0f1001d301e5748733157e14844128c07231155a60b282db06fa3be413782509e5729ac59b8f2b162554e65598779156954de5f494518d26514443f887b1e9a1a54349956703da54e440b82dd2a6d54e60f683252a72164479f556785be00fc0f69428a8a351445f487d31e9d2fa6ab48be92acd55a6a90956907ae0f648255569aa420b7c445871728512fa65f4888b284253ac752953d29cd2fa61eb83d910fa2fa4825800f0dd6551418d8720aacf328cab2d40d110d558e16e800eaac32424079555f85320c92944c7c5251155762048570a827167ca09555b929209faaacc1e10649555e2bb8a29011955567a7955383c20c8aaa8c579019615c2aa5c6bd2a95553e3a18449169955361a19540aa971ae42b855498e8651fa8edc68523b554eea9086952a75551e16e81dd24e9551601f845129cd550e1ec80ab064951fe3e8947eaa830f64a9fc0a5064554f622a800ea9d702bca75553baa421a4c01f5539a4ea50a4a7591732a6f54ac007527587b249d27bec4151ef954d61cb83ecaa67115ca98c3cd2a5f0f3c01f552d82fa2c52a95c4550e4154a60569172934f269c2b155278d7a1aec40155258d6e216aa91c51302d62f0a837c17720dd5486056859aaa3f1efc3e0803eaa3b0a9c401551b92462352a8cc695015e1c5c2cd526da4da0fcaa8bc37f1805545625f9434a5db4bb4520551385a60cf47534be983d61bb401f87d117d154460f6904b0b35543e021809caa1b)) (q (ReplayFast.packedGroup 6 0x5b5658a8ae515464f5c53656cf8c5200baa9cd6cf2a715b4e16b96d185b2003ab67cdef28112b864d48c7915c15b3616387d6ad9704ec09e8306ad930cf467f560dac1a2a72b60cb31159e2bd459493b9166d5ad61518882a22b2b0c88a8b0aad5b38e42fc56abad0a028cb54caa72bfe385ab38c1b3001d58b65538ae500a62a3a640c3391901578619f8cfeabbb57841b795dd0bd25a44b16563782d62e7ab16c16b2d5a0f6aaeed6372bc20dbc27290f92d52123c24596ab0c4615bc316947b083e5ad4aee96c92ce25b2c80983db279a5a44007962d2d8159c6b3896cb85460f6ab38c3bb0e463bfc64b929d16425884b388b1cabbb18b431187452bba5b2687096c782ce058c00782df00c55ad61b795e12d52122c27290f92d695b1665f835cad83205c2f68062a3870e5c8e156bb80c6003ab5ac3d907ae2e04b27ceff007d591e6298aaeac6f57841b7963702d617a43449639ad2200fab1bc36f09ca43e4b1b848f0b2558de272842d0ad2164aaf0c36f2bc2188cb27963702d65ad4b23963702d60dbcb2795e10c5a15a431184e521f21a242cb803f2c720dbc27290f92bc215a4b2385970e8a4c1c18b8818ac8f58dc327964f06de5784316963f2c8d5776aee83da9cdb0a8c7365637ac9e0dbcaf0862d0ad2188cb1b96bb0e8a1d2cb0c96bf914a3252b1bc36f2bc218b4ad295e12d76122cb27836f0e4618b4311947b0ade1cec3a48b212c7e0eec451963705a657a2b5dc36f2d53139489196a9084d57a6b1f95e9100609c413982bb060e5862af4c78b2bd15ac69f385f8ac9f0dbcaf0862d0c465ac434796592c9d5ac61b796b10016101cb5156b1abc25ae41b7947b0c5a15a42b7862f0c461394213849308f2164cb5896bb2d7e1d143a5873f2d815b0e6e7810cad8306241608da520a620643798db5035a06c40d380b104ee2f8c1d956bf8bf60eec0c496b71b4a5afc73087d10a1a36d4b5156bf8e461cec3e186f3110606c40d387fb04ee0dfcb1f8b1d2d7b20745128a3710ae2c4c8e18a6aad7700fcb5cc03b02c6398c2fc56b7a0a62062b58c36f2bc218b43178623007a00e41518e630bf204344418dcf0e7e1cec45455e186de13941da94a31a364c34216800b091e44a4af096b10bf15ad634f96b3807a0f6ab58d6ad02d60f6c313816b007a1a7c40c83170b2d5ab6347940cacbb2b649a58b1c95c320745708da115e557861b784e5085a346cb1a83b507761c8cb1f965d2d5a5ac4af056ab876a5aaab58c7452b495abe5718af526962ceab56c3b506de5aae68d96a980165a8e89485f8acbb002c89485f92c9f05ac43f88810d1e5972894c13102c60432890d2e3060d0dbeb27941d22425aa4b55968b06de44a4b51841f001d5a8e89196a2ad570f3489056a9a2420dbc89496a7a65e5a965d4800eac9f593c89056a3aa465a5ab50c7450e7e1f72b4bc77306e217da63bcc772af53c26784803ea2434484a0e969707b55a769839434ad2f0dbca0e912116ca00fab4ac5f10be6448cb20960ea24344a41b79695283a00f4151829b052a4f34b488b552242205c37484b7001e123c23c848b291215d4b20808300ae02042f98be50c9e0f5c34f96970e9607248c1889b2d015a5e2ba80570106019414f83bb0e465a5c430885b113a0dfc19083272d3a5a7e55b8b3d153e3d6c1638fb514915a76b4c881f144a288c4a78c0d10e62034423969b85e22a2ab4ccabb16562ce45518b4f058e2ecab4bc05701060a5414d829f06425a0410c8350ad2b0ed4b089691007e17c479d8513261a5a4e0169438ad230a8c7aa9438ad1f36fc937568d975257cc2f8568b807e142c985568996662b4459c8b2b19a62bdab3bd67716755a1e558879515695a1655b8b3d00a62a7ab41cab7153e0b1c1af5681810602041d98277005d59fe55c8b3f00a62a82b3ecaa900a62a42b3dcb3315a22ce457b8b2b0872151436e878d1c5959e680f8a6aacef1de459a567585a64cac1905673967a2cbc5668af3164e49bc21c8dbf1af9416e163905aace3340cb0f495381462aea1b7c95322520dbcac856279146200c3a655f3880e003a4a9d5f3283a0eec391962710c2564442d837f2c8204bc841810d27ce123c4138061224617c4327887f0d7a59141ed803d053e1a7c2d18321064e2c844398a49149e31e446388251622254c534566f8b3a59baa08d411153159be2ca8593007e02b4228800eac4f589cad2566d88f25992b35c345106559a6056800eac4f57cca0e962707b60a8c14a9669007a59aca9395912c8245aab35d6590d3e200c4518e6b2c825642b34c03d2ccf398c2f85665880a1162b31c05d01615986598879f1651597eb2c8803104e228ab13d59102c6589c347888110fe19ecb2c965d807e0a5440195a4acb70d2418156598916138429d5627abe656440b196410be213742039626acaf1fec3a481c9076609dab2ac1c904ed594e2fb96518216003aaf9d5f32c9f0ed489485f706df042c1b7800f08122062b24d61d164221cc5248c79103e2c72af9d5f3076a58441ed83b516c600faaf9c3b50bee57cc01c8a112c921cfcb26cdcf2c974a944305649876a57cc2f896432c8a193cb23c3bb0e4656eab22d645108e210c55956459576212c599564390fe216aaf9c3b50bee17c4af995a4ac830164b0b563f9e6e2ae44258b309407) (ReplayFast.packedGroup 6 0x48bab1dd70d08560ed4015802d0be217dc86894e11e5e017401e963aae770e341b156d18b2e597e02b800eacaf1bc41248770818b595c88d8723018a139468d856f28f65c2c21396fd0916597cb9d878b2e821d9cb689618ae83562c00781070bf2193c0b4974b05b2018aac5c6f12b155ceeb2f88a32ade404c401800f04d61dc405596f6acbf228ca46880304d60adc3b984bd007d0316b2b911b018a5bf43a4802b005a137421497150bee5d1c8688f2f001252343b9824f0aea00f415c95272cbd55be07e8107205d522e192831d2ade003a062d65722365d14247836f2e82108c2ba80c529161e2cb9d574b81462adc55c8abb1ec23c84714573b8e462c7440e8a23181a2abc7098b20a9172d0433e974b2c31031688d9745091e11e4b2b873b20a65d241b797410aea5d1c25e842309165a5434f948b2e965d441d986f10eda5cec0e4802f29aa09dc36c9183056e031406a8f74aea31dc4124974f047e00faba7c02f2e9b0204007574b8116020c817d02f005d5d262cb8819015a2dd2ba3c5f12e6a17daba2d1230ea65d0e3da8dbaae8310ac1da802b005a17c42fb81651c724f9ca4687732e7f41741925657a236595c27290f9084e122c77f836f1a3651ecb9cc7b7247a1a442f48f55007d2d062f98b4100b240bab2bd05306de446c91e86910f6e2214b9c848f0e922d9440c86f12e765cc42118575005e59042fb973d0eda595ab9ec083001d5cc61da803f0ee617dc14c9730ae7700ac2158575010e022c04083512bbd5ce61b7911b0f6e448c213876f0ee617dc015802d102e4174b98d3e706495cae5528aa91a7a2ac2b91caf5165234f456756eb95de2c34b878ca4abbf0c7400781e7007d446eaef970d18b2577cb8697192e56123c39d96eb0e9211e4249836f0e465c34b9b83b50bee10ac0158f2f00b200240b293e70c9e5cc42cb869f007a07bc191832710c246941bf972301be2adc5888a691eb63ef488d5737ab22420cb9ac1652c815c8e32796452e455cc655d80a310c2465c1d784dd0bee373c797572babbe5c34b8c836f2246109c2fb802b10c23cbc9f38e9100b20184af4d5e70ea60cf4b6482070645579e40c87090649577eb75836f0e4657a4aef95e7091e1d2458e970b0cfa19dc590864f2e625caab99c3231e3a017c18e5731ac920c9c7b089e505a64be4058831eae575c2c33e86791642398c21585f7005a00ac3278f2f2c8200240e395fb2c920c9c1848f60abcf5bacaf495df2e160dbc213802b005a19e4731867d0c9e5914391972b0ea617dc797803f00120ae40f08253054a1e2c59095e710dd5cae2fb93e71c7200fcb8fc1ed0649577eaf496eb06de1c8cb8f848f08f2122c3a4864f2bbe2c84b95973120a65864a2b92f8ae635cbc829961913ca003c78e832303420c142b7808b1e5e5642b97c6890d1a1f54b96c03f213a003ab95c3272c935c1cb2455df9a3610ac1da85f7005600b49f381650b2e1a7c01e85132bbd5c7e32796450e46448c2138429164200aca1e8f2f27ce0184b95873d2e3d5cae3a983250e122884b0c572999f25c9e2a28aeaae4b2c74b91c81d14463034b90d70710e55c7e58e971d903a5c6e5118c0d2be221baaf4d5e92e165c662f8970907695c5e2ce8c8aae0f0f0455755a1a5f217c4b8395a0abd35c549ee848b2dd6228c3918b2120a62c74b8485fb2bd15c56891842709ca17c2af4c56f28f62074af48a25146e591cb89c3c115715c463cf8e12ae1f0f045595701ae022c7ab86c62d1a355c2e3118d1aae1317c4b4a97078076398ab75c36f2dd648f4348868f2d6e5c1637981b1007e06b43e288850ff60a92b80cb1d15b22bacad8934aadd71cec3de9123084e10a4442888b005600b4a1e87fb0d221a3c0868e39001200fcaeec253054a1c2440c4cc199821e543c78b2299832c943cf8b2c86df577497d836e884b19e428a436fae020dbc27284252de6577487c842b084e51ec245873f048a5c14b7586f119825a8625e953099831dcc15196a10a263304007570587a60f54b81ceff007d413e82794ccae030dbc27284252de65bb421556f985aa5be2b79c745084d5bc614d829504ed5bb631695a4adc759745754b9f87a62e7aafac2450ee91096aee842525f7102471a51c38a2a00fa212c36f2dda5b8c27295f52dfa15bc21295dd0e4643e421384930e8618b4311862f0bf60eec1e783cd2de60624b788da523862c7440e8a23181a587c584883b15ea4bec53551c3962a2cf459f8aa3238629b2b7ec749084d57d6afa836f2dda18b4b7e95dcad7305acb5c56ff971a2062b7ec2db0e9e206437495a4adf749bcae855f586de1394213873b09165b8cb76947b0c5a15bc31195dd0e46228c73696f12be95be617081c8adef205c37896baabeb0eec1e795f5048a5bd601f948d097a1dcab79c3cf209e164ab78d47b05aa4b8c890826d038659441bd4eff8d1e1f3477f56ef8d16164a890c2d522415bb668d836eadd74f3412296e98ee21dd425e87dcadcf0dc42fc56e582ce00fa7b4cf6917255b8e1e895dcadc35b6479d816b007d59f6b3e8af6adbf17a43b785130fb910962b48424adb735ec55456abad560b4cb6588a72db55b1642083872d8a37bab6ecab71bde2a7a620cc4110395b6ea19864cada3206434d96d0adb3002c25f96a2adaf2af456b8dc115bd))) (q (q (ReplayFast.packedGroup 6 0xc041a6808eafb317dc8688e38a39b22548e653f3a7e6314abebcf2110ad5f566298ce91c255f4e7908857070e2aec8e38a8aa9e353c440e57d190ae0e1c69b8a8aaf9f5bbc75b851108b55f361c3839715155f2eb1f97c72d815f26052803eaf8f215c741877918a62ad2be2cfbd1c255f0e33b85f0a5eb00dc37092f4ae232c2cb888aacaf832acc5988b0d150244ec53257bf863a032419257bd87822a92bddc5b525f15ee609083f2af6f21ccb87879f2f515ed62ca97b38a1e116abd8c32706115ebe55a805315395eb602e800eaf57028c55655bfa0b256fabd4c3c115615e960b497a4ab7b56f459e57a782c2166ab44d68916795e960b085f4a0b3416457256db9c262ae4b6d8aacaf4719f42f9956f02b21fbc3f886d4af4304ac71c5249897a4922124c2492ce1491e25e9246af3f0f04bcecaad0cb62aa2bcdc32d15455e66169833d06015e5e1c589c8af2704bc71c5777af2219f4bbb85f2af2312f433c85f0ace31dc49dd9670af1f17cc2fb868f1cc552a642594a8af1329ec9968b0e84c7098c3f6576594b23f3c53a576395ae2ba454a8c5714bd5d869968a7e84730d8c1af828504715d7e53b932d15e15d764048cd0ae772104b9d569f8d220dbc91e569b903a10e489f8a22ad332b6c5698d3d157957765868b7d161556b6080800ea3c301c467c518b95d218445694ddfa3c220725a9c2b114f903166ef970d018a56b48689123091e122c42d8b53114e19f48c585f296a7377cb8695ad21a20ed4891848f210600ec73184b710c2124c8cb90f9018a0dbc34897610be61d3c0ac816116a631ba5d9cbb3103d56b66ef970d018a0dbc39195ad2bba5d8cbae886110b65a541bf86bd0c9e19e48b580652e8e04e425b9123005e465c249827304ea09bcbb2874f2ebe1e2c9dd8221064e5a7cb4c881f1c5228944068847129e5a6abbec6f12cbd5d966ef970d2eba56b4aee969510b61af48b59747096e19e4bc8575dab5a57746ef970d018a0dbc21583b52eba00ac2f885f70e9e38e4b98c6790cee5d5aaeed5ad1bbe5c34062836f2bba1d343a7848f08f25cc443084232106216cb4a91972c8204e445383b1234e21ec137975facae1dc440b965f26395cc6b86842b076a00ac2f885f71c725df4347803f0f9e5cc2aeed5ad1bbe5c34062836f1e065d74bb287552d2a123c23c975f2ec21a7aad6cddf2e1a03141b797192b5a19e473185f72f1210ac01f95dd005600b43a793e710c20ec419e9552af135cdc35e885aabbb10ac0158e3927ce579aad6cddf2e1a5c6406295ad0e9a123cb9b842b076a00acb6185f6ab5b56b46ef970d018a56daad6cddf2e1a5c64062836f0d1e1a2c73185f72e8e5774430908310b604bc24785cb10f638e401f84270eaa56b440c81e3005a3a441298349054a085cac355ddacda10ac214803f005600b43a187d31c720b0c79f95dcaeb718445854ddf9bbe5c2cbad867d2e2a17cc247848b23155d6e062975b1bbe5d8cb85836f0e465e3c32786790cee5e4c3a6874f007e123c249848b2f12205c378800f2f2e108c2ba974701021d9c3b6802f056a5dfabcbc3b52cc617dabc4c03f2e165e541da803f2f2a12dc58e85752f2e1e2c15082972f12207c19382212f3200bc0df800f00ae0c8abccc13311421b62bcbd795096e595c3b8823f2e9d5e563b7829d0ee95e4ebad8ddf2f1e19e4062970b2eba5d943aa848f08465e4601f86e90f96595c3b8823f2e9e15d2bc7cddf2e1617c4b4a83b4aec75c2c33d97150be217cc247848b076a1b440ac96949bbf1c8c6ef97630c9e2c7440e8a23181a5e36590978b9eb62ababc4ca23181a2c84b10886eaf0f5884714577d9a3610ac1da802b005a17dc86893e71e5e00242cb8f270d3e5d9e3b9803d049d5d8e062975b2ec65d943a6836f091e377c23c848b1dfe5bbcbb386912efa5e16a3d97838bd200fcbc0c7cf1ea95df6062975b2ec65d943a6848f08f2122c77f96ef1bbe1a441b79767084615d4bbe802f06de00fc3e782b5047e5dfe0f082a4aefb020401f87cf2ee7595c00757678d22346c21583b5005617dc71c97569bbf0314bad97632eca5d9c3a693dd084611e42478723168217ec2b7947b0b265dec58e977315722cdc57a8b2916262cfc42387950cb6377abbdc1c52d915de60df81b2aeef00e43ee956e968317c425e85752d2a2d04bbac0390fb95dce40e8a25146e5db2bb8c8572edf2104557576d94322ababb5c7cf047e1dc2bb4c107001d5d9e062836f2a115d963a18f030dd25d7489184272e2a1dbca1e87cb02ca00fabb1d75b018a0dbc3aa874f08f25d8cbb0d7612b115d8e3a786e92c325d04510800eaec31ba4781928b0d2221ec9db8771053200fabafc6e91e06164c346803f21ba1dc4390823f20b95d763748f031a3610ac1da802d0eea43441249434aeb70314ad2575982b20432babc03f2cc7078418e83250686598abaac7d303c61c82ba9c88b2c7617c2ba8c1c506015d2e33b8592ae830b5cad55709ae125644b9a8574ac771434731522f84de0c1a88dd7092b2215d43489640818b0dbc062970d22365bf43a4802b09ba5c542fb974721a22184797805d1c7257a4748511ba2365d1439d8479091e0dbc062970d1b06216c43087ef113a58ec2119083232e5d1c5a08139076212f4809826f0ee2205cb68869f0072) (ReplayFast.packedGroup 6 0x1c8c3278b212e1a601e4218b18afff0314b98901921a257a4b4f84792ff60b841b787232ffe1d24c038375048e00fc34498099642600c58e5807abd25ffcb7e802d041a0314b9890190bee601608183b8b0072074c00ca2b13de57dabffc4792e625a7c3918b212c3a193cb865731abd211e406297fb05c20dbcb8a85f10be65fdc247848b076a58ec084810304820dd41d482731006228c3688187103215d40d697beabd303141b7969f2ff611e4af490190bee4344ad2874f05c25cc4adb57fd998221ba23cc479018a5fec106836f2ffa360cbc7810305c22e843e2824706ea0ee415b82a5035a2062bfec36f2ea511e6062978f02125fec170969f06de1d3c3a6848f08f25bbcaf4868f2ead57a617095e92fed5fee062968d2ff34064b2957f78be217cc26e8103005d5fd67b08e28afe7210c71457f182120df2ba2c73b0e7a5d12beec2e310315a7eb4f80c52e5f1ba471a50c996b61544864569f818a5644af3c10b2bcd4e8e37693a2abd309041ba83a92b4950c65648b2d28622c32ad3c207054951e6bee8adea65b2cb49968a809d8709341be420d818a0dbc16a95a7041a13942b7947b25c63b0c890420dab4e031416a820d28f2123c2b6882d22460c1440c930b034e003aa3cd5a70aea020c062820d05aa0dbcbf891232e2a51e4344972ea8f3083406295a725f20dbc2ba97f12246020cbbb8c54841b031465995a7041a123c2b69123084e5c5498584e12bd251e400782d52b554e0e0e09382a8f30b543a98b4128f21d4c3278723060a4e0c193821f0b961a2cb138b212c3a1e2c7148b1cabd3569c106848f018a15b4891930b05aa0dbcbdd859d2eee57a2106c0c52b4e15d4041820d2bcf45c471a420dab4e15d4041800f018a569c1b78cb325f215d404580832bce5a7c26e85f10846007c3a990d109c25fcc16a81c12ff22d8c34485132eee0834180821f2c4d08363a982fd2c4e0834191569f85aa5a7aaf3d5a70aea020c97c80c505aa0dbcbfa97f70e76448cbe197772bcd5fde1b780c52b4e5fd42ba80832fee448c3aa971521a219e400782d50dda07040ef9624afeb15d404192f92fea5fdc8918753003e5c548688679001e5fe616a81c1007e091c0ed82b906ea0bf411057f78aea5fc6041808b05aa5fc2bfac08301165fce16a874d2fe3108cb4fd2e3005e0dd4120800eab4f346c06283b5261632cc214969f0e8a569abf6c61115b95a7e21480c5076a4c2c659969f0e76569ab4fc0c5196610a41da930b0e465fb43a4800f1ca65a7cb0e85f10c9e2c84b86cb1d14fa57c4b8657ef8526200ab4fc36f018a0ed498597ed001e394c5b1969f2e0a3862bf6c0c5076a32cc98595a7ab4e003abb3c1090cfa17d2b94cb1d2e522b62b97cc5506825e94aef5625ac4a00fab86c3371c5157be33d95eeacf71edcacf4b419ca6003a06ac76f2f2a1f72062c36f018a069406a970d10b6218441388291132226cb3d8e910856109c84197090e961cfcba381391682142c017972f1e4e1a7c809905302d24baab3dc0d52e1a031443083af232e13741b7967b18a9558e8318aec81ab0694062956301aa5d9c3a096190e7e448c213802b09ca5f643a097eb0ada20b4ad589e0aeef5e94058576781aa0314ab181a52ece1d14b799123005600b427297eb0b4217c42fb90d11e5e1a7c0048dcf007a1ee4bf64f25807a3c92bb3c0d5018a558c0d297772246109c015802d09ca5fac2d085f10bee43447938f2f0d3e0024bb38dceafdb093c3b957ebae8e15d2bbbc0c50e96069406a9619034a0354062848f2d7d035606295632e1616cc8b580d50e7e5cb23b5c1ed0639035606295630b6645acb85876b2de6227c01584e10db220cc06a91828ed70314ab185b322d65c2c3b5972da2465d1a3b5c0c50916558c2d9916b2e160dbc3b5808102661b6436888290cf219f4b96476b818a558c2d9916b2e16528c0d280c50e96558c211848b0b6645acb85836f2eee5e4401f85b30ed65adc84e88172fd3597c97557e78d36003aab1c1a5018a10a43a595632c320314214848f085600ac1da96351a360dbc3b597d9063e59ee9f385f6aac70314214874b06de10ac01682d3068245ec9b095fb0601535eb3d8ae4a9475d1cac88e63287b00ecb204de7af2a49246f3476b90520d1c8c142e986820c020d2c0c506de1dac0d2873f2246109c214802b09ca5f64ba388190aea1c14174476b818a22346ae8d1b10b506961b780c52946069489184272e2a00ac272943d0d221a3cba38f2f007e15d46e787cf05d3209c44241a5818a1d2c1b794a32fce535c1d9956328f606941d995a52f02562c16081ef039209dc1748819063a1da44148884834b17a43b5888b039258ec3b381a4aac71d2c24797090aea5d1cbf4805b2ac55fa640c87670de22214b2f882925d55f9e449923d184f2214348868f184d535ea6b9123084e1d4401584e52bf60d2cbec97470605535e3a594d70ade5f96169834119fe5f8640c81a713c1535e24797090aea1a6cb2f8c548ed717a4445963b0f9e1daca6b54a386de03142098d1b085610a41da94a3091e5bbcbf297e1155e2b6458f88412fa228ec4d48da115d55f968e697e395b22c243088b1eafc357ec01597d9005a2064ba38307034e4a7abefd75b15b5462e8c58af4afbb2cdc3088b0eaeb75d6c59457db860e)) (q (ReplayFast.packedGroup 6 0x2e4a827cb8b041a13942165009a0122b5a5c5c20d0bd60dbca3d904f083e2e2a827c20d0c5a2b84b858c270bd2139487c93072d56413ab85cae1041a17ec1b784132e1660445c9862d111a21741d4826f034a2de4204980f10320b1457595c315b236842a289a5155e2c644258910b0235c2c348868f184e08342f484e530224c34b55803eb023309cb85820d28f61a4434785e9007e5e04ad257f9abea5692b85cae1041a17ac272836f2e162e4c313862d2ff21024216874b248e5ec2b85cc2715c20834272970b1e4a6044986842d0e7e5b7cad25811984e5694b85820d28f65fe420f8c270c9e17ec5aa8b790f1609145d1cb212db629344ef8ba330222b3c6e08b36b0234fcc55757f9841a17ac1b78b8aae17309c10685e92e16102479796abaf2a56925c5cb8b0189592613782a4984f2b841b796491126309ab24c20d15c213943a2842d0c4615bc3a393071c6a5f94b0c4ba396264fcc5564ae195c25aac345836f041a17ac5d18b932ff25fb45dd9649081210143918b1d2c8a6044327881d14463034590886f0f164332c08c64f2bca288c60697fd1641603e3478691295600fab55c20d2d5660362fd968d88261c8cb71565985325a32b24d65906de08342f58ba317265fe4b2497ed1776189cb55840909ca10b43a497b19bfa58625ddc3a917755926b2c820d17462e4cb558ae10bd613942fd836f2c9159661068ba30c4e2e4c3478691111e596401f87c52805592632784130e4610b439d92472c922c72aecc2d32bb15926b22881d14463034bdb8af726962b925d1cae12b4a083427296ab301a193409e813b00522b84bfc800d0bd6193c1b78723301e1a2c2168b210e92071c5d196192f625922c07d6ab301a104c3919700b01b5aac10685fb08261c8c33b96e2af0f291c51b9646ad572b84106862d2d565fe420485fb0e4620641698b1d2c7e20745128a372fa22c7ab55c36f041a56fe2f5947b248f0b6c8c64ae1aff21024006820d0bd21394209872316aa2de492397950f163cbcbf6803f0d225e1c5709435254600a4137864d2b7e0354216874309ca17ec20996aaab7f391c42e4ae18d22193c2fd8245172656fcb57883b10de2b845245787aff208342f484092f2a491c01f869116aa1e2c5bc864f0bf61c8ca3d862d048a3c7c1698b3d967a2cec5508b3f065a5e1a59ecf212fa628ec51a8c79181a20744378b3caff308341b780c509ca10ac2f5947b171728445c5918c94230b84120837c841b0834005840708125fe450885f0b0170434b2092a500524a7abffc5bb25f15fee2d994a6aff321842fb90d110320dac95257ed8d121a3401f504f8d1a413ab92c5130fb53cbe33c8d618cfa00fa508c20d080e284420482492b492e26bf68b0c94235c946b0820d080e10241248b8914225c943a28747001a002cbfc842d005600b4afd97d91e5e071cbc797db2c315fe61b7820d080e5c94204824917121ce43a2864f0e465fec2d08827184e5fe2bfdc20d080e10241248b892e115fe6590963f2bf22924bdb4a11841a101c204867d0cf200fcbca97251712101c33e87452ff228442fb57f98b665c22b92c20d080e5c942f855bbae0e574cadd4e8396622c345328a9b1d065c3c78754a7a94e1b42bfbc351063d5c96106840700162e24b9285f721a2592ab92c20d0812101c12495a52e4a19ec347820d080e434401f868b001a10241248b89001617dc797802904a610141b784130e465fdc20f9700afef1f14bfb977f85725dfabfbd0cd0ea55c961068b89080e1024124963f0c9e1c8cb928b20af6f5edc437579b8fa643325c7c86108422e3a924d24915915cc654d8add161a498453256f9aeaa1d5297dd2fb29a95a361498276ace74b8c1ba52fbadf20dd2924cadd16462bbc5dec5451a792e2697d820c88f314142898802849343449249795007d083623c80c504922e2410685f12fee13741d496f32b4908365c4824908f203141b79019261617dc1b5820d10b620a440c8bbd001d59c64218b20abd32bac5628b1b164257dc9818b08a923224c73e420d8492569412480c5041a11e45c490190bee040c78596f2977b06b418e4b89849203141b78b892d1a5fdc170949097135fe4170837516eb06c471a4249818a2dd45c48ba90be217cc5c28bbd021209d425e800f0de209225c4c36f018a5e6cb29836f018a5e6c71d8b8b10312dd6062836f16ea2e141228b8896eb0dbc0628ebb2ce6594a1b9c77506e6206223cc479018a0dbc5ba979b2ff65cc4b3884dd2bd15fee1b780c508f22dd4bcd965308f20dbc0628b752ce65e6e72985ef1d855cc6b298e3b902e17bc71d569f902e0c9275dc2e11d7559ce2f78b8b06ed57a6b3885ef1d862e2c1be8245049600bc09c800f2bd25a2ab38c5f706da1dd2761c2e11d8557a60b480629c4f1a44171810b240e5a2a5bac479018a0dbc5d485f10be62e1425e824516ea509c1ba4b75848a04245d48bbd04ea2dd4b384d55857a200a23cd5e92d3e11e4bfd818f2b860314106836f0e465cc432790190bee4344bff980b03e21d2421488611f9a0dfc1b687ef0ff6603401f84e90d123554c018b2f164e59cc42183c3078a22d47134d55967a5e6c6aa580d83b60a926aac81f145e231c5118cdd145627bc5688b2b0c9e2bdc6bb8ea1216a34f413e804f1aa9602eb98969f08f2) (q (ReplayFast.packedGroup 6 0x239ab94cad9163e000c023843f0afa3644b94985d8c32106a1b7c36f163148c6198881f145627bc89386fb0dfa288c6068a251c5221c427c815522d23fac830923086df0dbc58b585382b25fd6095818686df1e7c421836f0ea61c8cbfa864f30a618b42f980c530b715c42bc85b918dd616611b8764b0a757b45118c0d24de0eec51589ef1afa10bc6b981cf0f3e210cbfa864f2b86614cb83859305b60c742d68350b0af188c96558559c521bec217864f24b1614e3cf8a7d152e2b645758331103a520c2a28e291456288c1658c690cde27bc6b98d7d08763faa92cc59f0b250dbe391961d06de496416d9706a4b31c8caf68b19145627bc58b8d73039e58743cf97f506de0eec92c831d064a0d4405495d2a4b31c8caf68b19162e587451589ef06de0eec3a98539034a35cc6be81cf085e0c741928351019e4962c28c59d0ae1613e04a80c0b09b02b4223800eb0972c946b98b2cb0930cdc19c8a50b08f340c7095845810615e2c21ce131515610633e85f2b07f218425b9196b07b186c30c88d0b07716e45a458398142003ac17c6df0df55ba6938982f03ce5ba2c1bc59b306b120c2ca5833b04a51ec88e58138116604ac18c1010be5149e45e89a10a4d05260a98148b05f06a4938582d871a0b1c1ae582b86620cec529414982920302293c46f08e2133c29358298c465eeac13ccc110e16096a3d85f2b047608c5674edb9db634dac11cabd0c222b0ab45d68b17512e8e5d18b62b0431a3ca03581f86ee17ac91e581d959e10e457a581b9ed2216ac0cc2e106fa0a94add531985c64c62c0bc2db06f5605625f84110ede144406a47dd9ca609340d984bd0ee20a843ee5813a8f615e2c08c447082160362f985f1020612cc017580982162ea48c683770bf251ecb67813d09be1932bfcd47b255715e49558570af63151470457878f16404aba2c7bb23955b3e31296ceae174ecc2cd56fd897a1ee43b756a9867e0dfc968568d8c4615c29d0c87310de0a342fd947b10ae1abc12b93a0a9e31e045b753e98ae215e404485caa09f4634a3d4ba38972003a59ec4b9007d2b8601693e886df3d84af68a2318f230341b7437398e20dec14d825086df21c4a08820d24de432c594420da1962cc2062c20d09ca06940628ae1209e18b439c836f06e65624ad24373834a031439f820d09ca413c8918ae10bf20dcc213930710320b1407490f9299a188c31687390bf62cf45aa8b790f1608b45d195d52f625e1cb854b3d8e7256921b9c1a5018a0834272904f0e7e4c1c8918ae10bf218b439c8372818b2b8410684e50bf6104c39180c50c5a2cf2062c36f034a2b840629589111658ec3e8870b110e48f4a10820d0bf62e1ca2594f10c4622a2a78c723082653c2addc109007d2e1e01f81090bf1031610680c50c5a603259ed0f9085a123cc0a4a1195a22c5490e8b38818b0694570820d09ca17ec1b7872321f22844062800b080e17e409893e7021a30d45c38b552e8a1e2cb468623083e1d54a898b3c970f139487c84070bf204c49f3800b021a30d42fd87232c8a5a3431195bb164128461068ae106de2e1ca3d96a90bda2842b54cb87034a2b84106947b0bf2042cb5497f9081245c2b54c1a5041a139439d93071c692e1e10684e5034a2b841da930d085a1cecc0841a595c20dbcb7e9813170e5bf4c098ae1034a0834272842d0e960ed42fc86270c660dbcb549808b02b164cb715813834a0834c06c4e515c243e4216848f0b266032b7ed813034a0834272842d2dfa1d2c215800d0016123cb1a83b515c20dbc9ee85f90c524f9c086803902b207bc36b88290645604e0d2820d09ca5bf4613930d076a2b84c08d3dd0c525fe4017580f8f8a2222b7ec20d09ca0694570842d091e43e42fd84132d52164c39194f1a9e22c72b57c397153d5aae8e38a96ad53083427281a5261a38d2b2cd65903dd57363ec888aa9e35abca7896a8a5bb2b5c2908abca48f4b8c16a97da997f14c421241a595c208342fd836f0c5e15bca3d862d2dfa5734443923d111620a492381a50016101c20485f9103203a408682c5007600e43ec8b79045a09bc1368309163e2a5c5579647197e5cea923cae1041a139487c95cd06de48f4316947b2d56122c92395a502124b74b8156aba2464c1c2fc837386e65692ae6d6fd15c2083427290f9299a188cc07862d0c5e5aac062800b080e102420f85f9021a00ec06a95ccad570834c07862d06de5694a3d96ab048a2de2c07d6fd15c2083427287450e8e4c1c89186230c5e0dbc2fc8e3530134f9c62a9618ace7448416a826d2ce55c2eb6d970aaf633c84beb8a35181a2564b6d836315755bf61068ae106de5bf4bd886230c5a5422bd8c36f2dfa2b8491e56fd841a18b41b796fd0e9a107c06296ab2b495bf6106856915c21394b7e90f90b255bf6106862d0c4651ec2b785fb0e465bf420f8753301210242038b5516f257d43c5826d2d922cf2b85c38715752cf659e95bd103a28945118a37181a5f4cb6d8b3eadfb0834316862309ca0dbc39180c52dfa5aac590961d2ba65c32508c5f91422463417195f2ad5751ec12296ab102e1bc4b28918cad5751ec3ba85ed248d413e39f842c984f1d142164b8b84de1dd2570cae1041a17ac2f484e506de309cb8586770d161a243468b8b209e1d2c39f930d007e0354bd895a51776) (ReplayFast.packedGroup 6 0x1d24a6885f30be2041c25e948d2c4d534600786f104860b5ca685867838a17cc02c96c8802b0054239580998a62ac2bc8cc5315492d0616c9866842f193c095872330fa2c7c41d82170d4e61ec54b881d144a28dc69b85fb175217cc2f89809001d085e58f883b0256193c391881d144a28dc10b8a97168256c469b52e5896e394a5a0ca25146e2c7c41d987d1a6e17ec5d485f32f22003c08492e4842f2c7c41d864f30fa61ec10b95b12ba6215c1bf8b8516820934125800f021617e46279401096e04ec0175809821212f4972540185c66024a00803ea833506425b8774b0fb1bbc25f96fd2e8a2e1a5a0d419263212dc5a057798f163c5ab13c53b2c4d506616a9419005d53460ee9778a5cb1bc4ba2803e842f031410b821f8a6e534210bd87d042e087c972587b87460aecc3d587d85aa4b8cc3d802f2d9e040c9978ba906f60934007587b848a071413b412b82562c72c3cc109231a6092c3bc00f0dde393ab73d6e70ee561d606295a0b0e7042c1719809189e0df4c37c68d30d3092c01f4f3d8de23cf2358d2430d61585e1719808a73b20ec51d90cb24ab0f0c92a42d19f7a3d6a0fac1cf063904ae3a982d103ea529c095862d200e5a34a509618825729f458b81f50ab20b443ab87e10e462c7cb0b883b161261a454b8331103e28945118a2f146e253c60688c71dd604ac7148cb710e61eac1e28b5b072e471c47789a30c2a1e1c0dc82ad1fa20bdc4dc939c8d4f51ec5c2412b8e4629f4c348a970662207c51788c7144630345128a3703ea585c0518aaf16122c7c41d812b238e0f0c353861526d26172c08c6ef097e6042c34c72305a207d4b0b80c50ea660ec40e8a2f118e288c6068a25146e29f4530833b16122c7c41d94a721822abcb8683bb025621cab07d47b3026022cb07570d85aa4b8cc1a5617818a56843a954a7896e14d4211862b09cd4c561679198a4b317cc99798450af255bcb0b412b85a207d432788710f16529c3a9864f0256228c2fd947b048a1dc440b931506fe09cc42b88032baa11fc92c54a797525c345c25315b0de51ea095c5b10c4630bc96594a72f224cbc3f7812b02b203140c396570ae6388603e800e83eb2c5c0fa82d10ea6118c3f087231c420314c368ad9200e2c2440e8a23181a61a4404880b108e2abca50881d145a277c51589ef144a30542fd8e170d5a133cc399314b0d321cc1dd98692e0d61be122986f0ee561ce3d4987189da1bea98ac5fb1726158c35786ad04ae4c52c37c5ed06f561b625b85350c62139ac35c4b70a6a139ac34c2db2b4760d477a95a2ad1b465c4304e2183ea0b443a984630fc21c8c56c8b1f1076388458495b1103a28945118a2d18f2391451b8c0d13be215c4378cb70d5a09a43d584d32d19388653e87e10e461a8c29c986310761d5c19b8e21103e38a45578a25144628bc3d487ab146e253c60688c7269221cc1dd83c505b62d6c46e89a3122e60d41bf92e310ae2a5c30c878703724da417b807102fd3e9689c8fa4b0cf0164183583586ee0dd40819834b0cb28b44ef817d26cd618e06294d0b0c3149435a585f812a02f24dec6ef1379617641d865f0cc22d6c45898558c2e0e6c42b5835848a00bab86c24520262de400754d1896e18942735357945e231c5128a3707364d5c42b41f58c9e0b443a98b1714fa07d480395d324622abc05182d310321a6c377800f015a60d4a905231a0d209141d48b792632003c37882e11d765bf4ba2837b02c600fa834cb93170907d6391881d1446303458f923103ea419636d8dfca0c31eac1ffc3c310e107d651589ef144a28dc41d8ad90eae118c3f0872303ea2c24ad895d30cb6197c330885704d241843d5803711c22d6c4fd89810f0e0ffc26b9068a0c328ac4f78a25182a449c37e81d329a2298419d906483eb0cdc41d85cf0e46118c56c86a320c221c43d58c73145e231c51281f5266640a2b2ec4b709cd4cce156933283eb21c43d58c730d4628bc4638a2d120a28ac4f7864f0b9e2bac47385a524860fc491d859314c210bc37f81f5029140a651b8c1510762b64814861909ae5972830ca2b13de289460a883b10da055489386fd0df6074c27c916911ce25dc8309199087625cc0238d9130ba33e2918cb1f0e462a5c9188723103a1b6cb8683c12e5338d45575347873e4d1ab86cc790662432a918cad9103a28ac4f78a25146e3054198883b08c648c458495b11dd6196c32f86612086215c1ce970d0f56238420b898107fd5c3651589ef144a305489386fd03a6105a918c81d145627bc63c85cf0d460cc441d90cb10da0f0c0aa86fb246213e421d88e685a30b4458c568d804e22c44d08b5b0a4a490c35955a18b625a329d4c26d12c149569a49254a05319bc5ad88b10957186c8ea885687ff00140e8843f0dfd0b461688b1686df13e42bf83ff087d0b463cf884306de570c39185cf14fa0b44b868337103e28945158a2311be27bc6068d7d2b2a49bc27c83bb22d25c1c4c992ef045a1d9481483fd09550b4653e879f10860dbcae187530e46173c16893a9067629840d2983aa753207c7148a2b0c9e27bcc2a95d30b62188cad0857085a30b94231833715b22c7c3cf88432b86207c7148a251456288c60a89ef181a35cc6be9595224e49bc27c916902aa25dc83088e112e62604b9482d11fd646641aa83f72752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c439185cf13d22a5ca39832d312b28945158a231c5227bc6068d7d16fa49bc27c8155078662542bf88e693d316fc00d872313d235f42178627018a5a342998498b1432c6c58b98a3152e1e54a398a23181a384c5578627018a6284a50497192e249bac5bc813206162d616f80ad306e17ac03158b398de15d2c58cc6f2b2162be12293189f5f211c7d78f83908e3e0ac56c5b90ae162ae5868add15de196c94c929b11ea21dc1e18f46b1532e44318885ab14f09d41398220b14b0cb454c58a38c4e03144308627232e6286299965cb13f229cc4d589d85a63fc49c78fd50d121a3464b589ba866216a450c8a11641625e3278ff0ab431f5410f800e89171b4424595a08c3f009c4e5861eb12b21c44b98289033222d2b52c24d0365228645080b9163a2c5c58d8b1f16121e5441d8b47144a288c51b8c0d0f0a3c5c437878307866172814c6f10365228605c874d11420694ad048a181722c7439188a10cee2c5c58d8b1f15d61e5481448a1962e5a9405c88a1163a1d343918b1b163e2a5c40e8795144a40a451b8aeb238e16942fd9894ad4b2c5c05c88a1163a1d3439196a516362c7c55787952faa40a42fd989715d5626609981350605625e2d298958d9e11fc2c94eb99d725b4ac38ca5518a629aab52c0b911422c743a6874f0e462c6c58f879520525a94575502990762b642a2881d144a288c6068c690f0a21bc78b83c320515a962d296a530e24b8cbcc56a5838a0704b67980d2d4961c631285330d9d01260248076a15f200c857877289e336cc0be86150c2e1acc458899f0a4a13c4c3858938b724be2a0cc1c7034e068ca0c586191a222c446e899f02ea618205cc0b91641624612081c329a9623e00082cd032662361ae8363077e03d2c45c2e106f5619e1488802afbb0a6c1bb57c3858e2442bd1c5f32e2a4472acfc0651b21482611e83749eab1eec7aa4ced8012023a11bcc8d00e233b4512412b9b6a5f7205ccb1d017204ac3a48723046e2c6458b881d1446303412fd70724dd08de3918353103a2c644218ac52be22c5cae185cf144a28ac51188df13de30346b98d7d1d7e49bc14484f9086645a449d89931aa2097c11b50079276264c11b8d509d7f210c75f40b9963a401c05c872324125e8c0629231294200ac01684b72cba4c2c72987f1001e1bbcacf5231972617a42f59230ae3b2e44431523187520914afa881706f5482680380b90e4620745118c0d24625e2a803cb1d017204ac391881d144a256c58b90072e3a193c9188aaf108e17c425b968d152e5c1c904571d8c9e48c45578847103a28bc4638a23181a5c74b838870ae3b2e4c12b8b090cc2197c0f887e110da1eac01b89490566085c54b955b87020cb41f54217972618c410b53a195520b1c548537b955a0b1c54a52098be63bbe074905a842f465c7d240b9963a02e410b87232c3a5c7205cc0b91639087e16e937a8173085c3918b1f107620745118c0d10e65c1c58f883b042e1c8c0958749158a1f8410f80b9161220745118c0d10e60eec58b886f0f561e2c5128a37145a277c9d08fdd196e28bc4638cdd129e31e42ac81f10b9e619c54b920915d634f4aad8813072e0cb477752099e7a61cc904800e81732c7c41d8ac5162e1a8cbe18aeb08723a8440e8095144a28ac511894f131a27bc6068cdd227e21cc65b8d3d216a1eac1dd81510a4e203c409855111ae238437f88b311fa073c0c890a5016e02e419182f3067a2a5ac28cf5b15155f0e31197c322466142c44c53b1cd9556e41d9889065a556a904c6ef097e4cbc90497ecb11344cc1e288dcb0cf087c09582d530f6619ca3d9887896e394c98598859e3e003ac28c62330a1619ec3d9866b0ef0cb4546555b90760e5caad5867805e0694c09421f843e2c72c31c1e1007d60c65238f5a843f085c09587490e46087c58b9831158a2c7c56c8aaf152e0e34163881d0fae28945118a61146e33746f78bbd2b6248ec57558318e921c8c5628b1f15b220ec40e8a23181a337443788730f160eec79e8bbd15d661ccc3b555b9a6e0f144e480370242556a10fc21f042e1c8cbd1caaf2f0f340c7ad57798a6e618a10fcb1f025661ec10b883b0e462b6440e8a23181a21bc439878b07763cf4b86802b2b3e0314377821f001e2c24c39942d9ba22baa10bcb1d02561d240f887230b9e085cae1961d162e57c45628b19103a28945158a2311be27bc6068d731afa49bc14484f922d210cc0aa88e113262fe46a8819703ad3e960e29798842f085c3278fa529a250b4a3d9779304950b610b8fa50c9e50b2bbcc5f1096e00bc07e81012c4f4964007542d8e4620745128a37163e5344a169515ab62591aa16c0c5043e5b3c017942d3062003aa16d42d24b31bc4b7e9259007d086609d96cb04320c0aa68c00d0dde545292cc7bb2cad3e9606282172c421d5c327812b0fc21c8c12b8b1f155e589c584865f103a28945118a37181a44e4a688fa5152e37bc30a92bc9f4b2abc01682572f0e17ec30a92591f4a5de2bc3c1c52f4553465578b1f2b62534450c5627955e095c3ab87e10e46589c56c881d144a288c51b8c0d2f0e2a5c6f793470c324af2bc3caaf31064cbcc338e132f0e003ac41c5fb2c8d620604196c8b0ff2ab46f78a94af4736c4bcc5627805a188c617932f2f465904a2154d195c24cbc09582bb005a) (ReplayFast.packedGroup 6 0x120e05c888f04322e141d98897035e03143a484830d1e1a4492c81c9286e092401f94a7001e523c01794d5820202042b9813f0b72062aa47c23f29a950de348868f2f09120e0d794a7170a031405c87b709064cbc2f9941baade3da6b208578890702e491e81af28f602e44478219170a0ecc3a487b720260724a6a823f0ff25b640078e81018a3bfc25e84830bf201642bb4e2787a237ca5c2c1af0172550ca3d8b851c4e09243489626914300ac0168960835f02e43db81af1142523c3a48f6924621a3c348803f0572200c857853b047e6302918c7b711053da605c87b71ed206be450948f0e92086405c8723111e225c40e8a25144628dc66e9791035e48f4327868b2876506cad89230a8372ca45de8ae2a4636024be8880b1a79092637784bf049106be05c887f1142223c44b81af07ae506a0d7c7b715c206bcb6c800f287250dc25b85ed0ee200bc40b813b2e39228605c87b71142223cad688892462360aad6c88f2b59228610c80b90f6e2284c5e55ad87a66282450c7b7112e2284ad697e32d2e040cb1c967aafc71edc7868cc32c73092c5d0923cab5b225c1e983d510fe4964c3e95ad2d16003aad6cf0d001e0b8c40c8e4d8216393498c548f843202e4b1c948f1726360aa47c0b90f6e56b439180b90432523c44b97e2b0270f6491e57e3afc65e0eaf69739944a28dcbb68b1ea7334e6454541af8de21dc40d78818ae3b018c0b383d72de9523e10c96390ea6031405c948f111e61b45c9971ca91f0864b1c80b90f6e523cb4b81031bda02e4b9c86910d1e1edc43f98692cf71dc440b837ca91f02e43db96cf1e1a37b405c87b72f0600ac25b92e52cf61dcc40b948f303d5e0e05c973910fe17a4c1a88171c8d5ce605c970d87a248f2b1cc0b90f6e550cb86888f3042220c44286912c7217a46c1570d8172550c3db901303920eccb8698211106221434896f1007d5c3605c989515c2550c1d987b720260724a6a823f1742506e91e941b1e11550e05c88a18f6e09143b8877307a238ec91e421984320314aa188a12e0700a4c0948a1818a02e4b81802d096e18acb4b88a0ae0700bc0e287b720263e941378b793102003aaa1c2190ea6529caa1960fac1e00baaa1c0b904321d4c06294a70f6e404cb8697392a86220cc109702ae7315e4c229747097e003aaa1c7f901721edc80980c52a864914b9c57038d225e0aaa1c753017221fc91b96d9001e020c2bb82d92a860f5c2419702ae1b0f44b865791959e608cbc855ad910a4e0ec10940ca2c31abcc5d4b418d16220a4b0d8c1005d086610c989f017262fc39198c7168200a4a6889610e9220745128a23146e33749c1916100120b5c0e0833d1d114586007807f22c14e0e01494d1317e02148b082d727054586ad6800f05b217cc031864f0d160254a1d90350b12458456d543bb1962bd24b0c0b90f6e61ac3b896fd318e2d0401494d1018a627c4b0943b24b21a44c61543b803a1d4c0149437314525865a0802901721edcc35877112c250eac65d18b18a62aa2c35d8c7168200a4a688219018a627c05c87b70de22d94c358749001e04042f985f70d221db401f82b9215e21fca7f586b81721d4cc35801d319561ae01481c728770214af04b41b18e086406280b9168200bc25b965d0ff250ea5a0c0b916820864c6698cf16ca61ac91e869129fe00fac66c7b720266332c67c753003a02e43db989f043203143778b653197628cc35d86b2815628e05c923d110a3adc79987f9314561ae348941a9683631c10c80b9317e61ac5a0967b005e0edc40b84b72e8e596a5a0c7b720260714c6596fd0ee21dbcbb5826f1681632e1a486ef3172561ac35c0b90f6e031410c875330d600bc80998cb319b5bf43b8876f2ed609bc1368b41897e003c5a0803f0d2217cac65c8170dde6326007807b067e2782c63c0b9318e0e940818baeb18f086405c9697048a0e8c8bf5697818a1edc01784b72cba5a5c3fc8884843302e410c98bf911e626ac5ece7d110a6286c1096229aab4914a324219b13e2b8405c8d550ea66284a6898bd027a62fc16b8218b18b5e4456758bf827a003c16c8218b17b2b843db967b0c9a1bc425b94390ee653fc12758a185aa628409e8218b1432b843db967b0c9a1bc425b8773049662841ea948f1d0f608401f4d55b13e2b8405c87b70e923a1c6aa98bf317a5bf43b785e93187503491e58bf95c202e432698bf318312dca1d4d558e922b8405c94191aaa62fc098813d175d62fe3fc8749003a2b8406280b90f6e59ec32686f10dde12dc3b9948f247a3adc79998a38b921262743c749313e02e4c518e86b177314c5564e8795c262ec09d813d067e3a1ac5ec8170de2071cb6558bb95c25344b3d83b7102e1bc40e38307317301ec00758a38172627c3a48ae12832628c6aac2d52d962b843db864d0a6a39f46aa58a38e92627c570941905aa02e43db96cb2cf6193437884b70ee6092ca4798a1a48a519491e548f90fe523c2fc589f8172625644b87b71ed319ec44149e9810e4df205cc0b916412286ba38578817302e43a788a1163a1d344f4989f152e2c5c58d8795163a229ca398a23181a384c5578f692b6d27a658b8b1b0f2a07c439185cf0d466284ae18b19108627a453098a3152e0cccc4a881eb147189c19c881f144630349378cb32e0d27a642186a30f2a)) (q (ReplayFast.packedGroup 6 0x220c44598c30776256c4a78b9310b22abca02ca97058e351c1c0955b036a0d741539404b18302e40d288833182632cc1fd83f0be1632e5c998c790b23e92c60d8c1155d630e5b2940cb183222c1dd940d144a256c40684bd0bf21dcc074822d06b60e0454b58bd87022a72c51c33f01616286afd84c2b13f14343ec5895807600e43ec4cd395622ad45528aa919a62acac48c6232d2d562e2fc958b2ed1620636e87aea89b1444a26587db022167cc1b88190aee28a4b69803f014e017c046508d8dbe1b844579199211a1602127c24f110d61b6443983585463a02bb6c3811765069605c81af034a5bbe443888305463a043e695a4849f0a8c4508bcb289a00fa0d2cb1f035e569405c976d034a093c0d7874d0e9e1c8cb77887d103a1f3c35188650b9e28945118a3719ba60d458d8aaf15d62b64b2388410f0a15149a486190bf6009c99789d5007e0504829931d012a61ae81a9869a52a19cac1ad837305b02bc01f56ef8172093cb77581f82ba059c07256efa81a222a6c4c85709170e1c55744258c5618bc2cf98372dde4f9c2238d88834b06bc3a6976d0c4630bc2d881a502b2122a0d2c1a508495db60d788a8aadf12dcab75695ad2a0862127c1af049e5692212c623185e16c4b208572849f06bcc0f84bd01721f3401e803b0e9a1c8c3b78773102e1bc4951824f04de2d942fc80290bf62b8436393e72c82109436286c9306e0c1c24380df103a289460a8a3730e25db45718af51a822a82c0fc0b90f9a2d943118e60b027223c6ae57e387ae48f2be1c3d52c2e003abc8cadb2eb66022bc2c159007d5cae0ac9640ae3b04bc1db570589be17e2808c3371a8e40447f39033036e35a2b80c8413059515e1699456ad2f17cc2bc81632c8158e61718960ac1f0e8cc4855a785361dcc2f4885aa463223c91841af835e2c723fcc5cb0aed1ebe42597c289e30f44a6f41af817213c4348868f035e1ebc73e803e89e302e4b8687ae835f1ebc0d795c30fc202e4391888f112e569c327868b09e21fe440e8a251456288c5168a3713de33744ef960f08c61d2458c8b1f107a2c5c53e8ad916125c0457595b12b2a15149a486ad245a2fbc267826930c1583e3919607903a4bee5118cdd209f50dc56247f985aa02e443f868b0d221a3c06287f9112e2064b82840f007e25849f484e70e92583c971823d25f525862f5904e89e302e444788970fc21c8c2788b1f103a2894ad8896089e302e4ad3887f0d161a44347888f018a1fbc44b87af035e570c3f087231aea28945158a2d18f228dc4a789ef13be581c3a48b191ec2118c345864f05b62c5c53e8b1f16122bac54b883d072e34dc72287810efe17ec46a84f114c216e42b980652f7e431417881cf05961bfc21d88b2ac0f02e43a982db2eae46341bb837d007e51ec1dc82990bee00aca4d95ad8016130aad3c0b90fde2e943d755438af2278418281c328f553565c48b3092c32c7c56c8851152d1ebe05c89610f5e1a3c348803f291f0f5c9445437962e2b645de8aeaa8372af455f8a8d0a8a5f0a9ccc80b10965caa3d7c0b90f5e446a908caaf10962c624b0c0b90f5e258433d911bb042630a4b0c7232836258458f50c9929e0b1c19683811fce25cc91590c892c335d488d846312c2193c05c87af168206bcae187e10e4628945158a2d146e27bc4ef9647242217ecc499398a237258432780b90f5e2d040d78723103a289451b9647242217ec0d293e892c302e40d794371aea289451b96470bf62584247911aa86f1c8c40e8a25146e591c2fd85f1224625825a0c68b1682608491e87c5007e2286345816702c622842fc47af81721c8c44788970f5e506e7b4881c8f5f02e44478d75144a28dc58f80b90f5e1a2c32781af111e031444b95c30fc21c8cb2385fb24224fa4231983b103a28ac51689ef13be4e6658b8b09163229843c084f0a42358fcb2395c30e4648443a495ed1ec22894511894f19ba29f45578b0915d62a5c80883811a8e3bac30a82c705e206dc4688973214235c2908d63f2c8e20745158a23145e27bc66e88c709b22b1458b8aaf16122bac54b8b19065a3f9c77591410f0222c43d087a316b53da65128b85946e2e122abca370aad0ace0a4801305651ebe05c888f018a225c6ba8a25146e1ebc4b08b85aa2a2c7a503cab9154228061c0832d058e1b9a4b0c5f30af259040b1923c914360dcb8547af946e17ec2abd647163d120e79e800e84333da42f941af835e120c6ae8b85017208640d784830aae50dc348867b0d1e22843db80c50f5e1d2401f925903920ecc124800f140253544b04a0187661edcb7888848f5f1d4c29d8803057200fa2abc0b92462120e0d780c5043202e43db888f0ff22e141d984830ea6155c347869110fe4964a1b82492cba00fc00787af005e24be04085788f5f1feca47823f2b4d155e5c287f9035e031405c87b70aae4cbc2f9965d2835155e3918b850906086405c88970ea607c444787f9035e03143db85fb28f6404caa19813103a28bc4638a2b13de289451b8a230ab21edc3ab87e110ca173c01f84e91dfe12f4b7e842f081a003c2fc8df10db61174020964100ba49142be92110776581c37d86ff05161ebc0e78a05140e2804190892f064e075c00281990322155c488939915722a845898fe7006d4e664209398aa8702e46f9c3d71be5) (ReplayFast.packedGroup 6 0x50e2b16cb1f23262c82363caf115be26b4533447f834a1b1c416882904be1d442fd8bc30e4663bca6783472d9e18a41d98b1b012611fc36d88170dde1bc40e4800f316a58b4bac84bd0eda4c8c13b8499054e145cb3f8f21155e5f4cb3e8a3b147a15144898e1b058e1fb48388aa2aeb307241d994490bf2041cbfa86d70a5a00fc7bad6592d220c9223fc81905ba0b7c00789bd097e11fc2fc97590dad1b1e12f8751034a63bc2de88330d8e3dd440b86ef0de24bac00780a12892007425e8499015a11827bac81905ba0b7c00796d9097e51243b7832305423dd2c77cbc32c3157a64de98d108bd3ae6660878d16652f0e16981a506823ae412f95e917862064c778db5018a5c0cc7d86f3035a069c5f1917b19fe0f6404480b0b1f70b4c40c98d1081e5034a248c54b1df0b4c34d911b1e3e1d2cb8a96bf104e5cf42bb56bfb1f6221aaf4c0c531ee57a42db96beabd363bc06298f70e4657a2c7bc6230b6615c2af4d5e90b425afac77c2d306821a6c88d8f1f0e965c540078d01b08a020c680947a998f331c37d58a18ef22b22789c34131dd3ae6c7b825f2b4a640412f98f32b492f0e0d2825f1d721d2c450d661104e221cc70888311424f2c5e14eb9834a097c3a885ab306e164c75c94490896111c9f288191052640c37898a11e25640eb2f89e0b203069434d874b05a62064377800f2a4202b49d9845b17c617e401d82072c825b22c7fc27104e60c1ac7bcb1f04be63dcad258fd8b7a3252c7bd8f7034a2b64c7e8aeb0a8a2abc420825f163606943918b2131e61d2c5628e0d88720a0e7078e0d0cde1e5455788412e0e0e1c70997d51c861e143c18a49148e186c4f6895b11a21c04141835cb1fb473444a98fb9f1a220ac7cc4b70c4a17c2c7bcb1f04be569412f81a50e4663cc3a598f586962b1458d8ad9161256c457584390a8a1484b238a3b147e26a44c58cdf13be158c23885870d6a01940088095016e05bc06e8a60b1e7446c0d24d67836a359ab95d11b1e59464e5628b1b15b22c24ad895d3182e2baa12fc25f162d42f619791929fb757449f9425f834a097c6728b21163e097c0d28ce50e8e3f6cb9590bd155d63962d09660a17b446c0514fdb834a1d1412f90bd31ce3394b108747158a2b645578a7d15d61514c728a97058e0e34b838329219626a44a88913268a0bc481986df1fb563c62e08cf4b1cb1d1c88d57fbab625f06ae993f299c710e46715661b1ca165288dc341223542f60d2825f19ca58843a38745158a2abc58495b12cc2574ca1b89b319be28dc4ed8a491c8a42f2b30ca7d155e0694b238a41118e44ec82f8a60a2371a6c16997e510324bac377965e84bf2c5c0d297fb104e446cae187450e46097c55c8b3f16622b3cb308e13149227b46be8cd1085e164c57a425faff603140d2889f104e446c3a3872304be15c42fd8b212c7e5f04b238a35181a5bac3cf96daaf8353342179647147629044f688c71afa3fccbe057fb962e1c8c0d287450e8e446cbfd98f116422c6455780a3192a1684ae995f71b7e3afac78cb172ff6097c58f58efa0be4e2a12fd11b1642545451a8c0d04be2c62bfdc1a52ff663b631185b331d703142b857fb962e069488d87450e465fec2d393f7192a10bc5908833064e2c7cb1f8b19152e5c1c6be89ed24095fee5628ad92b8658fc5908aeb31c657dcb838545087227ac7218972ae57188c61785b32ff65cac2ba58e9812a315455058e78b4e322cc72c59327665122a08d4111545638eaf88b20a2370694449911ab1c3220cc708886b123624444458e1a89a4f12a24c5f1289217e2c6fc2c727b1636e1638fb9102b231c40a4bf782da28ec04a8bf6a0f7010c2a283871082215c51a82c700e62444370907a842f4cbcbb485f2834b2c7405c81a52206085ac40cb252c062cb4c408a9cb18715143d757938562630ab8ccaad154e2a2c9308a549aeb1434261455d961a05f4532424f8c5a086210bc1af1aea085cc4a874f0e9a069412785f30be214349e287d929fe1574b31979310c11576b8c8723213260dc05498de849f085c0d7874f0e9a35d40d280b90e4617ec3168b93049e5b8cc6d8aaf16322a5c40e8a232b860b1c3d7832d07022ecc2ae8ad8849f18b4391824f306e02a4c6598df812a2074516890515b2637658498d9952e49845305405961e2b7c54e926114cd085e6ba81a501726364a0281af0e9e085c0d258db875a3e92a02cd75034a02e4a0298d98be6634cb26540581725014c6bc3d71115501605c940531ab00fcc69c3d9111550160d28633280a634601d800b097204342fc54058e4635d40d28aaf0172220c42c8b9320a6206437981b1034e09dc153881d144a28bc4a7895b118e5012c67c32d152d633619c8a52a80b222c1dd98cd10965012c66d55b1535630eaad83f120da2a526bac1af1aea1d3ac60c275025e00ba881c62718a135d66ba9103265e17c43b396b6a207069410b80b91aea1f348819564ad631bf458b51039aea63040d280b910fa18cc39196b110322abc54b881d144a256c162838120a612fc5bc91030bf163066ba8809034a1c8c40e8a2b13de02e443e86330f165ac440c80c50e46414c4de842f0df62c5ab58c8170ece5ac498e4d75817206946ba989b3196630c44554059106222c42c83bb280935d605c81a51aea28bc4638a253182))) (q (q (ReplayFast.packedGroup 6 0x446a83dd5b12c8e28fc4ef8a3b13522c2456c8b1b14c205f435a852105a62b14c3a8dc515d636442f9806515c2514c1814ec59d8a2b64c60905f20f5639e2d594cf094163065848ad9064e18445578aeb152e0e1c16389ad13f15dbe5588adb16162a64c1b8a629d8b3b140d28dc52cc216bc56c907b96122abc54b983714c13b165848b172ede58840d28ad93182204454b91f314c22c6c762907b0e4e2b12c60cad931822abc1638a96b1831844be88a3b2e4e244ab10d62111264e0e9c18886ae1716ac01f816302ce5c2c2fc571d9476244cb938ad8ad470d041a2967c85d70bac5245621ad4658827dac32b00e23ed4865562196125c74b1081a5106a62d62d791c09fb75f7c7ed571dae3a2c7abe0c5452eeb3d6c7c18a46ae3b2b643089774ac435884b8e97c0b0eb5bbc18183052bf66302b8ec1a5106a16bcb8e57c1963e56c4bba571d85a617cc40c96ef2b0e0c0cbf281c52e395dd6bba8aaeaddf0164096808eac43588458456c58b5e4dfab10d6c50bf60694b7788352f820d04b108a8aaf830694b7788352f82069465a96efad8a16bc8e096c50b5e16acb77882b15c2514cc3a587d858a204c5d8cbb1060561d616983030276023c0059521015a1f5422d8be3053e00ec1ed584ba3321602c1bc2c723e55b1655785fb2ee95886b6297c115762ae4b1097d1147626a492b905f14a95f061a280a2ad8b2a9c475834f2d895c4e6549256acf32cfcb899678aeeb2c84be08b1eaddf0694b70d6a310615b165718ae514b22a3cbe9923321d55a8e1a083452c31254e051895327f62aa45538aad14aa196c45f4fdb95622ca47ed8b2a91d7028c553425f8e5e29f20d2c1a504be23ac6ae862d104e63aab27caa915a62ba480f8a5a91d723ac12f81a51cb22234b2788872d7e4f142868d5f0c6259fcb5146c795062ad454e98bd06520b1c363567f9b9e57f2b02d60515bd5976c688d1aac9f097c0d288eb111a221c5da940cabfb002c6ba85f8a8672234a198d5ea7cb0d049c55303918e5d92789c0ad25d523ae0d2825f240606944758f1320be47065578a9716422b645848a610782407a8bdd01f14ad3c4e0d28f130e9645ec58b4f139e2623ac3f0967c9e270694789874716353c4e0d28f130e8a2c6a789c25f034a1d4444c91532c3223ae58b88eb1e26069412f874b3136226c8bdcaaf158a2c84b838ad916122bac423854519c5458eb2e968c9e2706943a5825f2cc2209cc4d48ebb1e6069412f88a10ea2427c7898f2b11d53c4e16981a50682097c450875110323c4cc1b9449034e103cc81509f913663f2795c8a11d722abc59095c30e46384c5248cdf13da1bf40e78be3012a2b64575906316112f0e56e8aef20c62c32475c1a504be0b4cc7988a10ea21c8c55a8b3915be2cb46608e131492337c4f6984b1afa073c2178be3287e45ec0b388eb0b56164a475c09515e202c48318cf111362c3a450c8993135097e12f8b1688ff2cdc1588b1314d63cac8e089b8884b23ac668425f84be069423f909f0b422f34a668bc3114257f4a0984470ae215dc212965f28f61bc4bb5987c9787069423f8bc322c61d2cc3a9618a2c7069423f98e5213f2c7c12f8bc3034a427c23f987516362a5c5848aaf071a0b1c3a58a7d0b6e4f9451d8a4106520ac44a888c705e20fcc4dc806502de29844fc85770926039a84fcb1f08fe458c12f8bc3213e4c0a9f2d6470bf663aa84fcac5034a4f945848aeb08722a5c3a881f10e460d14b27967f213e334438086db2b86073c40c87cf05ba0b7c007932f097e5b84a248322a13f148455788410e4627ac4f889ed146e263c4ef8a0d2c8e3bac3c2846d08e21fb426b85fb1162444c1559695213e05045ad567f955e2a5c163872311160eecb3f85fb2c8e5b1451d8f2d045a27b43b886db19a1593e0d293e50f161e344458b1907ae0f64b3f862b2db2150c22e964eacff5074b4a530384be2c6a8b1cb1f08fe097c0d2872327ca2c6c5628b2115d6574cad08b091af64c0c8b18a48a7cb188cc7b96952246434223fc47f034a2f0c12f93e5211a2254b7753d9963e0f641eb8b1b15b22abc5628a9715d6210421c82c70a8a4f645c08b18a7cb069445098370b5602b405785930896111c9f2803f001e20a41eb909c914322840d2508dacfe2c7c3a58b1b15b22abc53e8a9716122bacad89647070e21041638545065228ec520891320aa337c463806b1f723f9c1de908cacff1c8c58f907b96362b645578ac5152e2bacad896470a8a210421c82c7147626a44c58cdf122636448ab85870dbe41ea23fc25f2b4a62d40d2967f0e965dd4c7c842d08fd62d612f967f2b4a4f7423f9775a65e06943a5825f0e46414cbac8b1f1c1b3c8458d8ad9158a2c8457585451c195d6699785f110324ecc3789521001d59fe12f8bc32cfb2abcb168b2088ff097c23f95a4ac5b014c54b55a196361e545904c8380765dd2364cab915c62cfc5898a6b15425c4c80f447f834a11fc3a585fb1786097c1a295a12d9e639c31495e920a6206436d86f1001e1b24049962d097a17b43b3876d00c602ac01f81e1056a0a941dd8b1f1e422abcbe98a3b146a303454b82c71226580c6419058ac5b51242fc831f0642041c0f083da8d930d1405098f10b820c84364821301c95686570962d29a25684b5b86f1001e54849d993270a22) (ReplayFast.packedGroup 6 0x627644d8bf09e27002478957378c5a5cdaab4c16b2ad15bde37796f6ab070d24ac154db8a8e536a02ac2cb00a93ae63f08eb8a8530b7ca1446958f8e1ba49458ca311061a54c4e58e7913a62d666a8e9510b562769e6803ea96b4c84a5a43fb89fa0fea9f8c84527e1495641d9254af2760acbc95709ae1215c296cc84125b150060859400980f0cdc6035037865640da746c5c31d195f1e5bc958a9e6f3cdcbe35493a926044a49ac32f12694c163369304a0f310f483c4995908e2652b85c6272e153c4e16f8f12b0b718b4c2d437385aa0dcab1ec1612c79598e01c9662ae6f5cdcc1f40bf8e6e02faab4c0392ad14aee30992baa8631b84a185673805a59caa51c56f294558961709624ab2b1b74aca4c39908a30e2a6dc83f29b536762fe8d9ca8971a2ca25546d87a251b202ac54b00a941460f6905093d318bc4f4584d867e6272241c7cf09053ae637a8eb8ae770b1cb9d574b8b3a5d2ab6cd6d9265d332e4208cca973f05ac5cf4d8f8dda363a862c3312189612e0f6904ab07f18b42b856318a1e58c225dc03d09755e860ac97a0a553101c95451a9916223445ad9431115937be1638611108246a46f7575989ae106ab0ac3bf02ea47f2b02c21f03ba0f5ca8155cb82ea1aa4c2554e58cba535e0ba86aea8631e640ea86fca78b1e6413e86fca7731e5c5ad535b85062c728bdc3c30f5621da8a9c65b1d7d41ee5da940d24a139de0228238942346a4be84953893610bc2848587012a0374a728189026e17d2175c88b063e1f143e197c885070694141895305d6480c5088e7720f6626c169911b31965d6283dc5ab0b2a20d4a2492d727be0ed42504e77834a0a0c4a9920314224f1473b98b52cc13ed6bde8ac322f62a32756cac3151a43ac52b4e77a40616ac2ca883528924f7c1da98e69423254c14182eb142239dc0d28fb531363ab4c26983e9d5b254c5088e771d5a3ed658d8b171f5f2bac3ca8ad92ba62b1454b85451c1e2abc4048fae9cef069473b907b1cee3ab614182eb31360d04169911b319617cc2f896ef096e465c1814e77a78a069473b8fb52c3139de9e291c09667581455a4a11a78a2c82175d3c50506069473b889b05d62844673834f069a5862508c2eb01660a0c73b889b12a64f140d28347106a170c5088b172c8a3ab45998aeb2c8a3ab456c8cc11c2629244f6854528624ee45624ead961e2ad4b018af115960f046714b33955a2aa455995cb154926561e08e13132a416a508caf716562ccc58a8b3915a21e3436e872708724ee429094d7198e27b432c865d141a284415882ab1d59383620786f285d70bacb0a834105a617cc2f888192dde103c37981a706090baeb0a828305d617cc2f88dcf2dc200a49f3810d0b2a166c01d85ab26b50bae9e282831cee226cae196152c8a254cb0c915319820d142f98dcf2dc200a49f3810d02c60c7c16298f905d63832c7ccab1155a2aa4aff98f8adc3218409783b0ac2b0a0c73b81a52c2a5b84c26c34d10b22e4cc6582d3106a0c0418181c301964baab70d6151cee0a0c42c863306820b4c40c83031b6a023ab27c5ab0b2a61342c9515395ca454c55d5615850639dc44d93c512a60694ae1964f20be0d1c41a85c32c2a2c846608ad915d6151455795d31f5d593e9e282831cee226c8e042eb8782384c175964eac0b0f04b02515395ee29b45518b15203e2ce273bd3c5050606948a996e092e30f044b84953a78a0a0c0d288991142216c2fd86272e1639dc9798f7b12a55c2e3188b9310ba09ccb2ec8071e0a14ea9e2c283111a5afc141888d110e39641ec8bcb034a20c4a678f7b105e6414b859103278a171c283849b1abe18ccb2e564fac9e2a42c82c283111a4e0ac80c3810f5e25346995843921203d2b85c88331c2221c9e587cf2e155dbe762976f0f3e2a9c56b8a5915ba0e1c1e0817d12e160de441888730421f14b854ec5b06e2b92741ce830e5e1c9c5414e8395961ca4539479faede1e7c5568ec514bd1e7ec1b86112fa628ec51a8a41135230344638e830f3e610cbea925714a960de5518b3f15762c54c1b8a6cb1fb47cc5334d718aa235c25c4c779171123164628deeb1f32acc32d8fb0b1eb227cc7758f38a461fb2c75c5c121015fd636a97f50be941561a78838a03f0e04163854502fa01c4195901f1a6641541df83bd129a25544a78cdd13be25ac74983f316b60abc80a56a3882a3faa9ecd79525461dd2902c34f106141ee2e1834d10693ed62e1937e9d8b4dec1c38a9520f62c52706cad715a62b945478a59078227e68758fbd194904fe09f815d03150a0e58f82831d8a169c7da81a531d60a0c76285a7034a20ba141cfb51d8a2b6458b8b1b155e2bac420854513f216f456287270872383444a8283164127e67da8ec5034a63ac55783871f6a210476281a510720c9cc7783452d4627e454b8a7d239a0b1c85583bb12a24812706cfb51c1a0694c778ec5239a4f6444158ef868220c2c75c8952d4620d2c60c42f0a2e125a7dacec5113e06947da85a7105d58860ad81869f6b2abcb108341070e21041a28ad913f22bac54b8a7d0a8a0b1c855894d1222570c6728b212e0e3ed2b10cec5034a227c418507b87823ed24a2c38f128a0d7a762cb1f1d8a0d047629621034a20d458b8b1b2b62591c51d89ed20f616bc2e18aeb158a4ee43938b1931ea)) (q (ReplayFast.packedGroup 6 0x368c58448c58506193c347869120ca23126bbc6e10dbe20241c3861110ae28ec51f89a919be277c9268d91177a40d4356804323b23e2a462c6dd0db62a445478a95153600fc13c8d77154222344624d778dc2203c40483870c22215c51d8a3f1352337c4ef8d91206a1604a7280432331273e141864f0a92273c5858adb15da2ac454c8d771e4f3c945958e8b1b473d6c5248cdf1b46418a6bbcadb16162ac4141864f15da2a649ad94331651273e557854915b22bac141908d1e4a3a2c81b8f272562273c051834126c631540f78009035a06a46948f1d0196325441a88a50ee23caa4e7d037211a0a0c7928e8b2562193c959936318aa073c04a89cf162a4d7c7ad49cf812a15143278585136e337c4f78a491eb64d6c59f89cf15a21c9c6bb49cf82d23c9401f850b1da6273cc6592870bed4ace2a28aa3152a211c1e08ce3151a273c8e052b1953a2c3c59c8c55108e0f0465280951492442e66f9062a11b40dc141910b211a2234bba508d911a626c2a2864f0d1e1a444468a95153a00fc9e392b115364acc8468f8514de294c39482b11c5a10f421d885d06fe26e44b68cdf13da40d45be8099012e3faabbad89b15213b4e1a58ed2a2170a0c348868f206e193c8858af5154200fc59b854507ae53fc9b18c55150e073c04a87290b0a26dc4f78b7d22362cc2885d03715d60a0c348868f0c9e442c9ad803f161e0f5c9b181cf2eea28ec4f694ff14f61ca488d95dcaeeb56c462955a7936636c660a8a3712e636c4c3e535b8c2215144208c53147628fc4d48cdf1226277c9268d91221a0b3c16688f50d5e22b40be920591da01d2885c54510822a5401f83870c2209e442b8a11147628fc16782cd19be277c2c094e5233142363a58dd3068a20d443f803f0b860784191831d05be02c282acddb1b8140de82a908d114240da82acb7105053ecea7f911a93ab0d0caa94549829e2c720f9d5a72511053e9ad814f0a922abc9018811101219ec33c867d0d46193c2e781f313aa00fc5958b2904f25ea49f988730c32186c523895b071e5c0446c894120713ebe590970715d62b144398bed177927562e7864f0d4619ec0f98b211eb629245238951146e256c37086df102220241728b1f2e0e28641c69347071e18644ea4a098e8e41522a4caaf029e480c2a4454b9136216a2a4d35b029e19ec32782c70d46173c0f98a0915ee2bd442393f307820e0430c861b1eb6292452389511226256c2a585490ab60e3c1ae82f511aa064c4594d07913e1d1429c8d06928b34cc53041f3858e2b945718381108e4fcc1e08f5b09b2291c4ad8944829f4d6c0f98b17155e053c172910b01463ecc4e78b211f5e2c6a885c14f05ca423444c92f32c31423658f97fb16413ece17291c0829f1a44347814f007e22349e395c2918b1f3c9e68884829f5dd456c86910d1e193c55782e50b9e053c8468b1f1612203c40482e50c225f448858a3b1352337c50f8580829f204401f920504f2053c7d98ae8829f5f045878a5f029e186c46257c1902263f430890a7221605d40bd87851e8d5dd6348868f007e4bc436d93cd2b8507ce0f98b16ae3b0f5c978508d868e2ba4578918b287628fc4ef8dc1157e170c8468834a5e3224c3e2888483e707cc5574ec98bf6357a0f9d35b15b2193c0f98aeb14131514bba8b20939f170c00d874b1e961a7c0b4815f1d9107ce9ad81f315b2273c327868f0d2228245758545058e0d1c58f888d1f0a3dec391875125e210e4716878b2817502c44252f18a8a00fc1eb93c703c22b24191884b012a25cc857c9b3206928269ad89cf0d221a3c0f98ad9058e193c902888d10ba0dfc5048ae914b605f41958d33129e42bc4b5975e9413223416390af25e2282419596799ee226b2504c545058e297c01f8a512cf24aec13c87290562212c3c687af31b628244a683bf0fda5c2e7e88f46acf300fc9e38a64a5e30b947b886c6a40b2c4c57a8b37203e29aa857c3451ba63b462e388329ba71d2c97841f3955e4d6c56c89cf0c9e0b940f980a30e8e374c85788991da25c2c42d50af95ea5f0459f4dd385ca374c81bc0a31d8f22649794dd3acf22c4a0f9d35b139e224c348868f15b20b1c3278dd31d8e40dc9028aeb0c9e2b6416383811612413c5628a7d257626cc4db89bb08721cbc1948c15129e26344f788c705de3f448ab86ff1fce234413e81f3288a237281bcaf5007e2b3c2a287c5087222146828295053642bcb1f4dd391261a44347864f1ba60b1c1c0971d15d200fc52d9289077640dab8ec893161229847b888bea95f224c9794dd3858e2c4c535803f070240dc3e28dd2a40b22643a392049d8f1d142e18e56984b277c76349cf939e2aba5b8c68f0d22224ca5749cf90820b1cb8e9514927b17ecb6785631732095c5b8414f8dc21b7c36e878510820e04163814f0c3227544e7894d078230920a7c84107020b1c2a28d37147628d44d48cdf12b22e64459890d127a08e402580f5029e16124e7c84107020b1c2a289d5117623444a68951121e24e4456895919ba28ec11c804b211e4a544e74f018b7e14e478049d591a22354456892300d60bc417a83290375273e4208c5309b20b1c4e7814f077e416a4e7c673139e275445888bd077a0e3ac82c0730c26158ac7cc0730ac5234e3d388d2a5b31e1496c561f90ca587aa49c0092925) (q (ReplayFast.packedGroup 6 0x17b442d4e0d8be2145431885429b7f60545bb864704060b6c71a8dbf30de5fb41e68f490b22383459053e5836a4f92706c2032fda193c00e8e351c1a5d14c57882930353d267a498db835a0c92c57c49d08124f0aba2c3cd106a602439181cf2b89383610197ed079a1a2471a82db0ea24c9c41788350b2e5d1418a886107520b0c15281b11c1961ce68c8b0916362c645628a7d1b36290c90f586f9c6a0b6c2c9840d001e06b40d8986f089654c4c0c837504e60b0ac37c59505b61d449af882f106a216418983749b7f080c71a8b77068a20d439193d52fda36fc59053d585b60f349ea4dbf9982164c217840d001e087c1dd8dbead1f5a3c6be4dbf962e2c646be8dbf1c7960569728202ae8b2e4c2f58859047a0deab7ac86109ce2e42b6fc6b319323afa6f3c86109662e425bbc20316ee213c6f386ef0de2003cc39810b189e54c2a19c27503994d7e2c993b30be1379e5bb8de72dfd417e14b82289bcf213c6f34e4d9c9a417a5bbc20316ee2c7a972c2db20be0d1c726cfd50d1254c25bbce353036205c5bb810b25ca313c1bd986f1c994cb6377800ea5cb21645c884b72615491e16d8e35068a3c7c378800f0faa042c05683cf189e41fe64b83209f2716bc82f80a91c6a1a2499385969da741fc42b4b97964256846bd48bf9076184432d8873172e36423eed35f1d7d080e5758ad90fba206c2a48f93117e1f74450820306823b4a90cc8931cd13b4eb0e85452b862c245908b1f31c61844c6d8d7a8fbb080c40d8549117e1f7476995a4a32715749964fb387a2087a706c36d0bee383440c4ed3874e48623eec2032b4a1f7440d8549117e0b541d38cb3001218cc5c981c32fb51f7610187dd2b492f0e17f837a8fbb080c3ee881b0a9222fc16a8fb31b6a0e9c76981032fb64ea497783bb15b232cc2fd834125d65f9404a80651b2226945908cdd181a330471e8bc28fbb206c2a487dd117d3ece40d8e350a913b4e16a837306f600b401493a9248d1f761d382d53222575a101c81b0a9222fc3ee820305aa1bc412697450ee21ee401f810906f64b949714203917e446cb6f88bf0fba1bbc40d8549001e080c1e68fb284073b4ca46834b0dde0b5401f84bd0406575cac3965f0ee60d9c62a42039da600fc08584bd0bf21414a46874706961bbc16a91930606597c400820317c5464e769803f021612f42fc8505291a1d1cb7a880106ce080c9b14ed3879e02ac62a4ba78a8a2e9a3eec7dd117e206c2a494332f851f7640d8549117e1f7437786f12832229488d8ed3163e2c848c98b16a8330e9cc8798af001d1f7640d8549117e0b54b6f87dd1036152445f96df0382070ca0c56df90361524c8688be9bcf12fc6f398152f2a5b7c9ee590d85aa6432c88c1c5321f2e4c659590da1e26212c85d2e3005e040c1b958db9b62291a90ec727243963061648f8a9b2b17ec6ca5463882a518ac43d18d04a147ce59f91f314d960be1cb8fce8fd7276c4b685fb0d5621841bf87eaa3e718448f9880d1a6d572e29095cab0130b6c18e55cba55e1fb2465c43b305d005e46588d1002e06e4100533d9b5a294a7d7c69107aa221a45fca971f5e6304c04884f1036152456c8b21162e2bac58495d32b422c6c95d88bf14fa1ca499e8a49320e4e5494d917b10ee2c647a383bb04ae0b6cad18b93310d4cf6158872906524aec2a289a912a2337c4f68581224e10ec99e8a4b149a293c70d89df118e1fb495c98db26424da47e883c30596572ac6dc8d911a227ec456878905963ec299ec43d253645ec437919916b620345cc8fd1202922fe57588bf14924e5443b8b1907760b6c1a28ef52b46087c78f831f063a2e4c25b800f2f4a636a45fcaeb2576151458b8cdf209e418c2c0874b012a10f416d8345106a0c7c2e183bb14c221dc195817d117e4cf4527860f255e231c1f8417982f21abac83ca49141a276cc8386b2b21305d4359590790ee0f8c3f658fd85b6365ac6dc1e12d156306c04881b0a92626e446981ab0fb36d48785809952e3ebcc048b1f16122c8456c8611162e2bacad091c719d235eac04cfaf10361524be195a4aff700fc1ea9774af87480c5dc97752f8300fc241c48305c6042c903577582123b0cb73c0390d224accbe153cf8b864dfe3a5937ea56712fc5c344838f9e092c24186ef256312fc3bb52038d1e491425e87cd2dcd3ebe40d85491f5e476644c981aa217442c4ed50e785b60c7c9e78324a11b0c7c192834503dd3ebe54b8b1f15d62b647d78b211076151458495d32b624f5c69b8a61147628fc4d48cdf13be493482785810d5a104c3a285c331814196437878b1e7940de1a38fdb8b86439a7d7c81b0a923e4ea4888933042519444994911ecb588c4434f27955e2c5c54b920315d60a0c33d8f271e5721044238b3e9e4f2b6414186790cfa193c7938f2b163e3d6c5248cdf068200fc79688c5053e3e4c5f14f2b850619ec5904f2795b20a0c33d864f113e63bc3a28fae9b4717a4bc08b92939f1bbc99193c2918b53fc169831f213a3c7cc814549963a0a0c3278549118a2c2c56d8aed15622a644e78b251e4e2a64327868f0d2200fc13c943316165d6c5949809147628fc4d48cdf13be364481a88f529ca1ab435780430a3605f47b249cf850622845b88fda918b2abc4e782830a92231454b8f251d16193c56c8aeb1642) (ReplayFast.packedGroup 6 0x103c1ba85f106fe17ec59088572bf228ea765c89f24ae500cb6742938fe63c9c1498202997f00bc15b87fe98b73cf44de800e852700e4a4c889f05b663c41e6961701620c9414987fe8fe7080c79394992c263cbc7658cbf0fe61fc43c58c5b0776227c16d98f11d8a2c7c01f850d0f725fd42fd86250c525b3cb3f818701621b5c416832125d606840d4827706fe5d1265fc2031e4e584c7978ecb0406227c16d98f11d8a00fc2988803057a09cc014826b030e0dec8dc85ed197e38d4206845c98b7080c79394992c263cbc44f961718b659d416d98f12e2738d40588325035a07ba62dcf272c26316a92bd2570b821b3a62dc203113e0b6c76296a118b600fa765cf270406227cc778f2704065264b099713163e227c7628ecb077600fc29887fd0f161434bfa85fb2c665d169b78b209d973b1416d889f2c2e02c419290e703de00fc0818ecb0a620ee41398806ae273c9c101889f31e14dbe41d936ead430af4135827306e959d601d8f410fbd584e793820325cb227c97952578daa614c2f952479752091c11e980d001d3c9e101881b248e053e0a78f26a48f080c923867924ae17acb6782db2a62463292bd2e52b4a495c10153e39c5e2c5a972c2db0406491c33c8f1f2a6238d471d86f12ca5495e44d98a910bd491e1018b412b4a080c5a0916185b63c7c6da800f0216585cb5085f8a1bf490c1f64f419e820424b0b8ec3001d3d0601c803b25653b1608482db079e4634b6798409683226cc0d42038406119c3458ec511262d04c1b882e9d8b080c233868b0506626c762820308ce1a2c141989b1e8241fe01f84832b493d0601d8bad07aa5dd4c4a4ec5a40656925c2c4bf2f292cce0e68f40920f02a41a3907f1fa923ae15c81e104512286bc88b288d931844c38817d22c1119e48386c91142119c141864f11d6591459997b716412cce5c28a4691d7080c483846705061a24346911b0e8e304c2c6984e8f3f1d1cb6246c988ce0a0c3278907040623ac92386c92c261e7ca8a8b331d8a437c9fd46c98e8e1b22923c467120e080c44c9005238123ae101846705061a34344890724ae4b94b09924716663b14bd593fb11d6028c2c78a54a48f119c1018021248e4702972c68d0d121d1c1a297451069495e44c885b172617a47aa803e8f3f119cb09820300421e7c923c5af30dd1b26b6286c90f3f1e7cbb78a5906562a3a86fca3b146a26a460693e31d7e2b74586925714c930f6bee837a97870dfc61e446788ce080c5e190dea3e7201c3fe829705792f0e16a92e506824e2cbf293a92dde2f0a86fc90723b2080c86f8b3f15ca2c5455192e514da5c4c8f950dfb02a241c8ec8ad9163e2a5c5848a610b1f18442c744678406618c2338b209c9b56c442b4db585c2437a2c7d713238d119e4838ec70406393400f834527aa0b6c3a387e10afa4bcc71a9247106a1b6c6da961d0b1e602c2cd80af007e13a4b3a932b038a0704c85800f0056131c257852b301a023c28a85fb06061e2c3fb837f0452073c58b85cf163e215c51b8a4710de21c423381550786239a233c86f0cc221c458f8a6110ae28ec51f89ed13be1bf438183c302fa1ad42338ebcaceb59d458456ab8c225aaac05c34527aa5fb2b3ac203120e3b1c7268ad9163e184453096ab147626a492b8a969c9b0d1416d8e4ca56301c40615027893e1274270853e9f6b0d346734e8f955a2b5c52f8a95070234ca663c91f037532163a596c496ef3ed4552490796ee080c48388a5190a331c2d58c952cf9331e4838cc72b49321648388a504062ddc141868d0d120d1401f95a503c24ac42c68832920f2ddc1019675120e2cccb0c82d306824e2c40c8f132fca069c642497182fa0e044b84b338b5602a41a38ce71d1e61ba483d675204e080c5bb82830d1a1a243278b330b5e16344838eb9b0162f8a599d6750042409c5bb82830c9e080cc37890714270d043a88834920f3a0c5998b2b15ca2c5459c8a8914da2b445518eb9002605f4038921f1426241c19480c296675eac5998cc11d065914bfe8a4b1c36028c552921f14e161bec2680a9068e3c4c04858638b563acab3ac20316ee0a0c34686892cea16bc2c691c1309f3074c05cc9718a959d61a28b77204e591410182830d1a193cbf6883510660784ae18b210e46330458b97fd149227b437d842f0b2e02b405491c131960b4cb3a881903821bccc05840f0bed409e5bb8203198e16ac759828322361a34bf691c10b5602a41a3859725623c4c22381e7001d3ace1a28eb2998f2ddc1018cc722361d4481391c0998f080c5bb82830d1a1a241a28cc72e8b1634c3192b186420c8c40b82dd05be0f6c14d82a32562003a663c20316ee0a0c34497ed03c2331c8e0869b05a6307478f9668998f02a44ea859705360a8c9d993270eed2dde5bb8cc72b493a0e7418b2514fe1cd456353ed84a20de2706c13b012536fe2fc93ed0be5331e5bb8203025636fc2d58b21162e16bc3238e0d198e193c7e54cc78406330458b95c31a322c2458d8a7d14c22b14009817d066a148490f8cc7141a10bc48194c5b09e166a7e5cb0916362c645308ac502fa1484b6f4f49961a15747e586b49c1b38d41a293d50b1e5fb4706458f8b1e1034a6298fc9c1b0d149ea8e3505b616bc2d5801f0b3602bc01f8e0d095e103c5c8800f03ba06c4a81837b104e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e069e383d92c6e2e044415889a2461dcab33c9bd308a003a26dc4db3042626a5b8c5bb2379136e26d8b710fb251944414b7189b63a045b8888689b7599cc4d94c31cfa1f14978829531121ffc40180c50a7615e426d9746b11318acc4456678c4663dc33d9666b1373574ad2578faf1e15e2c4cc68f19414b263e592c8b10f11648b0587383ca0d149df8ea6b0df226c417584fa13a102c8b054fda9fa2782c20c4bf27d560de3e58776a39b17e42f8813131a12ede0a7885f176e1a441ea81091f5e56248e6888d27da0b841bb837d1e1a06a49b153ed82120f5434880390d7e0b542f98f0d15c24fb25dbc85f176e224ca488e86b037003401f84590fa63cfac0ac88d2b4957e61a689beab8b0d2cae2507f8dda0b8401f8bb90fa657e25dbc85f176e1a3c0a7907f111a603601f980b87a652aa83fc85f176e1a3c83f4bc78fa6003c2248f1a976f217c0a79727176e2f1c01f5791b13206225dbc14f176e5e448b98bb72f22053c42f9727007e217c0a787d1001e2d7c72c93dcaf23053c42f97270012042c5d4803f0bf21f4425e84af1cb25e42b93c3d328412f1e3e88e59178d559e5a983eaa3b32b5cbb28ade88ff2a1c23f8ace9e5f1f442298718976f217c0a788950cf647346508bb690bf053c42f8e350dd61bb43748f2f021205acbf84f2f9e5e5c9c8ec814f0e7238d437686eb10be602c3449173007e0f34ab3580b8d3e3c94007850f0a0a144cb45871f15c2079496bc2bd10013cbe0a797270e7238d4375885f0cee19e496b8f2f08b21f04c02c1ed0e3d5fd622785ab315e165c41a80cf00395c9eb9397f51c6a053c374873f10be1d043278b212e8a61cabfac85f0cf2053c71a881722e6042c01f8c3d029e38d437495a51136189c5c88bcf26155c9e0a78e350dda1bac40b885f300a5c9c287800f007e1a7c08585910b1630f4031883505fa04e44838092ae4f60140a78e350dd21bb4375881710be5fd401e86890a26003c38f810b2d161afc2fd8311106222945c982572e4d60160a78e350dd21bb4375885f0cee19e496b84592feb5fd464b97130e3d5fd6bfa803f0e3e003c14c87f2afeb5c9414e87f3001d4b5e0a7885f1c6a1aec35b86790dd21bb437588170b7a20bc41a889b001e00fc085930b187a406426184a125ae3c2abf8c039001e0b8c35f57ef9a4600fa6f1c83b1bc621babeec50f0a261c62b01caf12c061602bd5c69f2a7a4582bcad63310ad1afec43837c8d771aec35f882eaceb0a6414e871a8d6f1adc35c882e90bf053cb3a8e3510be1ba4bca8df522e5217e0a78e350dd2217abcac739113e1efc9315613ac262b7abbcc1091b7d217e42f9674ae8b4114590567f88ea1b42727ce4f001d59d60a7967523b259fc37686e922e6042c5d48df50bf22b8401e84af2ef137d60858df5175159fe0a796750e725d14b3f81eb17a13c3678685f29e1700ac7855745829e59d439c967f0f7e427438c85f908a65942b3fd6752cfe053c39c83cf2edd59d60a79745007a38d437586ed0dd2003c0858ba90bf2137cb3a979195c25de63268251027a4c62b3ad7451c6a053c37686eb001e042c2fc85090a1a2ea42fd86e9102e59fc5c982572a425c9c3a0873f16424114b3a572787761c7c18d806300ca2c8456c972715b2158c8228c1513b226946068e3d31562cb25e3d5a5097a1f245e357758a1a14246c7570584820dea6fad7051be912162428224aedf458464b8bcb0e355d16a98967eae270a8c3ed56e98be217cc08491610816003a5afc45316bd59fe0a78e35102e1bac376800f0216585c5d4918d172559ee01e803b167a17c2b3ad5d330e558d6947803eac271e3c56e41f983f22c52afcc71b03d206a4bf8803eab8b20d42428228a8070d14788525795b22bac59095d31b0d458638e93bb0e31427628685090e312f4638d85110e390a0e1a68bd0829f080c0a7867b05060f448e64f9398b600fa793d287063d316e1a293d49683142424b414f8406053c33b8283168219dc9fb945b276617e444f85a71c6a3e4c99398530a621b5a5a0c203029e19dc1418b4118b50a4e170981906ea0df41399804829f080c40d8293029d14ceb77837a8527080c14985bd0a66227c63f4ec58966139a42fcb412b4914ce42f820305260f3c1e68f270a663b12793c20310be0f341e798f111363b1601f867918b74584ad2485f84060a4c62d8ec50a66569416d824b1e3e0df40858db5001d14ce2de889b0c4e217c1d58b910a66460a762c2db31e20d1c44d831f213a02840078f1f2b49316e2de8eb305b6316c5a08ec5007e19e4b0b9712996306b471a4c5b8b7a3acc16d98f1068e226c18e81ef035a5ba4ad2452d8a5a1b42613c5bd1d651fce1718cb08527080c40d8293029d097e562825f162d0a4e3f98f270406227c149829d05460a8492b42938fe60f3414987f3007a117c7938203113e316c28b86bb105e1c8c61395c30c9e584c7938203113e0b6cc78812b1e3a0c940e795c516562bdc5688a89233a29b262dc2930fe600f422f8f270406227c3fe8c27113e0b6cc78812b1e3a5fbc1924c2784965de4613967b0216316a92bc2db31e20c94765d28706f90a4e3f983cd05261c8c3f9803d08be3c9c10194992c2e3b2cb1a8c5b1e4e080ca4c961d2c2e1fcc01c889f05b663c458f80b1064a38d414c81e70de6) (ReplayFast.packedGroup 6 0x5d56348868f303619ec23f87051f5e00fc6c1805f001e0b8c085930b018a30f426193e91e153ebe3758e348e0b11fc062847f2eaa5c9c7d78623185e17c45d48109167a1c14ad24faf9f5e5bb402f97552e4e11fc2f98ba902125e3e3828e610fa200fa382d42710321c14ad7888a9f5f5d54b93805f0dd62d7c01f8faf0212594c2f9575588fe0314348868f007e017c348868f303619ec1e994ab2ca65d54007810b2f1e5f1e98b8570aeab017c33d83d32956594c23f87550a821bacbaa840b2dea22a2b29c62d115111fe23f96532e4e5c548918f2f170d594e23f868f0d22406483f966522c21bacbe3965288ff11fcc064e7b8be22ea473d587985762002797c6eb1e5d6036b938ba507a20b6c3e89879007d39ee84e86ed174511fe02f868f0d2219ec23f87bd1cf600fc43f980d0af215c42e582db03da5efac19c39717656036a3d862b056e46ce29d880088ff46cc23f983ea367017c34786910cf622a4c06447f80be19ec2e595a50c5a1a3c348907f0cf615e403e8541001e1bacc2796f484ab2c745628dc91611017e02f847f0e7e270c12a86e90f8e46cc5ce425580be11fc2db873f105e2234a6195a480bf11fc12a868b179a533422b8455306661043e38b9d2b12017c0078ea32cad6106a2484c31b7e00ac9f3583388fe1a2ca66845508ae4e8cc198df5001d60ce23f92b3973a36d424182e3321e003c5d092b2af9f1a3c3489886af8f18ac98380c522c15e6e3de95a4aeeb078c38f577182f60fb273dce7b007d5c7e16a9121074609b41bd568182fa2982afec88b02c636fc2fc946588163c6a8c7c6eb08b13e764498f9c9dff1bac40c4bd98f7a2f0212ac47f2cb2095437487c7173a43c400784bf1be109565ec847f04aa448c77f918f0d1e1a44b3294650c565fac01f882b2ac95196983979b1741463e89199112e2a1bac8e6940d1032221c18688290e393bfe891847f2cb238d437593070c56594a12ac341068a0d1c23f8eff04aa20acc4c956528ca4cb423f50979d02221a12ac47f2cb20724c1f85710aee555c3158c6f05be015c12a868f0d2200fc7bac3d72e3d09560058dbf2bfa00f45e0825505825a0277fc341068e11fc1e882db1dfe20acc4c8faf2ee13bfec1f85712aae2584b0b4bd988fe2f6477f9123315615a4ac885f121a22d8c94397752cca20c48b0887f1f453bfe23f8bd91dfe007c7ba918f0d1e1a44bba883110fe21ec01f81ed212e1daabbac6910d1e209cbb8c03f2acb0f5ca55518f88fe5964a5d95651062223444995e90582463cb8189e531f6003a8c7c3b32caa60ca7bac47f106a15dc8c78f750d1e1a4478e8eb92aad596616e95aaacab0954b2a49e793ce4faaaf4c1e52a05559623f8827265b6264ab2518f88fe20d451485771eea555c16998fb2b56003a7bac2df21e2015c38483209dff0f4471a82db0dda0c7ca7792870d7d2f6623f85bb1f3244f4c0a49e7967a5dd400744dba9761f443869541007d11fe26d888d112611fc34589e72c9e4384ad249e788fe1a2ca6685a131ca0f4471a840d2f9d11fe26d8893111a225423f85b7299662a4be1911b13ce0c9c1a38829299e2f6477f8b65248a12f42fd83bb163e1a3c2fc80e9152e0e5cbb88a35148225644638ccb07da2ab40be8a549dff463c8134bd993ce533c26d8829068e11fca6598a9223643840e485b72aae3bfc24e800b1e65279e26d889508fe532cc54911b21c216dc41a8bd90d2221fc43d947513ce03147ba505f937229f27bac5772aae0b7c02b831e93cf279c20f8493001e01f407349e78ae215dc4f3807d26593406943832497b306945d28e35272606b491a447f9a02136c44698a92f862ae444a8af5159e2ca421c8893321611fc1a2973317b111fe59b8b29159e1c9c88d847f07022a82680d8a921c2136c44697c31a020d14415834103920ecc82f868f0d2221ec4e397eb28f618ac4f388170dde4c1c0078577007e015c7ba505f89b622341a090e1068a0724415990b2f8662cc77f97152246002c99785f9308217ec0748a97072e5dc451a8959155e5cec11697c69dff62cc26d888d2f860ecc44985772aae31bc87885f90ece1db4445827707ae0b02680d8a93216438426d888d2f86224cc8a88351a021a3c43f887b2e66117c88d8eff224615a45aa85f7001e4a1c16f92ea9dff0ecc0e489bd001e0b7c975831d00ae15e4b2c947a9a03136c449888d31525f0cc859915106a438444a905f17b2446cc19802d0052150caf4845d1dfe003c16f90f125d65124055876731ae00fa5ecc4db11262234be1990b322a20d482f90e117b20b4c6809884a0bf5c542b4932e97b3136c449888d2f86642cc8a801f2c0a2254c19802d0052150caf4845d1dfe503482f905317b2003ac8ac7512e660692c85c4db111a5f0c44985bb068e20d43a881a50d1e1a4443f887b138e00fcbf581e1321651eac89c32914a15cce347869110fe00fc0f09732adcf36d4b73990f007d64462029714b21f1a3c3e684bd1e0e17e43779650a8eb06240999474adcf00ecb734ec187763b02c59d82528f662ca82fc88b034a417c922850d321b17e46e793eaa0bf00fc9dd905eb21708fc15a82a4b15f01f42bb4b498b760d345a498ab818a20d2c54c4db111a626e44995a4ac6f16dc63a4d559bd61aca26dc4db17034f1c5c08d55110d)) (q (ReplayFast.packedGroup 6 0x2e7c1e882c321930b6c5d2918d0f8a1f0cadd4b9f80be11fc31688a907a20b0c443447f858608f42f885f3276611fc5cf859b02c254145d291230431406e01080dc973f0b0c2f89123173d3c1e42a83ea8e0b1c145504e398e0a406c6844b9f80be11fcc0993e9047a2e7c2bc80651c72281a5cfc47f05862e7c2f9810929ba2e926fac72b158911fe5cf823d058617c49d985f300be11fc2cd8161007e14347308ba52246093a23fd5a500be0b0c2f8823d1bea448c23f4df585862e7c2f985f11752042459e9427260256bc1ba8b91095e00fa5cfcb9f058617c401e8e630072499c10c4b9f80be2e7c45482c30be200f4731803904320f4c4434b9f807a0b0c2f88e63007217cc8f4983f043204b402c83d3248e4bbc04680db007200f45d293bb27250b0e161823d00be06bc33d868f173e18ac29d947b17421f146fa4b9f80be2e7c58e4ea99a1228945158a23145e27bc89f88c718c21bfa5cfcb9f0586604c02f868b0cf6193c11e963f1d5256440748b1f162e2bac5628b19155e10e43958387103a2894511895b19ba44fc69e875d10260d8a754d63f27d22c7c71c80650ae6172c0598b19162e2bac5628b09152e2abcb198ea1065a3424021961518f2026c3c088f7226538e658b8ac5152e2abc39582c7065a60ca630c7a121912e7e63090192b224c2c11e868b0d221a3c5cf82d510322e8420486f3035a0f4caef8325067e3c725cfc103058608f402f81af302619ec348868f09e200fc43d8b9f0a7637d40174b9f88423c2c5cf800e9beb0adc4004c618cf61a2c02f85790ae2172caa880db18c12e7e170803f048e2ee41ba4a01944a28ac51b89ef2f95136e54c838d16510b0eb7682c30d2208f426d95912c9a569226dc2c30cf61a2c11e805f08ff4fa45a18b1d103a334c51589ef14025832161d6ed2b4a08f45cf847f102e2e8426d84090de6091c1ba81ad260e00b4ac8868b0d221a3c7e6887b30325d5c16144db88fe017c5cf867b0d1615e42b885cb01b615c42e595511f4511fe5cf95a508fe56440819019261620645c7942688ff569411e868b0d1e117c33d805f103247a4c1f812b0b96509c0438ba1082217bc2598bbb005d08f611e847f09b61ba4b7e868b2b124f347404bc996262ae48748aa089b708f423f84db0d162f243118e46979356243748b650be65a5c0b180c52edd136e3e386e90d165c9c7838bad007d11fe11e847f0f7a3adc1ec823d179211fc3de8eb71bea18ac26d8e7b007e14ec71c94149cf71a2c01e84572a42279a71cc62b1c721bac38384c3289538e675b8c970c5e1a2c39084551b7e38e440c4df588fe2f2411e87bd1d6e1a2c2f891232d2d2f2611e868b30191fee0838dbe88ff5bb4ad2823d0d1617cc5e485f1224608640b092d5186a1154007917309b611fc40c82d70ff52f2611e84db08fe1a2c5e487d11bea45ccb7685f32dd2042483f4bc98d165c9c02f8bad1cc200fc3168e7a89b71a2cb8b8c2f2e96058422b8455179261045dc8eb688ff5bb411e868b0be217cc891847f09b61c2cbd3969489b71a2cb1c447f8d1617cc2f8805f2e4e2ea40848b3d2f1d08f623f823d0c4619ec6178b65265e56240b18459192e4eda11ec47f0dd208f426d95892db25c5475496fd08b24edc959c3d9192d3aa6ac496971c8f1f1c441805f2ca5136e23f87c70dd21a3c5d084db1c8e4accbe74e478f8e1ba472384bf08b2393e75493b69c8f1ba4c1b8e4705364a2a26dc68f0d22606c23f86e90f8e2e8402f84db08b2002c72744dbadf2458223fc47f047a136c3118fbb0be2448cb4b88870ff3225cad244db89b611fcb2a862d0ff26444b8a979b1e351fe6b2a862d2f361fe2afec73115891fe6b2a862d0bf6017c26d847f047a222cafe87f92fc65d541eb89e7007d5f8e58e85571ec2307a3fcc47f09b657f489487f8abfb00ecafe512991160f5c0f2803f0a121c7a3fcc47f111608f402f94490bf244a40b1964100c237ec1a187f8acab017c26d847f047a17c489193e90ff65a5cbcd888a8ff717c489185f300be38cc8f4824f2dc2019401d802d09861bac2058819058a2d3468c8a9710c20dfc58e8f611765136e23f823d00be136c3de9813247a1cf444188970ff60314b4b947b2fc60f6401f89e72eaa00241d99654aeab515c04187f889b75bb426d97099f765692b1cd69711153eee4488d5c89b7569402f847f0be2448c11e983f23d25a5c2e580db09b6222a23fc47f0d221a3c3de8fbb007e4acc98bc45930094ace37593f49f7711fcc09805f0cf61a3c348864f047a1c8c95985fb28f6095c01f82792bca28945168a3713be6314b238b1315ea1abc35694e502f614747dd52b397420314347869130364c5c007805f0cf608f49599708a62f11fc3478691303608f4ab286eb0f7a1a443fd887f219a002c205870f0bee0a94086802904a511feb76847ea31f1f4c0f1871b231e1c7a23fcba10d1e4c5c375845908fe1f4cc02531788fe1a44347823d2f9e4584c2784052e8e47a4ad2447fadda1a3c348803f0d1e1a44c0d867b047a017c23f86eb018a5c2400792b3a62e15e223fc47f2b491c1682d8ab888ff1f4c11e9737219a58c4202840b2e8e47a211ed2b3301a11fc382868f0d22606cbaa947b0bd208f401f83d32c72003a11ec7bd0dd62e7c5d0823d056e0a94062870f0821) (ReplayFast.packedGroup 6 0x8f4064805f0d1619ec34787b7035e1e8c348803f056602dc92c800f05b2020c2ba85cb07ae028436a42b3847a032402f867b00fa1a3c3db81af0f46092205bc2c308260324347867b00fa1edc11e805f035e1e8cc09868b0d22193c2ac82b30492136c05b803f0eae173c13c84d1157e2b0c5468aa51a120cb41c082c7108228945118c792c2a391451b894f12b63374c628d4705e2185413390a111b222ec4a0890f04b603d4b9d44d18f6e173c395881d1456263451788c7145a277c512894f146e09e42688fdd0d562aa454891391a8e0cb41338fe711622d6c28c843708d91aae395881d145e231c5118cdd145626345128a37087234f4236880b0a2e5f4440094e310aa1aac1538f6107e5134640e8a2b131a28944a78a3715d22ab454a987f222a351c19684d10716099c4e440b796262b3c57a803f15722a8439584391d4209e4684832d07020b1c5d98a2b2c2a010c4c6846d08de146405b8e0489b7173c5638aed16162a645948ab109b634244208a25144628b463c8e4524b2253c4ad8cdd13be003c6a390b51fba010413388d11212623c45642c381921a3c33d807d0f6e08f402f81af0f461a2c34882c28f4751ec31585e90a76117e3b9826b10010b0e22f89bd24b20b0c00746d385222002161d7c70af101f602f868b0cf608f4347845f0c9e03241618acd17422c445938af3166a09e424187cf08721c9c29086d308da104c03e879791524f1a369c5210e4e10e44c3898d19ba44fc4ee8d3d0b121e5c3598551028a05f4702407d8c5a47a4c1f89bd2e8e172c25b807c85870b0c347869100be19ec454803f278e0322161c62d10b618b4427867b00be1a2c11e86910d1e193c06485590b9e21fc15982c327d2104c89186d32fd6172c5628aeb1d42025416986d5867e0c7a369cac715da2c2c592803f04f214843988dc9103a28ac516898d13be11b487286b3086a05d436a42c381920acc43d887f0cf61a44347868b0c9e08f402f82c30da6172c4e346d38192017c11e864f0d161a3c348867b10fe21ec15982c3096e12fc89191e900fb01f4043902e858718b4bf585cb0ab218b4ba391e9082602cc16186d315962afc5618a8d154a00fc3928b47065a0e041638279144628b4b0a8bb319ba277c85490a100ee23b446e8797087a44fa369c5590c5a5d1c8f4841301660b0c42785cf0e5620745128a2b145e253c4c688c70da62ba401f8af115522a4413c85211b920cb4236838b1fce10dc36ac8bd1396136431046d38e5620745118cdd145627bc21c8ea11a7a025440786ff039e37c419242c3958e2bb45858b2515322ac4c52803f0e6214841c08d09058e09e46e49615176628ac5118125131a337423690a1086a4072159c48317410326161823d0566188c2f893b32e9603222b9c7250e562b2a064c2c305663eec02f80c9165e2cec3bc8b35112e4e0a064c2c30566188c2f88fbb0d4608f42ac85cf01921b4cc1486d5112e15cc2988e632d2e221a3d0cb17158a2bac3958cd08dab1e8436a8b2315de2b2459694c714ca1cac5a38785145628bc500878313de231c6fe89c90db6461c3f38cd08dab1e84a7d963f0f424ec4395881d145628044f787790efe1e045788a671392375419c8ec126ad1b4e06482c30566188c2f88c2f0daa225c2b985311cc662443e297850da616d488e46d585663eec06486a3047a15642e7962f0daa16d44a387a329f5251e669962f16462cb454d94c728e61e145128a010f06253cbcb47a399a658bc9d8872b103a2894500894f28121dfc3c0832d2f2d1b56311916b294615c2064c23d05860acc36a80c905aa188c2f887a307462e94a23989e8f470b0c15980c9305230bc94382d50206042431185f1005e12bc5d283d128bd1e865948acf2d8229ac39589ef1456360236acc2f0212188c2f888970ae614dc29884c3167a0f4cc074573912e30bc31195ef0daa16d4c2940c980be0b0c1598623185e17c408482db174a0f44286963b27760c74bab832506a203242da85728ceb2a7cb418ee51e1d11fe864947a85670acc02f8b1c85671e8411e82c3173e59842d1847f0ad619d4a3d82570c5a17ec02f8c8d0fc20accc418a3b18f2208419382d319ad0ace5948b13159e2cc455c8a6b0dba1cac19c882502fa37e45158a2d145e27bc48289df118e1ad4277851d08d21bec3c587a31d6e0eec1f683f1070a22c44a382b316b511a621784692989323645498e08ceb11fc31687a10afa51ec12b85fb058608f443285cf173e5984b1f85a324ce2ca45898acf15422ae4535872b07020b1c1968c8d02fa36cc5d98a2d145e01b44ef88c70d6a3f9c277851d266e19d2864c3d121913cd61e888868f434b5411e82c3173e069423f862d28f63cd43d09883147631e440e8821064e515c00f94871e930aec0e2822a8f4308f423f947b0c5a2e7c16192d52c7e095c5948acf16621b743958af515722c4c2fd881d144a28ac5168a3713de277c66894e50f161e8c3d088dd28ae222cc3883bb02fa5af435a83850a3a234279ac5fb2c5e3cdc5008a3f1042277ca2b83391e6a3d2296ac47f0c5a2e7c11e85fb18c358fc6309267afa228ec63c881d10426294395987698c358fc5948b1315ea2b3c5988aa115721b743958d09087228945158a2f13de231c6ea86ff0f463182899ca3b18f2513a5cfc47f28f6))) (q (q (ReplayFast.packedGroup 6 0x1f420f800f0d16624c14941e98d221a3c01f81ab00fa60ec3458f1d00be1a3c32780c9302608f42fd85e903d206bc50382d31bfa0f5c18f89c726460c9c00e849b0a2e1e8c4108b1116761ab46ed96468f4728945168a3713be591c3d14a0787a6323211ec1ab0af201f4c1d868b1e3a08f4ba38dfd048e2d9a11ec3d305aa0c7c19282fd05320dd20d5c6910d1e00fc03e81ab083e03243e2800f047a08eea3d82b704760f5c0f382a4847b06ac03e841f001e1a2c11e82939e3a091e1eb81e705ba0c9211ec1ab00fa107c00790190b725fac06487c50d1e604c1e9824703ce0a4a0d5c6910d1e00fc03e80c9035617a40f4805f035e1a2ca3d9813047a2c740f482b70bf61f1415983d704a60784bbf8f1d1d9e08ec4e38225001e200440b848108210acea43978284a70d0c00d88ea83d345cc0f4423d9a4a06aa107c9c72fed07a63698d0d03d2003a0d5c0c90f8a1a3cc09807d00be15c4955823d0af216e40148065256a04b42fb84c3001a103c2058baf04a6433458e87c5140e0f5c40c82c52efe521c7b095ed144a155c42a8bb3152d03260d5867b00fa30bc2d880c900b245aa064c0c9035619ec311932f056506ae72381ab041e032402f8f0921ca3982784c05f1c8e06ac79980c89c8f06ac1078009019218b410b8f09091f1f3cc6b42d780364bda0d5c0c90d1e1a4401f805f0f2e017c58e820f0d1e1a4401f805f019206ac3e782d700fa2d0c3169489103a28bc463848f10c2354e1bf8a1596362c245308a7d16a626e2247c07d0356017c064820f0d1e1a4401f87cf05ae2d0c345862d2912207451788c721e24f1c1eb82df2eae5ccc0f085f7064e1db41528861054e0dfc5848d5314c111de5568d5314a90b5e03e86e9173a016c8418477091e1c62159c93f0191083e03e80c90356107c49f41ab819201f402f81ab142a51ec315862d1c8e404cc1d820f0016020c2bb859f05ae407488087cd0565440629f846109a14076041977a85af120c9019400841f404c064807d041e6044bf3420f80fa404cc1d80c903562854723862b28f6017c88081a5203a14fc16b84970ad6083a16bd3231bf9083e4de849b09a2003c0e286f105ae090c182820f0365440631697c3019143963e6803f020e17e43b390f0a05f16e4c575013942a03240d5901300be391c31685fb16865ce4af25013819206ac50a90130c5a5b9a80ec03b097a4faa809c0c90c5a017c799c7cf1cc128560d580c9265e28546b1d8452fcd28560d58a019e1e01f20d5c1ab0bd251ec0649781174106ae5d080c90f9e1a2c0d58a010af25d1c59e93df097e01f42b885b900be1a4434784d12ee6016c02b89c787ae55620d5cba1140203243e386e900fa017c2b88579173a5d1c02d84bf001e271c0d58a1494031a4434797c101911aae09c8860849f016c00740c9ae1201f40648f3308465694316968c819356947998d63019218b42f9824f0d5618b48f4984522e62802799c05f163a56947998d63019218b42f985f11cc65b8401d8029021a373c79980c90c5a17c4b1d807d1ac6528c841848f08ee17cc074937d0e3e5d4c1dd81e51ec220845578a25145e256c463901310962cb4bc98a80a0272a5c43082c7220138e671c8aa09e675bb47994fbb8a12102c6df4f33819201f42f9985b2b491aaec4a86aa9e1f62b488f4ee587a648226b1cd632b493b06923921a9ac7358c3168cb29c4f0f54084918c9ac75bb406495a500fa2ea411e94a09a4b0f44adf4cd7a56a2182646c2d512c12e7e454888481935bb406444dba2e61b4a064c6910d1e00fc03e84db01926114211968d2b490326ad280c90d2201f4b9b8b9f083e56442478477001e3494b264b9f80fa136c6ae887f312603243458f1d0af25d1c16983251032079c5b3c40f001d2cf62058f329403358c40c49cb89aa133c35649c78e86078c5e386ed0e35261e5988ab90f5e2a823d1c6ad16251b4e224841089b7032403e84db29121b4cac880610f45251e36d88188f471a2c943805f07ae0c7cb3183508da7002c34785792e8e130cad286a79d22218226dc0c90d22136cac892a52b65136e03e8579255604e4ad944d18e9e007424d423d8056108c95540c98d221a3c064803e843345cc40c40c9ab4a0f4c03e8cb310c22e441d483ab08465fe406491e900120b8c3f9965f2abd0326005841f2ff2616c5dd407d80be2c7403e80c9047a08643db91fe8433032411e862300fa4cbc6178219020e003c34d807d047a03243118b650be212dc29e8c2f0432056436885b5265e5e8a10cc07d047a188c268821901910ace809803d097a473400787731be2020c951922e847b032415987b700fa08f444542c3a65e0b0a11ec3d90d4e032415984db0da637d440e8a25146e08f4c418b64847b0acc26d823d00be06bc01f80c90f6e01f43d1888a84334cbcb8a82188f475b6414a97152d2e18ac8d946d3847a2c5a355c16311151a9e064807d056648c458f44db819201f471344d180fa0324353848324061344bfd42c38be255bc2f942b380fa0b0c159805f11525afc06442b380fa032431682b321c2085a161c0c900fa1a9c26882c309b61f34bfd44db80be032403e86a71cc213463168b668587017c03e80c909061f3c01c8e61056718b4127932f2e2901f602f807d163902de89184270ee61384369407d80fa) (ReplayFast.packedGroup 6 0x1a2c34887d300fa1d540f1812b03c620648b986eb10c23a4426185f702020ec415a96488257205c39084590816002cb2585f680fb1a44347868b0c9e016c1e9807d10f61f4c9dd812b047a216a095d5a91db2280cb17832d05b60c941c494bc80fb0f4c44288a9047a01f4095818a841f15cc56387311649062e1e98885115208f4107818a847b2e4c2f58bba841f0f4c44288a90a82016c40b88611722069cb7a8ec50bde2efc00741a7881210a20c5c8a9031617dc40c82e11bce003a0c5c8a910320dac430407d80fa0f4c347868b0316002c3f9845905321c7a0c5c68f0d161a44c0d807d07a622144548541001e45cc78d984f2cca5bd203ec3d3173e1a44347868b00fa606c3a6407d87a61c8c2a0805b0d161a3c32780c52942139c76285ef08b2003cacd829900fa1d32064cad315be2af48db8ada81032c2c56b8ac3177a2ba203ed57d163a0b8c40e8a23145a337448289df16124f541928343012a501403e903515d501f652c92dd1a95017e56b8d9115d1016e03e80c900b619ec44b985680b7032402d87b70102634c02d805f00fa03240f4818b034e1edca3d803f0a5e12f422f41ab8dd234420d3c05b16ca062c04080c90f6e0b0c01f418b810203246f9805a81032e8402d80c9034e016c040805f00fa03240f494a70f6e062c65f808b2e0615d424487fc83171a44040807d3126062c02f805b019207a4a5387b710fe1a6c0d5841f001e020c2ba8489047a09241bf94e31e8a23141538327163a208451788c71612417c53041ab8d36120c345807d0af26114b339747178e2cf2040c05b01922e8404081a7a8f617a47aa40818d2201f4064805b0102107c11f818b3026069c1d981ab041e092449f420f80be01f4064805b0d22020420f823f294e1edc01792591e8a5dac0078575102e015c107423fa912589a0d5d4a7056e4964017800f13d2062c12440818192016c040947b0bd23d545d04081974202049e3805a81032e8443f80c93026069c1d9869100fa016ca5387b7035602040179259047e09dcbbf81c88493040485f408180b6069c34880c90af25d1c04084bf2c4d06ae15b9259049200bc497800e834f1a4434797c100b5043600582b280b706ac02d805f00fa03240f481a728f6043420f856f08f60b4c6fe98ff090a1ef4b1d87c30de65124a0698da890b032403e98d711162004b5c852f007d11fea43881e821b11fc03e81ab3076069ca3d805b00be03240f48dfd021a1ef43e287c3007e0f6444387f5090a3ccc9914485892e126c2b5977b0039043616980c900fa635c44583d9007e0434c3e808328fe2fd41889542821b18bcc68852f307651ec9f5810d001e3eec24281c3093615acb64801c88ff069ca3d805b08f7432406441a78356016c02f807d019207a42f885f308f6398c01d847f294612346e795f3254a0b4c6fe81a7060d1236a5185f300fa624c2f88e6328264a1c284963b1b1e3274a3f975305a60c444f0447f80b617c423d963b174911ee0d5807d3126016c2f985f101924264943847b0f7a1f143e195bb2d2e0b4c6fe8325081e06b4379447b80b611fcb1c423b8a5e1ff20d5c07d0356107c02d80c93026017c3fd847b0f7a58ec3e287c30be251242fd803f04760accb5c800f20a60774192447b8ff601f40d5805f0192604c02d87e108c619d42fd947b04ae11ecc6b888b07765ae4646803f2826391a23dc1ab0cea15a431785fb0ff6528c03e841f00b6017c06481e93026222cb5c818907ae369401f847b091a006c8298515047617b4a3f89e706364eb233ac1ab0ff6528c06498132c7e01f420f805f00b607a42f885f31cc603a401d803d0a5e504c5b3928720a65d4c1dd8d250cea38e46868a2f1792231cb6180290202200400782a7057a077419083271e0d38e65fa8e390ae919d633a8b109c733d847b38a2f1792231c42a92691e89349671c8b3a96cf01f40d587fb29464df23fdc1ab00b6032423f963b0f8a1f0c5c3447f80b62e92159c7fb007d06ae5b381ab28f6095c2fd847f0566016c06498130fc201f4231805f1a4a222c3e1803f1e123cce2cf914c9e132c74723cd0d144a28b45e48a37129e277cc38964716262ae457a8aa11b660ccc1de98650cb23534c304d2588fe06ac2fd8b6700be0324c0983bb17923234686ca01152d32365888a9f156e2cec53496dd246643a25e4ca25145e28dc46398712c8e2f225fac1e528fd2d9e03e85b9035617ec23f82b300b6017c06481e930263fcc5b3803f07b2222c44387bd0fea0b5c11d4b678a5e128424b801b089a08ea5a0c163140f3eec2fc4675ad5e19d45344a0196f6298223fc05b019201f423f8f0e8f4709448bf44858a5e2d02159c0c900b60a4e3e298d684770acc58e41ab9402016e02f807d019207a40d5868f0d2200fc02d87c5203208ec211959126165fac080823d805e0adc7a2423b819251ec15b807d0f8a61f40f6871f08ea20020f4c73b035d016e064868f0d2206ac01f87c500fa016cc22808328f615dc15b987d0e7607b40f48bf480b703243478691035600fc02d947b056e002400587c500fa017c817987d05be0f5c107873b29de07b45fa965f06a20a942bb8ecf0909083e1eb820e83d311f4400405b83561a3c348803f0af2015c02d8f7530f906ae348868f007e01f40f4841f035603243e2800f0476)) (q (ReplayFast.packedGroup 6 0x29fa159c2e52c7e28945118a2d056628dc66e89df114240d415a8b0d15662cc46bb935a856b10ec21e8c15146e151413c86dd12e6013415a82b70c22493491689cb0c2223d4a7282c2856f0134162809504f22ae416683d723320c7c04c833f14d50ad65568b1331760b349a4861929e109feb1f8ad715ba580456d8aa715c609fc4108337067229d41298a5884ff0e1c5128a2318f2256c66e8e450f021dfc468827f12e6160416782cd056909fe48488130aa235c411a988c8433016c12481010d1607a42a48225002206bc3e287e10c9e09fc2a282191ece208419382532e6646b210cca25144628dc4508219161a2acc54d921516610866b1f86dd130e086430897d08493523c0084219952a1ebc55641e9963a1a2c575805b002207a4112868b020206bc3e2864f056e09241c4881d0432521a1c4cad904f228945118a2d19ba277c6c38b1f162e10f458c8a37182a20f458495b12692493491694e513960b0e1cc8b6c856f0044112868b020206bc34882b71ece208419384f104a65cca15bc05b0c9e00443f0810103d209fc112846304f228945118a2d182a33744ef8d87206a2c2415b8611249a1ab435789cb09da14940a28b68856f00440f48b1e84ff2b5c56e960115b62a3c5718397065a342441e8a25144628bc63c87810efe253c66e88c71c8a22ec46c88d111e6252413f89110b020b2c16482b5887622b213fc8130aa235c417782f1036e01dc0be827e844b004411298bf02021a2c13c864f00c60ad45978b1115e62c9c5668b3b0c222ef441e89b319be28dc4ed885729ca0e6496342b580b61a2c080864f25f6207411ecdf5162d0896345810100b600443f082790c9e08942a482b5056e2c7cb1f8c61047a608ca6a975b0c22151421c86dd26f6341215bc011020206bc3e2888f0ffe0a5494442b595ae2b4c56e960115b62a9c55e8a8f10961cac21c8ea8847b2a446858aed15222afc8c58af50e562142112cb1d00b60044080864f0d161f14c3e821925f63d9a10cc2db03c2526a0f4c3d3047a360a080c05b00220894c5f821903d2348c5e38249163a2c7ca8a810114760cdc77e42b3944a288c51b8cdd1b0e50ea124c7c507a6042c3f98c710522289c971421980220894c5f805b0d1e1a2c10c8249163a29f45628b1f0e6e0a9640e8265987e5452124c22500b6004432783d3251207b49c9833f15b22c745848b1f14c208fe3088db2844b004411f81e91a462f1c005822503da0f5c16f948a844b1f1415c81e300fa0924112825589022002124c7c51d9e0a9443f87fe847f016c34580110d221a3cc0d8219047e0f5c9448b1d1ed23d9a11fc3d305b607b471a86eb2915086639e918e8023004402d814f2b4a2234ab2420f86820b4ca77401180222c72064c545103a288c66e8585012a28bc4638a2d13be28ac4f788c304f20b4c1eb831f064a271c193833f039e2df4aee8a6314fe23d46d9817d01320ac40fd860f1d265d841328b6c80231a2c575805b0c9e03245a1868b103a288c66e80110d1e581c56c8d87206a10bc04a82d307ae0c7ca7f833f0e9e172400e902683170abc49340c9963a00440648b1b0e66040653e83d72a2503263458aeb0022018c327881d1446337481a809505a63dd2031c05b15b1004658e868b0022016c32780179686005c54b8b19103a288cae18ad915d6630c557401787a62c6c58c881d1446337451589ef15b22bac58b903516fa02540e78e5480232c7400b801100b61a2c3e98063152e2c6c391873315b22c645758aaf14fa34242a281e31446485c3d740639636193c3e98ad916122a5c58c881d1446337413c80c90e86078c03140c9945e231c5158e1b144a253c7b08aeb155e29f495d8fe71fa640447a387912311005e58e83d30fa6004402d868b0d221a3c32780170e462a5c83f8bc70fe60a6438f842f15b22bac6978d08802f2c6c1e987d3110a22a400880c9002e2c2203ec7432ee9005e02d864f0d162b6440e8a2319ba0f4c3e986910d1e005c83f8bc70fe60a64031c71f085e361c575401780b6193c3458ad90c26183c3e984630e8601f47b0881d1446337451588c3144a30545758545206a160454b8a7d16a6159404a842f18ae005c032806b0202042c171806282033cfc8b9800f0e420fd40e788ad036e07ea03ec74307a61f4c209807d0201032602d864f0d16207451689df1446337451288df07a61f4c44288a9047a0044348868f031641fc5e387f3261608b4b3a829909461b6c38f842f041e2c2435680c91b0e2bba064c0c910161604575420f945a277c5118cdd144a237c56b8ad315ba1ab42c0880b0191062e00887d307a62214454868b00b65b8c209807d0e86040610c88190012002c384948a81931f943b2407d902e0b8c170800f0892136c39085ef09660a645c883788023016c345864f0b8a01f40808549041e334c40e8a2b144628b44c689ef19ba62044ef960d249202049cc832d07020b1c064818b17661f5c6e4852100ca157c2ad86b308e652a40b7801115da298c9a1903483172b1c36e941a8203016c345868f0c9e04042fd8b1d03161c8c8c78d1883172074b718a23145a33744ef8b0904aa2b2c742960282574b7456f4101820222a4ab241018256590c080412b8d161a3c3e9807d02562064375931682571a3c34586910fa607b409541018d1e) (q (ReplayFast.packedGroup 6 0xace0f2954c84ff222c3c58b090586544c0d78aeb104228ac70d884b077a28bc4638a2d13be29f48c4877d243e09fc28d8f47290623d437182b285872bac1de882114463374512894f0a8a2a5c1638381203e1ebc17886e30dca01ac45988af11c223e404d9294856b016c1238011002e1f4444583bb155e2b6415a8b09018e0ade57582d3104228bc463854514fa2d4cabd8c8106fe298419f830300ca365461040c7b13238cc02d8c9d3196031cb3d81c1264a003a15acb0916322bac2748821145e231c5118a2512b6151415b82c3035e0ad2161c1e52a910ade0c582b5952e212c16383811fce416caad87af1766011415586e30dca2d72063c2d3193a0794b649799067a4cac06392a7044109fe15883bb077a0d5444583f30f1605ec13f42938cb2361a123c011002e2e9416d87d1007e04247138b930be508960be8a5683e71bb40ef8bd083d32c6c0d7cf1914f9069e58d818babfa2c7200bc0170022016ca5d814e802f2c74008848f00220a4c0c58039007a00440d781a731ae0f5c9dd942927d64f7c7318017165a513c59286dd145a241451589ef164a635c3c583d700b62d0c37d842f180a164c04a80a903d2501200bc03d007200440c581af07ae635c9dd942927d6398c9ef81a7289e28ac516801713de241459187251646635c3c583d700b6570c37d842f180a164c04a80a92e6207a62e694ff09a1005e01e80390022062c0d783d731ae4eeca1493eb1cc64f7c251878b034e069400b827900b628945158a2d129e237c4f7890513be2b6458b86dd0e4a1bf437d842f180a164c04a984101520fd42e68463093600740f894ff2e32212c3b2877d046a075c494892d1242260c0dd843f09da13e46a38a95202a1ab20d7c01715d5062e008829303160f4c008950883170f4c00897270906005c01c803d056a06bc0c58ba505b61e2c9dd829d03e60df49c9832506fe0c9c04a8b09104228ac5168a2f1c36241446381e9015263620f4c279007200f45778af12eae5d7c53b817b02ea09fa0c5c05b00220ad4b9381af07a6120c00b8279007200f456b8ad315b62b74b008a8f15be2d1475b832d28e61e349dd829d144a28ac5168a2f129e27bc48288c70df658242178c05012a02a49c9917f14b20d441bf8b9102fa35640f8922b098e062c1f9401780220a4c00b41af8f8a06bc0f440178022123c02d857d034e091c2a48b43103a288c01c803d0022005c55a82253101005e00b8b18844b635cc3e93bb07ae0326169831d31460c9200bc0630a8a016c2be81a7048e15245a1881d145627bcae18a2319ba173c58b8bef04f22c2400b82250191005e2be8b43103a28ac4f785452b86288c66e8bef04f2005c112c65d117a26641128aae848f091c58e42b585aa0e9c0f942b38cba22f45ad897b2eb24d2c3528263202909fe8c4877d1e8d09263bd95ca848f0f4c241857d034e00e401e8b432b86207451589ef048e1e2c9dd829d0fe62c5c37d842f05b64e4c192837d01625d5c06980cf0e9e409c3d042478022635a0f4c88f1ce207a2112c78d109620745128a2b11be27bc6eb88cb0afe35444b98235262908669ef957683e73b047728b9283d31f144478888834f0044a5d4101870622c2008cba10022040402d814f0dd21f3c347868b03da433438d873f170a11620a5c6e90e824b22080c05b0d1604040d38011090615241eb814b15da2aa4a1d918b15ea28ec4208c7918922074548872d29fe29da0a5c05b0d1604040d3864f0022120c2a48797035e018c1eb81e9155e052c40e88210e5a0cb46fa8db7056e0b0c6bb83b28297004424181a700c62abc5128a371612052c58f41e996162ac44508b292fbe28ec4208db3189226a466f8c7914c62a646c8903510420ad419f94ff00ca0254a7441a7802207a43458aeb0022016c345810100c608645a186f10dde003c2418549103a28ac4f78a2319ba28b4482881707ae368c112864f0d1e40d404a831f138e1d3c55781f3067e172400e89cf0a82069c8b14225902e1b6c345864f00b6361c5768ae90dfe073c19280950142017452d85f724c20ed49ef91631521086600884830f9e1a4434796572ed65344ab541f3885e0f5c02d881d145a277c51788c7144633742418279206a025412381f3043210f4112827f04922a74c5e82c71fce1f5c702427f864e554c7b0424991ea09e41248b5b1c0a36cc0be860f202a4abc1c183f2849305d41df8c6c844b151440e8a2319ba0104850800f19f2104c4de4219903a288c66e9035012a28bc4638a2b1c3609e459298a515320e04163901f1fce2ecc53190a113aa381453f851b09f646220f9c81d1446337481a8095145e231c512894f04f22c2c54a937b087a0cb41c08e8f17661f5c4ea90a12f12051470241e98f9e223c0f94101963a004437487cf0202207439193f48203018c3458aeb0022288c66e86e90f9e193c6c3842f1c9d004602d80110f8a04040a792f111261ce4738410180221a2c327805b020206bc11281e90a920864574948f231650ec6d98a3b14b631e4410833704a629da10cc1010d16016c0f48549044a00440d7864f0b9e092410c82e504fe0acc410881d056a1cb46db83b3056e0b0c36e8d7715650ece6db82b705864d6c538825314a90e26b1f8db085872a1c1298a6a856f29ec1298a5e856b36dc19b8a6304a6) (ReplayFast.packedGroup 6 0x3adc1dd990d0a1214041da8c050b2654ec04a80a90b9a134440e82b5145a28bc48288c72e326374149448d8022041cae180cf00aa2ed45a1805b09d215f400b85cf07a22e94443878b0a1a14442f88c050b2654ec2fd8b930c66216404a80a90b9a023c8bf8e352ce62074231822d0482289451686f3182a237c48283f52e622b6458b8c0b087e25fc4bb89931aa2202cbac8560820f033c02a801722ea115c3e88c052a760c6cab940cf802e004401f80cf020e0f6423d448380b61734b304107802e00fc1ec80551d6e1e2c00880cf020e48c400b803f168602bc602842f103a28ac4f78483088e414c19281cf0e022c5a241c011002e01540678483020e3adc3c59231168600fc0578c05085e165402d881d155e28944ad9327276617342fc8775048e03a41168819058a2c5c2a08809152e0e041b14355814e474a083c011002e1184067c0550022005c01f80af180a10bc2ca84db1d6e033c02d848d0f160d54ae18549088e36fc8298107063e003c19395471042521c5128c0b146e22822a4cad92b862abc2e682470a822c2c59498a521622a622a0cdf51815033e0088055002e00fc26d848d019d136e0b38163140e3012246c011002e015401f8eb724a21f64a759519180a3a94a14953c890741a412283a926322de4b118ebb001d0d5602a8017002200fc08485f91f76085e0578c3480ab016c02a8355042e1524781805506aa004402d82170a92005c230421786aa015410b8483248a122625e87cd00b62d945709438890b1e14c1e92d88907004400b8055042e3a0423dc88b2426221a10bc01100aa0d5410b923100b611ec5a18ad915d62abc008801724622c2458d84e90f9a222c1dd8473103a289460a8a2f118e256c4a785cf152e0cb416390f50702351c7f3955b04c22ecc155806b1ad22d6c0c9890b01ea0d6a23dc0551e06085a239c7cd097a222c44196d920a600ec5b285f90ee62164b2092a3060d0a4e56b8a8f21d2296210bcaeb00aa0044918801708c22d0c031835508e61e2c23d8b0905260e2410b8481a1c255aa1c4c017007d0a4e40e8a2319ba0a4c51589ef11961514512894f182a4cbc01f86ef071217ec5c98141085e364412b8dfd0b0e1bec3808043152e3fac55788ab1a8d11ee008801708c22c5a10bc6f10ece085cac58b9288e7004400b98d488c33a04ac44389a65e387c4de435580aa005c008835507a249147a0803e86ab015400b801106a90ade3e682b686ab0f4416d92451dea568c01f8b93096e04242fa42b7897a41a4132c2450ee5015602a8b1c819f222c44387bd1151015657582b7019e00441aa806300b6015400b854504ca208440e832708c211ec58b8db70076151400881a500b6570c5a19515290e37d4ad88a6107121f0c51d852f003626cc4d4847288f720744108011034a62945a3872b1ece00ec41083270a8a00446db832d14a62a745458a9b152a2a3400d87c3070e1844297922d147626a466f84739b223684032841312a511864108327103a58fcae18b432a2a28ec48982c508c200fc68683d905d511866db803f076729841abc3d9048d099615b80cf00b609921aac055019e016c00b8011056e0d541ab80170f7a004444583d9007e016ca8a8a3b18f2208419383b308bf0cdc53e44298dda27821d9cf2f20a6222c1ec8dfb225251221abc8a91942425a1aac72305490ade02a8b1e819f016c02a801700222e941e882db0f16221c45487ef0f7a1f0c01f93ed0212033c006837d1e1a11840d4824727261724ae18327067a208400e8a2b278627bc3d040cf82120f541bb40c78fc2569202acb1d018e015400880cf176a2c6a15ac33d31962e8c0e081dd2f324a9c11140cf8022005c83d80ce81a72ed4740405595d600440638055162e005c06980631632173c2748b47144a28bc4638a2b13de237c51187250a8a1b743c68b7d11962abc07bc84b12220b3c166911110960b3c16688af000e24a44cc8d5104660d5cabd81d681a71f84067c7d931a901563f080c7002e004402d8ba507a20b6c3c598950fb21444283835500aa2a445698ae915de2bb4a398725145628b44f789052c12073c9c98325012a498452d8343019e034c53b82b7180d015658c805b018e005c1e887e100222e94c4a835516120ad43c58725168e28ac4f787d909d2143416d83530b9e2df40e79393064a0c9c04a806301ee2a5c3928b47145627bc36e877d1196289460a8a2f21ea1dec8d488d11212015215bc49f018a126215ac7e1002e00445d287d909d214343c5805b15b62c2c59198a5153203dc15b82b486ab0e9c9778c630206042c06495d903520b0e1368250856f1f845a142b59042289460a90f5144633745158e1b18f215143be82490ef622c446a92af11f225e43f682b5208635049a5809b26765d6215ac6a50fd503de4108a2d13be53942fd8b6280ab43d407b8054852710f414942b3a55e0faa063c0111c662c6c0638b1c84ff0e04163884b077a08cc9738fb8848f0b4c16140c7802e00441238339065a0cdc13f83d9152e29f4063803e84ff0c9c44587d1007e09fc1699513063e0294528427f9ec20acc529424780b6091c0088017056a00fc5578ad904fe0ada161c0a50da90ade58483d9104228bc4638a25129e0b0c54b9513056d0b0e16383811f7225141598a7c84ff0f640a0827f1631))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7410f803d1d151b1687c84051972003c31f803d043e32cc1ed408d8e961d0436a80ad0d8a533487c802b0c7e023473546c58b421d2c89187650e821b54057870510521c8c44d888d0d8a193c794869d007a13a43c885750bf618fc74b8427260e095c40c8b5507ea38d416296451642298466095c30ece1f4cbdb8a49149a293c4f689df118e1e5c75687d721d62654033806d15f22c3c58680ef0ef646a23e9d7b714922934527895113be231c3cb8ead0fa61f5e54e8dc115291f4e1958fe88f2f2ab45528dc115691e46056801f011a00ac0148427260e0afc00681cb1c8208823b3d7a916162a6455888751f7a43a23b2d0830c5a434a36ac5a10da91c162d0966a8dab422c5e646c58e8e22647fd46a58aee555c02b800b179a5ecc2cb4699913663c2348c1e517d51a3e219843716b905e630181788d170fdc21f467b95b22bec33ac5fd161119ce9f08b05162617f4571465d90fe555232cca9715f62c242a385fd27ad184e24380208bdf226c96645ed85921e1c37289728aff1d0441840e785a60d1c04485bb270a20d4103821b063a15fc07345eba342022442c9197084615ea2f4c6e90e8261ca2e4d1f503ca37ec3a080d12a05171606593631a5227822bfd81f2f21157e2fe958c8a934274261454182d21222280c8bd130a151481a85811c0a000c22044db8ee65692257c81708211236223844509131a64008869e8173004405c435788c20d5c2b144618a8e151457343cb95f62c241c4d24f15d50d5e9f085fd16090ace0e081dd044d0a4e15483bd225503de19982cb273503b628385130dad0336045834d0b7651dc07340c9913662d2031c63b232d016e1cb82b124160faa02ac87b10fa05b2025c7cd0f8e116a00bd1d505e1004600b80110cf62254441805b029e6264c364017802e2c7201aca1b0ffd005e00b8b81002e004444b8891006a480c02a8ab5166e012c89980c880ab005c01a848d00aa018c5a38a25146e032662985fb16c9018e00b803524062aba02ac017006a2c5c025c03d002219ec14940358022225c58d8017006a004433d848f019260b402a4035802219ec00b848f11225f0c02d85cf006a1234066872500c6012c162881110260b340768327007e55b41ec878b063a073c37e8c09168d03b61c388410eae2d3c5128a2b144628bc51b895b13de337446387850f064d245758725278a2fbc46a88d911a22fe44a088dd077e52d2025c063002219ec24787570d4621942e780ed065a0ce4025803f15220d5c52d404b8e4a0e1c420881d144a288c51b8cdd2692012a076c063070e210400887570d4621942e78b4f144a288c51b8cdd26922bac025ca370f0a21042a2804b09090336008867b01922c5a01ac48f01921a8c5538ab9155257fc558803f0e4a00d40a0956d168e1e2c5128a2b144628bc60a8e1b13de3374463878501da475c06688110f062fbc66888b1255e267cc7940ed865a0ce407b40cd8e4a2d1c51589ef11961e1451788c7144633745128c15007e05048eb80cd10122fbc3c18853056503365a38a2319ba00fc0a0872510ca1e0c5ab88d10dc22734456986b012e010cc1980f6806b2d1c5118cdd145627bc39288650776222c3c587cf007e050401a880917de1bf41448964806b2d1c5158e1b0e4a1e145118cdd144a28dc3c1934911a222c44b189cd133e0f2c01a82ab019a63ca064d58907ae118202ac0110cf6322c60285a50d8a4cbc22d404b939a24e4484895b12e61b7c37088ad0472012c84780ed30d1005e008867b002e015406493831669032600b8489165d015600b8b2f0022225c4489676802f032402a8017109e6084ad2405580aa0324008867b212d054e3bf878111a903de01f8a8b06ae2952066cbbd2f62054c33940c9802e213c3fc8010802f0154008867b091a005c778888309b600fc1e8944c802f01542468389019a005c74380c8819b004433d932c81932cdc5988b290f1a1c9436e805b15c6173c57a881d0a8a302c5128a2b144628bc21e843b11be27bc46386fd019203dc55c40c9966e2cc4594878d0dba1c9402d881d145627bc37e81cf144a305457a8ae3181610ec2a2962f002219ec1e88ba505b64e4cb0b87d9312a0c9428380c901622a841a185bf019a2a1c36891270ef624f2246c01111222c7a244c3892c150156008867b00aa0f5c4434483ad6a3bc2239c7d311050e268818010834b0e1c5454055802222443fc40178d2239d2008c0550022016c0a781a5002e0a4e7818460834b01540d2805b029e0044149979b11050d6e3a08d92856f5b2cbed42b588161162149c1a5313601520d2c01100aa223444383d900b601540a78011111a32841c4410792b6416a02ac0551639033ea8c927480ab0a4c0088055019e513475b81071cc2122415a81a50776016c01d801727ba0adc602944b2a7602a418984af0a02120c24d801d06b617cc2fd8ae128a6193409d8801042a0c245e48d0c86b70074b1f80e92c824a944008215061234345128a3712b6545438242b7a89a3adc24482b500761424c8642b5807639ea149c107019e00441e88ba5110e1f0c4544107819e01540088bb5002e041c3e684bd189e491415b944b01d20eec23984570ee62d0c116881d144a256c5578a97058e0e041ad410780b6033c02a8011176a00ec00b810716861234a2681a531c2) (ReplayFast.packedGroup 6 0x2cb62c8816922c12b8ebee8f2322c12b865688a8d0ab21a8c52b8b7710be2b042a385fd0caa4f5a221c5fd0a8e372c805835b0fc2346437a857d158a2c845308a7d0a42211432a80131b82276c4ec89d71316257c606902508e2177420c841509e6110c4bf89931bfd2a2e0f58056944f0d341698dd91faa0574bc84a1b8e820b4c64e952930e50c2e409833305e108b6188830b12b6253c1dd8d4707020b1c0da835d05e208b403296c70dda06ca501d2f700763d2c4f4c6cf0dae04dc0c3475f8a22127a203c13d0dde13942038b8b005d17b651b8c15107e151c912856104d2048c26b88d11176009c479897b13fa1d7c4f4807505ce17b488b897293d3000c20d475f982a151c2b084d7107e257c20a87870bda01d4023804512e61d7ca6d45ed982a158426b8b990bda22b24f3c83f00060114a6d904713cb13d425649d382f604641f949cf9f92293237cc2b10e4e1484009817d0d6a276c4ee89331316386c6d784710df24872407c83b0f2a1c9c4e6865b101e383a4e6d31319a12656272864892f316cc8b549638682032a49ec53b005a0af2497cb2110eb004457d43ef805219221e5c65527e5032e7ce8b211aca032c58f4101870a0402065c3cb155e1ce40658fb514c21ce44938c531482231c51f89df146a30341c383c10fe62c240be86b507de145c1538d5b1c25032e7ce87f301961b26ae98b208797032c1e58f9d176e24f47fc8b2081970f2c56c893d1f3a2c8439c87f3124e35941e580cb163e24bc60a89a913b228ec35786ad09a621d4a1d8fb50d9121d639c87f3124e35941e580cb163e20ec4d48a3b10ae09a44d2894b181a2edc5758fb519fa2bec2ae85470bba129c3ad925510e924be0658aeb0e72249c6b283cb163e20ec7da88bf05aa2edc5308afb02fa4884357806513b22f0c18148bf94c246c4b2340cb9aca032c58f45c58eb61772065cf9d16421fcc89e892f161220ec0658a35181a32941dd82d318aa3a9c2e240cb924e591c41d89270796215c1bf87f3227a24bc58482d5060601940658ad9197a22fa497c92f127b1fcc584492f8e721fcc4938f9d1aca44f41e5892f0afa171c169893d0d5e05f45368a5927e629544bc89632a26079462d83cf130f520401f49798dda07ac9df980892c70b4c02b89e118aa01941dd88be927b0f2c7ce89271642275c60689d9146e0b4c41d8857194a0dfc1dd83011d4e4d8c62a81a100ad24be2be8a6b16262b8c0be82d30d5e276c4d48cdf1b224eac6c38065012a10bc67f8303193a36344e943cb925e4dac4e1801f227a168439c88311aca3e743f982d32a2661cc0f28dfb07761ba43758229012a4a1cb0e87f70e3e10bcb188a071eae0f2c590939115d50f2e58a8ae915f20f2c929492fa27a168439c8d651f3a249c3f9892f1f123d5c49e8b1516262ba457c854d27e62ab44b189b319be28dc4af8a4910ae1784929837f01d20eec63849638a9a0b4c4f292650b0202542178c551b1a0f3c00789e10dd6613c2b68410927b44f42d08aeb0fe6249c89e8f9d1aca4dac4e185a1125e3d5c7c48b21127a254eb4086ae927b0b4c4ed89d71206337c606887307764d8c62a81eb012a2784932806512a507f60be80130d5e276c48181fd1ace030a497d13d26d61ce43f9896312f21efc3e0893d001a00fc16989e50b4227842b5892e927b27948b989c30b42279449e800e92f327944bc8983ae82003a4bcc5a10dd63c6c20284532e0625e4244881905aa5ab24bcc9e50b420b4c497856b2a85258e4f2913d0b42270c39c896328ca45c484e92fe92c744f49b58d651f3a1fcc3c589c322461684169954300ca258c8c087131c31258e59085a12db629245278903118e258c5848a6114fa44ec557496394d62a1c5898d79159d24bebbb961118a9249e1a08927125e27948b98dfc929329ec4a48a5e92a7297453c8949866a3a7249fcae915ea1804573492f8682249c9b589c3003e1ce465a85a11aca3e7416985fb0fe6544cc3981e51bf623ac1dd81670dd245cc04a83db2a3e5874b45871f1eae10bc49783cb10e63d0a1e5ca4919be0f2a497caf528fa2fb42c44927868235947ce82d30e7232d42fd87f30ce6249c49798731bf6228402e9172927b07ac7d6492f8ce62edc1698341196a5f94065832118aa24bc0f6816307b524be3398bb705a60d042fd832118aa07b474585f2924f1fcc1a08d650ce62edc7ce82d30e7232d42fd98751142249c462858d0d1a414419049278fe617ec1a082d31aca19cc5db98750be5015e4f0805729f9231616983411e4a3a2c9b18c5503d6640c0058f1c914337ec2f985f70b1a142c2a0485393164092428c65b194a2fb46c347fba0b2004423047f588b253d43fa47f38e7263d2230c7f308c22b4a3fcd221163d1fd63df87fc8fe7118466c47eb94b636b457447d7807a0af23e9c6830b4e16523cbc74718251d9e34086ce82b346349e88376826b04d40ac8188811b168404694c88e0b19546e0408d8e0a226c44685a10e9620a43a0808d01523fcc68786d50a1e28a4c1f91a50d3a3764751821306451b161709704811b1d04382874b0b42023496986a5318e3a5a046c7051052023416986c51d2e2164ba846c58b421c14446874b10521d0436a80ad015e1b142c982d3113639ac0458767232e1e46ba8802e8ecf10840628cb3001e)) (q (ReplayFast.packedGroup 6 0x2be4956925320e20eec7884af99492293466f89df0b0a3704357809527b62a322e4caf9176e11843218e87111a3d5c44c85fb05b6316c9e785c918c22b7c6f58ada98c33d5c64c8c6116022c3c59c8acb164a454c75bcbed26a932663ab8f5715ce2ba457b8abf10925ff464c8eb698c32c246308afd158e2cac6cf8c992509318660b8ac115a24a147d88a49149a0b2c16489a919be277c6d092b9221a3e2a57ccbb708c2190c743888d1eae216444c85fb05b6316c9e78ed90b922be45db86431d0e226458d45c9869e172257ccf5706a63bf457c8ae715d22bdc55f88451d6e32646304af99e1a2be460b8ac09e1b2c2460b8ad11d8e3c263ca92ac9dfb3d5c1a98b0b15fa2bb45638b2b1b3e3b1c4ec895f23cd3b6656f8add1bd63b3e2f48ada9d8f211495d8a49148e29344d48cdf12be277c6d08b99221a411c2ee92b91d8b539435680f3132f13ac4cb4e87976e190c7638e869d832a44754d3d714b53a1e5db86431d5246fc56c8e8700be196632c8a609d532c246e98ea90e8215fc417834f0b8d3aa656c8e870bf63aa45624eb79b822bc2754caeb1636305c58b4e9d95262be49eb8a5c9947328c5dc8ca31d393a8e1a2857e9d3b221ca558f4c9bd72af456a8ad715a611846cf8deb1a793a1e3278f351d0d3a3e54e8a53152a380c5464e87976e372273dca8d177a2a4273ac7d53109020666f89a908c202041ab96989ce32b9456b8ad502564e7a732c2d306824bac01c816703de4d8a730c547244215849a2806f00d248a272ac24d31150f1e3d583c710e1393e36f8fec99a7334c55b4e478892390620f84969c731bac22a8e278b2619fc70fc597165a164a707c08b0c7215d26ffd7dd22c137ce5368a5d16ee296a6f3c65515ad373e561865515a137265908ff9161136e60d3881c9b4b54f43908d95192d368e2cd8595089e1732555caab10dd36560b58e64997f153465f40fd81fa17da6bcc607189135de0f2873d1ab535c62e08bde9acf45742cd4d65889a3ce26adc6e9220d352e423884d15ee00445734d2f95ea2b9c49f8a5b152229dc41f8d37246660ba45fcb09163e3e3c45f4d29906a533c7a54d25a872222a691c33f1fa930de3b38c370d0218e405792389a1730249634d05912e1a0444441578b7e006c0ab4cff811233862da915499b3494c5f69264997f1994670925297eb0f5c1ec8bf5007d32364a58a3498db006c7f880a91b72057c9e94c658be2434435e97aa981321bc1468872980b153421249a7807e1a149e445338ff624444a683738702251456c407b8ee61dc4401840f0a62130202fc05f1866226c446889917f201ec60483bb196617ec5848b211ff201fc52689df056f254c584407f90ee0adc439407b8a660b5403d881917f20024619888d1136017c1d38c0518ca0194b77807f18da0dcc3748cb314c62cac56d8b0b15fa17ec0be85470caa269a636c02d0c8a32ca632cbf900f60024619889b05aa0e9c94f802d00521914b464c0580f6020c04697e48a6714cc5754bb198ca275a299cc33113622345fc8f5700f6226402f82d5074e30241dd8533162a2c1c536854d02fa301457285fd0d5e276c1a089a917612fe603d800b001230cc446885f17f22ea4985984528324062604c07b00120b541d38c6300b259cc94f45339eae010416a8c0906820c0c299918098130b54602c083274914ce584846105aa0d4c6028afd06820c6c64e830106064ea42994c05908a494c5248a47149a293c66f895f13be231c2c08585012a0ba452c8adf15b652e464e8a7485d323d42fe8d9d29ca17842ee86af09da03cc1fe817d121a299c4c08d9f088101ee03d8cb2856f21143ca8b00811f298c5928b0b1b162b1a03dcc33111a017c16a83a717f2521403d8e9704da0ba203dc2b7034609b403d808f253d2fe6316885e80f700a409d929e80bf0e9c42e888d16420b541d3834d0606021418092d1176e01ec5e4826d005e068c007889b111a30247ab805f2752316c12886ef10c212d43b7878b17f231c41dd887697f34a84123810e97930b541d38bc880bf226c1a683a725a20b541808303181201946028bf9149226a402f4c05949226a41a683a725a22edc44d82d506020c0c6048461111a3d5c0328bf918da21146024c6d95aa36445734c619bd22bb2604cfb50b5e289c054821b180f184c2cb4c05949a277c523895f149226a416a83a7069a0c0c04280650602226444d85e101d20dec9d4826d10c200bc27284e30d5a301c2e18c04980f158c0954c0580364dda5fcc5fb19652f26a5292ee978f1684227873f1c923d2c8134bc393b2275c4af8c0d23cd2efe7da85af144e4e3c05482130c2616625ddc6551eb5120e34084829747272c2b04ba18026149a27cccb70f5213e43804b9f8b624642031c89118a2018c42e4a179092285a5c5c891259927164e284d911a21874133933e970b1534332814d0b020ff42564b81865a432a46dc6071885055e29c8749093d041e42680ef02e20efc3338099020e055a033c2c70a9a03c404b8067228e236c4aa4b77a4ca19947e14b698a9a21143328e0e96cf16f43a2919096cb18dc43046e38a9e1b8c4b94b45968a20ca5b1c34b01952d1641a87471149259e7678967044124f63ff893d0ff92b8654685590d46295c5708011111a2b045679823232a20fc59ecca91a6d) (ReplayFast.packedGroup 6 0xa0c1f4cc4515b10a0e55780d315b23f2457d810d0e722c5c08687470e723f4c7d3828315d622647cc872308722fc48d7885d06fe38ac71686c309d21f0c5da88850c9e0eec69e89b3136e26ec4af898d118e298454b8a7d1612004c197810702fa436c23883e90a3a0aa482b4e2d88723c141ec878b0f6e4944ae1864f1c5938ae8e28e811f692fc60868747050622645f880a28c7710e47158d3c85072264a5f40d38c76043444c91af0506034c91e42838c7622648d78fc705063e9c61485591fa604343a287390c9e3c642e38c95203a2baa7e3cfa70c7630a42ac810d0e721c8c44c94991f8e2bac79a83d10c9e22143c593e2850718ec44c90130ab2226414198f11f92226480fc85d1d223d027e3cfc9021a1ce444c86db2b86216c3db8fc70edd0a0e31d85591132335442d828318523f240868747235e0af47a084e310061f0c3619835048d404e79a834705b60f4418f816929bd3e9e0868745158918ee0868745158a15647d3863aa02317046794fa780be3f4c7e4810d0e72226457d8b1716425c1c4228fa731e240145848ce315d53e9e44c8c9500be2abc7e48afb021a1d1c53e87450e721c8c53080131f4e639c2e34fa78afa29f4530833506823254169938b1a3e06d4808463b8ab23f4c7e48899203e401454b863b14c252640388aaf1f4e404a80fcfc915f62c8408687390ab23f4c7e487470e462264422901f2932216c7ab85fb152e29f458b8aeb286e2c2421c89b3136e338c83c92bb174e30544a7898d07860f14035958d22ae518c5ad501f821a1ce47e9874711322bac332901d31e2586280ecb170ab234f44d9894f152e2abc809c2c706e540465dd817d2c553f4e7e48fd32011379e6f38ad4a0172bf42a38adaa0132bec7fcc54715b13fb653c854714e93f4e7e985a11132043439c87451f3232543528c4510663fa636a830f10ba206474893069fa73f24575854d15f53f26086873911323f166ae814e988b2264622885c9f8747147da91af1d013eee53882c714dd3ed69448f1924a13c16442816b11051b0e01f84890f8a2f02299ca97155e0b1c2994659a7ae298a31dcdc90cb22b62055c0ab001d11f61a5830288cf406c2e3430da0ea2bea086c10d1132216c42e813d106220bc31d802f04e6201c361965d0b6e11f47a0801108ce1c741868818821b226442d885d027a20bc31d802f232e09cc40387ff1e0a1b0cb2e85b7262211f47a0801108ce405ca8f87c122e64354086463b913204f4016863b0c7e138c8f982e91cd20ec27d8c5ab0e7e113c84d85131c3d1c2e3a08b4c85a3165c3aa87510e160b4458f889b16422c6c38387d31f624ed431b941f0ae2564c87c4fb1992a38d454b8aaf21fa0b1c645c96d0e1f25441b9470b912a1a04441870b0b310b46530833516360ac46458afb16423cb41688ad90c0e3eb47d883bb05b60c9438785969f63181c41f8a61066a016c7438a969f5b2abcb839647070e4bb2168c33505622f343e985970c9e143c01f928f155e5c1c1c382d107d523067c888c119913e5e7cb924e9f3b1b844b981990dfd3dd69b192b717c53db63328f5a87070ef41df83832a193da61e08bbb1f7a44aa7b3cd9f141e3cba2e2c95f0b893d8674a8cb29eab0ebc42e49cf939e3d6a733d3cb278e399a7a6ca911eda196c0088aa2982f194460b4085810a42e2791c7351e453d0e9878f5a9e83216c7e2885c98ef31dc4124f3f810a0cfc1814f198d0a3c62799d56909113cbe39a921e9e53144c2444df18f8e37c2791d21f1486384a78ec7412d893c66343803e90a7214c4ed4f0d8a1e05a401f422d864e08b2056c1e50e7a3a9c6fd8167277e547c8b986ed0e3e02b40508f0d29ea007cc3c81cb044d3c360f2873d0e3e520401f82b904aa23aa77ec3432a7d3b6600686ed1f5901e641a88330e8a2292021c0c10186010c03c47f18fe21fbc36c815f0d9d32be2238b50977f0b4c1a38fd5271e32bc5df4ecf8b7a2292763c60715f53aa616a837a9d3b1dc428687749d0f0b545ce911a9d0b20ac2ca4e75872e4cfa64cd2e305fa15d42728576990b0f349074c61810e04f42ba4c45972222646224b0780765aca4dac9b524fd2be606595f90e960b4c64e951303ca4cac0b381c507b648fc15195c50e3d2b865a68dfa8c87276c4ec89a9146e1fe49ba92248b932c5c64d8b1a85d32edc2fd864300be3a1c44c888d10b20ba45478a9d152a2a4c55185470caa2be46e08a8d279e4cf2174cb09176e17ec321805f1d0e226417485c918c222345708ff90cb12b865838b3914da465460a89d9068a380c75a8ae098c30ba45db86431d0e223444c85fb069e32142d791f51b922edc5908afb108a2f0c58b807f2ffa0eec83282db1ce92f0e58d8a4d13be42ea2e4cad7176e2b543218e87111a2b9432a884511322b7c17485fb0b92275c606886f2c261e5416d8ece8b932b5c32a986320110ba65db86431d0e2164446889900be17ec7ab84610b925b5463082e915ae2b545e18a5885d33d5c74e8b091d5221141a98c991492291c52689a919be257c4ef8d41173236842c08a67221a272c1748e851d8e63047d84c99a55a494c1dd93d714ce0d14788879514c531862308a53152a2a4c5e1c17d0d5e2be616d8bc28b932edc23086431d0e22347ab889900be17ec1a785c9153a2a545498a911546))) (q (q (ReplayFast.packedGroup 6 0x18b4041826d17913bf62be86a30ca23bf4ae74f1d902e0c840d692ea9e27047c09386ae812302a41a380211e26289c0484eff810e18bc2ba4efd80222c0276cc0cd005d369604495e09aeb16ec41a4d5dabea51ea632d39307a2225444388850d0e1a149dd4b6f8bc2177408b83f916dd184e054834705b62d44632861319cd32b61dd8c0d00fd32ae7ad8ab48f5b00c401987ac98cb0c7c07280e3303e021c0c447d599560bba16fc3470b5e3fc45a884570faa05ac16f8817120d1f563ea8c6485bf16bc5a884571fe205ac4838bcb05ba0b7c6d24c9faede2f44bee831b2a213196a9e85911d492f760b5976e8a931cfc0a5d7f50a91029e0a780a705b23c0c0a5803e97b702248da40798b6e01e25afcb5f16152e4e3a38bdc96bf40fc58a4b4182f61aca4dfc5a10f3e1a94462c5a10f2d018602e806102161a9e0f18d290b6e007c2d087410d4d217ea8f871e8a971d041a2854a83c716ec1a791f48217053c085834f137e042c1a7814f0e82004442f8b4103c6231465383db102e3a9a0f1c741007a078ca15871f0dd63c7422c4b418216053c008885f05b21f04462951e814f16bc053927a918b0d3c3a0801103ca029477e8ae11d162d022a4cfb1193d042e0a7810b0a9222863a083451d6a596400f854ba292152c69345498216053c3a08549003e1a9e1a281e52292349c76c854b84e2072a2a4c10b05b2053c008885f238216f45ef42d980ba5692085c14f00ba01865b195a480bb042c02e8b9300c215241d6854b038a0d2caeb830905b2541a2a5c10b0a9201840a786a70a951c2e4138cd48d4f0d04169965929fa2064384943e8a97018400e810b00ba152431380d3029e004442f854b05a620648b997e5196a2314a1f96ef0b8e1c5410c85f88a97152c085854900c2053c008885f06820b4cbf2965929fa1f54b77800b160e36fa2a5c10b0a9201840a7868d0d1200fc1a081ed287e0b4cb2c94fc8a93017431380610022042c42f91c085c7217cb0c406180ba189c03085fb01a6042c008885f0a922c8458d8b09158a2abcae980a18a42273a02ec54b00ba042c0a7801110be01841a3965905c6028401090f110323cc43a081e523ea003c3858bd108163192171c05d0216053c008885f0142206416982e281430d1c008881722e6028418f8bdb06410b8e085814f2cb201741a3801110be43c44508831106a0b8c2f897dd18c90b8e06986a705c52286085814f2cb243c4007881900ba01842a483470022217c0628b5f1142209c42d48a1812215042f997a12c7915261a3814f0022217c2d78f1d01522d445df8ce70042024438390f080c3042c87f814e80bb042c0a785490016216c44d80612da60024008885f068232b402b805d0e8222846094cad802231545f18bdba83a32b2030c85b11361524085814f0022217c6ba85f721a217c4030805d17b635748288d972c3135762e396191a530d148fa4bdb80221cfc5ed8d5d09123a2c9b68d289aeb216c44d80110216217c2a4800b029e1a9c6ba84c30a1258643a08cd783ca1c7a2a4c54919ae218409785f699af1524085814f0022217cbec8cd71dfe003a66bc54919ad35760088f250be1335e085814f0022217cbec95aa8a93034c008810b029e152417184b3001e1bb4430885f1d22260eb6988188a9300442a5810b029e217c3a096190216053cb4684b313050b8e171946522e215223edc4551e350b8e28687db1aea00e48b9984e821718b443082e3307e16ec316810b23d25d1c9698cd7308a5a3417c84b31032003c0d68f7499af18b4ba38c6f19ae3a448d395ac97f304e413a82ff07610b8e08594a3210616dc316959122464344b26862d0216528c84185b7224617c46ae889b1cd643442448011160e56442dd92871056209c7d197dc82173f0444d8bf90c5a3f4c2d085bb021647a466b862d00120b8a085cfc11fa616dc41385bb0b423f2444d862d01a600445d495910216042489185f10c9e3c9424497250a1e3fa4bfe8a4d13be3f2a7f4d3a31e36003a7e5cfcb011d3f4e3168bf90ae2420cac88c6f068e62aa7e4c01116413f1e32785f12246447a7dad165320d2ea67da80112ce22c6234fca9b10862a8a171c01102160b8c5d491a71e4a1a7ca0e86be9f8335745db4fb595f6212458c4f31869e15fa239c887194211ccb1149bb9e6226ec5984fa7a93a216a79dc2db07a23cd44428513312a1f64a30829d22fe0df41d5805d021d3a264af93409c5b4f84715d3391a6d376e69b80712671345664685e099771f2cad24b9ba0de18245cd89009947328cc898a5299470cac19a8a6e988b43a47dc8a5098531a4ca03497193b628ec4b88bf1943a5f425f5c56300e229820d2c67315262a3c7478aa1034a376c91249bb90922c124b8cb3714d62c4c7018ace9133298c57e8b2515b62c2c8058ac70d8617f465d8e028d87298c57e8b0b1f822a620efc1df17d512964468ca287d3129c25242838dd20a6c86682b5306d0436374928b1c6e05ac79d848881a7034c7e4810d0e8a1ce43a3872311320a0c2be8c29200a0fa402f8341192a0b4c78985a10b4e34547448abd15aa29d45538a5915ae379c42281b50782004c19a817d2c5621ca1f4c3e911320a0c80280d3021a1d1439c8ad90b4220cc7f486a48a3b2c6454b8aaf14c22c244b88b2087d3034c1f4428381a6) (ReplayFast.packedGroup 6 0x3cb41a98b170b8a14741b9889314223fec5754e6180c229f41c68353109e38bc57d860116321dfc6018a3b12a2155c4ec896b1e5a1ce42e28a6102fa43a470082932042452c8534e2f80c20b94351801101450186796874720122c840308aeb1c5e2bec730810aa013004457d838d058e0d4c717917315d538be7179009065629828b9c01115f6300c51d8f2d2422153448986db2b861ef494140618d4656d49f9861115b2180457d80611e5a1d1c1a99211068a35d453090ed2f6d402679687471c5e29848bb8ad91cc31684a644e2f8f3e3cb26b8c84f0196521c6214a119612180454b82c706a61534ae192111421245648a8f2c974f224c0514a098afa28243f98de51ae22a5c56c895d14c128264b18915814620de39c88932aca1ef45ec8c4b0ffa0f64282803e8e07305473045c58e063cb44278347237e2b640a78afb0c0e171441b96330f2e32547ed802104be462c56245c5868e1c0c79688931412171241bcb2131c6378c3278ff106191d6e30385ec8e072c5cae18b190efe1e0441e85c10b5e16ec2e18b092b622bac56c814f158a3f242a2843915f645cc48a8ba7136626dc0238c1512be27bc92685dd16de1d6c0cc87028b8b3cb444985c50e4620dc12f45c5a37e2b640a78afb0c0e402458b95c3163220f48e085c10b5e170c7c7917315d62b144d985c51c5d47067968893106546fe796936b162e570c2dd90b31aea3f6c449889f0e461d1c5628b2131c62c2401089cd23022bac05190c38c262aba855c011029e258c5db810b2c313f2632d8fc91f1d05ce58c877f0f0220f479687e11c8a009c46889a102e614942768c8f24fa24ba0b9cb190d5a1acc300817315f6004459091f11af5257653e884f01962bac2a28b190efe1e0441e9177071a0b1c57d90ab135a00444a689510c362c844588c69218625728ddd51f0fb659a28dbc45508ae02bcbf79668a36356d4584883b1042288c5168c79181a277c7228fdd236e40f48d851b7ab6a208426c883b144630344378617236246ce3d28b18a36320ec4108a23181a302474f91a1963246463c08b6ca31f19bc9a7491588c2245448e91739f1e413a065cb1f22e60c9cad28a7d163220f419b8329163a2a5c0658fdb2b862c5c010825f158a46040a78ad915f64024303918b1b9640445758f8f2b4e34f28c5cb172b865694449889f1642638c5848a27139a2baa8c0c0890b763e64066889f236945ce53e833514c145c639d823aa2cb303c61c4161a2ca058481f5165af5a058400551638b3a115c2c94c878576321a8a9c4e5084d32de65b87a9241945069df831c987f207461f9346a27b16a45a84c018f52300289dc66b078a21ca7bbc3972449286e0388e2c914322947bb469594362282086c695021944ce3a09873220e63ac16e82d3003e152a6f2c5b317bd1206374848083c70d044e182d303c616ec7cc80891b4a468401080e304ea03346f280a5005e062444d95faa24f0d0416981eb224d44ae1699129acb22064375973ca24f0c745f1911f82ce02c288ed84b0649445e34d973ca22b16ec9b851118cc26422883c0ff0bd1319e3368c66a207227c94940918b5e024260bc5fd182d269e4d38f68a20359a436a4ceb9d7e292466f89ed0b1233ac63e5083865654d49b483c316d923263008651119249fa4c4c4390a9a26244d9858717ce02642934eff868a2d12667c5bb1dfe0d3c667862d307e420cbf58bf907620314139822b0036448a87acb49029d43c63a488049f8722447e14017901a01cc00b50e5908e2aba86ac1e501fe0c92869d38f20de07848ae4ed58b561cfc65a49e788363b5429240338a8e20fc2f085dd13ce03cc01984aca193186c85fc06f184142ee30c90b989ae385274fc3c51d3d0ffe3ce83fea163198492186aea137198499445ed982a17b49105097868631b62d68c6c85e70b2c03582f29e5722444d38f2aa1173c64443507f8dd61bb4b2f47078e0e4c9a83ac16921b914f629e85030cfe164a837c5a91fe111962328560a0d3223444250338a8e004c51d8a3f1352240c49989df24421584acb806500d210541828feb26690fee81983fa81230b7c0484f3b80223cea5cdc06f17352be6a658af89097212cc6f43578ab20d5a726d4d91c99417e829948a8f77196c9c840b78f7602da82cd0532e9136e640d8db880b70ca402d5057ada6640a1e3c847078d39d61958e7483571f1c0d54f3f820a5fc26ddc2d31e7d348e008946c990b0b6c642411385a6348a087c7c71b7503feaa79052801f03fc0074105820a003a02cc059001d0106020800e8017002c08740098012044a81fc009021d02c600480b0a05f0cd48dd46f9866a1be22ccc44b0b5a1662813ca6714a23ee452a4b2795322c9c56d8a6329825b3455850258bfa535a302c5470c0a106470b501d807a00e4244848ea0272c14589865115e9403652e8a6ca0171c9c8a04fe990de3d6cb434a5d94ae297c52e900c9fa71b0c56d4fcb9e9e164a7e0cb1302fa29aa4d3d3c707b2269a7d8c8951ed20f541e989a69ed32254795c887110a1f3c78c4a219442621257ecb2515622bf453f8a6316163c861588f6894bb297c32a8a5c9a7f184469f4bc9a5922f2255ccf2b1e422ae27bac5950b36169422d4b958a8a2e544104f258a8a31a270ac5451c2a20825e4c03f0f923442041c13b1d2e)) (q (ReplayFast.packedGroup 6 0x258c0b9889321fe2a5c5848b2114c200742c7849f0b6e2b62027cac504aa08fc575822d1e5a1cec02786eb08923c6c8b0878b0f7a2c8406b896302e62c24ada80a31af62abc5238a4d05b60f3c51b89df063e0d1c53096ab02fa2b6435985b70a2e391a0b9cb6702e6007206bc84f1e5a112439d8f1b0f7a2c843c586eb22c208fc575822d01962c7406b8a6113ea2c2429c85bf0572125c72384131cc62b6470a85fb0c0e5d9c57d42b9909e08b4065871d1041035e4278f2d08921cec78d87bd16422c7411f8aeb2b821f043c586eb22c208b406580b30eba208400e8afb144630346bd886f1612193c94b8e63170e1c72027cf2d158a1cec02780d72a3e601401f40d7845a035c00e8a6105722a5c5088a33163a1c745bd4a339e5a2d9c557806116112846796873b1b1a26c61e78f3e8ebb208460792ac85733cb439d8d8d109e08b40658963163a0ae44108a23181a153c79f871d944a28dc0a0823f15d6213c11680cb14fa3cb4b2388550cda2c8400887bd15f6300cab68b088cdb289451b964709b221549088a2f118e288c6068aaf1eb60f0433693570aaf0fac15491a08a9f0eec1e783d9062248445908e250e3d0ae64278f2d12c62c748298255047e2bac11680cb063e0eec0b583d902c62c84a2c8dbf15f5035e796873b1b1a414c11698c91e5a095415c873b1b1a414c427822d01962a5c2a7831f064a0d1c0f68b1d007e1c7429c85bf0306127c06b8c1f109e155c2fd86d102ca5aea38ed211161234245128c49146e1804a8a8afb1c425da4b5d454f845a3cb439d854f0b120f64b0c4589aa3e39fa15cd053057254c418f42b98e76363482982b9064a07b479f803e85730c441e7885e816b414c19281ed007e0af4082826b04e60de2027d053158a095411f8aeb109e08b40658a7d1e5a1cec21780b5009e14e415c833f152e153c7528325008207b438b803f0ffa200444b82a7057a2c84ae0826b04e6162408283788b130e5c58c8aaf2e0e3eb43bf90cb058e48044a88c9312d60e2c37190908a9f3cb42df85390e76160c1e7854e8b07547ca0a803e8a9f0eec54b8397030605ac1ec86d1164217ecbe9936f146a256458c8aaf0eba5c0215cc84f1e5a414c217804f0b7e14e412a822d01961cec18f83210e2e1c5464b92b310022f740c183cf16420a9c36885fb1f5905ce44f9040809f095411f8aeb109e08b40658a7d21fe2c240598b1d104228945118c79129e303466e927d15f6004459095c12b6a32945ca8e450b1216041dd804f02a2026c2a7831f11f20cfc47788af152e01dc86240b5885e2b1411f8aeb109e08b40658a61016a2c2415c8b1d1042288c5168c79181a33744ef927d15f6004459095b502e50ae611f8aeb16123cb45d48963152e018455782b929862c84ada854115f64e8cb288f331b7d15062a686011db6160215ccba915b215143088b3d1a7d02d6116801d20a63cb429c80b505722c7468385bd113e379401f919b02be564c21542b98c9e3cb429c842f04aa08fc575884f045a032c39d85410ffa225c4108b212b82288c6068cdd10e616041dd854d064a2bec0f68d60816b3cb429c822d003a2984217905304aa08fc575884f01961cec15c8b1d0a821ff44008897054e20845908a2f118e02d456c85b10b060eec752831f064a0d440f6973d31fe0af22c1d45907e22bec0b786230da102d64108a2f118e15148f68b952192026433690bb23420f0c1f883eb016a2154610454184aa213c11680cb1e5a1e2c3de87171642570419283bb17f90ae629c85bd113e37942c14255847e2bac427822d01963cb439d8255085e1134224871d003a4a1c15c8b1d12c62a5c2a08d070b7a14e444f8de51e1a160e8cd8d1b0d9d15065d4809515d62c242a08dbf15f619442a686011db6160a15cc095104247b4511854d19ba2bec2c480110c9e2c8415c95b48e3b0294bf7983885733cb429c873b0a8a153456c8afb0b62188c368815b2fde597c8b54255847e213c11680cb1e5a1cec6c68255014a02ac00e86eb1e361c743c587bd062a5704590809515d63cb439d82b916ce2e7c94b8b1d15b20ed42098e1516ee17ecbd28afa8573213c59095c11e5a56d44d88b7710422bec58e807921550956796873b1b1a08b4a8f8f390e3e3c6c40b907f03da0c5418d98392f5a10a401f801d0d7e2a5c29792110936127c40082bd005a4c344e18b9f0ad22c7458491a71466312211fcf2d0e76113c6c6823f015e46ea11fc44f209a29845f9859b0b2e2b6432785a50b562c2411f8b1c845b3cb442781e501fe09541168aeb015e113c6ca8324845b3cb411687bd2b82213c590878b04aa050403e8345163a0cf454b834314c20c9c4108c49144628b426c8c0d120a21c443783bb078619b486a91a1012a3562116c84f1e5a095403e833d152e0d1458e832701fe079439d92830dda1bac0558821064a28945fa83cf2b8208b4557425580fa0d140f294810e7600fca8f82b910021ffca7b853911461224a5d407d83ca520407f873b1d4e37ec0b3803f2a3e0a54475825500f91476427851d1042032c48a80a5193a633a48ac33914c1147641d8a23181a21c443783bb0c9e0c34ae9970705b604248c696cf0be50dce58b8aaf078e239a030c6a300c238bc57d838d06a6300c51d89511cc20dcc172891486e7213c06582c705ca) (q (ReplayFast.packedGroup 6 0x115411f80bf015e3a9428e83c11e7e2aba05fc51d107608fc226845520a6115c217804f1e5a612c01f8325063a09e404a91b701520c9c39187390e7a298458e8a7d0026369c05f8a2b144628b44c68c0d120a11c406090a309a6323c08e451d907608fc226845520a6115c217804f1e5a1474c25803f064a0c7413c8095236e02a419387230e721cf45308b1d14fa004c6d380bf1456288c516898d181a24142388c7310e603042698149023b04748d0451d889a1154829823f015e0c9438a8f2d0a3a258c3e98a9716120184b94451d889a1154829823f015e0c940f28a7d1d4a010418f83271076115c0278b1d1b4e288c60688730c9e155cbbc810515f65aec32a80650a3a2c222abcb1d1076113422a9053047e02bc19281e514fa013c18f83271b4e288c6068c73028212e651788c7144a28dcb23935710aa13642ab423f889a115c0278f2d109e0eec2c1803f07b20f3c59095c1047e1ce439e8b1d14fa032c3848da7055228945178a37118e3c1cb23423f889a213c22b8583007e0f6459095c102c60f3c0b580af077611548298255009e118c796823f03ca07ac53e80cb00825aec032851d161224f425c88a28a3b02bc2ca81410afa1a8c83787d30b3a298458e8ad9104202fc5128a23013a305460688fb244231cc43989d10ce108fe22684570b0600fc1ec8b212b82058c1e7816b015e0eec22a905304aa3cb4190871b064e1bb450385952d8e2bec032851d161230b42ce823f1639147632a851c8b0711341dd845520a60954796884f007209e40f683d7079a0a5459095c10b1e1c248db87ff0b060c8474288a28e133cb439e87090e722c72384c84f019629f40278da7144a288c5179357146e3034463964718e6215426c90df2341160e22b91b70b061ffc36585948b1f11341eb8b212b820f340f683bb08aa414c796864f0b220c84193851d16122f846358b1c8a3b3cb46358b1d0973258c5578061152d113612a8f2d109e19b406584b9077636542a7859b0c9e113438f87230e722c7440f8a23181a14741eb83cd2f191476327884f007e5fb434989bb2c3511362268f2d04aa12e42a7851d1612165c2cd8d95109e07b43848c971e9e141459087fd11460b7c4b185a114c22a5c2c78ad8889b3cb412a84b90a9e1474584859b1b2a0eec427866d019629f40278c9f0e42433439c90511e9e2c7457d844d1641153e6c7966906361bac390451d9b2a166c2cb867f2a4e0a5401f44b984aa147458484b90b360ae48ae44b99e5a09543368a7d009e213c28e8b0901962f8458e8da7145a241451588c3144a28dc6c7913d14c21cdc0098095015e59a406086eb0e4243340e7915d007e07fcb3792cf07ce2b6425c922515f5147679682550cda363c28e8b1d12c61ce454b87db0e321c7c03090532cd23e8c55781ed0b2e5a8441587fe8a3b213c79682550cda032c53e804f0a9e1cdc40f8b21145a241428e859b05723d3a336c73d19ad153e027883b109e29f40658da7144628b463c8c0d120a277c28e859b0c9e39144378c091fba21cc1e291b32341147604a80a91fea2982226d1651b4d0ae60f6969f21990956226825515d6115482982b8889b3cb4a8f825515d611345848683015e166a15ccf2d0f7a2c8415c8b1d2a3e095457580af0f161c5c1908325064e0eec896444d909e3cb43de8b2105722c74a8f825515d602bcae0878b009e14742268a97193a29f406587371b4e38c45118afb181a30d443887171aad1476057905308aa30d457d8e310e461cdc5a68a7c889b0ae458e8f2d0f7a2c84a8f825515d602bcae0878b18920cb4300882115f6288c61a8c0d08aa1c5c43890531aad0ae6796951f04aa2bac05787bd16420b7c4b18a61152e1f4c5848061155e0b6c1e783250e2e165c2c785a115b1095615c8f2d04aa258c54b87bd164257043e0951f0f162c240308d7b155e291c16d83cf146e5e543008afb02124e8c35f42b99e5a09544b18a970f7a2c842be951f0f16013c44f8de5072e3a8c116c463004208b405285c1068e060c07242559e5a1ef4590857d2a3e1e2c28e8b1c845b2b64530895d155e2edc57d830d0c0e378a05acf2d113e2c7440b86ed0dd602d4400951f0e221c4c0558321064a0c9c5fd854e816b1bac376884f1e5a227c58e804f08c61fdc1168aeb08b21c7c0f281ed14fa032c01f8da7028202ac33683cf016908b637586ed102e3cb4b34822d0e2a0c8419283270b061a0c0b196c70b2a281c032859d15f608fe56c85470c0e3082116c71f03da359a0b9cb1d01ae3cb43df803d164257044108a23181a3a7c0b9928317a21c6453e81eb08a619b4829825483e73b8c57d4173963a035c4108a2f118e288c66e8c0d054e00f440b86ed0dd605cc53e82550cd905ce37586ed102e3cb43df81e50e3e143c0b980952f5a49945038afa82e7079464e8325152e0eec90040d79e5a1efc42780cb06720cb40f9928314c22a5c37598391939013e796884f158a1cec11680cb047e2bac027803d0f7e45c46b2844d0a5e363c78d880101ae2c740b9889717f657044278b21102e032c53e8e9f04aa19b44104255857a09cc13596a106f60eecb28925315f505ce4278b1d01962c244108a25146e05cc590801115f60af4300826b04e645fcb234173909e219445140d79e5a013c3df8ac50a5e11348b8822d0e76) (ReplayFast.packedGroup 6 0x10b436a883303fb0c3c40c41d1805614dc272918280c312e40fe8a9703a22bec5d48f2d0c0205f40308d37155e28fc4ef86af0c9e1954590970d1cad12e642781d115f605245758ba908c6035c0278f2d0b4216bc2d38ad914c22c249f0817d14362a5c16983410c861abc32786550ca62c84449921931de29f4065825f2e1a40cca8a444d82922bac2318f2d089a1e7c7f883470152008407280e302be04cc0c4889f106511360fe8a9703a22bec0a48aeb1752118c0278a610d4a2b6403886071c5507f642781d115f605245758463009e3cb41698341192a1e5c449889f14fa032c010825f16422c2451386550c0207f453041d182922bac231804f1e5a213c008814f164216840e88b09089a26fc969857714fa032c2fd947b00ca12e427788330aae6134530817d0026030c481896d13b643043578aaf0c9e38d4b0794cd081a5cf22abc04f1e5a26fc2d080a321861a92277c5a1068e0d0435244b98b4220d465a83470d4911360a48aeb08c6013c0a785a1018a20d436a8f2d03a2213c0088eff196a0c3c18980a3155e38d420493072cd23c2c0d8837483a363b4616414981ae10e45d48463009e570c7968149152e0d040e88b09089a2bec2a6927d0c0223244d9817d1b62298456c918101ce0082226c1d1161207fc0a48a9706820b4c06b843900222c846758b1883ff196c328892e83a3052454b834101ae10e42be8463009e570c11f8f2d109e227c80892f3192a298453e80cb04be16cc0098ad9029e11849c58afb036a2e6c0e886630cce46840e9893083a3181c02795c301ae2ef431d8b19136607443c0870282933cb40a481ff25ca2c220ffc0d7163205241a284390afa1a8c03081ff1f922abc59082db19d507fe0308aaf01ae10e45d48f2d0022224c1e88afb235615020a4c0d71752118c02795c31e5a1f8453e825f0292074c0ff8a6100262c6422684b9161213bc590801115f615344c48973058e2abca48851d9e323cd2277c4391afa5a3c4f889ef078a263c5259273174112e606b804f2b8605f44648afb00222c84c7189cc889b035c02795c31e5a224c44f8b2131c6273458441ff809e17120a4c04f175211340a485c514c10526027846304be213c0658a7d01ae10e4ae186ff13e624dc4f8898f120a27ac51b823f1e5a1f84009919d029207fc2778b19055246447758ba088a73cb4449889f2b6a2c82226c04f08c6097c42780cb14fa035c21c95c30dfe27c448e89eb129e28dc1cb823f0c7642d4409854d0aa20bbc1788afb2122049400891c7164110ce0b290e688632c643c0883d103a288c6068a2b13de289446f8a3701ae013cae1823f180257c46b98d7d1d7e49bc7188289086645e48b49139200d0d6671080e284ab19443008a25144628b451b8cdd13be215c134895f0a9a161478986af12e617840a2804d11a20d64ab0422d8c9e035c008868115f6388c575420d8f023afc93791791af907de06b823f2342565458c41f3a8824b2a08ec60d1dd1035e0278b16817f225c73e8f19110502b67758a96809f02fc575884f01ae2c84ae0804f047e02b453e80cb023a2c7439b8da7236228ac5118a2f0d46230c60688c71d3e07dc54b81f305520f0c1f893571e2e4ccc14581ff002624620f9d1b11b4e288c515898d03e6303474f8737047e08b48d0839b188507ce66e8435041a07ca11fc77f163108b66d38a23181a3a7c5168905145626345128a37236213641168afb041a46849a48121024a2b64c148d1714c108366068737086a3c94647847115b2004cc148a6083ef369c5118c0d1d3e3374512894f146e46c435187371a6e136410683c3045a07dc79291f9102660cc7e8935283ef369c5128a371a6e136439b8a2b072e28bc4638a23181a263479687e111ba46844ba899d26923bcc090925f07e607dc776422d89b215343068c69234108365128a371a6e13645118c0d18f2213c9ab820d18e63c5c3d391a082e7143c28485f0823b213c05680cb01ae2c8405f8aeb2b82095402784631e5a258c39c8a97072e04740b986eb27ea00fc11f8aaf0782028c163889f1bca1ffc56c82a70a8a4804116896d12261d6458c423f823a3cb412a804f08c602fc57580ad1f5e05ce39c84591b1e1c7c50481ed155e26c401f411d9e5a258c54b8739015a035cae08b21017e2bac12a804f09d204746c787191e36010436d881714122abc0b98afb047e2c2444f9262847f19942a686010a82471c2188a3b146a337c4898c0d231e0b246048b5c82e700f47968963152e035c59095c1017e2bac5db96511bca469c35f8b090bf60eec8e38ce9194904767968963152e1ce405680bf15d6035c59095c1009e118c21784530a1e14243fa889f161256d40518541155e2becaf385f8815b035c05f8aeb04aa013c2318f2d0e7a4a0c33688170dd63a6c22c817312c60d1405640d7817e2bac12a804f1e5a213c00889bb15f604741dd83d907ae0f4401f84e9106e2c7411f873d0cda035c217850f1042220c511889719ba49f4584423f8a9a213c53e80cb1b4e12e45128a23145e199c51b8cdd118e1614b23814510aa0fb208ecf2d106e0474327884f00222bec4dd80bf15d6013c7968b1d1896225c58486011b6631245308a9705a60cfca89831f14fa032c04a8da91b4d047612a888a817f095411f80bf1642514444540bf889a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c840088afb0c0206140a4823f1e5a1f8419c817d1b6620843298a2d145e277c46386b526d2453a0adcf2d02922b143a4884f01722c840088afb1376013cae18539112e201464387fd1e321f0c0f9803f15b2181c2a38c49152e056c2d285bf15d6298419c8db71842520c5128065058a28dc42b964706fe0f541ba8f15060d056e05c8b211e5a05245628749112e14e44028f190ffa1f0c01f8c8719121b5c0c0818302ba056c01781d10942082c10e8322830b213c05c8b2100222bec4dd839b0c1a215c51d8c79030a20820fbc34917b506167968149158a213c02780b9164200444dd839b15f6183442b8a3b18f2120c3a48a3f13be0ce41968a61152e094c23482d3161205ec357864f1f1e51ac05485991d0102e640d8149158a035c02795c31e5a20ec1068a251456288c51b89ef181a061439180b90e9232dc57d8a7d227649dc0fb418582922b1479684f5161214e41068a2f118e288c6068a2b13de20ec06b804f2b86213c0c28a7d0196521c24b8cb703ee0f149218f1707e21e2c9354497809e0614a43884f019605245628f2d09ea2c2429c820d145e231c51589ef144a28dc41d80d72b860e6c9a4885715b217ec30681210b622bec1f982a710021e2c71486fb0c9e10bc2f8963b092d13d606b883b041a288c6069061144a28dc11f9387097261548d044b9878a3b9a0c2c0d7107608345118c0d20c228ac4f78a2511be013cae1823f163257c43c0926f1d7e384c1e2818511a246848bc893909ea616463e418582922b14796823f01ae2c643c0883b041a288c6069061144a28dc75f985d161214e4327839b2692215c56c85fb0c1a16c43688afb185e0614c294483819611fa234c149158a3cb4193832d089a2a5a106c20d15b236dc5308149158a013c796881d10421c8ca438327065a2a5c2268b091ba231b4575444d80360acc29c85bf1e02128420298b93072038a106c149158a013c796881d0e46521c410832706720cb45308a970b720832218c4471c810c3e33f9412845b1a0c8a6418582922b1479685390036128420f8423068606140438e21005e077415d93bc830b3cb40a48ac51e0214e4432804f1df60614017987904a614443ef420da6f2006c04494771e9246d4a2097ba8293118c0278061163a08f440e8149009e2c845118c0d041a0f14af1420d81ae018458e81492b822c845118c0d20c2118c027823d2b8628ac4f78c01144a28dc106857d047e46841cd934910ae2b6430686171612239c2ce830f097108360a48b2108c6013c0308b1d047a600a0a4c14908c6013c4278061163a08f406b95c3047e3cb400889bb15f60834584889708622bac40e84391456288c6ef89ef19ba33445f7828b1c1234f4116878b009a199c44491a11c0a0eec1cd8177067247f2218cf2d041a2c2444b9467090630a4740420d909e004457d89bb0292118c0278061163a08f4ae1823f1e5a1f843008ddf103a31241628a2504aa2a5c51b8aeb10ae0e6c1068a610bda2b64ac2957f10320dce2729306841b018458e8463009e08f440e8a2d13be241451589ef0c02035cae1823f067205f47008df90a32193c32b84308293118c0278061163a08f406b95c3047e202c1b98149103a28945158a2d146e27bc48289df041a2c840088afb0a8e2b642ce85a3161229843008e011bf2194c19c817d10ae193c32b839b086311a48d0828b8dfe0a2c37d420d809e035c0308b1d08c608f440e8a2b13de288c6068a25146e202c11f90610862215c1cd820d163110c60308b1d08c6013c11e843100c22c7406b8463009e08f4ae18373103a28ac4f78c01144630342ab8afb10aa202c8308a2f118e15f4584923b14c20ce425c88e7078a437a1b9c463009e018458e823d01ae570c575881d0a9a28ac57d89ef0022638c6684149829221542be880b00c22c7427f8ad90a8e184457d8b09002248ec33b8b2114c20ce4226837289ff052442a85fb0afa204c4058463009e018458e823d047e3cb4187881f144a288c4ad8537155e0dcc590801115f618342e886010baa175c584835f0d02225c1dd83bd077e164c3678d05234210bc28b878b09fd0dce5578061163a118c027823d103e28bc46395c301ae28ac4f78a23181a289451b8c0126a25edc1e092c521be0dca29bc463009e018458e823d061e207c5118c0d145627bc0a485fb1016035cae18537164230042ab8afb26be193c25c4557901608fc30685d1181221cc1e291a08a6f00446918a3889fb180458444b980c22c74231804f047a5c6c40f444d80c22c74231804f047a207c51589ef01ae570c2c9842f0df61e2c5d298e28293202c231804f00c22c7411e80d72b8608fc0a48afb0a8e2b64187881f188628ac511837f07360e1c1cb89ef181a2abc54b82db085a2984226864f0b2610bc37f86fb0f160a2c27e8ba5234219ac590444d88c6013c0308b1d047a035c6fc8b091a462c8475f8b18885b0cfc8cf430f80c22c74231804f06720cb45308a971fe20c3cabf414988c6013c0308b1d047a05246218339065a2984c268a96829300445908463009e018458e823d01ae08fc134839b072e2a5cc268a61067220945158a2313de303458c8d7d24de497475f406182922bac231804f097211340308ff1061f42145a84061897205245758463089a013c7968a6100c22c2444f81d1260e) (ReplayFast.packedGroup 6 0x352c54893a100e20e04699894d12aa25644a58c1b20b60d742b185650ba6176411882351ef9019e0ad8aaf025221942d385b30ff616f42e088950022269c1eb8ba91e320604441878b00ce0d1441880c90e46216c17585fb06aa2a5cae182c7084a2c5a1aaca57151a0b1c1c0832b1359019e09483d71e3222540c088830f16034c1ec803f09d2269c5d4815b155e21942d385b30ff616f42e0801101923a0c17583b300ce295c5648a8d0dba0b1cc80406799460d5440886dd0dbe2bfc5328a811536004c1c0810700ce42f45cd89ad1fd613548488934876700442d985bd02b62abc44a89a7175204a41eb8f190302220c3c580d301923a0c17585c11946298c54c82c7070259e21aacca30872334421289f113e60b1c1678fbb131e247449b8a53153a2a4c009846f24f25a8c6d742eb95b62af456a9601151e0b1c602418182520f5c1ec803f1e3222544d3815b0b4e16cc2de85c10302501c55788650ff63a0c0278b29159e29ac5988b372d822a1c21c884b13e60ac4550893727ca4e5a12ac75131dd0606a5795a482b70f44094c5a70b8222547b4815b025222140c08887312a08fe78c8685053a0b6c765946082b73da4027815a841b29bc53c8a7522ee29420b9cac1151a2af48bb8a5682b708343f08aaf02e63da443285a70b661fec2de8011043a08fc0ad96c116622c1456789eb13e2285c21c891d058e63a42c3415b912a056a11fc21d112a056c594421d912a0522106cb1b1ed207ce0698185809e2c7a0b9cf690b4e16f455f806102e5060644a9491211505ce2d3889515ea056ea928886829352ac8454129912a11ccc058f1881af58b455740b98e82329a056c6eb2cd101b63e18f64809f3cb40a48ac501722c74027903714c1013e0598149158a3cb405c8b1d0e8a2ea411f815b15b2530c2db8b210302227c584817d009e05cc21880ad0c9e198432a865f179a504c57d8cb5015e2a5c87b803f072e17ec13c8dbf1a6e46840748a4100da04a2056c149158a02e458e85b71e5a1d1458494c3164202b435785fb0c0239ac9698afb0b6e32d4c5840ad81ae05245628f2d01722c743a28ba9047e27644eb8a37181a302425c9387234232d4056417382922b1405c8b1d02b62b642db8f2d0e8a061428b815b15b2013c05c8b1d1e5a060444f8b0902922b14a618b210b6e02cc5d480d7047e0b940b9864f0caa533457d8475140e31bc2bb417382fa1acc4ec89d713c628dc60688c71dd612e49c39082809f02e458e8f2d02b62b640c0889f161205f40a48ac529862c8406b8aeb08a6013c28b96df1631013e05c8b1d1e5a0524562815b15b2060444f8b0915d6532c3a285b7196a2a5c1cb80b3003a29f4229817d1752013c24f92f7085e14442a0880115f60a9c4dc8173184a25ba0c0c0b9163a3cb40a48ac50b6e31fa0adc0b302922b1479680b9163a1d14027818102b616ac0f9889f0a72341c41c88070ffa4ffc3af87de83e7052456280b9163a056c2d5804f0ab2053c57d8f2d0e8a2ea450d8185996a2a5a0adc181164202e458e804f0ab2053c57d85470c0e2ea4ae18f2d15d619940ad889f1612286c0be8a970d5e27641a08db082b702e458e804f0ab2053c57d80b302922b1479687451752061450d815a830b1d1429c85bd100e20e49ff8a02830302e458e804f0ab2053c57d86071752376c05c8b1d1e5a224c0a48ac50e8a056ec778a9681730524027823f109e02e4590801113762bec0c2815b0196521c2418a25146e257c0c08ad90c0e151c9128c531c2e308413488d1004e24244bd91ef07f2106a0c0c1f3109e013c0ad8483144633740c280b91642004457d8149158a035c11f8f2d03022c2429c88970b6208342fd86cf0ece3c64575827917ce082c8d0420d82922b140f98181161216c442780b916423cb444b85390166013c0ad8483144633745128a37030a004457d80d7047e591c61b8aeb17ce082c8d082790a39082e2a68667013216120f9c04f02b6213c2418a2501722c840088afb02922b1479687e114c21d6c56c85b9109e013c0ad8483145e231c5128a37019602e45908011137605245628f2d03e62c2429c889704162a5c1cb8d370bf61b3c36c8f1902de1f14a8e83f2841702e45908f2d03e62c2444b8149158a14e410585fb0d9e3c643e28e6d1109082e42780b91642013c0ad8483144a28dca4380cb002226ec62196a92c8d07ce427804f02b6120c5128a3701722c840088afb1376052456295c3047e1a8c30082551a6e35c4b238aeb152e0dfc16a81f32b0a55fc61e84e5026219220f9cf4f28260d5401f415b909e02e4590801115f6056c5848601137605245628f2d18922a5c0c08a6103e6082c0f980b91642004457d815b161218040c08a6102922b1400d8f2d0e92094c1e88e812c8e14bc51d849f19be10bc225927d15d5082e1a4801b0e92094c15982d3048e00fc18f852f3072111424f41f3909e02e4590801115f6056c58486011376312454b818114c20d240a48ac51e5a1d2402795c30fc207cc2dc85ad04162b6457584890c9e3ca4297935b0ffa2abc43f82d5063e17b404a90ae8417213c05c8b2100222bec0ad8b090c0226ec6248a971e5a0524562804f2b860d242dc85ad15b22bac0ff935b155e0b4c1e882ea83e7213c05c8b2100222bec30089bb18922a5c1d981818172)) (q (ReplayFast.packedGroup 6 0x4e3c91b8fd48f83107c9b885768f1b3c7cb9e4767870e310a173c2e71c951d7e28d86530d591d760bc809723511d6632b9024880f15d42bb8407084d08ce51788c718f20aac13e83bd0f2608cc47240fd827a04e407e84bf2d75048e054832503da048c01f45a98ed65f2418f41238b5208b208fc11f0246030a39ace210aed190e00686f10c851c7e13a8139005d1c2638f873f0e111c7e58d8b1f162e2b64590814f0f2a2bec30397d5155e3a1cad2471d8ac62b6238bcf89176e2ae2384d8ef1d9e32d2383ca4d13be292466f89a91b424ae48868b9931823e1a381c2db0aee1284637852f02b23214a97449d885e127236cce9707520b6c1228f1f1c6a0dec37880590aed1b1e12787708d8315d42b88087171d1a1e37496fe8d0748942419220818305f419a80c08ce3227c64a466b9c4215d2333c26f0ee5190e3b887750a1a130231dd10325021cfc5578b1b064e2c5c3ca8c5d0782384c0298a4f14de231c7eb46398cca378a2f6d5a1162d1766a9883748bab026404b8b5c8ba32fd41a280ff1d4d171601e803909125c9a2d6cbf52a25163e72c8bdd20d1161e55f8d8b14b502e669480b903ca160c2e3881701a2365a26dc78b09b61354ba295a506233964834888d07ae05ac418803f0622143c38f4583a29202e40f283451a4e205c18e8271247d15ce2878e588aaf5cf41814537902e1bb4375973d08510dce2d08e6b06e615da299cadf0bfa1b1a298d0ed1775147637586ed2e7914663f2929889ff0d1c6ba442593b6292421244f5acd2165a212c655055a10940bc8fe289b741143c597452b4a223478290691cb201748d683d11e9e00fc55784e909b63e1458d8f990ff62bec575806116122b14ad2878b1cb2193c02e806117522c6433d8ad90f26367c4ed89d91352257cac690db0bc21df426b80ef16d9136e26d874109a9125e5658b251602125c57844dbab4a1e2c83483d11cb222341dd864f00c2136c27a8aaf16362c245628a9710b631142fd930912dd13d672c888d235a3d3c0308c950b8e11d43a844db8e7e135658b8b190f1a2c6a066c34d0b7603345ed44978a9a18ea23ad12b2fc9107616d8f1f1c6a4384b539651190a17dc8d3803f283a38ea095cafb0b5e298458d85a10b5616bc2d3820308ea125c095884f1f1215f459085210caa4e7c4ed89d913ae26a44c58a3712be303442b877904d21e0c26a85531fda151c4378735083a1e543cd897512fa3ffa26ac37f0bc2177408c83f9226e14848ca922100ca08d4537802700261cd44cc847109e612b224bc84f1f12373c55e8a571b5a276c4ec89a9146e46549108857151a120e032846e8257120c52c812b15be29d4738873510a5120e4278f890a8e15844d289ab182a26a4606898d13b228ec806885704d2120c54490d91671120e84d86551a1511d62be8d1e8407213c2d085a7090651e45c485a70b4216bc23a93e1176e2abc101847301450316062848108aa26f2241c5a10b4e16bc23a93e10406249c1714475a7c21a5410144738dd237f2237c37f0469076e01e81db2c4911a61ce82672309114e2b98d4f1a7910c63a18d26884b44ec46e91f120ed0f4e6378158876701dc0008e7685d71d0c65342d1908a1e6c3348e28852f1c9cb4d424facea4fe4400423585a64e9210ecc2305ed084e3288f9f249d07f6441888507a63d3a0e5cf191ec902d60c085a70426087405a86b90c6a18e45e694cd207645b42bb40b5a5a6072c20291a30302084c213802b271a597c36a87d320960874030824f09c2448c5908bcd0fa619fc44d984b06420c944148bcb05362f7458f87730169072e0c0821323464b4c891821d1136169c9fb8597047e19fc341802b005200fc2139307001a072c11a81fd106908d600f8829046a07841108967052e136a11ac2d10ea1087610e93f70d0619fc01f85a71ff620cc1098181068a1d4411a86350c7218dc11f8577260e0b4665d90cc847f4dc49c696d0846b06042d392d32346507c36c95930a7908762d388331ff606041188345045a1d44a0f845728ba164410e42318b4e45ba109c5a7192a169c7078181003e084c9fb85970cfe1a0c35c954b007e468c1a082d3196a08c43a881ed0ed641fc094872084630784a7f8295044207140e0802f084259a2109c5a7196a169c0c0801f1052084caa585770ae25104116823122561d42118c2d32ea2629c0f081dd2cdd084e0c090f90c6a1384109867f0d06164475c421d85a229f2109c5a71c1e2f34b1091b883031a6458f98eb043a1d041a785a7237a08b4054913d20de06049d9867f04261c1c1918bcb278104b60968160843b63ac16f875083031b042ca415b8f324ee2094c2a32dc903b644191ad1e31019e8ed8f05281501860308895134e2c6403383d707b23c6401f80ed1cb22c7cc788779163614c44f440ed80ce0f5c1ec803f1e3222544d380610f8603b428386cf026e061c34c95a480cf018444a8cf5112a221c778821d1e325c7444a89a72b86056c0088afb0252019c4328f2d0a66627458f415b912a0f446328f35110a3bc41a38687047d04a65d4884d1f622aba033c895192a01860308129112a0f5c1ec8f19194200fa030c5a700ce16f455f8895134e056c0308af482b722542d385b310ca1fec09483bb02b62abc03385bd157e00445738ad30b82296c4d38aef0192) (ReplayFast.packedGroup 6 0xd62113c22704e208a25edc4230a521282226c74908992f5e0ad918882d33e143a88f7a80db224c1a9816900d92f461a0889f0fe62e24808938a886716dc16d8f1f069e4164870844b2c9e59a434e8039079e10ca5e5c79b16b5120e2418856979359642a54bc1a5a639ac36a958f16aa5df2514c5a125a628a4324488382fa3772278c9ed19be402a036caaf292201b4441416987a25c74278816908652cde79a8ce5166d2ef671b82f525152cde9e38883166e221a257cd551a7912262578b8c851f00f401c8488827704ec1d78302833706640cd828e965b436c87d81788f7f41ac7248bf30e761efc59640c382fa0cd4060950f01852e7e29c87fc892f3bf424b4b9b930223825c4c5b30ce12cde7c68b3693570b744d54b87a0a659a49754b7bae7a3994a11493d91262f0449e85050ff92d9e1a68d750846124c76c4b4d87822c8259ec78b0f2a41a459046678cce50e259bcc8307b5236646c90ee8bd758dc2db80d319e20ecc2f5475d84161d72124c17b02ea0922593c0891d2e21645734b058d26504a581c03d0f864b5a1f7c02d07dd2c060e096c895ff0b4c2164ae78692560256ac63719652b061e88d01175d2ae6b9e857495433bf45784a93ade248223ebcaaf078243ac81346d38dd61b4a29dd1f32cba1f5c29d4315a0a60c54b5d4a7991ba457a519d849104a369c3988a82944f2a245dd8a70943b61445514a1bb0be1652508c175255d28262dc857a9037206c53e81af18ed281e0be833923f62092501c6f10ee91c4e6fe8fa311160c9419e871303dd130e16d84c3007d25869718c3c81fb258407e84bf0dde3574868496181fa0034084803905b6130e1e786be81fb042407e9825171a0f3c8c640fd89862e340b5816912c203f486844c3971a00ecbbc816b12c24344261802b02120df479f81a91df20424ac8857902d205ac50182fd0645280e08495910ae215e40b4816b271a036c19140fd82120ddc8c684b71d8603f401749f3849a40a23bfc7810efe23424f8cb1115e656f43288011160527a6c2188d093a312d43b742ff85fe0bf411549cd872a5dc24dfca910a9a2a4a4dec84f13732c6c0698b1e936329dc53c8a7f15062da453946a18a261a824d6cff714f926ae190911f0639269e2b881d1084d26965f1936331e2447a4cac831106616ac3a8498f8e861ba45e4498982c2165a4beca1d10ad25de4c2844087675b4c2dc8089076506760ce927c92eb547ca7c4969a35e3d3a4b3c67f20dd046641f860110ae17742f08269099a046495e495d91363f124acc2d311c925561fc89770835250656985fd15d10a0e58383db05460a0a49bc2d303ca544c19e8c9d277e41fc1814935955e28744268b0492633d3454a40fb849a091408280fb096a00ba493c03b0bb1222644497948b1f1774251810e8ae71c642b9858e924b0b6c2f441cb952e58dc56240bf912e02fc73e87c303952476007802e9233210c43948e581124e140e294f290ab1c8482947ff815e1b520afc5bb1fe637640af94748c7717bc31d4721883e15c2372c81d0bfa151c69c42918ee21ffc01a82910579174e1378e948767107c2bb438d8dd21154390859320ea165a1c5d8392d750d6e395881c866300c41988e10869f1ba48e4432f848a0dea142c02f288231ea11cc34f0112467c97c8b490aee31844ca411b92c622941ad40318062046a0ecd7ad0b35054e06e80e10b7e0082018c55b12b6253c51b8841071a0b1c17283530022239442b84d90dca0cb45eb82f10716099c45d88d9121e23cc492894102a607643bc828501d2011401880f5244a175c12e8973016608e47d08ad321261b7ca9b8b26806300c41df825b2e010766580922515bd054e4a78a3710961b941968841071a215c1c584d917ae099c01389fd0d4615644e481d902a61e1a0ecca3710820e3442b894f0dca0cb41c584d917ae099c46c894112b61de40ec828590820e34163835f2e760a1412d41d9908228dc4a7884b0dca0cb45eb8267071a215c1c5895b058e136445d88f311b2250417885590ef20ecc35189c9124a175c4b98fa1065e0e344a78a370dca0cb44208bd704ce215c1c5895b058e136445d88f311b2250417885590ef20ecc4928fa10e66208451788c71456230c45889290dbe0ac47dc83f3077a02ec0ec4239871a253c51b86e5065a451c4208857071613641638bd704ce23644a0892512b61534410897314463e840ca8cdd0472174c86390928dcb156c58e4153946e21041c688570c1a054c26c895b10820e3416386e510aa25ca472c04f1096225644b87618f6e03b2372c8410dca1e043b048899d8e2b62429c5b514c1212e0088a3710951d864ad8fef0ec2214a42ac5d72002064cb9d48539f2a0d8a2adc11b146e156c030884b9612442457d483984ce546c7d048058a161dca2adc0110237046c59042f5afba2f7208dc2f50fc228dc8e3895b0782332c08d84d9058e0e3c46c89fb0f0e1d5c02742f5946e471c4ad83c11996046c26c9701058e0e3c4a78841071a0bd402288d911aa2344492894111e224244028e5f065601dca07855b01ea00c481c8972900b064c0dd91c702360f04172835303e25ebc3bc8fb904b625a4018879d181a03d42e98d2a85eb0bc417a832903263eda3fac6e922650cbe197838d228e1f7e6a690928fa7183462147c585a6))) (q (q (ReplayFast.packedGroup 6 0x3672095c31f012a489451d8cdf0711045e1a3834507bd01ae03a806d01c601d44498c952f9a2abc364801115f62c24a578e5719ea328c3a2806a81c701d40088afb161215f4071812b02e652bc4498e5700da1d1464a8117155d05ce09580e302e63acc24141a5907e5e520b9c0750256038c0088afb0a8e2c243088173034a2a5c5f58ca91eed06961a2883500ea004457d8547161218446129225147626a42b180652d922c041038be326c659a4a0683d708a23f2a0b9c12b01c61d4465a83de8257038c03a801115f6151c5848611109e16ac0958893034a05cc241d72b07bf2a5c03a801115f6151c584861117d626bc4639633142906962ac82d305b606944b8820d93522faa0b9c075025620ac44980e30b56007c413960500222bec41f8547161218442ac884f02e60f441eb83d91b12540c51d8a3f063626a44ef954517d6158c747806530ea5aea0b9c12b105601d418f831d015e16340f0803f2a02013a08bcca3022d04ae03a8e67009d038e03a85af01520d1c2ac900501c6024432e8ff081c70d1c67385af01524f3c7468c0701c5045e2ac820d02e65f342a3861117e228ec51f8a411352240c4ef88c700d615849a287590ca610540618a5316b22e64c82909080d720fc308806b20da3772035c2c7107e151c30885591eee0e5c9eb8e2d147628d43ea8a5114ae01ac4d4894b037206dc9a28b6f0ac1029e16f869480eb029c3f0884f0ab21c5c5908b0902562bec08b834105ca1954308807510e621bc604913b0f16120c4ec86af207a0f7c470922511e20112241c6550a8e18444af8db1009e177436d8e1c80eb18445238a4d13be1a62022c547147628d451f89a91296277c2b185e11b5a23d40228074822f2c243088b2102562bec32a93f3109e156438b8117152d04ae0538559109e053c5db8963155e042c05141178caa151c3088559238e0e5c51a8de3181a252c604913b0bba178427b8b5b1216228471640a79612029c364812b022e15640a7846115f62c844278717152e2bac2e484630906302428c8a3b146a26a466f8c69163646548c78f090a0114663088d3689071564590884f0e2e18443838b1a86af29344ef8dc1157e1c1c5464117822e2c24590873f014e1b242ac884f0c2204ac44d871716365e54575886f147e277c28c41178ab22c243088b21014e1b240958483109e1c5c452882f1ef6171c63280d715f6118458d83532f2a28ec51a8a3f135230344a589df06ae56342ee85e10fd6272c1fc8117008a4e54762463b8dd2013a241c84f068a22942bf412b82560b4c5ce8f2c8257029c3648b091642213c2ac87170c2204ac38484830c762c6a241c559029e1b24584884f0e2e18445248a47010228dc241463bac3e21bc1dd879518aa2b1c576809522163702095c0a70d922c243088aeb0b924f3c5309131161204ac57545c9913604ae5cb8b16814f2c24590884f0ab21c5c30880a7068218ec0a78afb0caa04ac75a85c9158904ae0a7884f0e1204ac509463b814e0b8e239804e814f2c243088559109e029c5e18a3b147e26a44ef86c305be18ec171895c98d72a340388a5692bb257459046c3978628d46068a3b13522c24590884f0ab21c5c0a78afb1636151c32a8c6b1bd21b0a635c84f114a40125e1cb090c22213c2ac87172f29029e5848b21109e156438b83451d6a029c34a814f15f619545e18ac715962a3452b879519b646525e1cb09164215640a78afb0caa151c42787170c222c6c6e089db1352326c36140a7909e156438b8b211612184416f8b1b014e2b146e48c9b162d257657d8b1b201a19548ca8dc115192286022811701e5226e3088bc28d331abc0be875a8c7716ac45042dd96162b0c5b48ae8826704cc0c640c9963e0b740648a968bdf169c64a42dd8bde2c7c31d89b9313a01845908aaf07020b1c1728699003e226c3518ac515b225144a7896b21fa29f46368c6b15f60b744ae4c6d964201746358afa8bdf17bc58f4c6b868a15fc4198b1716d2347a31dc5bd163e427cc37874b113620cc030863b164131965db810b0e12035a60dc10506ed27ce3c58cef09b517a689d8c0916b5152e0ee89f285bb17a416e854a8feb4ba46bf410b829e0d14085857f1aee1fd44524bc785b6107407e8f1f28f65234870824518351aee5e38e491b8e1cfc35d4c3782d6325a5ecc5c321012f060d081ee927b01843de8bd9051e24f2060c01301811ffe2d08061002256945e087cd0f9e00fc7a787ff299a4b4c35293b3264e0fbc34d8e1928692f06ad2806100222f0461b85a118c9317626d878b0b422f0462e8c6589ca137c35285770ede1a6c377973c98bb018426d878b002230de97e8a28986b00e41ea86be985b1e0c45846a98d520fca550caa1161d30a60978160825b04b411a4c2586fe0e1c11a8aaf025b0f445d7812d18a9308e3a08893068a52ec0f28d290ba257a400f85bb01a202e443e832298371dccb2884bd180b321401f46c9980a1b22149c65b15d5030e009829306b2030a602c0111f1d300639f8d1097fb11447584bf59c92113c3468dfe97df41c49564be18c7e3a5c3168b9129261b125eec63f1d2e18b4121864297b71d2429a84a091f70d0cc1c832083ef021c09b8efa810b006c1a4808503ed0d6647d88e084e314bc24f422980360d0c5ed802f275e107c11381dd3072) (ReplayFast.packedGroup 6 0x321413f85750ae21074ba6815908460f3c017803f0d420914402427f8bf6510431191c7231a32b451a4231907603a4b28805915f615d42a685fb1a2a471a107c0611642014c55785b305ca02d41878db505b608b4b278f1f007e241c82c8c8518de468c11886b6840f01ac2d98eb300d616cc5c980611642013c56280b515d6060457d82071e122c6a103ceb715f5060631198f712f21074b96406b806a2b62034d13b2286237202dd09d056900d602d806b006a0604107881700d217041a68835009e1bc437786e931721d44ac3820711f5083637686eb317210a2034c20f0c76060401a805b0ab201ac0308b21029e2b1457d820d136601a43918d191826169c186943680d301ac0308b210302016c4278ac514c215640a78afb041a291c4f586070a8e083c36d871704fe28ec4d487f9268a1584037806916362c5c20a8785228644ec8d4427f8ab2053c57d820d13d600d41a0806b00c2060410788170db64894027837f0de21bbc181965f162e2f8cad08d48841f37f401a420d806a305451b8682830306040358035113e404473487f30ab208342d38bd105a60d045e08be3134a015a106c0350ce201aa0c0c03500d6227c2f78039007a01ac01a889f202239a42ac82d306823ae4058805682171dc49fc880281cb060c05280e4806b01ac0308b21109e0604107810b00d6227c02d85590069042e035806116421564085820d176e035a106cafb0c0e151c0c0884f0ab201ac0308717152e1564444820d1475042e0c0806b00c22c842ac884f0216083e57d8a61152e181c03883890ff1060602d884f0ab201ac0308b210b8263c444f8b1b0302083c0858d2915f62b145758b69162d083e02d806b31e2227c0c098eb00c22c843a8827f01ad00d60a78bb717be1ce42d3804f0dd21ed46ad9017006a41749f78bc483371994606894b18d217a42f0890b01e5016e035910300d6018402d8aaf1642066c0298c2700d5066e0358559109e01842de820f152d016e427855900d601842de819b2206083c5db8afb0c0e1c5c02d9795147626a454b937f15f62bac3038d4114c10e2665491c680b701ac0308b21109e156488185bd041e2edc57d860708c61c5c351805b00d6018442785590336440c2de820f04ff01ac0308b210ab22edc57d86070a8e213c38b9795146a30344a58aeb0cca4ab402785dd0f161ba470e420f98ea1c220cdc06b28b601ac2de8eb30ab21524427855900d6066c5db8afb0c0e118c030871716421a8c02dca971636471c51a8c0d147a386c53e82b100b62c5cad083c507861ca48a188dd0fda1e0c8af419b8b7a018463a945b0e11050e520812d918e2852071c6ad0fd6145c6cc8d86810344d420d4075958a3cbc53e406b80ea01ac071808110fe0434027408180d6020403a81431126038c096834703360b6c9c985a9063e07ac28598390dd64f020cdc08100d643fc03a814305be1b240088afb107e2c24308819b1b12151c51a894b0b1d066e035808105be01d44498b1b0d922c243088f37147e277c6e098a0828701d4035928b009d04b616f834710f63ca47bd870d2a81038e035808105be1b241a3807500222bec41f854716121844a5d80e30f7a1f1c3e88b1b281a16a401f82c505a60b6c0a0954121fe221ca9c97cd155e079451d8a35028637744a8894b14e62b24546817b0bba3f4413f83e881c701ac03a812d281a328403a812d174a01ac04094bb05be2c243088c2301c628fc4ef863b010201d44498b1b161201ac16f86c90c2237041ec83bb00222bec41f8c0114e6016c6fe8a8c825b222c03a408180d601d4040945100ea01ac5f480808257083c7a7812d281a1f44095412d86820b4c0538c5515164d8a095d40d022f115c2a7859a81c7004457d883f1b110206035807500222bec5848611010248941bf883701c6083c6b7812d25463cdc3e38eaa81c701d4040801115f658cc91240819612184451f89df0d92254a035cb090c22038c364808100d628ec51f89df00db1abc3f58e5b14c101ae035806d105601d4071808100222bec41f8b090c223624912811706fe04b208bc011244a2fc41bf82db07a23c9c5d7406d822e0d141a0807501c602040088b090c22213c1ef806d117d045e07180810ab201ac2e38dd310621d14241408180d601d42e1811701020044612839715190206071806b0b86045c55f80b30d9201d40088afb107e151c58486110ab2213c9128ddd147628d44d48cdf0102252c2b090352142177426581450136255447c411780d6170c07186c900ea2c2430885590256413c4d98a37022d050e03a801115f62c243088893244a415458d412b81c61b2403a8b090c2215640958b1b1b82276c66f9436825701b424541178022488c57d406b80d601d4b198011184901ae584861101c61b24035807500222bec9128b1b1476337c4d4811702562a5cae18aeb05a632d481a8d912236025403296c9040e365a095c07500222bec41f80e30d92151c5849225146a244408b883f0a8e18449128a351296178402885dd147e277c51d89a9147a37742b185610ebe272c08a814307f2011495788ed1212264446e88ad114212b43c983bd0335045e03a801115f620fc07186c90a8e2c24308806b244a28d451f89df1476337c4d482e5071237bc4888aaf058a0f4408b812a87132bac0b9cd87143e)) (q (ReplayFast.packedGroup 6 0x209c590805f01a6316c1a282db0b8e29cc16d80d12a060c6c77a82bf26b90b7650f884f01920ba44928d5f15b22edc3a58b2101a62bec16d8eb3147a3d5c539809515160b745874a8b95f62c5c4de85fd108a326c3ca8b77157d29ce57d8845068a0c7c1dd961f1497292466f904e947b38d46da86ef2cd25ed482c4925868a2edc57d82db124a029c0f294031bf64e4c1dd8095164233641ab8ad2872f450c2f440f3907e0e5c69b8de31bba28d43d4817b181a03cc1f08872943f01ac58f474b909e03245848ad916422bec32a80d3109e136c06488450bfa21bc5248a4d13be2c6c6e08ac500db2c842fe8655068a4f3c3a58dc500d90d5e01a8b1f01a6136c16d805f01922bec2a38559108a0d5c87f873f02963d5c50f83451bf602545bb8df315d22a444a093d6943f00d458f80d309b6032400e8b0914272bac071c5fd255a292452689a919be277c6d0841301c5052e39f80a702950d5e01a8b1f00be03241ab82df152e29846e4803515f6151c06485590cf600d406493d716110d5e01a8b1f01a6136c02f80c915f621147ab8aeb255a2c2458d85fd06ad27ae40c84090ae244542bc464780ba213c06489af1eae034c5d48b211f4e5ff45258e1b148e257c34b864709b60b6c02f85fb10b2190431f880510321bcc206840f13d630f426185150a2e150c2db8eb30f8213fc58d8723140b2d4c3f649eb95f6273607485e11363153457549af81a6223479d49a78bf63b24590884f0192173cb9789a71eae26f48248ac5108a2c5c4378a4909e22baa4d3c2db1e3e4b4c6da91008a1f3a5c287470d8e1a15d24d2c7750ee214342ec497d901a0e544e682f110d642a24bcd0cf0d5e2344092839505e125c61588725278a0fcc0a3817b1e8e2f5a4aad3a922fd2226169832125c24baa3c0c32d1892208430b8615144631e43c08c0d219622c425c83c3111112ee8cc82cb0975254e0eb8197000a35420fac1f10e5a0d440fa8d72926f498480a809d072651a248fc2db1c6a2e7437686eb1e7e59a4a888324862b02a416d8ff10b361154a998fd5064a3a9406d8315020a612a3c8c0b324c202546d143e79c8a433c468436185a6465c6dd879084b30f0496083e7121622c412c8360923b0f045fd92c31eb51a4e089940d01521a4c2cc4911ae7a1bbc6fe49098112596a1c1c17d19023f3c1bf83831ad9241e430837f0dcd23e643088f19986091474b48d384ce28944a7903111b122fe3db888f1bd9226e16588b29113222432f8b5a911328945118a37181a234c43748878dfa1c0436f843e90ff16e428741d98de21bbc3b6850b0a120764754485f8dde1dba41bc0fb0edd20c622b885e8a9f115c2a748058c822f82401c16518691fce4478c4a8fcf0e0c7e7421d865a207c51788c7144a253c0118395206201cc10e881305920b2c67c8c21082a048445683f3123e0ac40dd468f8f2a203440882c905960ffc34786fa8fab091474a47218f2a288c6068a2b13de5d743ca8c670872334497a87008a4f10e446e925b0a4d143e390850e8f630e9c49b47939c425cf41a8471f8e422ae238bc33f18c65bbc913470d8d823882361c2db0bb230a41be46b79eba207a25dc55112e503ee125824501f600fc25884bb12391a863c18b6c8d33313455c4485a2b6237424246838c22381c4be40858b720214c4941d18b721d240e846719e3222a231dc37506fa0eac0b0463585b60a741508c8506ea30a4192448ba152122a2f7c7ed04ce134c45845c989ae15822e1c619065a42e22e0c821144620ec63490bb16d916f617096a48b1f31bc38f837a8a93193c7ab947b1e1d14b618d93be8a331dd43b88c830a1a4eea287c5710aea108cba7419999ba41f45ea8037140a1ec439584390dfe24440cc88b51b562ffc5d044f58e563752265c79316b5122e7a386b289071ba45de44798e8e4e02228c479176910a648588a087d338cc3de8c4b0cda143ca064081800602021efc269257d0e265a78a2f118e28ac4f78a25129e1c94177918505924f140eb86fc861b1f9c0ad814787d6051c1f942298b4a08a215ac39b2f7109fe547811315a5097e0bf83f284630cec8154229889e1cec6c6820f9c7213d2103c7cf1e9d07461148253007d060651689df1446303485840f3907617a447791c7147e277c51d8951072e03cc00082c905e236b403b40f3a38e28d44a5883b10e60f1460483970bd2238448590010bc22284079407f87a615d403f857681e73b4c16580f280ff13943248131175501ee1268ebb1e16190a029cb17009e01ac0308b2105ca014c881818100fe074455782db1e3e060444f98f10b6638d44d3863528824c1c122857718de0df41bd83cf04e6523403d41d18ab6291c1868f5a80ff014c44f806b31e216cc417910300c22c8417286a503a24c1c87c8e350b262abc327855b3061014e035804f00c22c841038053155e0b6c78f884f041e2bac2d982e51b6a08c412f864f056a09fc56281810aea10e457d8159077601fc5f68ee284bf018403585b31642081c0298aaf009e083c16d8f1f1b6a08c45758389185e097c562875115f60c3421c98eb04fe29844d8857108263b8c88290d684632c845759651061a08c21c4c2db05ca213c6178c85061a09fc2ba8e212e9a05641e7803f030e14b215acdb505b63c7c0308b210b660b94427864f0462) (q (ReplayFast.packedGroup 6 0x275c66f8a37181a499469b961f012a32f454b426580a20b6c0b480e3109e01e44528f99009e3c7c2d08ffb20b236d477f8c950ea2112cb27807f079e1a7203cc04f01c605a4427805105b63c7c1b98e350de2099478580790846448c27091010d2e11741b8837506ee092cbd6908c86e30f3c1e6843280f309940288373109e38d437882db1e3e038c0b4807906e21cd42b8807f0d4a138c26f83cf079a1a5c22e843286e3213c0b4837300f2099478580511c6a1bc416d8f1f01c616842dd869708ba007c1b8857918de0f4c642837b079e00fc3b687690a550dc602885bb0b4200b416d8f1f09c6137c2b5847d2d760dc41a2882d105647ca1b8c2db25d60c7c979874726ba0dc43fb877288fb4a1c0558c85086752348e1426580a20dcc4278e350de20b6c78f81691642038c57d884508661b241328079146211f42dd801f0a7615e42fd8649026204f4b5d8377012a0eec66c887306ae2ba229dc05105b63c7cba6965f005e4bac12282bb0e8e163c115447d80a228c416d8f1f068a20b4415965d0a7609cc1f7824506f601642bc407980a201e42db8745068e533c381426580a20dcc42782db1e3e05a421396f300f2532c2db84ff299e01fc1e783cd291a00fc297849f100250bc13282bc8867014416d8f1f01c605a44278433220228a21b9c169109e01441a080791c6a014416d8f1f01c605a4378911722360dcc23e869708ba4b8c2af80ab1f265234258852b8a5614522afc2db18aa125e1b496ba882729bc52980c115190d5e5248a4d19be277c92787ea857f2bec4228b7715d505a6071805100a62bec54b81690397446c0274169952e2e2458d8b171642532c0e580b516d22baa071d72f009d014650f884f01922c2456c805101c626f4069884f0192136c5d4805f176e2bec2fe8169135e2c847ab886f162e326c5758707152d05a60718051109e03245db82db27460afc44683d1110a05a44018f28857f0d5c5904169911a3cd2071cbb700a2118442780c900be034c15f8afb02d25cbc8708413092e2f64071906916423d5c58d801d16122b642fe8a1320e21e5432c40e3857e017c00e884f01922edc23080d315f60eec1e88b211eae21144398a49149a26a44ef8fd30abe2b6458480e30bfa1faa2afc7951635125e42780c900be034c15f8bb715f60b6c24b83bb07a218d45908aeb19b232fc04a95c925d61e541a38898892f034c15f8d19109e032402f8bb720d22c847ab8aeb0abe125cc0483470ae62c6a24bc403057e2edc16d81cf03de00f412586c30ee20c7c36d8347092e15ce3ca88988abf2bec4228a4b10dd104e5db805121c25cbc15f82db0f16157c0f784130c6a15cc1924635909e03245db83bb07a22c847ab8a4b10ed104e5db855f05b6104c40c455f879a18d2209c6ef057e05a45ec801d00a2213c064878b176e4384b97805f01a62bec0f7863b07760f3c1e88e99007e2c847ab850710ee126c5248a4f0826346c4d488c710c25d8c1bf855f23b118ee16d8325176e0b6c2b9c63b0ed22062252c6e90f8e15ca248c84501a6276c4eb8cdf181a3b8c437842f13e505a616d8b9d176e0144230884f0192017c15f8afb1c6a1bc43778169111a20a45908f571e3a124404a9839077633645748ad312823b020b4ce350dde1bc406982bf0ea2213c064805f176e0b6c0b4885b0bf6383425297ad0e960ddc1d586448e970254028884f01922edc230805f15f60eec1e8831316423d5c4198cd91a3a3b04569464590b6213c0648bb70c8a138c42e837f057e38d437886ef00be034c0b48e0d094a025468d801d00a21b6c3a8872308c212444168499085e1d2c4b68a148e97213c06480d31352240c4f68fd3280a2cf437d44a590b60b6cb5d813110ba19141b4836d179e0c943b9863503dd124615f8bb705b618ecc04824b03dd1236585956315b50ba653a8adf15ae2af437c8a588127151c32a8c9b151a4f5c52b4051909e032402f80d3057e2edc57d809302960ba45d484db2b8626bc5908b090caa12340c78ad90bfa151c4378a49148e293c489895f118e2c6c82385dd00a22a5c58c8a7d16a60ca43be89d31a591236049814b05d226bc2d5884f01920afc5db964f1c6a55a4379848d0d3a10245a88505296d0ba604985ab02962edc71a8db50dde593cb34905908960ba401c83cf020a439a174c84f019200fc34e888d278d024e04982bf109e0324048805f01a62edc57d8ba905d226bc5908b090caa5ff45248a4d1352277c24884958bfa2b62248cb2115f619544ae96d685d32edc248409380be38d415f884f019202445db82db173a28f46da86ef05d220acb34885d1e820eac5e780932d760da41b68325246a1dca248c4a516420d5c56c42e99b6a0b763778b86857f0d1462d8a1f109e034c02f80c905d2216c16e8827057e3ad4b62801f10c20c6e1d492a726b90afe50f831b279e2a2c9438095109e03241748925176e357c3a5885b05ba209c56c805f01a6316c1a28afb05b62b1c1dd821f1dea0ddc15f935d1722124424a8a732dea00fc25a80aa958f2c84422961f19b229245268ae900db277c0364a8b943e0c6c42780c905d2357c5db874b10b60b74413805f01a6316c1a282db063e0f3c7c98a7390c20ea45c892a726ba14a425884912de90c6e50f884f01920ba44928d5f176e3d5c3a5885b05ba) (ReplayFast.packedGroup 6 0x14455780d3163e24fc36490a683970144557801115f6213432881cb04a210e413b8b1b14a6034c2a08b1e84ef004457d817d119226e2128c65100a22abc4268acb151a295c069838102fa542c58f41cb80222bec3288051155e21340e58b1f070e18044da888314ad072e0088afb111a2b143288f71136903260358b1b00eb004457d8b170042014c0e5815f0192223458f807514de2a545468a530c021be20e5c01100d6014c048825101af22340298051203d01d60288aaf163e01ac029855b1416317403a8b08819301ac3a88ffa81830d044468994816b00d42be805300a22abc56b8a75029e2af476f872f18a628ec51f8a411206262c4ef88c70122296419a8013288a565c061406b81a62c7c01a8ad901a601ac0e58b1e80d7034c58f805300a25f340358a9527f6004457d8893180630ec51d834709de240c36a8095082501ae0298051155e01ac5d38c3a80d7014455780d3163e00c44808053068e13bc36a809500c32c2453e8a6101822b12029c05300d60322029c0b51712014455780611642032405a8de500a60f0454c889f25262a342d9882f31da09dc57d8a91087232fa05ac0d705820afcb1b80b515d50b0606b85b300a20b04b1b82c300a22abc0308b210b66035c16092db2c6e2bec1e092531492337c5629355162d0b0606b82bf8d4e0afa06bcb1b01ae0b0405a8051155e03240308b2105d22bec57583870782494c52788c72acd0ba602882c10b660b0e8b586232e5a63da06bc2c114fa01440308b210b660c9c41a8751066a035c0f18a60858316cc064884f00a20b041618a7d066a29841698da5085a0224a2a827516ce15ea161c0c900c22c8416189c300a22abc58d8387078229f41588b1707d65684be242c386820b0603080512cf90afe0648053152d09de05a80c90b4e379444f8053192a2a5a0d1c1a30585094658f8673006a0ba456d42258d5a1abc2908224839315d42bb84210c91058628985070da104c651f89df022b2bac6cf8ac481fb2e346e696fe80ff09141ba8379102e2e34afa8b790816262203dc5711462137c3b7405f89824aa426f857880a30b6c028805f002203f4590807b1e3e1074870862d0c4618aca3d8bc72ca22c7c12288a516124634642883b06f63e641dd803f06fe4b8c5308c4f152e3efc575407b80be01e602e818480bf0b6c02f83d100f20d1462d8fb3063e01ec35f8161005204bc3d1407b95f601ec58f805f07a20b6c03c8345063e02547d980611e3e038cbd698390d922ebc1bf8a39107e215c51d8a3f19be277c7b187ea80f7017c03d805080f3017c028807900f722347d3407980f601e402f83d100c20b6c1f78115027a01fc9b18c5502c20df414c81ef173a1afa08ac3d105b645fc5d7813102c20c9414c81ef173a094203dc07900be0f44030805105b6201403d818480ff04f41dc407b9d761bc41268bd280f3017c1e882db1abe01e403f8f3d049a2e0cace8c5500f501fe028805f05b601e478f8d5f07a2018440c82bf173a446c1e9807f1cd615e42db901d260e07bc7858ac080f3017c6af818480bf01e458f811510c201e458f805f00a20724353811506520b6c40c86eb15f6034cb9784db164209dc57582bf255a293c46380c91aa50afe2dd866a822b01e458f80d300a20724b9784db04ee2bac0648b091d2e095c2fd8b2115f60d4c08a427780f2014416d832910320724375972f01921684b348bcd0b2e55a487141158caa153442292ad149a250c2ee85e113be2ddc35786ad022a3e04264908683930ca403c8b1f01a6032457d8b21108a014416d81c90b4216ec7ab82771f4e0afc2fd88591d2e091477a837b077603a4b0f8a47149a257c4ef85e10a9a1faa15fc079163e218402881c90b4201e458f80c906520b0416d82771e3e11747d38827105616ec00f869716422e4418d92eb012a4a1c055965f057e321401f85790f1612c427085148637017c0698c5b063509de02882db1032017c3798647185627aa0e4c079163e014416d83291032072404682770de6191caae427780a2072403c8b1f01920ca416082db10322bec59088451e3e269c1b385751c4209da1b3c63f260e1b6213bc05105b63c7c1a288350e46316c04682c110321b6c02f80d30aea15c4b2f8861211a63f41bf83bb06ce073cb0f9889149229343c589ed13be2c2437e8e8f15da3efc53141c980f22c7c06483290582014402f80d315f62c8442282db03921d4427f83711e3e09dc51e8e970aea31bcb2f8c8510c242341bf83bb2c3e04b4527437180a20b6c40c805f0de6102435286470ae10b0602882db1032017c06994cb0b6e0724287802904ee1bcc4f587c10c26191a13bc3a9048a09dc54982c086534e8c658805100f22c7c06980c915f62c844228329011a532c1a28f5713560dcc27f8a490e4627b487095f716410ca603c80c916422bec5848655196201e458f837108660ca453e41cd8de207342de443385b60eac1b4816106490dce83297fc865332c403c8b1f00be0ca43788e55286616f2194c079163e017c0698afb1642211416d97fd149e231c1b8837f16ea0df41dd8a9706523f5c58d437180a20b6c402886084cb571c0b4c9b9162e1ca453e40e385b63c7c6da966880f3038c0b4884f15f62c84422805100f2372458488a50c023e64530817d04ca2bac35789db13b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c0c792e126c626ac1dd816701820f6c59082790caa3fa443c8a47059e390c4af90470bba03bc1fe84f316b901b61a08035163e034c57d8251016a2ea408d805300a2374c75a888d1eae2c847f48a4900da293203cc0b500f1039e05a80e715b216dc64a8cb50e461d14c0a80b1816a136c1a085cf0236570c5d4825100a6014459086551fd229244f686fd0df6073c2178be326c62c1c0b3869d299a02c417440e7ac6e2b6205ac051155e046c0b5814f15f62134073825100a60bec19480d3163e19cc01a823515b6296405a838702fa48646ee865516410ca617d834100a22abc08d816b029e2bec42680e704a2014c112832906ae223458f80351b12296456f92dd147e277c70043579066399c2e343298bf6357c3394225829e2bec128805300a22abc59082250caa21342fe8a5915be0f040be8bb106cd0896128814f15f62c8432a8051155e21347f4822514990bee169834100a22abc08d816b029e2bec42680e704a2014c17d80d30652118488d8dd3111a2c847ab8fe9149226a41ab8095183a31540f083db02c62064b7b80650cf61c721abca4919be49944a083568653046c1a08eb522350bee0298051155e2c7c3398035070e314c52088c7046a3ad46e2874523b108d6029803500a22abc6298a3f13be094452c817d0d921aba0b5c16b2c6e0ca20b5c11b02d608d4046911a846b0144557816b297e2234590884701a6039c08d825100a60b4c78f82351fd229344ef808f04a2046c0b580e701a652fc4468051155e2c8442382d31e3e08d44de81e3158908d63278f592e2a445c8f441e38f2a3fa45248a4d09e2277c2c3416b83c6039c08d816b046a446a17cc2510c0226d458d4235963e09440088afb0c02014c3648051155e210408d921905f105ae58f805303c61b240b58051155e2104073811b04a22c841948e6915d63fa45628a4d13be2c6c407808e83c7078c0b5c11b00a605ac4528341046a0b0c035423580a22abc58f838702d62c8402986c9114a039c00f832906820bec5238a370e8e3d2412882b318a6300c2fd8afb29a25cf42bc82352bf6109a17dc0512f1505ae1a08893023605ac17d85a107650bee02888350ea207140e082fb0aee15d489184e52d390bee17d878c8767224c0088afb01ce2c7c02986c904a218040288aaf1082362451f822593be089458d416b963e09440088afb0c02224c0288aaf1082039c08d805302d6168436482f99b1228ec51f8cdf13be08943f58b251c462b2a0b5c051076605ac6b7405580aa2e0a0b5c08b00220144afd82f9076e3c7c13786432e79039e0298051069a039c0b580cd1aea16ec04490b3111a0c14010821b07670c24afd8406860b02242dd834d1aea014c06680510766124c8cf830528aa15ea0b5c0e7143e22341a680531b96046c0698cf100a20f4c0b59069048e2e0a1e9c88d166d05ae147816b110200fc285969306c10ee656d8f6b1bd50cd60bd8a1081cf039c194415d96e22c9cbff40e784a22c8408d90f515f619549e7805300a22abc5df80e7066a034c0ae8b1e866b0944590865500a22abc4238a4b1fd10ca608d911a82bb19cc9f9411b82ba046c069847309b504ae590825115f619540298051155e2aac52689df025617f47a18a5c82570ca456f411b823626f40ae411b82360b7c0954329957a3c8c53a42e380ba2b645628afb0bfa1c12095c2e30236057476a847300ba2bec19a83b9065204ac59042c18582283c11243298236094443283288773017457d80d304a20144557888d16420dc61e0865510ee290c16043358d2a046a194c44315b10b8e0ae811b011a11d2160cd19158a148450241e38b42325208dc11b15d505761718b1e823709440298051155e15f40f1832915f6057458f8673006a258c56f838718a628fc52089df118e367c55e95f902360b048ec415d81a62c6c0f1815d06522bec1288051155e0dc439f833514b20d04c77888d16422be47908a74866b0dc439f832915f609442fe815d03fe29846d698ef09220cd21b8c57d03c6014c0ae80d306522bec12881ff0b8e4b6c56c85fd044a276c4f189a9118e3644032805308de28520aec15d1e62078c02995f901a62c6c1948afb04a207fc0288aaf06e20d9c4eb8c0d17760ee40868b2086e3057479880d3163657e40f1832915f609440298051155e05bc1dc8371021a2d321dcc4db15b20de656283738bfa3d9c53e420d902e08321b8c15d19e63cc40f180530afa57e40698b1b069a0ca457d825103fe0144557885b021a17ec59089cf1eb6336496e8a49012a26a4acf846686cf1acc35785fd25b9057644680d305a62e7459095f9069a0144557832915f6213426d92ad16ee292404a8cdf17c6315464e8ee303d607b458383db004210bcb89981f02ba209c06e8f1b31710ca60f18329143d046e0f18963068215f4029811b0e122294768432988e601720f1c96303c611cc16c41e386521ba402881e30afa0b4c8938a20865301440f18329012a327423a4335911a2c82194cafb04a215f49278cdf149211d45b184db255a0b04590431b8e7224f2174c2d313c22dec97542c380a602342d08b4485831d0402983450ba215fc00f8c2310f6160a15fc01101ad09de028961884a3014c58441cb962e004402981cb14ee2a4455f8a5b02fa09445788d2f1d921be2128c01100a6) (ReplayFast.packedGroup 6 0x9440288aaf00f6004457d888d021a17f429984db15d60dcc1aa40b5813201b41288051155e43fc0668afb00222c8405a8035163e0174883807a816b2b4c52c8381016903362e78051155e0264036825100a643fc06685fb0bfa19cc4a08a59070202d46af8b20819b01b402990ff0b9e1cfc04c806b04a2014455780cd15be2b4c7b58a59070205f405a86af1642278c2e89302819b43fc0368235163e014c2e7846100a22abc4268099058e015c12880cd111a2c847ab8ec107823e1c43940cda1fe01b42e7846100a22abc39f809900ae374c65180cd058e296c03880d387023062066c05100ae09440358533046a2c7c2e7846104a207fc0288aaf00ae328c03593d7257603044b689db0fae31147f38d9d16420ef42528f470efa2992060c2c70e1d02660368057151e00d458f82bf00a6015c4988a9100da2a3c1288051155e2c8442383c11eb6028c4288a49149a10bc66f89df20c602540478a99029e39ec57d93cf0bfa4cf2047c3450e822b82036c06b00ae0944029806d299601e404c808f15222a744988a8d0e4e14840608b2120e23ed2060c25100ae01ac54e85211522014c498801115f626fc17c84af163e05f44468b7114a5023e035808f163502d642383c11f7d023e0288aaf013201b4a65806b00ae0944029808f16e202d459088a5199e2bec7ac8f5b1492337c575927f158902d6036808f16e2532c1288051155e004457d888d163e180401889d90229023e04c806d29960944047801115f602d45758ac50a9a1484b4084ae816b00440298f8e811f02640368079299601ac02b825100a22abc590808f108e02d457d862d01823f1c0f140c180a22abc423825114ae2afcbde89f8816b01445578b21108e01ac128865503c614c452b409980da01e458b406d80da02647cc807b00222bec4468b17163e014c364806b16362bac128860100a22abc6298a35129628ec426854d21b6178407880b5058e244c36f86e111661e0c3c288d4816b015c54b409980ae2a5c1288aeb03fe02d404c8a7c816b01ac1288051155e2c847ad8fbd0fad0266575806d00d6004457d8a61163609442a68051155e0e040ff817d1f9e041c596896d12d625bc4998cdf0062277c58b8be724fa05a4867843b0b0a025c8488feb205d01b6036807b80a22abc0298057014501b6035805704a2014c0288aaf00222bec03690ff1efe223458f97cd0c02050c50c406d80a22abc0088afb00d6015c128806d1f322c6c4468b1f0c0204c450c406d80da004402980990dd21f1c5ce810d1be22234413912300f502661288185111a216c2fd8aeb03fe0262036c4ff016a223403686e90f8e2e7438c805b1be102d627f848300da0c443e8940d2356216c2fd809980d6136c12882c1163501b603584db00222bec1288053163e2c6c3648601058101ae036806b0132224c39c94c31ff652bc18d409980a22abc02b805301462c840698b1f006a0144557884100ae094404c8a8f00620f044b58a4721d642547ad409980d601e602b86a680d7034c036806b00f211e4047c0531642015c0288b1f2f9a2abc42082511dfe532c2d086c9011e2a645298a8d152228741e0817d19c610e45238a4d1192204c2a887bb146e256c4ef809922720e3c1af8fdd13d1023e0288aaf006260c203cc05300d6015c13b406b80da530c449806b0b424bcc03c406b912601b4a618e570e8e01ac03cc05704a23e640e5406d81a6287a02bc25100a60144557811b00ae0d3403c80d31fb62c7c0368035029e19cc56d8abd18a62bec51d8cdf24fe2b4c3cf806a80f3015c08d8079011e17ac182408f80ae046c03c93cf19e202d45d4825100a601440a78afb15b200d458f888d164219545df82652ffa073c5248be319be02548318aea80f3046c128806d029e2bec24a8b1b04a22b1405a806d0236053c57d95a509b601445578079164219546958a4d13be0b8a03cc11b00da053c57d805716360944029888d162e372c1dc8c1715d501b602b834d00a603346ba85bb01122d24010821b02ba08e418496d318c2072202bc11b00ae01b41a58079011e02c406080e7811a1ffa060c0b5011e0b64029867b15b2094403680b5011e0b6457d811b00ae030432b8653069601e405884db006a2c7c4468f551b2620cc385802f0e46131c58d8547158a298470189db13ba26a470d856300de572a060c06d0236015c1a58079011e02c405a95a5111a3dc412880b500ae023c26d806d02360d2c03c80b105b256944468d930e462b644198f550e1600bc2638afb175201445578ac51636151c2908dc113b227744af8e1b208e177486d87ed163203bc25392ae81630b0c112408f80f201b408d805300a22abc06992190f2e231458f8b210406053c01a8de727e501e605a81f3016a046c03c805117522c8405897b7149a277c5248cdf00ae014c16c8afb158a2bac9aa808e8163014c364407980da02d490c95a500da014c02b834b111a20cca5f85c680db02d40c280b500ba034c08d805300a201e44468b2115fa02d402e8afb00f2223403680570236034c74180b080f3015c08d80d304a901b605a80d309b6017402b811b00a601b464a85c7018204aa036c0d3111a04aa02bc05702362c5a02bc11b016a570c5d4825100a22abc03c8afb01ce156401a85fd0a8e2c7c06984db06820b4c036888902d2)) (q (ReplayFast.packedGroup 6 0x1304903802d1e1603a402c81c700be561c33983270bc627044a18c79147e11fc42b8b3a816f00d4066805b018201d444a8011016e034c08980c514be2c445898aad0672521c3b340c5806a033400887b70182016c445864f016e034c089807501ce2cec55b80c514d1039e03a94871b666124535876714a9034e01a8b1f17e228ec63c8b1d290e57b205bc01115f62254060805b016e034c3008b1e81a700d45888b13155a29ec54a9487066102de01a88950182004433985fb016200f43db80392cae016c1698f1f1572445c2cf85790ea602da066c3d701631edc7a7888b0162503401a805b0f6e112c28485030ea61dcc400826b160502c67a787b71116016c2cd8313062e206437882dc80b71edc066928f00b63d3c5d2405b806a1edc0668f3d0dd2024408784a30182225403a8011175e0dfc02d8b3b1ea202c4646885680b7034c060805b163d034e066928f0f6e3cf408786e9018200446b2873b1e7206ac2248bb9285e2e340498a211e15016e44a87b7019a3cf43748091021e030403a801100b61c8c5d7837f1472310202dc05b0e31033608784a30f6e1ba43b880c1112a0044066905d053206a4016942f202e1c8c06880d3103a289407382d31441039e58f80d7946e004457d97cd18062ab44258a9481a700d40088b3b156e3d440588c8d18a503467a792411115033601a810f0dd2030444a93b71ab6102c3918b1d00222c7c40e8a25146e260c51c8bf0819300d403a8b3b156e3d4453489f1018b0e1c44140c19b0a223c42d80c1117e1edc008813d076209cc13784510ee21bbc69087728183223c45f87b719aa217442d9197110a137ca1c405d80ba561205fc74905ad01e603c8b128173004457d893f0a9a5c8c3008b0b1a7a2b0a05ad8bb18a63dba058c03500222bec579854d13e201d459d8f510bb9029e01a8b1c8147004457d80751042288c66e8f63152224fc624407580ea2bec41f8b1e81331bc4377810501f9024e5c68c1a812320dc3b8408f806a2214338888a811b00d494586712b1101e69278af480eb004458f883b164101b612583cd2efd010e01a8b3b03e21f84535833915ea004457d854d00da2c4c7e09013104236cc5118a2d145e180c2ff85fd19ba24144ef88c704161614749927d0d66025c2178075165234f421d914f0a4a24ac4ce899f1342237445688ef119e1b840ea822f033e0064164804280eb1ef4336406d806a004457d886516761f8453583390d4602fc44b893500da1d845948b3100ea1d2429c808d00f243c4a6e408d912e52b203dc01b0e920d0c00885390b7e3c6407286d70d9e128409b84e503a2192a03cc0791a0a498ca06407994d60ce43b08b31002226ec57d8865173e01d657a854d0dba2b3cc0e872b104628ac51189ef19ba13d4145820b033101b63de80ec80d7521c0168a6d167e5a342fd86371bf22c5202ed57f09ca24249c2958325c6515202bc32d3199014e71a82db00a25aecb288105007e0f3418f83252ab207b414c85d900a647942ca4053806a1a742ce8c9906a1014616d81ad2a620c9201ac05700a60144557806d00d616ac75980a300f2156402e814f006a2c7c02b80d680d701e4128855900ba053c57d85fd00a22abc426806d00ae014c0358b17012202640498075164101ae036807904a2156402e814f15f617f40288aaf109a01ac03d85af16363fc405a864f16422c5c64d8ac480f701e401a8b1f00da0d142ac805d029e01ac02b80d70161017602b8a9700da0b7c5308051155e0b1c036805700f20b7c0538ca304a200d458f807100f6017457d85470bfa034a02ec0c500b901ee0368079006a2c7c03d8afb00ba1ba42408f0308aa085c8b0407b80d601e403682df014e15640a58b1b006a2c7c12885470bfa01ec9eb878b0caa0c44590407b84a217f42a380571946014455782c70ab20e040608c19141a01c46358f2f14a101e6036805704a20144557807b013201e45478adb058e0e0416f80a719165d9203cc06d00f254dc03d8b1680f3026403d8b1700a601b4035805700a22abc03c82df011a2c7cbe68a97006225ac50a408d80da01ac16f8079003a1aec59085a104a20144557808d011e136c1b88afa811f16843748b9d2d6e11541c683190b2d023602b8765224660fa03dc08f011a01ec37a8ad900da118c05a806b01cd02d61a280a90b5e3fc432e8832811f02341a2806d05862b62046c05700a6014455780a300f6118c37a806d00ae032203dcad900f6532c562407b80ae01ec37a8051163e5f34035825100a658640088afb18062904463808d142a01b402984ff02be121c687408d80da01ac02b8075159501ee036808d00f601b4046801115f622347cc8e67011e02660358b1a811f01ac02b8051155e014c53e86f52b8621340478a97058e20541c08a14811f328c54b85550aa60e045308a15163225b44a8877b0fbd01b60368ad9011e2c5c5758035163e01b4047814f15f609440358b1b00a22abc04c805703fe02d406b8b20816b305c2fe884d0e0e3d6a047c06d15b201b402980b500d6015c02880cd068e03bc590807b0e82079469480b9179203440478323085e1c44288845907760bd4b8996d915f632fc57540ef80d62c6c01a8b1f04a2014c0088afb111a043479884db06f22baa066c0b500da014c2e38d2900a600d458f806b00ae) (ReplayFast.packedGroup 6 0x288c66e8a2b1c36219493e84352b961ecc146931e887f00440c24437887e25fc4c288af286222f2219cb05044e2ee45c888f88863223c4b4907a866b181c2a38e8885eb153417a40158a4246243f682ab086610dc218865711c22334226833502fa135c00a444d8d6a4d9c221c603255d10ce29087ed0556098c8c4847108da135c8898cc90d6a195c329860316d910c629086b31fc20cd204fc09f007d10b641080c080fb1cec169842506420c7416086eb00fa415a212c6ed03d6450220ec4d30fd9104e008804e88171cf40f28830853f4e3c14f811282e719440b944078e4e1a3a154c849055103b60769192816f185c05b43efa4225baa10ec7310439024679e809087d3223c1f442c186260b021f2c95901090f4e33f91628797173c34e40098b9e00221dcc5cf207d002e2e7800a876f173c26243b38b9e1302088c5cf02210e5e2e78696871f17dc57d438d8be62bea1bcd65115f50dce3158afa86e318bc57d43678c662bea081c10315f504260848afa86c318b457d435f89662bea1adc63115f50d663468afa86af19f457d43558cf22bea1a8c67715f50d363148afa8697189c57d43478c4a2bea1a2c62315f50d0625e8afa86771a2457d4329897e2bea18dc4b715f50c6642780751dd50c5e427807510ad0c4642780751a6d0c263f08058860b21145c241738bfa05ca154c2a9084900ce303803285f720f43c042f9908a17a217ac46308a50ba64278e4c85c74844bdb42e18c020f2a16fc845072d0b76447845080d3211403442d997ea3f6216bc53d0a850b3e3d080a6850b16c414242c3899e279a118c73704610b0618b852c857f0cec68b42b3a0a623ea151c33f0f890a6e422913a852f1e5414b4279867e113213bc02d2e3d09ce8ae966e84e30cfc1b0426b85c2152a132c6ef17f909563a185ac84a71baca95425185b617620edc03903b508e619e82b2846b1d24129422f8dd24b220fac34303e903ee12680fa844f18fc8a2422585c2201210dc4630479019e448806683bf1bb40ef40eda98e03b2083cf5f020d085e7bc807483ef02547b140e5803616fc07281e5003607da0fac0a903e9075600d874303a9071ea358c37038d080e2f88afa83ff17d457d41f78e860754475898683eb07946fd8323102e414c22a952b2a46166a0f9c5f915f507a6395835b0872288c66e913f214a1ea43d5835883c7072c50e41d583ca03fc2188227247e3a9a0e8c0a920de44f48ae81e113aa071c14d82a3102e414c205877680f71d24129889700f5072e5248c79014507262cd85031a26116a0e3c0a906860c820d3c8170dda07b437581a6835f1c9437e41ad908e21ca0d5c17d067249b435941a7acd20c9201ac03503e9067e01a8790833300d43c9418b806a07a20b5c03513e105a601a8da282bf00d40d3415d806a334a0a7c0350315052e01a847a828700d42684137806a06ba098c03527d104ae01a96e2823700d4b424115806a5a22087c0352b6d043601a8350820f00d454240fd806a2c42077c035114d03b601a8b2e81cf00d459a40df806a228a06bc0351151034e01a8acc819b00d42e540c9806a2bca062c0350b99030601a8a9e817300d453440b5806a1d3203cc0350ea901b601a874e80b700d43a94059806a2d0a022c6e9264d010e25c8c0911b9004601a8757112a030402c8043163a21943fd80110ce601d457d87e1163e2b645848f8f189236cc3ad89d9144a1abc356882107ca215c51d8a35008a26a44a588ed2b1a17744c889cb07f2403a021c0c1112a004402186ef014e02d458f8075189237f454b4043806a016402d80c1112a1edc008806d008601e459d8f5101a63cf480e83d103de417a03cc0750146031458f8a25146e5e52021c06d00222bec44a80c100b201e4066804301720322066c03500ea2c4459d89f12d5e29a47a8888280f300d458e806d112a03040518a2319ba01e4062cb1f0173004451c40a3b19e208203cc06d00222bec44a80c100b6016458b87b70172006c2dc80a30ede1bc4710807881471d2405184dd17b5028e260942f04e101e62dc801b00222bec2ba8577084619240fb8137064e037c04a807900ea312449880a2817301d458f8c4915222a5493f8a8c80db004457d88950182016c02c8b1700ea1edcb69806d018a033404289091bea0dfc40e8a2319ba02e46208b1e817300447c780b8819b004457d87b7112a030402c805b162e01b406280c91472010a064cb0915d619446d98a60818b00d4b69807516222cec57989f11ea2031453480c902fa3cf46ee973d067a4dca062c035162202144848acd06fe3b7493f406d806a01b458e40b7873605ec6ee406d802201b405aca39163d01b658f94872da601d40088afb18820dfc03680b51e7a5cf44aa8306816b521c40e8a25146e62ec05a80e680bf5cf402f406dada610b202cc06d00b102c658496810d69017e55c91530aed0166053805900b6030444a80110162017c3398b1f155e2c2458b964715b20e1c51d868318f237d46db909714c102c603a8b1f00225f3406b8a25147236dc58b8a9714c20cb484b8df5188501b602c87b7174a01b47a7405f8d36004419e82d31e3e59a488b96bb063e0c0c0b1957880b300d402d80c1112a01d43db801115f602c401e80392cae0334445864f016e092c66187710ee60dfc40b86ef0946))) (q (q (ReplayFast.packedGroup 6 0xd04101422395c6164a00fc22104461d2400f44bd902e1bc43778556896f0c6c3ba44b3895e3cf41bc44af8652217a252c8170dde0de41bd44998f3a2f2a24ac6e90f9211ea249c76f063600ba248c36110c1123e01781030719121e1a6848386820d54101447d8636080a23dc3410edd11e6081838e88eb153442292ad1812463c96f907d173511c62cf90992afe113c724801d0932138c282853e88df03241998a5a88db0d2c10144678bf647741a544618ed660b418f445986f20e32228c897296110f6074837a869b0d1c1a6802e87d3127c28892f687af0d2c65943a18c9e0e320ccd05303325fa21c1d0532cd2271ca7342ff8bba43ec35741179a1e5ecc7f940cf822e033a17ec379071d068e25c8c7316b500e601c81a3124d094e1d392ef18c65bbc1818307067a4ea20b4c169012a4982094d513193a1cf40f28b07015e04a4bf782532cd10b761ac833b007d0a86375845b2cd205a214ec16502210a661019735071d09ce80c8e63287a0e3210cd01909ba448cb1d838d2d1a3d140978e7282f338d40a4c6ed0dd6388209ec5b918f504ee37696fe825b38d437686eb06f2034635f828f0719031671a891f0dda069c375833b06f2130a05ac2db16a202a45a58e3481632bac02788750a9a2c7c584957120f6223c6c18d850ca246bc56c85fb027a465c6d991a509c62984037881d0e461ff43e18f29281a091a037c33f05a628945118c1519ba36442c28065012a578419080dd040a2f0202ac0ed008e2a5c43a80592b4a018c5848b1b15d601540378a2b144628b44f78cdd13be49f4927865100b2570c26a8b19162e2984465877d0ef610f43ae406f814e36045304055ab4a018c58480a700b20b4c19f881d00b2570c43a8a2b144627bc66e924f012a0c840e784d52d61011e076814900b22a5c169804707ae0a7ca7f805500c601bc3c582a1053a53b4977832716362c240538a61155e29f44128c81145628bc70d88c70fce4622037c05500c60f5ca7f888b0c9e0a7c053984900b220945168a2f13be231c6a988610bf60ada030c3d729fe00e401e82d310ea1f3cb2b88190dde59a45c3832505324bbc3b983b30056137c088886105fa5aea02ad5a51cce123c34080d6808f05240768a971e9e011cad28b1f00aa41bc02395a51e9e015403a805910ea01845d2956d155e05e40538a6115b20e1c22840619e9e011cad280551cce0b4c3e68b8310fa49d4057831f067a07bc0068f7480ab035c73340479e9e0b4c43a8009014e01543ec84e90a22141c28680b500c6011c40c94130b26166c562809500c23a5cb46886109ce0dfc210856d0de62c04519812d145d018656280a7075a02c45198a2d120a0182023c059014e20745128a2d13be28ac4f78c1515b2151cae18b1b16322c5c5848a610efa1dec6eb8a170bfa1d647258e1700de011c1fb91a8816b029c02c938f039e02d440e40558012029c7a780591116503402a80a9271e16640e78db9016b28ac4f78b1b16322df458b40559e9e222ca068e6f00ce00241698055067a02c48cb8859075e4a9c0628819282602d400f82ff2a0608e42bc80d1080a1bca062cf4f1116503416980c519da2c02062cf4f10321bcc206840f1f96145429480c481630cf416988612f320c0c09d81c1038a3a5c3fa4055911650342748ba500ce0eec05380590afa21d4036801d00aa504c225881d043228b428a89df0a2e14a4b4685fb016101565628059146628ac5168e1b131a277c02a84d5162e00545844055946628bc4638a2d13be2414c248ab51506299c58780130186281c88c959680133d3c16988751cce002478f90e1222e59a4b5d87130b36058ca0683d110fa142408880291a4900267958e6705a621d413987cd170621f493a8247015e0c7c19e8bc103de1c5c00686f103521dd41d9802b031a002402a42739e563d3c445940d174a0b4c87088190dde59a42cd85950896142406286671a4a0a8cc5c8ae682f343841394149802210c40c240ed952e1164076940d07ae052458d845302f22c6208bd40d0fa2514408b4179952e1164076940d0fa2476c1eb814909d221d416e8255193a057c5628095161205e42a78aea82f31484328924f136e337c70d89db02f10b7654b845901da029ca0687d123b60eec1698a7d16123204530845b103105e63598175049105261f4888f05ba335415e40ed88b204ac07680a6825722440a440ed952e5d0422c8a9708a604ac16980cf2a261fcc43a88190dd6116c29b851d064e2c6c5758b090a9a062c4128a2d145e231c4ef8a2319ba28944af884f0ca2493c04a96bb01d211842ae8a8114ca03b48679369070605e41d04461909e21243be877b0bc2298453e8a150c060e0c1d0412b8fe60b4c06795130dea5d0456c88650ff621d433a8ad90316207451689df14463374512895f182a0b4c095856300ca278419f846115d62c2432882131ec649f46cf8cfb1b3a44340ba809a88c32bc4587821314cd116e37686eb05a60cfcc1c8dfb0419033ea28917511165084067803e88b30614229c473152d114619c88da845f08bc04644418d020f4c5d69727007d026e276854d088225fc4c2899311fe026c84785e10bbe212426484ac888717fc22142498efa1dec0bd82491162132a226c731104a28b44ef8cc902ea37dc2fd8521168221d47f08a2f118e) (ReplayFast.packedGroup 6 0x3034512895f02860c1c0fb815d908a088c1e0815d09f63b8c554418794463374606818f02860c1c0c381f795762b4457b8b15077a194493e924f216a10d42ea4187877648441118301078221b475281f71551050e5118a2f181a231c18384f52a5a0fb2036c63f0186141c2ba403989c6002e00483af075a0a14c738009232e131c1d380a70566061c036803900161d5c0af8825144630340a18307104a28944af8a2304da0a72183ca5b14aa3db4536429d99ba2c840aec3c507860f045ad8aa91326499404b830482872ce41e08ab4807300248cb863f074e00e40a1829906be5cf4ba08115078205720c3c009232e18fc0af83af074e029c159859d0ae208b4270818716421b44327852a80db00248cb815f098e0dfc05382b3104a288c5178c0d118e01b40ec817704da05c61f5817107d905de52d925314d905c60b8817684db20945118cdd05a22b4457b84350cc63b820eccb3924a62bc2036d1970c7e0e9c01c8143053248441af973d2e8201b20a1d1970c7e0e9c18d82990071030e061857480db609c08a40398c7e134ca5f400b82be0762004caff001600e443086371d2e18fc1698fa5173a007414e95710012206403684f304da0c4c18381430ad2127a183d3230a120c1a189c53f27be0c1e3e68772853b0acc05388610c6e002c1698b9d1d2e3e9423f8a2d13be288c6068a2512be2f7432083610bf600e428684c1164215344228665044617743c584a30ee609b4279400b81062bfc01c800b16ca21841b08e97053a167c2bb841f2da60c1c0e1966917ca1654b5d844b02ca0f2a14ec86106c217ec5b280a705662c844108a23181a13d42949706844b2fec111d2ad10de1954574406b871e40641c6400b8566029c5b2803901160894113802f1f4a21842b7801d04460a7423f8a2d120a288c60682d306c2167c032884f1032002c1398b1514da01ac0be864f1435088e2cf822300da42b214ec51d0f7d088e2cf844f08e214743a1822284e714ccb888b0c8483090436289270771089601c80a7056609cc43085fb06c23a5c31f856f0ad63e9400e8313164208944108a23145a303466e89df0602130439d849d1dc508960538273007221842fd83611d2e3e94590863f0ade15ac00e831305660894b9e8529104a1c8c14e94868a5328945118a2d12be30344ef84c10a17153442284f50cca0eec2f080e918e11306574853d0fd50c4e16990ad225201b2180c2e32f3e13d214ece47099214bc1db42738072029c15986370b621c7c56a80c3199a142c0c581d9904a04465118c0d0a222c82061c29904e615c201ccaff018600e44308bdd0c6e0b4c0048f1f019a017a061caff007252fc430863701de3a5c5ee864106c2030c18082d3060e288478f826d2cd25aec0ec8045853a04442cd803b00890766169892704a2076427743019d2e18fc31b80cd0aee4c1c89195f527b235aa061c03910c22f7448840398072020eab8805480732bfc4308e9704ae18fc1b086370bf6029c1598fa5135a209451689df00724c1c584808319f638d40614083ad022c2201cc2b310c218dc0538e971f4a26b44128a23181a0b4c12b864106c217ec0418577060e03340e1857d018638d413b8039060214da061ca2f118e28b44828a23181a26b45848a2706262b445368abb1bf2195c32980c28627484451689df1446303461c8655207a5ef46048fe116fe1aba180c2d3060e070c71a82772ce600e437597ad07760f34825859b0c9e0c0461c854086032c3448c8b148107029c15988610c6e3a5c7d289ad104a28b44828a23181a0d8403285430982147400580830a662c82041cb0d162a2b0c5af85291c79002e2b582d30c820d8411280832e7a0c0420685930b2e55a4189800b18e1130615988610c6e029c74b8fa5135a20941b08e3509822c8490885308983218431b84c11641150e15980a7135a20945118cdd225614ee29d8b088a8337e4536453d8ca2195457b453b958a2bac93f8b168a6f002c37945338caa0b8a298ca2d120a288c606853105c621cc1dd97bd2a2614a2298ca23181a0a6c5168905145626343f0864f0caa373c3348b0d14be2ab4709878b16be1e9c9418a7b129238fc5d044c1814e0acc0af8825144630342969707098114b655681f91c2514ae35b8aae85af138416b452987822ab45388a5502fa0afa288c51115de2bc4289d3311551144633292531eb65c3c9428ab489eb30e49298ae880c3022427a400985a62e7403080088a1b0b4c2cf8f1f222e4164b34844b00a65aec14e85948a170704bcc450786360a62279cf1f222e0c1a278cb051dca2ee47a795752b9913bea4687728567029c1598914852b18fc06682950d310ace277863f09e20b4c1938da501122bfc27981c10af21084c1c96bb026a037410282b28a070cdc53d8a7714e2196cbc344ff866e2a2227ac423141113ce6d282d301120c9cbf0405585ca0152278ccff122a029a277c0a705a60c9c8cb8aff06060c04045802f038a612214ac1dd135508860ee821f064208840b3829507b513b667f84e381de52fa26fc155269913761bf8b9107d60fb4263817782ee4aba26dc4d318de0e3c1c684dd2a95134e2ba85790d7a137410144d1908a195471444cb805e3a5c3558574898330e426044c9883e1b4a262d1230af1130e4ab862089830d84432810e897f)) (q (ReplayFast.packedGroup 6 0x113c0ef86ed1666363a06acbf30b2a016432780c1903e303c7f440398012002c9da859d045a507c01586370ae2019416b86d10c9e00e405ccb2101ce030405c8aaf06560b1c1c083c105e225344a78c0d12d6317c43b403982be002459080570a5500ae9da8c6f0c6e16742b8822d05b600e471a82d708124c1c368802b22ba4e3481d823f079a321488e86f281930d0c0ea400b8c6e002c2d88855001245542b8841f00720354557811b1642030406482c7108e0e041e080dd010e388400d8343050a06fc11040dd8182019405c8c6f06560bc44a68c0d24a60e8443940d5801600e431b85b10ae2107c8aa8855164203540438e21050a03745ce88610de2090c5fc85190365037600586370b6215c420f915510aa002401c8b2101aa38840618511149231e454b80dd00b23f7a06ec14903d65efc58397131b1e59b438d40d5a2aa019400490e501ba04545ce80590222199406a41158396144206ed0e522aa0024637863702ba0e345ce864f01ab3fa45248c791a1900e631b85b10ae2108ca50400b814e002c2da8637001233842b88087224600e414c80dd10c23a441d8826f03ed00e631b800b0b6a15c48918ce1007205e406a86c1031103560af811500db330468192ad15d500e631b800b0b6a15c416d8ce1031e0d5c1aa803f079a21845c884211c42079cbdf400b807201b40af8009103a288c606863700162d9474880d50af2510c5aa878b025e2c8206ac00900722d94748813926e2109c06a412fa1ca4ab443883c1155104469d08a9108de5db455440d59642002431b803901aa01b4005815f103a288c66e8c0d24a63b8c08897bd08725ea206ad3a101a9044660680090c6e2e7416280d52e0e494a06aca9108de2aa41c086e6801718dc004849100763a441d8826f10b607dc2bc954b001500ee09c812f0af2448c1c74039801201b401c83530eae057c40e8a2319ba303451589ef144a257c4a786372e5e0444430837f17220eac2638b21108a05dc1dd827300ca31bc9b8903b271a321402082950ae2448c270803b283e00fc36884e902c2193c3b78c091f460c9c14d82f905e2264c18282a880770eec3ab8c0d0076050406a8fa3064e0bc4409829d05532afc578840715d90a764228cdd181a3b8c33292ad18d25724604849913260c1214acfa70c6e1b3436586bd04d909ce004806d00725cbc31b886116420eac2bc8b8f2246394c0af881d14460b6c66e8a2b13de09ccb5d809524ca2baa139d12306da62243ba878b0db60b3a0bbc17706660762136c86107562e44637856d20763214b7a84b1007e09661e7816c83b30764929884518222bb2088caa317de2a4201cc63700722182036c15f001220745118c0d00da09640ae406d84da01b406ec15f02222072036c6370012216c35e80dd00d909b60af8009103a288c606863710c200e412ccb2115d65d1495642198c6e422484c841f1c42021c113802f040a1bc412187750ee23a741d983511c920e346419640840b04f4a5041f7a2464c1c3ba418fa24a080a0c4ce531c41061e2ba886102720ea49c6850e82bb18dc2b89155028731bc03540dd8406020e63784c480db0e34035954a807318dc5c884db1f99008631b93b506a2002e637838c80130acc0538009232e0eb41d7863f001602240309585004255c403182d31b4a0cfc01c809515d6057c4128a2319ba21d49278b0880730c7c19083d926c2062410280dc804300248cb863f014e002cac2806101120eb41d3837f056600e4169833f1042288c5178c0d19ba231c01094bf01de020c0a184f507da2b4457b8b1502de49fc9278b2b012a35dc80d40218566029c00491970c7e002cac280391042288c66e8c0d067e0b4c1d3802100da050e1dd81430a7a3e5c57b8f5b1551050e58a83c1155901b65118c0d09ea2c82010c00b067e369401c8009232e18fcac2806101120ebc1d384ed00da15e410c806b040604d49f3828f1d16037419182050041020e31f831b04060e3c1478165291a538201cccff00170b94005804700120b4c8cb863f0072108c0418f1f1ac5020e041800a808b062c12a80588073002400580632ae2465c1bf80a70566057c4128a2f118e285419e8294801701140058009232e00e41138463098e0e9c1bf80a7056620845128a23145a28bc0a1895f181a33744ef88c7060e061c3ab94bf02ba03bc55d8af7162a1f841de96150a9a14f40be8e931d7a1aca0c3cc0d044e2c84908822306020f04288878b10da1cec0d58aac808b002c00491970072089c211863f074e0dfc05382b30af20a6418d835f2e7a5d044108a23008a303459083c12f3a0b8a022ca23145e303446383ed0aba07dcb7d82e2807300240c38039008a0acc00580a7104228bc4638a23181a31e41d3837f031e2c841dd82732f7a5c3c1e09513155a295423b82a9144d011616983af074e438478f9117103259a402296ba831f288c5178c0d118e0fb40fb8c39161100e600483a7232e0eb41698039030e096490882b3014e002c410857d098e0dfc0c797071641096640c863f06361bc478f82032cd20d6416e84ef2d225cfa0c7ca25144628bc4ad8c0d118e0fac1f6818f03ef54b4536418f90e621c463992430502239c0be817b04b229520c3c00b0012465c31f84c7074e0dfc05382b3019a1a640c7806d1042061c3ab8a2319ba) (q (ReplayFast.packedGroup 6 0x28940148a23181a256c1b0803d2e41014e5ce905300a30ca4264403daf3a211c32789312f3a0e341e08eee805300a4590402b9f4e17ec74b88590bc2091421e4029814e0024c678bfb005602d432a8021007a089c5c8859f108a002461c886f07761e2c01488f1040a061a014c2271722167c00482db1c6a0dd40d8850f005201443798caf0f8101460568bf2807b00ac42280090016633c0108463072e20845118c0d09ea088c584803d1f4e027c0778205030e21845c883ab084614d40c6826d0af100f64108a23144a0d4c575828d10da3374606895f108a153477184df18d223844c0800325be1bd4af8400380060ff40a6402b8042002c004836100a20814015859f2132050c2ba402b801600841b0820500a20024c678559109e00ac4108a25144628b4517894f181a277c463803d016a0b6c04183bb10e62464af5897d0aba0e4c029408380a20d84004849117220eac211813d0af231bc9c680d0807b002c01580b500a2002434f803c80a30d847d380ef00a2218201eca9106c2329443783bb0f1600f4a08808320e102d60058b08810723e4028c087172100f616d972f025900ae1b0800910c20ea45c884230a91008659080a70012002c01e8021319e2c244108a23181a2eec5574021814e002c010803d016a0024c678821145e231c0158ead154900ae004800b319e008401e8821145e231c51689df144630341b0802b00a2193c5848359016a3d6c0418a54816b0d848448fe522460a62041d0e106c205f44608ab5291a12bc43090532cd20dfc5ce83ed03560eec98e805a80a30024c6782dd0c9e0d8490880c30b1a162c4108a23181a0b8c439886f07761e2c15c403d9642029c01e800b1f4e03bc028884500420024c6780830b4602d406987231bea2c5c3da87db0d0d034e7d3881f1c52288c3c58c0d1e7a21cc38683bb10b223c205ac5a3312d020e004800b319e00f47d380ef00a221140108821144628b460689df01a621cc43783bb0f1623e45c880b9171a2c240718325063e043410882091002145cb4086b2807b029c00498cf17f6008401e85a301a601444228873077638d47f98b51016a566201ec0d30012002cc678051108a00844108a23181a21cc43783bb010638d406c803d18de29846d985fb05b6211400498cf1042288c6068873077615d406a858d063e0c940f2810c807b0b6c1be81b12ad21afc01e83ca81b30084004805101a62114c6788211446303443788730776247caf840d5908a0024c67971b1041020e5af81f901060b6c71a891f0dda1afc37581652f5a00fc18f840b0219034e0058051019b195458440519642002c010800906c200ac1ac82dd019a014405340cd86c23e9c12580ef09de030618d94a080a3601c02840538d5e433c2614051801200841b0802b0676014484485750af216348918479171e014a028c02106c201447f2886117221084710813b022d014600483610056193cc6788211446303443983bb05ba0cec637806b071e15c42c682db1c6a0314aac8051081e0662041cb5f034e38d2015c18f071a080c2d1808280432c84010802b0016002405398cf1042288c60680a1ae0e13d2010c02101422c82010c36100560084005800910b62184748803b076239cc137827503ee15e42b88299019a0ca406c80db1c421bc43b887ef04565862050c0a7001600ac1b080c3019a484400498cf1042288c60680a10af2448c101864f2e410286004800b319e0d84061856d01420b8c50e81491cf2241a050c36112625e741638906813f0d844228e970752002c00498cf17f6088c27a878b077623c2015cb21014e00ac1b088451d2e0ea42fd800b0012633c4108bfb144a088c27a895f10da0eec16d89cd06ed00ae010800b001200ac4308b910756029c0438397319e20845118cdd013e2c545688af724fe5cbc595409fb19e20845118c0d010e211427a822307761e2c79e80b9171a02842ba8579019a448c27098892e86092c1b6845d2d76145404f40a19e7a388405040b98dde2742050c0cd026631bc9b8903b0ae205b489184e131125d0c125845d2385021e18d838f007312cc084948c8057029c59080090016633c4108a2319ba30340158397108a088c27a878b077600e42ba8579019a448c4308b910842138429d82db1c6a1bb479f9839064a07b438a91c280730024043800b0012633c4108a23181a00ac27a83bb108a088c3c58cdd019a31bc2b882db06ee0eac9c6903b0d7e00f4b3282b90a7500ae0058021005621845c880390aea15e4066912300d62e3c270820306d20dac08483792c620a3c7948d8f01425a8402d880081430d0c10f40398016002401c8087b19e05e411e9801104100e60668c6f00d615c2015c10300d615e42b88087019900860058009164203bc01580390bf60d8474b80a110ba09bc0108845319e2fec11184f50f1621b43b886e91fd1028608a80a68073002c087402b801603bc7d3402181a6039c55780fd02d60282005c63718a240b40058021015218dc2ce857116a21014829822d12ce00fc9da8e2103ce0c8419397bf079a3fc40e3800900560864908811b01aa2c82015ccb900f20524bb7402180164ed42ce822d283e002401086370ae201940158039061e215420f803f0222193c05c8b2100ae211406a903b2cd200a406e805901810446b3f859281bb) (ReplayFast.packedGroup 6 0x459c03c4053963600a40498ac51f2228ac51189ef181a384c4388877155e2024422864f0696030402982ce818745443f6405380a60e3425f831b065203ec084837917222e341ba9629007d03061a586e9013a505c04f409d8f961f2401f8109018207fa049cb1b00521e540618ac5162e3e445128a2312b630340678093053602741a8834b155e43941c680e920b6114a067c3370672034453e409396361264004802915b2030c5628f91145e231c5118c0d0f2a2c5c2be879d0f361e2c0af807908aa115c0498aaf019e1814080881b02e203460e88a6081271ba4056884510e6193c18a8a6109ba0944125824d007e0f3c04940cf8d46239cbc540c380522c6c3ca878b02be20745118c0d162e2bac3749253015a0d2c5578f5b0c9e01e48b3820280f32c5c3ab9023253a079403c40bd8cde5e2a05ad513193a059c14140ada82e027c1ab8355239600fa050c351013f0d2c236831b06522e4401784590206395204ec29b01070d2c0608052805300a458c407f8c1242fa014c0291636029c6dc8b211446303403bd70723ed00a601480a680a70d44236402980522c6201ec8611d2a18f412040299642014c58d800915b200a4562884302be3e443028a23181a2a5c6cd8669007900a60048b1b00a62b64014884f158a0d443c7884302be15f43518f911456288c5168e1b181a241454b877b0efa366c8fb832d043a00f4468861f02aa41bc64788f7208629843f6809d00e20f8c05e405396422c6c0148ac505aa00247c88a23181a47dc1dd804b8226094a024c00915b100f66cd91f702aa00f2014c009014e00a45909807014e057c40e8a971642288c6068b19158a2bac58d8ad90ef63a7c792803d87fe08743be8b6c8053057c004881d144a288c60a8c0d19663a541a58b210052119c03296730776494c575402995ba2b7c9428ad280430f041c082c705de324c4a682a7181a473c40040158592226a004c009014d002e1de8faa801300a40048021152e21d4005884f319e00f45848aaf162e21341638381002a1d5c00880591636207c5d98a251456288c5168a2f129e256c7278e1b13de33744ef88c71a8e3f9c02482670db6351c032838110ea012c40c905300a651a453085a301523d4a029c1951156001c45782b113fa056c20e8788809706545848aeb0ca249f485088ab23320ef47dc404996120e04163884d28e215540248267005501262a68aeb109a06440c986ff06c610bc2ed85d71a1e0ada015c8af115a25c466340158012008454b8029155e0e04163803d162e002c58498cf10ea1564ae18b19005615f421880591636135440f8bb3295228945158a2d046615542a980491c3626344f789df077e1df400a8dd7085e10dc68786532d02122a024c381058e21344a7895b1c9e25cc6a382f120b60d742aa85db01d6175c0c98db3116e23cc024403d8012002cc67802900422a5c43a86f5007a1d5c5848aaf109a0b1c1c0953715d620842a68651144a288c4a7897319ba351c178819524fa428420088b911d100f601095370052002400598cf00422a5c43a855900572084512894f145e231c51689df144633749088b0915d62abc58c865100a615341638d4707021ebc37182f1032a428445688ed00ee05f449589788053029c01080290056089c2cf8b0517222ee401e8fa7086636d443d8b830b26111c049403d844e2e44582859f293e21d426583b709e22e3420f8447091100ae010949f02be002400598cf103e00ac51689df1456263470d802910ea2b145848b171636005426a803d0b463e9c6da870d1d2e190431f8859048a01fc0fb8bb904ca1cd201ec3d11c6a0b6c6da80e31e3e3e8c192810d03c20e0c7a7804b174900ae010802905b6033a014c0a715d6002c0048021319e00a45848821145e231c51689df1446337451589ef293e0d4c43a8865249e0254041802b1012212401e8059162e2c645f382db07a20c9480e90e1063e073c0f786fd06861e6453082b72d02082c221896507e100f6010887500562124b978b188057020c005800900422a5c01e98cf00522c2443a88211446337492780950a9a160451589ef144a257ca4f809f00b22c5c5f3843b01420b6c1e88819064a43840158ef50db6073c43f89730dfa298416487990ba9028658b80592b8613544b986fd058a073c72e409f80160024c6788211446337401088750a9a00a42c08a97007a2c249278095144a257c23185c52e5e0b6c04f894722f9027e37a887505b638d41e88ea50dd61afc02080e91ee6179a041c021293e2c6a01ec0a70012002cc678021293e057c0148b09158a2bac58d8875103e28b44ef8a2319ba493c93e8a2b1c360bd401e405382f6180c67d403d9992113421a8145049100a601080b510ea194457540219642029c004800b0052008406681e3108a633c2ac803d1492291c527895118f2256c4638db7155e0b1c1e083811a8e416caad82f106ba064c078827b04ba23b449c88ad1fde096a01ec00b0052008406688452e41008601490e50106008401e859f06c215d401480531492254463c8009319e0194014842d1c162aba029c2dd0c9e0d8484c841f0b3e15d406188730776416442a805321c21644aac81988107008401e83610b3e15d4004838d1fe231ba01ec0090016633c014882114463034050802921ca002400598cf1042))))) (q (q (q (ReplayFast.packedGroup 6 0x216c10b806d0bf612e45dd86550dca02be823842905f101de3918ca7031501ce0028b08805300a4053404b91ea234430790f2807b2c3c5a38b0a805300a402c881d000a2c840148cc100b22c6c01e857d1612012458c8a23181a28ac4f788431c7a366c3be84b907fe4e245ad88bd202a26148e88521162e375c1b780ae807b00145908b1b16122c645118c0d272a2baa014c029000a012c01e8a4918f236dc40e818b03ea298201ec02916362c840398a25007901ce0028b21242214b49c484b907fe2d6c49d80ef129e256c03b970f1566034c61c8a9b00db217442d835b232d00f640e8db91b6e062c822803c8097012c5248c79103a36e46db806c80972c8429683ef00964e54289404b954232aa014c353000a03bc59080091866633c56c8b09152e20845118c79181a00a42fd904316362c643be88431b361dec1ff84b92712195446b8b7f16da243c1ca807301f2238a014c10f000b029c59080050052030ca4c90e531ce1d5c3f080a3144a288c517894f12b63034463804b05360344830914316b624ec55783c101b72a5c069c2c70702400c6a340d1af522ac454c949510e20a04aad40c3800a030c014c029164100d60548034805300a406d80d30012034456c8a970a8e570c0518a251f062aba06ec5470c1263e206dc04b0009034e00280092932012c06980d10452484456c854701b626b4af68a251446256c6068b19155e2a5cb838e1307020b1c7c1876306b9036e0fa8057104228944a78aaf152e29841c08d3481a70014068804b2932633cb83945915d50346c73800481871ed43748771113a216c2e9885c810704241ab838c80970d2c62c4029a932001200bc547108a20843328de1144a288c5ca895f181a3c9474f887307fe0342002c0a70052005c067800480532c840258029000a005c060881f1446303458d90e52e0e21c4608878b01062c5a057c68b1c2d020e37480c280972c840028017010600a40608009103e28b44828a23181a28ac4f78b1b0afa118c42282d105360ffc47088cd130202bc16d8ad9162e568460888870776073c025831d064a2a5c04a80a914c2043403881f123c502be00280170106211401480c1103e288c60686e919fa0b6c061878b274e02ba061c44f219a45745b040c18b4a1c8c02c844f0dd2389a00bcb21002e029a04ec6e90e86079407f9140802f005c014809d21ca5c1c4388a4918f220746db805900db01b40c5409d802e001401480090f162b6457595a1162e1ba40608a4918f2027440e40c1962e2c6c55797070f1602f424c809d162e207451788c701820404abd82eb14f9030640e8a25182a036204ec2eb0315005e00b80a680a710740614017800a1d5c4278b1b013a01240608aeb152e0cb44108a25144630544a78c0d255a014c02c8b1701a6005c06c88d90726099c61840d989ae13646d040d3904228ac4f788cb1446303494d8a25129e30542a28f2507fe2d6c47080151bbe1b8445782f31732136446940c1813a00140698a4918f2030440e40d387ae211416a887107763bd47b0409d96360d4c002802908c61e543cd879d013a01245758a97162e15141968053104221143328a2514462e544af8c0d0536494c068c8bd000625da04ecb1b0f2a001458b86e90139030639180590f62062a056c3fb1c2500165908005015a029c66080590182611c55a40ad814e00140148b1b0182062c58c9707015a47da060c81d1446303403b8b18815b292463c8db700db0324530403d9c26032452a4005964200a4036857d08c61a8c004803d015a570c02c8cc1014e2b6454b832d16362c6440f8a251446303451589ef1c36210cbf98e3d01820ffc58b83c503e21bf465b88e711c222d42a38a17000a0052056c4630d4602b40c580a72bda28ac5118e1b181a2c6c58c80c190861e3c3bd91f707fe2d4c1e287ed191e29e2056c44f0b4a077c3a1820e813f0eec025403d874e0b54014806d0b4a32cc1eb92cd013e1ae401e8e350b261034379404b85aa012a04fccb3259a1ae45b0406d95d62c8403680090d4600a40538a97065a2b642318b1b014e20845118c0d1456386c512894f182a2c64ba288430efa1dec94d8f2507fe2db45ad88dd23aa40c40398921133a0bdc1648523231206ea036c0a7013e0f5c590805900d9027e01483d7014e2c841d382d5001202b406083bb013e4bba060c18b108a2bac33295b8815b1d0c3d840a1a5de544c04fc25327524d9204ec2d5074e32cc3ea89a4805300a405340538dd20d2c060809d06ae0d54a0b8493007e0eac081824b187a1ddc1948b8c80532c8402983c1163600a40688aaf07760f141e1809f00922b1416d8ef51d2a32cc6dc8a23181a28ac4f78a25129e057c05088450c0a033c0568a9710de0b44203821d0c9e2db48378393128902be3e587c908c200fc091810d015e3512068c05307822abc0148b1b0f2a02b6b978b16813f057c1e183c1078a0eec6dc80d100922abc5628a23144a3054515809f181a27bc4c6894f0eae213c16d8ef51d2a2bac98292ad006e27ec04e8b17059e1c8421c881122ae1e246598fd1152d02763e587c901aa027204fcc0d1e7a034c55f92ad05b602b477a86ef013e121c1bc83571809034e60682db1dea2bac95680ad013e034c327829681ab0d5c01f40d18f161e5406880d38dd22c5a068c76f0127) (ReplayFast.packedGroup 6 0x291c52689a912be277c01e85630ac2177482387590d5a0fe44cb88a0806f17f432a8547108a0a6c61c8c0910de00dc1f08d3109ee0bfa016c5fd0caa151c4228a230302303401640418052005c00087570fc2001400488211446303414d80430a8e0104039404394463034512895f108a0b9456b865518722eec1dd8aa71966318c2fd80e91b66331413f8a58808319542fe93f1177600da016c03727e100a60538b21002e00040259707002e0004025875700e6013401480a3144a288c4a7895b181a2abc42383c7034624ec06d4029809a1bd40248073002e00040258029066e0ce4020884714fa2984138802d06b60c6c03b864f2b7208f411a94e1291a05941c7404180962aba014c2d30dea012c4108a251456288c5178c1512b627bc60688c7155e211c7ad8e1323be010c1e38c73194a193c3c58b5b005212bc48585fb06ce0d6c017825715d61a6c40c966900821b6c2cd81c901ea105c21782cd06ca065c37f872330f2521a026c049002e0004025804d319e20845128a23129e256c606809515322ac41c08847015a3d6a04ac7b500f312bc240404d80e6005c000804b0fc2001400484731562211c0268327066e0ce453f8a6304e200b418d80770c9e56e44398723047a292484b82350036337c2468e8b047202547d1943480ef0d6c014404d908e1d5c4108a23145e30344638f5b1c2631cc8ef864f2ba234c4014828106b61a6c1f8817d14c609c4151402980525a32025c03900960d6c043404b990a0b6c5c8837706f60f3c122803f005e0d041b38478808705ec1c283ec807b183c5d1403592be21242a385dd006a12a400a890c806f17f432a884518720b7c14d890b006a276451286af07c2208201ac547182a00da00cc547187217f46de4001814e2c8401a8001108a006400b87e1000a00245848ad9163217f4410881d0a8e00f45248a47149a26a44af89df0ac2177435683f9094e11ac161403d8bfa151c422886f10e60a6c7ad87a507c20be4357890b13b627644d4803792be158c4509046806b000442280050032288c606886f144a257c60a800905363d6c5848ad9163217f42a387a5015e158a000c0012b860064002800915b200d46db8b09104220740518327065a1c8ca43821b047a00dc58c804b14c2210c75f8aeb04e2292452685450fba131c1ad89a919be244c4ef8cb31b0e013447a8aaf08760b347c588ad240a159201bc017000a00245918a631086425c138801b15da0d6c29a8cb310c25ea41718851149210bc66f849b091a0ed40358095053204d47664035800200645118c0d16323afc58b4001800236dc4108a61319e116c6fe4001800a006403980491632210c00b8009144630347ad891910de302425c8aaf07761e2c3d28035018a2a5cc6788d711fa2d6c5118c0d1eb62abc16d8a2d13be23d466e8a25129e2bac01b925720c602cc2178e050cda00041798a7d037235a201bca2319ba00f4548803714b500f68318d87012a10bc18f866d021900de51689df120a28944a789371b5900d616d83a70141006600280cd007a570c02180730cc2197c327800900ee633c56c8821144a28ac5118a2d11be27bc60689051632638c58b8a97108638f483083bb2e0e00dc45e88e105b624b44cc88cd006a521c10d872d28d600645309681256100d64218c0b2c1210bc4a980350b3501de01e8043000a0024c718b190096288c6068e131c7a027c557404b9b6e20745309487212e08f201ec04300e6193c0028009007a633c56c8821145a241454b864f033e298402581f52c3100f600280090079010e1498072807b5d0416982a1103100a61ad847c802f029c00b805900521d5c0028b210012213c01e98cf103e28945158a2318f230544a78e1b181a2c240218b1b15b22c5c54b8079013a38a443b990722f620341e280770a362d6c01b8f471fa24abc2f7892d07260e2204ec81f144a30544a78079145e231c5158e1b0cbe198404e880b101a21ac13080c30556107446c40c396b601b480a85c8813b198432f8a25182a253c03c8a2f118e288c6068a2b1c3621c4830807700d901e6c5b990480ef183c28f91d080db2db4957826307261aa2021cb21002e412458d403d802e0164014800501de2c84004806d007a010c8398e308087216c2fd8217103a288c5168c0d13be40f4061403d800a03bc014806d042e005c5908009080600f45118c0d0446384c438809f1559005e0148017149231e46dc881d1042062c193809c802f2c6c03980290dd2001459080090092005c7098043155e33f4c678077029e1a440c54077904228b44828a971c262abc3748e3100964a3416e404b862a05a45304043800a2c8400b8e1300e6012458d80ef15d6574c55792ad253621bc43b82db00da20341dd83c3319e2a5c41082872576289463c8095129e0c940f2818b14fa5c2cc83401780e6012458d80290dd21bd43ab800501de2c84004878b0f3601dc40e8a25145a28bc4a7895b120a277c46380c3319e005c2be8a9700f23d6c557804300960abc1c983f302fa5a043b88315049642dc16e85fd1b81010e3ce879b0086237443481750fd2444203cc79d0c9e1984433886d0932067c49d8a6101a60c5455740178dd21e2c03b881d1446337437a8aeb2ba6495c7ad842f155e01e4a0b8463002e124c1b383ab10c5030e40e8a2512be)) (q (ReplayFast.packedGroup 6 0x12c00b8b1f152e2c6cb19832d00e2016458b8c43103e1864303861b144a28ac5118c7910ea24bc51b8e1b13de303486595a120c21e1492a88b1196e323c27c89290dc246240eb40718002012c58f80711af224ba038c07110420004025815f16362c7c5128a2318f228dc60690cb009a1e143c192550182319c575407180022c7c40f8a2500620134b978aae802f029c000804b002e012658f95b118922a5a00bc0a7002e2b6201ac04b023a0e7c1a88c43007200d200dc04b0cde56e40a88ea0802f000421f8001002e1f8454b8b1f1642006c11e804900e22984036807280e3012c0008b1f047a2b1440e8a2500622abc51589ef129e305461f8b170d461f8403887f906a201dc03c8d3b00ea17ecae18039071901e6000807106662c7c409830b1b860e744688fa9032235cc95e40778c32106411b407580960ccc40e8a25129e305461f93451a7647846ef841505920b2c00a88ad11aa0e744e240498002012c11e8b1f158a20745118cdd181a28ac4f78a25129e305463c8b1715d6151421c9079231e4d147ce804900ea0cb4234939c80eb0a2c03c4049809620745128c150a8a4d145118cdd2f6210e451589ef129e30fc19991e1012e105445685d511a211a4145401b800201242d28017152e2c8403a94870e4614e458f87e100ee02cc196801b02ae20842508447144a346c21580310eb62abc043804c80ef00040258b1f14c228040388a25182a488404085fb189101260008017152e2c8403a94870e4614e42318b1f162e1f8402480b30b7e0cb400d8157017e208425085091e9611145128d1b00621d6c02681ff00722aba024c00115d6151458f8a6114020ccc8648a25144642ec60a894f19ba315c03b86df0dc2012203bc00100962c7c0188aaf14c22bac60a8c57066615140388c210c0e17ec4a790bb12e60b241658f8b07ea44343278459009a09ac0da8e7480eb01dc5758001163e1f8404a80b300da01d204ac00100962c7c40e8a25182a30fc3f08a6100e2488404085fb069a013c2b382570eae4afa040c3510b4a14e43689853071901de000804b08c62c7c58b8545103a30fc5128c15129e01dc36f86e1065a42ec234802716e625ec20d8564809311a402440778096151440e8a2319ba30348c78b1720f201dc8308079809615146ef82cb0592207451284bb1c0a47aa03bc0010096151458f8ddf05960b2440e8a2319ba30348c78a2500622abc51589ef182a30fc58b9079066601c469d91e1217648842fd8f8b07ea0fdc88688cb05161bfc32795f116da073c45a845904ae07c40e6407586a2419a036c06d1039005e053801715b101be025882114463374606918f0b81005e54b8055065a01bc02680171aee26b44118a250f6a02cc3f0875b00f101be037804c80e70d44837406f8f6a1ba479c8449090101b63ad8a2480cf0d442ca40638022013200bc017014d015e101832908b1005e02b8a97045201346bb8017135a208c512972f00022abc0188b1e80af029c56c804d152e012c02b8821144a28dc4a78d7700aa4d1c3ab87e114fa29845758e750b8606e495e405580022c7a026c0010309012e0008074809302047c54043908a088a01ec29f17824e3a01bc2dd005500d62fd838c805712fc1c68109007d00a63a18ed680331d0c37482d8802f60ac0834009851208c2003c5471ded0006053800110ea005c00c98cf0012208451280490a8e28b44ef8a23152e2c2458b85fd0eb2001c008907b1632570c32787af006a285a003c8751042289460a8b09232a29842a385fd0ac2410c51689df0eb2534c58b80dd145e231c5118cdd145627bc4618e1b129e2c6c02c875f000e00a4406884d155e0b6c1e8803715d602a4a35832514fa2d4c0e78fd10dfe07ec1fb81b705da00aa01bc5fd0ebe151c2b08651249e34f4886803d1c0a50c47c540299456386c43a8a25182a03745848b17145a277c3ac85fd2086151c2b08b1b00b21d7c0038a2f118e27bc511802900861d5c01b40078dbe1b84457800702b625ec26b95cb0835010e43a8c15232a29842fe854710ca25cca3882c505ce2abc9e283d112ca51ac40d4037944a30542a38b090bfa158406e8a2d13be288c66e895f15d600dc3288cc5221a51c401e8ec50bb900a602c8b1b182a151c2fe8561162e037458c84d52b861ebca378b7d006a135c173827d00d9002600c8017319e000443a80090dea010c0248b09104228945118a2d182a257c66e89df0eb200a4a9b8aea80872194a9b87fa8083393c9258972806f28b44ef8a2319ba289460a8b0902e62baa00bc0a70002006454b832d1f86005c02c88230002006454b8f2b17162abc16380172b86484443a8009144a3fe44b9402d8d0a3c64a0694fe8033006405340298bfa15842b1865124fa493c6ce8213221a119404d401985ca00040238009000200a4008801915b2001451689df10ea2c242fe8547203a2bac239865119f60adc0b7806e8053000400c805508620b9407680b08033018c000401780ce52cc09540059b72011440e4001814e2c840048019000a00a400b8001319e2c244108a23181a1d5c3f08bbb005a2b6200cc0a71642010401480010eae005c3f0800915b201cc2a388450caa17f401b83c11776273cadc8019148e133c235895f0bba0fe427584ad16d6149201bc5fd0caa151c42280371492) (ReplayFast.packedGroup 6 0x406540dd8096463a06dc00128a9035e02584b881ab012c83040d380963102068c04b1d3d033602583fe818f012c79240c58096310a061c04b1bc10306000814a817f012c9ab40bb80025752057c04b1c5102b6025961e81470004b6d40a1800257ea04fc04b23dd0276025814c812b012c9a44093809631a2046c04b22b10206025927280f3012c648404d80963042020c04b10e100d602585e48063000406f402b8002035a014c0011651008e0008ace8043000457a40198002193200bc001150d0056000804b00322c7c54b8b1700422c6c02c8b4f144a28ac5178a37129e27bc4638785004621d43c1811d11aa22ec458891b00521a8cb19830d002e2bac2a688cb002a2d5c1778041107251a4158814704bd005e0008019162e2c7c0108b1b169e2a5c5128023005200c45578d23002d00a60008b1f00422c6c00c802310ea2c5c5a78a25146e2c2430081a4804700040258b1f152e006458b802116362d3c5128031155e28dc3c28a2f118e288c606894f00b2005c2ac8b212b421de44378b190c9e00d4584979507fe17ec3c1802900462724015838d06520ad4040837916a606d4024c6f103b500d6000804b18222c7c5a78a23181a21bc0aa8a25146e1e1451589ef1c364e1c4fa83190f062db446a915905122604024402180022c7c2098001163e013c0108c1e80470d14101402180021d5c0108aeb009a1a8c58f8b210fc2006458b8a97002e1564410804b146e0c4426c803112be253c5118a2f18f2303466e88c7170249cc74f906116b623744c9899b1346245c3c3802326d2099c30e817f01ee0c12010c001163e013c60f8001002e013400c8b17152e2c7c0188aaf006a00846fa403580022c7c54b8031155e28dc18884d90bf6253c3ab8017009a1674b1987e1006a4af413382f700ca15d2026c001163e2c8400c8b17152e005c2ac8b09009a195430082e101e50136000804b163e58cc5848b210fc22a5c03c95d315d6028c17d8c49016e27d45128a2f009a185448e92bd04ce1e2c4a788c7155e4da417b8f3d095e00e45c6968100ca0e2a03ccc1f009a000458f8a3700620c4455780390bf6321401b407785ba01a61a081f280cf0dcc043405187a2598c90340298096207c5118c0d00d223441cd87d2804300042ce82db045a0c3ca46803f079a092c1ba80e31e3e3c2c03383b30ee5006600c887500422c2402680110dd21f1c03b80510e46057c38c8029085e067457540518002012c00c8875163e0084584860100a101de000804b003201340088b1b10ea2c7c0108b090c0204dc028d633188500860008b1f00322a5c026963300a220840008b1f0f8e1ba40088a970dea005c5128031155e4f04010844101250146000801116362c7c09b8a7d103e0cc45178aaf118e55ec1dd928f011900860008743131e0f5411740199642008454b80170032015403b80950dd22c240288723029e0b6457587e313e901460258b09103e28945158a23146e00c470d8c0d0f0a0c64557938900a22b14290809f00964d6203bc0550032008454b801700f201dc04e8aaf0062291c050409d802e0d1404e40a180960d143f18871013a5c1a03bc079002e00641a28055152e207c512803100ed027e3c180a080a3012c584881f144630340288b8d013e3024439906507760de41bb837f18861854050cb6d0282026a04fc64f1c92574a03cc001018e008203bc09d155d00660258021152e1bd400b807900aa027c58486010caa37dc3bc8ac51632006457582250f3a1e6c4108bfb144a288c7fe895f19ba01da04fc04b026e207c5128a37023a1e14025881f145a277c5118c0d0f062c2445886010caa134424c87e50d6101de0258c390caa153403b927c80f3012c01087e1152e027c0af881f05a228945118a37181a015408e87850f0601e4468409f8042005c2d8809f0e86015452286e90142008454b8aeb1042012c3328a25144628dc606811d0f0a319c61682f881430f4c2278e1e813f012c0108a97026e207c1688a25144628bc51b8c0d118e015408e878516a65e54b1981470c160ffc5b640958002031a010c09500410276041809b892a58d2039c0012b4900860108a97002e2c6c0008b1f00e6037c04e407380022c7c0278a7d068a01cc04d89ad06622aba04ec04f0dd21ed43b8876f05221cec9fe98670215026e3da8495095e4a3c79e80d508b100860108095963635dc026409180963374606854d0cca4ab4634918f181234c203bc00308e9008654b8021164101d666e8c0d0a9a01dc26f9252804300040258b1b163e1bd4027875700ea1c8c4d6834f15d6153433280910a7258cc010809509b213347cd83108043394453e825703720af4010928f155d025602586650a9a4af43c3811d0c1a27dc51a863913fe1eb49f840918002012c57586650a9a2c7c5848601104206049f88a2280eb012c0008b1b163e013c3da86e90eae29f400b881f066228945158a2f18f22abc51b894f1186231c048811d0ee21dbcb198311219617ec300860b07762c2495e82db26d206e4156807502b2080417b91230af602ec4294081824a049c17b407987fe0a6c46e4077981a01c48f892ac80eb14e439d824e80e71ed437485390e761b1a038c04b19ba30342a69253255a463c8fc828d1a61005e00b80a68093487444340178002012c0248ad90002))) (q (q (ReplayFast.packedGroup 6 0x3602a800d008601345908045002a000416a88e50fc202cc8698023003501360268043808600343f080b3008a01c403ac06d15b101c600a804515fe0dfc035c4fd01a5010e00a800d010a118c3f080b3212e2b64036875b15d626cc5238b21000e13d4021866501ba41f4146811f0a0100360068054809b09e400a400d801a0004027803b802a0b54c3d8039069a0e3c014831b12c1008e00a83490e7a3c4464e845b0581008600a803900410036006800100462c8401d804e808b00541a4800105aa1c8c11e8f1103ca116c9df403b9aee08f4002400b802a07041354005800200e464280050015008e00a808915fe2c04971806706e615e4035842106f100861268e550de212dc971400d8e9208d45908031009e00540008039001a31c41e78017807e523411d400d802a00041bf92e30a6a000401c831b010e1ff40f985fb0f16193c6f1400b802a000401c8c7107760f3c079803f0c9e01a2002c015103a289451b800106fe4b8c06982e90bf6021a000c00b122a005400688750016000400b80210046033c3039647147631e40024023802a0004010818b0016005c6d28aff01b6044400688751c0e042a010c00b0042000600a82d300462394000804500aa36e45128a37001a02fc43a400180aa005400680230002095402c82d311ca21d4086881c8047003443a8023008a00ec6dc404580c60032011c015001a21d40118045103a00ee5128a3702160152011c015001a03c412a80b08043003400880ca801b002c22f800b122a003401081f50192015405a804e80430054010800d155e016456c803b21a6008c575403b801a01645578b21103a0f045118c0d009a02b2010c01505a602cc006805d11ca0f940af8b210042048401d4023964220745118a2500460152026c015001a2c84005832705a601067ea83bb0bda0102011cc0d146e031c01184851635003600a800b064e028c03a804d001a612405e801708b602cc27f82d3014226b4038804f0f6a11ec2d4828303060294190815303d612bcc5c40a1802a116c16983270e7616fc4ba84250306029407098b90892405c065400d802a01d400583270146013400b949709fe6124169810901122bfc6d289e10142036c00681eb00fa109c0984109866e048a026c01505a61cf402681e52a26327458393bf02ce162422d942480eb005416980a300160c9c03a98491faa0a7c5838e8b0152311c08a407582520052038c0a30dea1f84557881d144a288c51b81090eb62b4c55e807500e1028e051845f0015033e19b8a74817b00540448aff1b4a09d4a7940a380aa047400a80cf022607c405187e1016609e411e8b17164220745118c0d1456263406a8ad915d62b1406386a3017a149a067c0a30016033c0274113802a028c169800b11ca245200fc01505a623942d8871f1c1e07740e082850576007a051c00b0146044c00bc337002d044e00580a309fe044c08d412394f6374453a411b8016521c28141138016612401e94870549028e02a811b01460054089800b024208f404289148243005440e8a25146e0474584951715fd046e08d800b054a08f484b89148237005408982d30016017419c8a6d14aa0b8452f41138236044c051c2a52a2a28ec51a8cdf181a2c84051811f2bb62c2a08fc6f724ad044e00581131229047648a800a8227005484b829f022602a416e83db0b36058c9d981f28237002c48a803b802a021457f8da50142036c0e2803b005d017602e8014803701b456d8ad3157a199400d400b80160152037c54500dd045e6fe801480e32af4572807115a5041e3038106816b02d400a4115802a044c9c781eb192e62e4b63400b8016013c239801481db014c07640fd802a5104030802e809b00540f2833d00f9002e02a800b01fa013443a8059103e04365128a37017f591c3038ad88017013443a80fd00b2207c5128a372c8e183430585fb021a044408a8aaf0f0a234458b8a61145e231c5118cdd10ea011c5758387017e2f9c00588dc822b03f458d4111af760052086c10d00a9011e0298046821b03f4026887500b20432087c06d15bd043640f8a25146e042e27e964681fb03f4228804c81fb01340298047002a02c600880b081e31a4c00a40eb88722f9c10580fc817f0efc98d404d80aa2c8458b9707009a2084b838aaf144a288c51780bf146e3034463964724de4c8426c92bc817f0f0405f408db0ba2374078403d802a00f46d2405385ca0052004c785056200248c3805280270d441a6847d091d00264108a2d120a289451b87330f0a004c004811f062e048409282be8013288c60680eb00261e0c08588b11446303451588c309322d6c78b808d0011042e4108a2d120a19bc085403393ca00ca085d0a301e503d616886a081774f54014408381ea2892014c083090600fa011c66f079206b2010c0bb004200a4011801b803607a2084c3910c1a5f5a00ac0a7319e0052083c60115ad04061e7929081ff350c18b40fd9742004c0e9912f0e0101d603a877e81f71cac67b935481f3321401f83570306029412c40f786e200ba060c1052d7501ee04180390906301200ac015014d012e9e581fd1772081c06040038096000a000c00100f503d6025833481e7012cadc40b7809602da047c001011d03c602583e681df012c0c040eb8096319a073c04b0335037e02584aa8197) (ReplayFast.packedGroup 6 0x14007c001001e001c00887570fc20034c24847f144600b401186a3144a337451589ef131a230c4af801d014600ac062837f0052009ca20824504a20dec3dc80e90ee6128c4d8803480570004007800700221d5c3f0800d309211fc511802d00461a8c66e8a2b13de2634461801d0bf6009c014c02915d64d545624029801a2a245368af701d62b42013c5b10a7203e479e948d0fe20fa2011c007001a612423f8a25145a277c5118c0d12be000427e80c509820dfc0898b208023028c03380390162605c9d4810c801f0004008800f003716740648001001a028c87081111e3e017a007c00700620004008800d014643840718f1f03325aec00781050222523402d87fd039214141e540118146019c01c80b1187a605c01b824501ed001e027800710ea1d5c00880198a8e181c0008353103a034c70b8a2507360e6460a895f2442135c01388bb1332243c04f83f9006500460088ad8800f013c008800d0032001c575891515b2008c303801a80472b6440e8a25146e305406f8545144630340698b2101b209a4049925500de2c6c3ce8f168037000400580750bf6184402b8b090c9e00a414383cd03c23aba003c01100321d5c3f08ad9003620745128a37182a001c3039225012a0e6495f856080370044000803b000a2c8200cc00d0046245440f8a251446303451b8c1514c2004456c8001014601d408093d5007e13a400c86070a8e489488790c904d22c8426b829b11a22c6c06688dc803301d49ea80a3020200fc005801b006e040c1bc826509ca004c00c40238046004400080a300ea20745128c15146e2b64910922500ca0dfc0524023800200e400dc0a300ea04046428077007d00460278011162e008c575881d1456288c4f78c0d00361f8400080a300ea045c9c983d100a21b6c0e7808f0f1606ba00dcb170fc2013c0008b21172e3c240618b090c9e0d14014805700fa0122008c04f0036004458d401b9636003448a801b009e1d5c40f8a23004600ac016caed01222caa015c01b103e008c512895f146e013c00080bf0eae2c8403a8aeb0a9a199407d8119158a2c2400fd441003d008e02780218002028c03a800b1c6a038c377810b063e03c424b401b809e2c6c00ac001001a028c01d80bf00ce00e4058802f06ee022c1b8813e801b0154010801500360034034818b01ca057a010c01501da2c840008015004600ac07e8021005a00340398ad915d6437440e8665010500ae00d80010146036c01e4021800200ac00ac015001a016200ac00d0002028c0398015004201a49c983d1063e031c5c18f3d24e21bbcc1c403d8036000403080708043008400a800d00e600b400080a315d62c84020866508be0224057878b1e7a01a40564021802a00b400d800d10ea00845758ad9164220742a2845f144a288c51b8c0d012a034458d8785019a170200ac00d0036000405180db15b201cc016803d00820f4402880152a02008c01f404195b200b40598aeb1642199403680c3162d00f6026802d00360004575881d144a305405d85fb068e0d346c880b100ca0382016c01b0002028c03480b51faa04044b38c968027028c0398013048a028401689a48057008c006809b00e5008e1e780c68037000400d80fd1c69006e01e800d0056000400d83d11e6a37b40638f2880372c8400d803d15b250b4584401b819e0dfc020801b001a0164035401b8002006c01140418002033c058837f0112003406e8085008a01cc58480d30bf618042bc831b08420bf201ec00d0056000401e804100ba012c027405d820e003402c80b316422c2432a881d01e602dc08780d301de0f0c1ee878501e9010601e800d00b200040518ad91612184479680d306fe01a405a80a9021201040f781a91e3a2692020c04d001a016443a881d1446303459080010146010201ec0010146017401e402d8de21292006c0630019005601680148227142c00a41118a1a0052086c4f30029042e25e801482130a7c00a40fd88b6005202fc05f002903e638f801481e3445c00a40e195ce005206ecb0100290216042801481b7239400a40cf95fe0052065d73d002903267078014818f091c00a40bfb0f6005205ed799002902d69c7801481634b8c00a40ad93c20052045c08b00290226044801480a7014c0de40a586060052051c2d5002902861d18014810f0e9400a407d8382005203ac33d002901a619f8014809b0d2400a4043869a01ea006c00d00a9008600a83452f7500360218021001a1f840268071135a01a2038c015067e000416a80890b6a369457f89e1275209d4a20857b2246280c0274043809a008400687e10002010c030807080d302cc03a4061802a369457f8275074a03f2026c0010042013c01c80f906aa01a2021c04d0029008600687e10166010c4d6802100ea00340218023802a02244d6800105aa0cfc6d28aff13c24ea41bf80d30bf6013c2bc912314050086006804300422c844d680228043003400a808900020b5419f89e10042013a021cb21001a010c00a87e100020184038804d8e76116c02640718166521c03a4061802a0cfc00082d50112369457f89e106fe4b8c0d0806100fa17eca4380d28087003400a8001067e010c3919487041a01364ba83cf048d010e000801b00470014027401b802a02242dc98930aee0dc41b9841f005e44840e1837904ed)) (q (ReplayFast.packedGroup 4 0x2c00f8031072e004405e80a50116032c017841f017212d429a84e7100e15ac10a83e88023000c391800d0002028c0588087084614d40c687fd291a0f3c04c8011019602ac0604011800202c41bf84b50822139c3ba842f0bf60db45fb8316801f151c03f4009808602840518039065e010a001c00300a9001eb9780008007013c000972f0005001600080150021000e003800d3092207451788c71446337451589ef118600140018875008e298453e8b1716362bac5a987850f06082c5f3918716da2354a1881d31246014c81740058826000e027875700120064004800d000a29843ab8007309211fc5128a2312be003c5758b2119ba082c2a68c0d00020d4c0ec92650cca3b8c04983c3012e0be4001809d132612b4012860b01cd003e0028007001a612423f8a25145e231c51689df1446303451b8c790012006c007400996422c5c0028007001a29840098aeb103a288c6068a2518f228dc51689df145e231cc24800f0d4620745118c0d010228bc4638a2b1c3629f458d95a10011004e00680050002001c40e8a25144628b45178c79146e30344ef88c73092004c007c00d14c22c24590817d01ae4da403c800f01aa0334592400fa6ce0232002c757001e00640008039000a01ec00e834c8033006456c401d81420914c0b40059642) (q (ReplayFast.packedGroup 2 0x181c3ad910f244a003c1ef400d801601544108a25146e3054001800515b20c24ad8804f01fe1d5c006826915d642ec06f92bc801b000ca43823d00b200c400187230002028c03a810127aa005a002c00300b2104c002804e8017003448a4005800601640029487047a0084575854d000202fc39180a300ea) (ReplayFast.packedGroup 1 0x29c02a804f000e000c02c80550826002c0018055000a2b641848059001a013c4108a25146e305400087570012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h54 h58 h59 h64 h91 h105 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2908 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3821,Z977,Z977⟩,(R u1 Z1656 1),Z2332⟩,⟨⟨Z454,Z3257,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,Z2414⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨(R Z1317 u122 122),Z4136,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1988 71),(R Z2619 u59 59)⟩,⟨⟨Z769,Z3645,Z769,Z769⟩,(R u32 Z1482 32),(R (R Z2191 u44 44) u59 59),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z998,Z3854,Z998,Z998⟩,Z1724,Z2354⟩,⟨⟨(R u91 Z503 91),(R Z3312 u96 96),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1155 71),Z4061,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1851,Z2434⟩,⟨⟨(R u6 Z648 6),Z3489,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u91 Z1372 91) u123 123),(R (R Z4152 u50 50) u114 114),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,Z2028,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3696,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,Z2252,Z2818⟩⟩,⟨⟨⟨Z368,(R u57 Z3112 57),Z368,Z368⟩,⟨Z1035,Z3879,Z1035,Z1035⟩,(R Z1769 u3 3),Z2374⟩,⟨⟨(R Z552 u44 44),Z3333,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1214 u72 72) u96 96),Z4104,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R Z1900 u69 69),Z2471⟩,⟨⟨Z686,Z3524,Z686,Z686⟩,(R u91 Z1405 91),(R Z2062 u72 72),Z2682⟩,⟨⟨Z873,Z3737,Z873,Z873⟩,(R u32 Z1538 32),Z2268,Z2839⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),(R (R Z4025 u50 50) u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u67 67),Z2392⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,⟨(R u121 Z1260 121),Z4120,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3602,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1452,(R (R Z2138 u44 44) u58 58),(R u54 Z2707 54)⟩,⟨⟨(R u91 Z929 91),Z3763,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1593 32),Z2299,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2923 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z3826,Z982,Z982⟩,(R u65 Z1676 65),Z2336⟩,⟨⟨Z463,(R Z3262 u123 123),Z463,Z463⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,Z2419⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R Z1321 u122 122),(R (R Z4140 u50 50) u114 114),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1997 71),Z2624⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3653,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1486,(R (R Z2195 u44 44) u59 59),(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,(R (R Z1743 u66 66) u114 114),Z2359⟩,⟨⟨(R u91 Z510 91),(R Z3316 u96 96),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u32 Z1168 32),Z4080,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1869,Z2444⟩,⟨⟨Z656,Z3500,Z656,Z656⟩,⟨(R u32 Z1386 32),Z4156,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2038,Z2654⟩,⟨⟨(R u65 Z830 65),Z3710,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2256,Z2823⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z3122 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z3883,Z1043,Z1043⟩,Z1775,Z2379⟩,⟨⟨Z556,Z3341,Z556,Z556⟩,⟨(R u57 Z1225 57),Z4108,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1909 6),Z2477⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u57 Z2072 57),Z2692⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z3746,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1550,Z2272,Z2844⟩⟩,⟨⟨⟨Z425,Z3226,Z425,Z425⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4029,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1806,Z2396⟩,⟨⟨Z580,Z3408,Z580,Z580⟩,⟨Z1280,Z4124,Z1280,Z1280⟩,Z1958,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z730 71),Z3614,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2154,Z2739⟩,⟨⟨Z937,Z3784,Z937,Z937⟩,(R u32 Z1608 32),Z2304,Z2869⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z986,Z3830,Z986,Z986⟩,(R Z1687 u105 105),Z2341⟩,⟨⟨(R Z472 u66 66),Z3293,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4053,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1840,Z2424⟩,⟨⟨(R Z630 u69 69),Z3454,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1353 91),Z4144,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z2003 71),Z2632⟩,⟨⟨(R u1 Z795 1),Z3661,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2214,Z2809⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3100 u122 122) u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,Z1748,Z2363⟩,⟨⟨(R Z522 u67 67),Z3320,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u32 Z1181 32),Z4084,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1881,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3508,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1390,Z4160,Z1390,Z1390⟩,Z2045,Z2664⟩,⟨⟨(R u65 Z837 65),Z3716,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1528 u96 96),Z2260,Z2831⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u54 Z3166 54),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z4015,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1783,Z2383⟩,⟨⟨Z562,Z3372,Z562,Z562⟩,⟨(R Z1237 u27 27),Z4112,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1920 6),Z2483⟩,⟨⟨(R u7 Z703 7),Z3566,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1427 u96 96),(R u57 Z2080 57),(R Z2696 u114 114)⟩,⟨⟨Z902,Z3753,Z902,Z902⟩,(R u91 Z1573 91),Z2277,Z2849⟩⟩,⟨⟨⟨Z437,(R (R Z3233 u59 59) u64 64),Z437,Z437⟩,⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1824 u44 44),Z2404⟩,⟨⟨Z599,Z3415,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4128,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1968 7),(R u121 Z2532 121)⟩,⟨⟨(R u32 Z745 32),Z3619,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1468,(R (R Z2164 u105 105) u122 122),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z951,Z3791,Z951,Z951⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2323 u105 105) u125 125),Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z992,Z3837,Z992,Z992⟩,Z1704,Z2346⟩,⟨⟨Z481,Z3301,Z481,Z481⟩,⟨(R u71 Z1148 71),Z4057,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,Z2430⟩,⟨⟨(R u6 Z641 6),Z3470,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1362 91),(R (R Z4148 u50 50) u114 114),(R u91 Z1362 91),(R u91 Z1362 91)⟩,Z2016,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3670,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),(R Z2221 u123 123),Z2813⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3104 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1754,Z2368⟩,⟨⟨Z535,Z3325,Z535,Z535⟩,⟨Z1196,Z4088,Z1196,Z1196⟩,Z1889,Z2464⟩,⟨⟨(R u70 Z676 70),Z3517,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1394 32),Z4164,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2054,Z2678⟩,⟨⟨Z856,Z3722,Z856,Z856⟩,(R Z1533 u96 96),Z2264,Z2835⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3200,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z4021,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1794 u67 67),Z2387⟩,⟨⟨Z568,Z3378,Z568,Z568⟩,⟨(R u121 Z1252 121),(R (R Z4116 u50 50) u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u54 (R u6 Z1925 6) 54),Z2487⟩,⟨⟨(R u71 Z714 71),Z3589,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2117,(R u54 Z2701 54)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3759,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u91 Z1579 91),Z2285,Z2855⟩⟩,⟨⟨⟨(R Z446 u2 2),(R Z3237 u59 59),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,Z1828,Z2410⟩,⟨⟨(R Z606 u5 5),Z3424,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1301,Z4132,Z1301,Z1301⟩,(R u7 Z1976 7),Z2613⟩,⟨⟨Z752,Z3635,Z752,Z752⟩,(R Z1478 u125 125),(R (R Z2168 u105 105) u122 122),(R u54 Z2755 54)⟩,⟨⟨Z964,Z3811,Z964,Z964⟩,(R u1 Z1647 1),(R (R Z2328 u105 105) u125 125),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2909 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3823,Z978,Z978⟩,(R u1 Z1659 1),Z2333⟩,⟨⟨Z457,(R (R Z3258 u123 123) u125 125),Z457,Z457⟩,⟨(R u7 Z1122 7),Z4044,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1833,Z2415⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨(R Z1318 u122 122),Z4137,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1991 71),(R Z2620 u59 59)⟩,⟨⟨Z772,Z3649,Z772,Z772⟩,(R u32 Z1483 32),(R Z2192 u44 44),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z999,Z3858,Z999,Z999⟩,Z1730,Z2356⟩,⟨⟨Z504,(R Z3313 u96 96),Z504,Z504⟩,⟨(R u71 Z1156 71),Z4062,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2435⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4153,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R Z2033 u8 8),Z2647⟩,⟨⟨(R u65 Z824 65),Z3701,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2253,Z2819⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3116 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3880,Z1037,Z1037⟩,(R Z1772 u3 3),Z2376⟩,⟨⟨(R Z553 u44 44),Z3335,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1215 u72 72) u96 96),Z4105,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R Z1901 u69 69),Z2472⟩,⟨⟨(R u7 Z688 7),Z3539,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1409 91),(R Z2063 u72 72),Z2683⟩,⟨⟨Z876,Z3739,Z876,Z876⟩,(R u32 Z1543 32),Z2269,Z2840⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z3210 u118 118) u122 122),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4026,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1799,Z2393⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,⟨(R u121 Z1261 121),Z4121,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z726 71),Z3606,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1453,(R (R Z2140 u44 44) u58 58),Z2713⟩,⟨⟨Z931,Z3764,Z931,Z931⟩,(R u32 Z1595 32),Z2300,(R u54 Z2860 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2924 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z3827,Z983,Z983⟩,(R u65 Z1679 65),Z2337⟩,⟨⟨Z466,(R (R Z3263 u123 123) u125 125),Z466,Z466⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,Z2420⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨(R u91 Z1349 91),Z4141,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u71 Z1999 71),Z2626⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3654,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1487,Z2201,Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3097,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,(R (R Z1744 u66 66) u114 114),Z2360⟩,⟨⟨(R u91 Z512 91),Z3317,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u32 Z1172 32),Z4081,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1874 u5 5),Z2450⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1387 32),Z4157,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2040,Z2655⟩,⟨⟨(R u65 Z832 65),Z3712,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2257,Z2824⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3123 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3884,Z1045,Z1045⟩,Z1777,Z2380⟩,⟨⟨Z557,Z3351,Z557,Z557⟩,⟨(R u57 Z1226 57),Z4109,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1912 6),Z2478⟩,⟨⟨(R u7 Z697 7),Z3555,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u57 Z2074 57),Z2693⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z3749,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R Z1560 u27 27),Z2274,Z2845⟩⟩,⟨⟨⟨Z431,Z3227,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1811,Z2398⟩,⟨⟨Z590,Z3410,Z590,Z590⟩,⟨Z1283,(R (R Z4125 u50 50) u114 114),Z1283,Z1283⟩,(R u7 Z1962 7),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z732 71),Z3615,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,Z2156,Z2742⟩,⟨⟨(R u91 Z939 91),Z3786,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R u32 Z1609 32) u64 64),Z2306,(R u54 Z2875 54)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2928 57),Z161,Z161⟩,⟨Z987,Z3832,Z987,Z987⟩,Z1693,Z2342⟩,⟨⟨(R Z473 u66 66),Z3295,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,Z2425⟩,⟨⟨(R Z631 u69 69),Z3458,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u91 Z1354 91),Z4145,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u71 Z2004 71),Z2633⟩,⟨⟨(R u1 Z798 1),Z3663,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1492 32),(R (R Z2217 u105 105) u123 123),Z2810⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3101 u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,Z1749,Z2365⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨(R Z1186 u8 8),Z4085,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1883,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1391,Z4161,Z1391,Z1391⟩,Z2048,Z2665⟩,⟨⟨Z840,Z3718,Z840,Z840⟩,(R Z1529 u96 96),Z2261,Z2832⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u54 Z3167 54),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z4016,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1784,Z2384⟩,⟨⟨Z563,Z3373,Z563,Z563⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4113,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u54 (R u6 Z1921 6) 54),Z2484⟩,⟨⟨(R u7 Z704 7),Z3568,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u57 Z2081 57),(R Z2697 u114 114)⟩,⟨⟨Z905,Z3756,Z905,Z905⟩,Z1575,Z2280,Z2850⟩⟩,⟨⟨⟨Z440,(R (R Z3234 u59 59) u64 64),Z440,Z440⟩,⟨(R u70 Z1097 70),Z4036,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1825 u44 44),Z2406⟩,⟨⟨(R Z601 u5 5),Z3417,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4129,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1971 7),(R Z2537 u114 114)⟩,⟨⟨Z746,Z3620,Z746,Z746⟩,Z1471,(R Z2165 u105 105),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z954,Z3792,Z954,Z954⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2325 u105 105) u125 125),Z2892⟩⟩⟩,⟨⟨⟨⟨Z187,Z3052,Z187,Z187⟩,⟨Z993,Z3839,Z993,Z993⟩,(R (R Z1716 u2 2) u50 50),Z2348⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3302,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),Z4058,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,Z2431⟩,⟨⟨(R u6 Z642 6),Z3472,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1365 91),(R (R Z4149 u50 50) u114 114),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2019,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z809 1),Z3680,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1497 32),(R (R Z2222 u105 105) u123 123),Z2814⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3106 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3876,Z1031,Z1031⟩,Z1760,Z2369⟩,⟨⟨Z538,Z3327,Z538,Z538⟩,⟨Z1202,Z4089,Z1202,Z1202⟩,Z1890,Z2466⟩,⟨⟨(R u70 Z677 70),Z3519,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1395,Z4165,Z1395,Z1395⟩,(R Z2059 u72 72),Z2679⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z3724,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1534,Z2265,Z2836⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z4022,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1795 u67 67),Z2388⟩,⟨⟨Z569,Z3380,Z569,Z569⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4117,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1935 70),Z2488⟩,⟨⟨(R u71 Z717 71),Z3591,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1449,Z2124,(R u54 Z2703 54)⟩,⟨⟨Z925,Z3760,Z925,Z925⟩,(R Z1584 u96 96),Z2289,Z2856⟩⟩,⟨⟨⟨Z450,Z3245,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1829,Z2411⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨Z1303,(R (R Z4133 u50 50) u114 114),Z1303,Z1303⟩,(R u7 Z1977 7),(R Z2615 u59 59)⟩,⟨⟨(R u32 Z755 32),Z3641,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1479 u125 125),(R Z2169 u122 122),(R u54 Z2756 54)⟩,⟨⟨Z973,Z3816,Z973,Z973⟩,(R u1 Z1650 1),Z2329,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2910,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z3824,Z980,Z980⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z459,(R (R Z3259 u123 123) u125 125),Z459,Z459⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1834,Z2416⟩,⟨⟨Z618,Z3437,Z618,Z618⟩,⟨(R Z1319 u122 122),Z4138,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1993 71),Z2621⟩,⟨⟨Z778,Z3651,Z778,Z778⟩,(R u32 Z1484 32),(R (R Z2193 u44 44) u59 59),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,(R Z1741 u66 66),Z2357⟩,⟨⟨(R u91 Z506 91),(R Z3314 u96 96),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1158,Z4078,Z1158,Z1158⟩,Z1860,Z2437⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4154,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R Z2034 u8 8),Z2652⟩,⟨⟨(R u65 Z826 65),Z3707,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2254,Z2820⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3117 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3881,Z1039,Z1039⟩,Z1773,Z2377⟩,⟨⟨Z554,Z3337,Z554,Z554⟩,⟨Z1216,(R (R Z4106 u50 50) u114 114),Z1216,Z1216⟩,(R Z1902 u69 69),Z2473⟩,⟨⟨(R u7 Z691 7),Z3540,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1410 91),(R u57 Z2067 57),Z2690⟩,⟨⟨Z882,Z3742,Z882,Z882⟩,(R u32 Z1544 32),Z2270,Z2841⟩⟩,⟨⟨⟨Z421,Z3211,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4027,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,Z2394⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u70 Z1949 70),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z727 71),Z3610,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1454,(R (R Z2141 u44 44) u58 58),Z2726⟩,⟨⟨(R u91 Z933 91),Z3771,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u32 Z1599 32),Z2301,(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2925 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z3828,Z984,Z984⟩,(R u65 Z1682 65),Z2339⟩,⟨⟨(R Z468 u66 66),Z3291,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1838,Z2421⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1350 91),Z4142,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u71 Z2000 71),Z2627⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3656,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1488,Z2203,Z2807⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,(R (R Z1745 u66 66) u114 114),Z2361⟩,⟨⟨(R u91 Z516 91),Z3318,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u32 Z1174 32),Z4082,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1875 u5 5),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3505,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1388 32),Z4158,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2042,Z2656⟩,⟨⟨(R u65 Z834 65),Z3713,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2258,Z2829⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z3124 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z3885,Z1048,Z1048⟩,Z1778,Z2381⟩,⟨⟨Z559,Z3353,Z559,Z559⟩,⟨(R u57 Z1234 57),Z4110,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u54 (R u6 Z1915 6) 54),Z2480⟩,⟨⟨(R u7 Z700 7),Z3563,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u57 Z2076 57),(R Z2694 u114 114)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z3750,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u91 Z1571 91),Z2275,Z2846⟩⟩,⟨⟨⟨Z433,Z3231,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1820 u44 44),Z2399⟩,⟨⟨Z592,Z3412,Z592,Z592⟩,⟨Z1286,Z4126,Z1286,Z1286⟩,(R u7 Z1965 7),(R u121 Z2529 121)⟩,⟨⟨Z735,Z3616,Z735,Z735⟩,Z1462,Z2158,Z2745⟩,⟨⟨(R u91 Z942 91),Z3787,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R u32 Z1610 32) u64 64),Z2311,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z989,Z3833,Z989,Z989⟩,Z1695,Z2343⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4055,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1843,Z2427⟩,⟨⟨(R u6 Z635 6),Z3462,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1356 91),Z4146,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z2005,Z2636⟩,⟨⟨(R u1 Z802 1),Z3665,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),(R (R Z2219 u105 105) u123 123),Z2811⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3102 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,Z1751,Z2366⟩,⟨⟨Z528,Z3322,Z528,Z528⟩,⟨Z1190,Z4086,Z1190,Z1190⟩,Z1884,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1392 32),Z4162,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2049,Z2666⟩,⟨⟨Z845,Z3719,Z845,Z845⟩,(R Z1530 u96 96),Z2262,Z2833⟩⟩,⟨⟨⟨Z391,(R u54 Z3178 54),Z391,Z391⟩,⟨(R Z1056 u69 69),Z4018,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1786,Z2385⟩,⟨⟨Z565,Z3375,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4114,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1923 6),Z2485⟩,⟨⟨(R u7 Z706 7),Z3569,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1429,(R u57 Z2083 57),(R Z2699 u114 114)⟩,⟨⟨Z911,Z3757,Z911,Z911⟩,Z1576,Z2281,Z2853⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3235 u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2408⟩,⟨⟨(R Z602 u5 5),Z3418,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4130,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1973 7),Z2594⟩,⟨⟨(R u32 Z749 32),Z3632,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1476 u125 125),(R (R Z2166 u105 105) u122 122),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z957,Z3803,Z957,Z957⟩,Z1640,(R Z2326 u125 125),Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z994,Z3840,Z994,Z994⟩,(R (R Z1718 u2 2) u50 50),Z2351⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3304,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1152 71),Z4059,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1849,Z2432⟩,⟨⟨(R u6 Z644 6),Z3477,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u91 Z1370 91) u123 123),(R (R Z4150 u50 50) u114 114),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z2022,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z811 1),Z3689,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2250,Z2815⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3110 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3877,Z1032,Z1032⟩,Z1763,Z2371⟩,⟨⟨(R Z550 u44 44),Z3328,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1210 u72 72) u96 96),Z4102,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,Z1892,Z2467⟩,⟨⟨(R u70 Z679 70),Z3521,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1403 91),Z4166,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R Z2060 u72 72),Z2680⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z3733,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,(R u32 Z1536 32),Z2266,Z2837⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4023,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1796 u67 67),Z2389⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4118,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1938 70),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z720 71),Z3593,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1450,Z2126,(R u54 Z2704 54)⟩,⟨⟨(R u91 Z926 91),Z3761,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u32 Z1588 32),Z2297,Z2857⟩⟩,⟨⟨⟨Z451,Z3246,Z451,Z451⟩,⟨(R u7 Z1116 7),(R (R Z4041 u50 50) u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1830,Z2412⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨Z1307,Z4134,Z1307,Z1307⟩,(R u7 Z1978 7),(R Z2616 u59 59)⟩,⟨⟨(R u32 Z758 32),Z3642,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1480 u125 125),Z2170,(R u54 Z2757 54)⟩,⟨⟨Z975,Z3817,Z975,Z975⟩,(R u1 Z1653 1),Z2330,(R Z2906 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2911 u118 118),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z981,Z3825,Z981,Z981⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z460,(R (R Z3260 u123 123) u125 125),Z460,Z460⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1835,Z2418⟩,⟨⟨Z619,Z3439,Z619,Z619⟩,⟨(R Z1320 u122 122),Z4139,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1994 71),Z2623⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3652,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1485 32),(R (R Z2194 u44 44) u59 59),(R u54 (R Z2776 u50 50) 54)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3095,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,(R (R Z1742 u66 66) u114 114),Z2358⟩,⟨⟨Z507,(R Z3315 u96 96),Z507,Z507⟩,⟨Z1163,Z4079,Z1163,Z1163⟩,Z1866,Z2439⟩,⟨⟨(R u6 Z653 6),Z3498,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,(R Z2035 u8 8),Z2653⟩,⟨⟨(R u65 Z828 65),Z3708,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2255,Z2821⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z3118 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z3882,Z1041,Z1041⟩,Z1774,Z2378⟩,⟨⟨Z555,Z3339,Z555,Z555⟩,⟨(R u57 Z1223 57),Z4107,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1905,Z2475⟩,⟨⟨(R u7 Z694 7),Z3546,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1411 91),(R u57 Z2070 57),Z2691⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z3743,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1549,Z2271,Z2843⟩⟩,⟨⟨⟨Z424,Z3225,Z424,Z424⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4028,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1805,Z2395⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨Z1275,Z4123,Z1275,Z1275⟩,(R Z1952 u118 118),(R Z2511 u50 50)⟩,⟨⟨(R u71 Z729 71),Z3613,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R (R Z2143 u44 44) u58 58),Z2738⟩,⟨⟨(R u91 Z935 91),Z3773,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1601 32),Z2302,(R u54 Z2863 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2926 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z985,Z3829,Z985,Z985⟩,(R u65 Z1685 65),Z2340⟩,⟨⟨(R Z469 u66 66),Z3292,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1132,Z4052,Z1132,Z1132⟩,Z1839,Z2422⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1351 91),Z4143,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u71 Z2002 71),Z2630⟩,⟨⟨Z792,Z3658,Z792,Z792⟩,Z1490,Z2205,Z2808⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3099 u122 122) u123 123),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1005,Z3864,Z1005,Z1005⟩,Z1746,Z2362⟩,⟨⟨(R u91 Z519 91),Z3319,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u32 Z1178 32),(R (R Z4083 u50 50) u114 114),(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1880,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3506,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1389,Z4159,Z1389,Z1389⟩,Z2043,Z2657⟩,⟨⟨(R u65 Z835 65),Z3715,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2259,Z2830⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3158,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3886,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1780,Z2382⟩,⟨⟨Z561,Z3359,Z561,Z561⟩,⟨(R u57 Z1235 57),Z4111,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),Z2482⟩,⟨⟨(R u7 Z701 7),Z3564,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u57 Z2078 57),(R Z2695 u114 114)⟩,⟨⟨Z898,Z3752,Z898,Z898⟩,(R u91 Z1572 91),Z2276,Z2847⟩⟩,⟨⟨⟨Z434,(R (R Z3232 u59 59) u64 64),Z434,Z434⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1823 u44 44),Z2401⟩,⟨⟨Z596,Z3413,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4127,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1967 7),(R u121 Z2531 121)⟩,⟨⟨Z739,Z3618,Z739,Z739⟩,Z1466,Z2161,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R Z947 u67 67),Z3789,(R Z947 u67 67),(R Z947 u67 67)⟩,(R (R u32 Z1611 32) u64 64),Z2317,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u121 Z2943 121),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z990,Z3835,Z990,Z990⟩,Z1698,Z2345⟩,⟨⟨Z478,Z3298,Z478,Z478⟩,⟨(R u71 Z1146 71),(R (R Z4056 u50 50) u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1846,Z2429⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1360 91),(R (R Z4147 u50 50) u114 114),(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2011,Z2639⟩,⟨⟨(R u1 Z804 1),Z3666,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),(R (R Z2220 u105 105) u123 123),Z2812⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z3103 u123 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1752,Z2367⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨Z1193,Z4087,Z1193,Z1193⟩,Z1886,Z2462⟩,⟨⟨(R u70 Z674 70),Z3515,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1393 32),Z4163,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2051,Z2667⟩,⟨⟨Z847,Z3721,Z847,Z847⟩,(R Z1531 u96 96),Z2263,Z2834⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3181 u58 58) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z4020,Z1057,Z1057⟩,Z1789,Z2386⟩,⟨⟨Z567,Z3376,Z567,Z567⟩,⟨(R u121 Z1251 121),Z4115,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u54 (R u6 Z1924 6) 54),Z2486⟩,⟨⟨Z709,Z3570,Z709,Z709⟩,Z1433,Z2086,Z2700⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3758,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u91 Z1578 91),Z2283,Z2854⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3236 u59 59) u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1105 u118 118),Z4038,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1827,Z2409⟩,⟨⟨(R Z604 u5 5),Z3422,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1295 u58 58),Z4131,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),Z2600⟩,⟨⟨(R u32 Z751 32),Z3633,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1477 u125 125),(R (R Z2167 u105 105) u122 122),(R Z2752 u125 125)⟩,⟨⟨Z963,Z3810,Z963,Z963⟩,(R u1 Z1644 1),(R (R Z2327 u105 105) u125 125),Z2894⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3841,Z995,Z995⟩,Z1721,Z2353⟩,⟨⟨Z501,Z3307,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4060,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1850,Z2433⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u91 Z1371 91) u123 123),(R (R Z4151 u50 50) u114 114),(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z2025,(R Z2645 u123 123)⟩,⟨⟨Z814,Z3690,Z814,Z814⟩,Z1500,Z2251,Z2817⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z3111 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z3878,Z1034,Z1034⟩,(R Z1768 u3 3),Z2372⟩,⟨⟨(R Z551 u44 44),Z3331,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1213 u72 72) u96 96),Z4103,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,Z1895,Z2469⟩,⟨⟨Z682,Z3522,Z682,Z682⟩,⟨(R u91 Z1404 91),Z4167,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R Z2061 u72 72),Z2681⟩,⟨⟨Z872,Z3735,Z872,Z872⟩,(R u32 Z1537 32),Z2267,Z2838⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3207 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4024,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1797 u67 67),Z2390⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4119,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1940 70),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z721 71),Z3596,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1451,Z2135,(R u54 Z2706 54)⟩,⟨⟨Z928,Z3762,Z928,Z928⟩,(R u32 Z1590 32),Z2298,Z2858⟩⟩,⟨⟨⟨Z453,Z3247,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1831,Z2413⟩,⟨⟨Z612,Z3430,Z612,Z612⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,Z1979,(R Z2618 u59 59)⟩,⟨⟨(R Z761 u8 8),Z3644,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1481,Z2181,(R u54 Z2761 54)⟩,⟨⟨Z976,Z3818,Z976,Z976⟩,(R u1 Z1655 1),Z2331,(R Z2907 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
