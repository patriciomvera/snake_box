import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2438600 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (lf 4228243495) (lf 6376005711) (lf 7584129101)) (node (node (lf 88520954929301) (lf 1867876) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 104576584825608357357895706) (lf 1007715)) (node (node (lf 14966841503) (lf 136355146301546) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 14967070879) (lf 141304224686273)) (node (lf 95668787273890) (lf 6644359235) (lf 131407277777123) (lf 3391797))) (node (node (node (lf 13691617436) (lf 3506559) (lf 13691617436) (lf 13691617436)) (lf 62125695688745) (lf 1712209) (lf 61030076833871)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 68725987057755) (lf 8523849851)) (node (lf 1008894837821505688) (lf 35738356244527) (lf 141302345490641) (lf 3227907)) (node (lf 128104447402149) (lf 125908377247941) (lf 62129454243881) (lf 3547567))) (node (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328744) (lf 1744981) (lf 140203773485287)) (node (node (lf 1946378261) (lf 128657088397396) (lf 1946378261) (lf 1946378261)) (lf 105016045559987) (lf 121510733455517) (lf 140754468700348)) (node (lf 15235080355) (lf 1144019871287689390) (lf 7181492323) (lf 3260687)) (node (lf 102816082665643) (lf 860169) (lf 128108608659625) (lf 3514795))) (node (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 794709) (lf 7584161873)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 69825498701903) (lf 1153061708313116862)) (node (lf 125905692598437) (lf 106115691323553) (lf 7047258211) (lf 3309861)) (node (lf 401453) (lf 129207314768067) (lf 7181459499) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 100949364644900102929465414) (lf 8389435437)) (node (node (lf 88520954912905) (lf 2031736) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119913) (lf 122610379350171) (lf 679987)) (node (node (lf 35736342732825) (lf 138554572243056) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472885) (lf 17114587295) (lf 141303956119745)) (node (lf 1384489) (lf 15235326147) (lf 1071984270166999238) (lf 3277113))) (node (node (node (lf 148439304618014) (lf 1245208) (lf 148439304618014) (lf 148439304618014)) (lf 11216124835161333678124) (lf 7584096337) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 123158187999296) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 68725987057749) (lf 8523833451)) (node (lf 2885984291) (lf 69823350956063) (lf 141302345474209) (lf 3482023)) (node (lf 128105521225897) (lf 1026937276964839618) (lf 66528037642341) (lf 3162451))) (node (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 121510330671253) (lf 140203773485231)) (node (node (lf 4093878293) (lf 139652204838996) (lf 4093878293) (lf 4093878293)) (lf 105015911276715) (lf 139103322218709) (lf 69826438225983)) (node (lf 1351717) (lf 1144019321196232862) (lf 7181459491) (lf 3227925)) (node (lf 129205167038635) (lf 50033081278531) (lf 136905372803301) (lf 3391845))) (node (node (node (lf 810733705035423890) (lf 125356405981236) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608667668) (lf 696345) (lf 132507192074449)) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 12913153249393756454942) (lf 141304359002337)) (node (lf 1026915284316102818) (lf 141300197728441) (lf 125909316706469) (lf 3326247)) (node (lf 11611234469) (lf 1679437) (lf 129207851638955) (lf 3441009)))) (node (node (node (node (lf 2751668233) (lf 3473789) (lf 2751668233) (lf 2751668233)) (lf 12819226795) (lf 16040730831) (lf 62129856929895)) (node (node (lf 828750302635278484) (lf 116560715481146) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524816023577) (lf 999920078253801626) (lf 2039929)) (node (node (lf 10625756950164884652056) (lf 139654889193596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139100905971869) (lf 53332690051153) (lf 9482770506747171569856)) (node (lf 57727649128485) (lf 1017924579749298371) (lf 1071983720075411622) (lf 3522875))) (node (node (node (lf 13825851550) (lf 119856968712216) (lf 13825851550) (lf 13825851550)) (lf 106114751783081) (lf 131955422773452) (lf 140203907735787)) (node (node (lf 102815008776339) (lf 131954281152576) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 68725718556701) (lf 8255266875)) (node (lf 6644129827) (lf 106115691405487) (lf 9445746397716005126304) (lf 3195149)) (node (lf 8560118005452542083208) (lf 6912860231) (lf 66527500738601) (lf 3359067))) (node (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 120960574849172) (lf 9372026984762366017710)) (node (node (lf 10537361557) (lf 128657491050586) (lf 10537361557) (lf 10537361557)) (lf 855787295844221098) (lf 139103053717709) (lf 14093884496544365527102)) (node (lf 55528894308389) (lf 11806208975238511067168) (lf 15369789635) (lf 3195163)) (node (lf 129205167022243) (lf 120410416455883) (lf 1117024664621465828) (lf 3408231))) (node (node (node (lf 10268893331) (lf 136351522422836) (lf 10268893331) (lf 10268893331)) (lf 101716973625493) (lf 8120967193) (lf 141303419314353)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 123710025195679) (lf 141304358969537)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 125909249589412) (lf 3195179)) (node (lf 12684992677) (lf 13758980293) (lf 129207784521898) (lf 3359091)))) (node (node (node (node (lf 147339658756124) (lf 3383707) (lf 147339658756124) (lf 147339658756124)) (lf 16040583343) (lf 14966972615) (lf 62129856897071)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 122060489179290) (lf 140754200363192)) (node (lf 106113677893785) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3162371)) (node (lf 89464347826477860678582280) (lf 6778691653) (lf 7047274597) (lf 3375425))) (node (node (node (lf 5570256915) (lf 128653061865496) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 5704933395) (lf 132507192058063)) (node (node (lf 837756402579759250) (lf 119860995244116) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576050203) (lf 139103322218715) (lf 1711436586065559612)) (node (lf 12013838499) (lf 140200686117023) (lf 6913040483) (lf 3326221)) (node (lf 58827831861283) (lf 15503843527) (lf 7584161833) (lf 3211615))) (node (node (node (lf 99516071190675) (lf 136350717116456) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 1818774) (lf 9372022478413690945710)) (node (node (lf 14832378013) (lf 139652607492186) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 9298154428528259072156) (lf 140203773386943)) (node (lf 99517413499043) (lf 141300197744829) (lf 15504007331) (lf 3277089)) (node (lf 1053944579064422562) (lf 129207314784459) (lf 1117024664621465768) (lf 3178861))) (node (node (node (lf 1253401) (lf 1572928) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 51133398278171) (lf 1153054011731804336)) (node (node (lf 12819095707) (lf 136354877866086) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 140202833862863) (lf 141304224751857)) (node (lf 96218610196643) (lf 1597507) (lf 13208364209916567371846) (lf 3211569)) (node (lf 7449485359) (lf 14832738501) (lf 8389484645) (lf 3375481))))) (node (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (lf 7449468967) (lf 7449731147) (lf 8389533773)) (node (node (lf 101715094462613) (lf 1884262) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542169) (lf 104576584816600607743361050) (lf 1007667)) (node (node (lf 8191210140627843104918) (lf 138554169589866) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 140202699612367) (lf 141304224555201)) (node (lf 126455112851618) (lf 6644392003) (lf 128108608643271) (lf 3424565))) (node (node (node (lf 385055) (lf 3539327) (lf 385055) (lf 385055)) (lf 35737416605737) (lf 7583965263) (lf 61030076833839)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 68725718605909) (lf 8389615723)) (node (lf 1008911880453079196) (lf 35738356244511) (lf 141302345490593) (lf 3326211)) (node (lf 101716705222823) (lf 116561924366530) (lf 8121032807) (lf 3195211))) (node (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 1080969475564880044) (lf 51132995624981) (lf 131407411994831)) (node (node (lf 6241361947) (lf 131955623329876) (lf 6241361947) (lf 6241361947)) (lf 105016045559963) (lf 139103053766861) (lf 16980345020)) (node (lf 12013887651) (lf 1144019871287689374) (lf 6913024067) (lf 3293455)) (node (lf 129204361732267) (lf 1663051) (lf 136905372803303) (lf 3162467))) (node (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782356) (lf 8120967253) (lf 7583965233)) (node (node (lf 2214846491) (lf 136354475212896) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 69825498701855) (lf 140203706269886)) (node (lf 125906229469349) (lf 141300197744817) (lf 6778806309) (lf 3211559)) (node (lf 368677) (lf 981897982156300482) (lf 61030076801067) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 14027448523) (lf 13429734147099646853164)) (node (node (lf 101715631349909) (lf 2064508) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 121510733373595) (lf 1666398938913718322)) (node (node (lf 53330676293661) (lf 139654083887216) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 9371954918371161129118) (lf 141303419248833)) (node (lf 26940786663461) (lf 13624729795) (lf 1071984270166999206) (lf 3359035))) (node (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 132506252353743) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 125357211287616) (lf 102814874558611) (lf 102814874558611)) (lf 864792845361676440) (lf 68725987057741) (lf 8523833435)) (node (lf 6644080675) (lf 69823216705583) (lf 1153045214564942032) (lf 3547567)) (node (lf 6789194545579406164104) (lf 125358554316997) (lf 7584161893) (lf 3227987))) (node (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 14765695172) (lf 140203773452495)) (node (node (lf 6241361941) (lf 123159932829786) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 123709890928797) (lf 1720444884832075870)) (node (lf 29139809902627) (lf 1581121) (lf 106993846205060452603936802) (lf 3277077)) (node (lf 102816082649251) (lf 58829979639883) (lf 132506789388457) (lf 3424613))) (node (node (node (lf 954848893111279762) (lf 126455917625396) (lf 954848893111279762) (lf 954848893111279762)) (lf 103915996995733) (lf 8120868889) (lf 132507192074417)) (node (node (lf 6375596059) (lf 128658162139236) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 15101321435) (lf 141304359002305)) (node (lf 1026919682362613922) (lf 106115557105825) (lf 128108474179749) (lf 3424553)) (node (lf 12684992683) (lf 5436448843) (lf 130857656139978) (lf 3457393)))) (node (node (node (node (lf 1245321) (lf 3506557) (lf 1245321) (lf 1245321)) (lf 16040452267) (lf 13893198023) (lf 69826572574827)) (node (node (lf 828746454143238280) (lf 119859250413626) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 122060556427418) (lf 206716307046456)) (node (lf 106113677910169) (lf 7084401006900703232156) (lf 6510338081) (lf 9482770506746634698944)) (node (lf 57728185999397) (lf 1613893) (lf 1908841) (lf 3211583))) (node (node (node (lf 1204243) (lf 123155503644696) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 131956429430988) (lf 132507192090831)) (node (node (lf 120407194820755) (lf 136352327729216) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120665752) (lf 105180088500219139439820828) (lf 8255135803)) (node (lf 87650737709102135901454371) (lf 106115691405471) (lf 1153045214564843680) (lf 3244301)) (node (lf 8560118009301034107016) (lf 13893165251) (lf 7047258153) (lf 3391835))) (node (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 120960574849172) (lf 8855513644349823500462)) (node (node (lf 12684861595) (lf 131956025983066) (lf 12684861595) (lf 12684861595)) (lf 855787295844221082) (lf 139103053717661) (lf 141304358887647)) (node (lf 10773348923201055662114) (lf 11806208974138999439392) (lf 15369789603) (lf 3244315)) (node (lf 837765199746654370) (lf 129206509478091) (lf 9150666052579048063144) (lf 3424615))) (node (node (node (lf 10671562903) (lf 138550545711156) (lf 10671562903) (lf 10671562903)) (lf 103915996881045) (lf 991257) (lf 132506789224625)) (node (node (lf 12819112095) (lf 139653278580836) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 15101321423) (lf 141304358904033)) (node (lf 56628003266595) (lf 9445602264933595480224) (lf 127558718357668) (lf 3244331)) (node (lf 846773498580123812) (lf 14832738507) (lf 1071985919098699946) (lf 3391859)))) (node (node (node (node (lf 1417373) (lf 3408255) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 16040714439) (lf 69826572574799)) (node (node (lf 50031738724379) (lf 128655343566906) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 1810525) (lf 17181909176)) (node (lf 123708011454621) (lf 9298010295745849426076) (lf 123710025212113) (lf 3187075)) (node (lf 89464347826477860678565896) (lf 117111747289283) (lf 57731273498665) (lf 3408193))) (node (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 6107586627) (lf 132507192058031)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 141304224522429)) (node (lf 15235063971) (lf 140200551866543) (lf 7181475939) (lf 3162383)) (node (lf 10994736874783114616866) (lf 126457663250626) (lf 8121032745) (lf 3318163))) (node (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 837768498751226002) (lf 1622166) (lf 1974385)) (node (node (lf 12684861589) (lf 125359358771296) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 9298167940976408625308) (lf 140754603065566)) (node (lf 125905692565667) (lf 106115691389105) (lf 15772442819) (lf 3293473)) (node (lf 1417261) (lf 120410416439491) (lf 1117024664621449384) (lf 3309933))) (node (node (node (lf 2214797333) (lf 1736788) (lf 2214797333) (lf 2214797333)) (lf 846776247694688404) (lf 52232909905947) (lf 1085498367650955440)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 140202833862815) (lf 141304224751841)) (node (lf 127004935774371) (lf 5033730115) (lf 13208364209916567371814) (lf 3260721)) (node (lf 3154468903) (lf 1695823) (lf 8389484621) (lf 3408249))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (lf 7449600047) (lf 6375989319) (lf 8389533741)) (node (node (lf 88520954929289) (lf 1917034) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023605) (lf 104576584825607806998102042) (lf 811091)) (node (node (lf 1318945) (lf 139653681234026) (lf 1318945) (lf 1318945)) (lf 106115557138605) (lf 140202699612319) (lf 141303956250849)) (node (lf 126455515512999) (lf 13356277955) (lf 131407277777095) (lf 3473717))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 62126769446953) (lf 62128917192783) (lf 69826438324303)) (node (node (lf 87421711769747) (lf 116561118134336) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 68725718605901) (lf 8389615707)) (node (lf 1335331) (lf 69823350956091) (lf 141302345474257) (lf 3350935)) (node (lf 128105521160359) (lf 125358017388738) (lf 66527500754985) (lf 3342667))) (node (node (node (lf 12013756563) (lf 1376296) (lf 12013756563) (lf 12013756563)) (lf 1080969475564880040) (lf 6241820693) (lf 131407411994799)) (node (node (lf 2214830101) (lf 136353669906516) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 139103053766813) (lf 140754468700348)) (node (lf 15235113123) (lf 9371810785588751483038) (lf 6913024035) (lf 3326223)) (node (lf 102815948431523) (lf 50032947060803) (lf 132506789404841) (lf 3309923))) (node (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 11363446580124630417428) (lf 6510256153) (lf 13577312605488242360368)) (node (node (lf 4228128799) (lf 138553498501216) (lf 4228128799) (lf 4228128799)) (lf 68723570860085) (lf 69825364451407) (lf 141304359002361)) (node (lf 125906229502117) (lf 141300197744801) (lf 13134550210374361710628) (lf 3227943)) (node (lf 499757) (lf 1053955576194228418) (lf 109412288176132714901618730) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 14027448519) (lf 13429788190295175299116)) (node (node (lf 6789122479188201341064) (lf 2080894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953443865) (lf 122610245001371) (lf 1859763)) (node (node (lf 53330676293657) (lf 138555109113976) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 1843297) (lf 9482770506747171700960)) (node (lf 31338833174565) (lf 15235342531) (lf 1044962122311188646) (lf 3391803))) (node (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 132506252353741) (lf 110620845065368920025317422)) (node (node (lf 120407060603027) (lf 126456722931776) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120764072) (lf 68725987057693) (lf 8523833403)) (node (lf 2886000675) (lf 69823216705567) (lf 1013431976714698912) (lf 3383707)) (node (lf 8560118009301034123428) (lf 1630279) (lf 62129454227497) (lf 3277139))) (node (node (node (lf 46732801122323) (lf 119858042454056) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14765695124) (lf 140203773452463)) (node (node (lf 6241624093) (lf 125358956118106) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 139103322218701) (lf 1720444884832075838)) (node (lf 55528894275619) (lf 11806208975238779568176) (lf 15504023779) (lf 3293461)) (node (lf 129204361715875) (lf 58829979607107) (lf 136904835899561) (lf 3457381))) (node (node (node (lf 954862087519248530) (lf 128654940913716) (lf 954862087519248530) (lf 954862087519248530)) (lf 99517816152213) (lf 991329) (lf 141303419363537)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (lf 68723839311901) (lf 123710025195727) (lf 141304358969585)) (node (lf 1026919682631049378) (lf 7121298999747529801888) (lf 127558718603460) (lf 3457321)) (node (lf 11879686309) (lf 761933) (lf 130857656139946) (lf 3482023)))) (node (node (node (node (lf 1376393) (lf 3539325) (lf 1376393) (lf 1376393)) (lf 12819226791) (lf 14966972619) (lf 69826572574823)) (node (node (lf 828750302635278472) (lf 123157785346106) (lf 828750302635278472) (lf 828750302635278472)) (lf 11511308769138242289688) (lf 999920078253801626) (lf 141303956185273)) (node (lf 123705863954585) (lf 9298023808194401697964) (lf 6510321745) (lf 9482770504547611443392)) (node (lf 89462576903014139050622984) (lf 6778560579) (lf 62129454243941) (lf 3277119))) (node (node (node (lf 1812111379) (lf 125354526933016) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 6107603027) (lf 132507192090799)) (node (node (lf 120409073901723) (lf 138551351017536) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 123709890978005) (lf 2072701)) (node (lf 11208532131) (lf 140200686117051) (lf 1153045214430625952) (lf 3260685)) (node (lf 1400875) (lf 127007486173379) (lf 8121098345) (lf 3277149))) (node (node (node (lf 10182981046451145187346) (lf 128654135607336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170899) (lf 14966907031) (lf 9372026984762365821102)) (node (node (lf 14832345243) (lf 136354072559706) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 8265136760400524181660) (lf 141304358887615)) (node (lf 99517145063587) (lf 106115691421881) (lf 15772475619) (lf 3277083)) (node (lf 1053937981860438178) (lf 120410282221763) (lf 1080992019110461608) (lf 3457383))) (node (node (node (lf 10671546515) (lf 139650057355316) (lf 10671546515) (lf 10671546515)) (lf 846777897163571364) (lf 1794139) (lf 141303419117745)) (node (node (lf 14966595743) (lf 128658296356966) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 17114603743) (lf 141304358904001)) (node (lf 1324083581899038754) (lf 9445602264933327044768) (lf 1892455) (lf 3260715)) (node (lf 3288719403) (lf 14027432133) (lf 7584178277) (lf 3424627)))) (node (node (node (node (lf 1679517) (lf 3441023) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 16040845519) (lf 69826572574767)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 53332555817045) (lf 16712007864)) (node (lf 123708011454617) (lf 9298023808193998979228) (lf 141302345490653) (lf 3195139)) (node (lf 97318121824421) (lf 125907840311491) (lf 66528037642343) (lf 3440961))) (node (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 6107586579) (lf 140203907735759)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 121510733455565) (lf 17181941980)) (node (lf 11476983971) (lf 140200551866527) (lf 6778806339) (lf 3211535)) (node (lf 10994736881380318609451) (lf 663623) (lf 132506789404901) (lf 3342687))) (node (node (node (lf 117108525670547) (lf 139649252048936) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 14899789974) (lf 7584211049)) (node (node (lf 14832345237) (lf 126458870415456) (lf 14832345237) (lf 14832345237)) (lf 35738222026805) (lf 1826911) (lf 140754603065534)) (node (lf 125906229436579) (lf 106115691389089) (lf 15772442787) (lf 3359011)) (node (lf 3020251173) (lf 129206509461699) (lf 1925227) (lf 3342701))) (node (node (node (lf 1677893641) (lf 1785946) (lf 1677893641) (lf 1677893641)) (lf 846777897163456660) (lf 104576584825608357357961290) (lf 1153054011731607728)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 14967070927) (lf 141304224751809)) (node (lf 127005338443943) (lf 5570601027) (lf 13208337187768711561254) (lf 3309873)) (node (lf 4228243499) (lf 5436465227) (lf 8389484589) (lf 3424633))))) (node (node (node (node (node (lf 141841429446674) (lf 3219847) (lf 141841429446674) (lf 141841429446674)) (lf 11879702699) (lf 7449862223) (lf 8389435469)) (node (node (lf 101715631349911) (lf 1966192) (lf 101715631349911) (lf 101715631349911)) (lf 31339638497305) (lf 122610379350219) (lf 811059)) (node (node (lf 53330676293663) (lf 136355548954736) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 17114587343) (lf 141303956250817)) (node (lf 126455515504802) (lf 13624713411) (lf 127008828350631) (lf 3522869))) (node (node (node (lf 647215) (lf 98966247473176) (lf 647215) (lf 647215)) (lf 11216124826914795126824) (lf 62128917192781) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 119859653066816) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 68725718605853) (lf 8389615675)) (node (lf 2617548835) (lf 69823350956079) (lf 123709890896033) (lf 3449251)) (node (lf 128105521160357) (lf 125358554259650) (lf 7047274537) (lf 3457359))) (node (node (node (lf 801725406134829203) (lf 102265856147496) (lf 801725406134829203) (lf 801725406134829203)) (lf 1466419) (lf 12544200348022960848916) (lf 140203773485263)) (node (node (lf 6241394717) (lf 138552693194836) (lf 6241394717) (lf 6241394717)) (lf 103916399583387) (lf 123709890928845) (lf 2089087)) (node (lf 8338730055520019054755) (lf 1144019871287591070) (lf 7181459523) (lf 3178773)) (node (lf 129204227498147) (lf 58829979623499) (lf 136904835915945) (lf 3342691))) (node (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 11363464594523139899412) (lf 991317) (lf 141303419363561)) (node (node (lf 6375612447) (lf 139653010145376) (lf 6375612447) (lf 6375612447)) (lf 68723570860077) (lf 69825364451359) (lf 141304359002353)) (node (lf 810742502202319010) (lf 106115557171361) (lf 128108474425541) (lf 3309863)) (node (lf 11879686315) (lf 1053962173398221003) (lf 131407411765419) (lf 3408241)))) (node (node (node (node (lf 13020446866) (lf 3441021) (lf 13020446866) (lf 13020446866)) (lf 11745452199) (lf 14966989007) (lf 1957999)) (node (node (lf 720660063086346376) (lf 105565599039546) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023593) (lf 122060556427466) (lf 1851570)) (node (node (lf 10625612834976808796184) (lf 139654620758136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139100905971885) (lf 6510338141) (lf 9482770506747171700928)) (node (lf 31339370061861) (lf 15235375299) (lf 1071984270166769830) (lf 3440955))) (node (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 123159329751244) (lf 132507192090855)) (node (node (lf 120409073885339) (lf 128655746220096) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764056) (lf 68725718556749) (lf 8255266907)) (node (lf 6644097059) (lf 11732417495893935505438) (lf 1153045214564941984) (lf 3178765)) (node (lf 8560081976655523119240) (lf 6912794691) (lf 8121032805) (lf 3424597))) (node (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 14295793812) (lf 9372026984762366017742)) (node (node (lf 10805813403) (lf 126458467762266) (lf 10805813403) (lf 10805813403)) (lf 102816351084699) (lf 139103322218653) (lf 1720444884831944766)) (node (lf 29140078370853) (lf 11806208975238779568160) (lf 15772459235) (lf 3162395)) (node (lf 129205167055019) (lf 12175328513094859710530) (lf 136905372803241) (lf 3359079))) (node (node (node (lf 954862087519273109) (lf 131953475846196) (lf 954862087519273109) (lf 954862087519273109)) (lf 103916265447573) (lf 794649) (lf 141303419314385)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 140202833862875) (lf 141304358969569)) (node (lf 56627600613411) (lf 9445602264933595545776) (lf 127558718603428) (lf 3162411)) (node (lf 12685025453) (lf 14027432139) (lf 130857655943338) (lf 3539313)))) (node (node (node (node (lf 368669) (lf 3359103) (lf 368669) (lf 368669)) (lf 16040452263) (lf 16040714443) (lf 62129856897103)) (node (node (lf 828750302635262088) (lf 125356808634426) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288703145) (lf 120960977551514) (lf 17181909224)) (node (lf 123708011454623) (lf 9298023808194401697948) (lf 6510321697) (lf 9482761497348356702400)) (node (lf 89464347826477860678582308) (lf 55531042021443) (lf 66527500755045) (lf 3350935))) (node (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (lf 106114751766697) (lf 5704933443) (lf 140203907735783)) (node (node (lf 120409073868947) (lf 139650862661696) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399003) (lf 123709890977997) (lf 8389369917)) (node (lf 11476967587) (lf 140200686117039) (lf 1859683) (lf 3293453)) (node (lf 58827831877675) (lf 15503777987) (lf 66528037642281) (lf 3342685))) (node (node (node (lf 86321931657363) (lf 131952670539816) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 1818822) (lf 9372026984762097385646)) (node (node (lf 10805813397) (lf 138553095848026) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 9298167940976811278492) (lf 141304358756543)) (node (lf 125905424130211) (lf 106115691421873) (lf 15504007363) (lf 3211553)) (node (lf 1053944578930204834) (lf 129206375243971) (lf 1117020816129425576) (lf 3391851))) (node (node (node (lf 86871620378770) (lf 1523770) (lf 86871620378770) (lf 86871620378770)) (lf 846777897163571348) (lf 52233044189211) (lf 1153054011731804368)) (node (node (lf 10671579287) (lf 131956831289446) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 15101321375) (lf 141304358772929)) (node (lf 1324114368627269666) (lf 9445602263833815416992) (lf 61029808365607) (lf 3309867)) (node (lf 4228259887) (lf 14832771277) (lf 8389533803) (lf 3252619)))) (node (node (node (node (lf 1679533) (lf 3473791) (lf 1679533) (lf 1679533)) (lf 35737416622121) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 53332555817037) (lf 140754200363192)) (node (lf 864779649745649816) (lf 1564735) (lf 123710025212065) (lf 3219847)) (node (lf 101716168335525) (lf 125908377182403) (lf 7584161895) (lf 3522881))) (node (node (node (lf 12013707411) (lf 138548666662936) (lf 12013707411) (lf 12013707411)) (lf 864788446912544936) (lf 12470404363979179180050) (lf 140203907735727)) (node (node (lf 2214830107) (lf 126458065109076) (lf 2214830107) (lf 2214830107)) (lf 94905178115550791936065562) (lf 139103053766869) (lf 17181941948)) (node (lf 12013854883) (lf 864796144299262110) (lf 6778806307) (lf 3244303)) (node (lf 96218878664867) (lf 5436399625) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (lf 29140480991253) (lf 14899789974) (lf 7584210993)) (node (node (lf 14832607389) (lf 128657893703776) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 69825498701915) (lf 140754602934462)) (node (lf 99517413531813) (lf 141300197744825) (lf 1876069) (lf 3227941)) (node (lf 368683) (lf 129207314800843) (lf 7181459531) (lf 3162479))) (node (node (node (lf 3825410069) (lf 1835104) (lf 3825410069) (lf 3825410069)) (lf 1515577) (lf 104576584825608357357961242) (lf 1153054011328954544)) (node (node (lf 14966579351) (lf 131957099724906) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 17114587355) (lf 141304224686305)) (node (lf 127005338427555) (lf 5570617411) (lf 13208364209916567142438) (lf 3375413)) (node (lf 7449468971) (lf 5436465223) (lf 8389533797) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2438600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x266c2be4ad991360b7c4574ad78fe61a2a56ac1570add2b2637689ec8dcf1b9c3768ac9158f2b1c569c63f06761b72373c5070dcd2b263768ac90c7a18fc01885090dbe2b4607e8458959717242b94ac98dda1b7436d85070a122b2427a8acb067e2b3e105867c959b092443b4acb885e0fdc35e4ac9866e00c2563c03112da142436f4ac58a7214ec47a473b900a1cea561c38707c92b0637186db066a1c5a3efc8050fbd2afe1248260957b1b9436d4abb83a217c255cc62f0cf51ebe3ff87ae956f0f842f547cb8ffe1f2a55ac6f10d352ace38389ec95630aac34e4aaf8e0e27a22f4c5e909312ab62e4869c9557199c2f54aa98a9e15b2553c7d50af12a9635486cc954717a416c4aa182c606aa54fc04501712a764cf86ca95372a5436749f584b61a3a2cac59513ea29943674a9982f6162a4e3c76d138e1a4a54bc5bf0b152a564cf8692952704e42b84a9180821162547c81f0cca1fae3f687ea951b09543474a8b864a1b32544c5c10ad91cfe39f80288f8315342de856c8f7f1f043df4a878a9e2a16128868e94af002c05b8a5695070f8424c82cf12752a0634685ea94ff16fc53ec54d0add29ee35382e50d711db6353876c94f3183c33e4817902e20643f24a7784a20b4a53ac065012d29ce51086b894e318442a0857894df1a3c0a185f092ff15744bf4a6d863e1b724a5c049129529ae50e826094d3183c36e4a6780be09ea159c2ad00ca0aca52dc6a914b5299640e87d38ffe1f4a531c5550bd529862a6868e94bf0b6c35c4a5d82a209a252dc6130d95296616d86c294af0f9424c49bf864a26fa3cfc823069e1cae395879e94ab187c2bc49578c3e15ea38fc4bf0d791c76403871c872f1c7c1cb8956928b25140144a53809e098a397c28504920b74130471b8e5e006238cc71b0e311f8e17586b8879b014413141b9805218b43a187bb0fc506de0db81b908fe11f404d809f079a0f1c49b46d1864a1b4218bc38707e20ea218ac31700360c52528c701149f1afc4e589aa949b10b433f4a4b808601da4d5c30d135529261fa856c948f18ec0bf858a948b291426686bc948b1af435f84cf1355290e4c183e294831b6c36f833912f128b61dc8a2c947f0fe41d14a3d801a0edc2c4858d0c76060251dc3f9075128de51b85b90b56214251bca3711d928e635e86bf0616254a51bc5b310ad16662cc85b310a528d607880fd06e5254e262895294670c2413b4a0b89e614aa4bec63b12f91e1e3c38a0b0d2528c60ab8a2f8aa615ba516c6390b1128ae2a6856c94530e7c2b64a2785421a6a512c27f0d35288e13f869c944326744044a1f8c2a26b250ec2db0d7d286e17589968f2b00a419787410fc21e5250cc30f0d7d285e2a7868e942b12fc3614a1382c6172c508c54f0add283e14b89e2936b0a5c4da4a0d89921af2505c72b1005282612882f304e91d1614b823d06d91c9601487250e89281e17282bc940b1a342f64a03870a0eea500c6290d9527fe17f86c293fb02dc16c476b8ffe1daa4fdc9270d7127e622782710ae527de01083a10ae1249e493878293eb185429c857893e7192c36d49f1842a00c24f7c5c90d2d27b62e1869693d71e043cd49e985361a6a3c0c80d0f01268627584588f9320343e447fd924618544d047278e4e1ff23a7c8050e9d279e36784070d99279601480a30e7a1d4640387508e5b1dfc39688170d9d278e11e837493c30bfc16949df8cbe0d324eec6ff0d79276e1d080208edb0b7c35c47298e521db24ecc6e90d79275e345877f10321fc24eac4fd07be12624e9c4eb0925274617c86be939f0e6c22549cd8efe1cb440b86ca9397134435e49c98d72271e3fd880b901a202a4e2c7090d2d270e27b845893831bb434b49bf89be1b3a4dec4f508b126ee280845e93730bfc35f49b782c615ba4dac23d06ed26ce16e82ba936312d424949af8e561e1a4d6c72d102e1b324d5c30b004126a63fd880d0f0209924d3c6fd0d35269614f869c93471f343c249a18d9a267e3fc899d9032205a4cdc7cf0ff1266627f845e932f128435c43b1876215e23b2c7f70ec9265615d878b8e5a1e2a4c9c5bf0d2d264614d87070d31263e2a0868a92cf259c3c0498d8b86262e382869693131d543bac7e10ee9261e12482e504c11f3e40c87ce930b0e642b2498387e61af24bcc41b12f12606326841b006125fe0e885f292fb18e4018497b8c5e17ca4bcc219006125de4b686e292eb184446e4973858a124a4b8c553001d25be0e082d492db0cf44b5c33b006125a62a9868e8dcf18f437386da92cf20343fd47d58fda1f524b2c2cd0931258e19e85090dc52586007895f816e124a3e6c7290f992576282895b8a0600c24acc5550d1d255e38e800692ab15c42b685cd02cd254e261802086070c0c4a8c3010041253e12b894d84b2003a4a5c393089d25261ec8020928f19243238030928b1cf44a1c01912831c7c398493f842e00c249ec5f511bd1c6638c80069277156c1f085f0927315740074937800e006438c88050e5d24d618086c292670f7c498c503091d24be1ed8390925b001c014871d100e1cf2495c73d005124a62ff88e0924f1c9c407492587120e1c2f549238b3a1a4a490c5b50d25247e1cf85708b5316a4349491d80ca113a48dc28510f1246643c8917851e211248ac879050a217a489c0d10041) (ReplayFast.packedGroup 6 0xa041a68191157d2d6e5ad85a517652e562ba86cf0d962e54192861f14a22e925e0c2dd064a21645d7828112020d3455f818b12ad2ee65b78692974b2ebc457485d96ee2f045dc832505ba1b3c40e88230f061c9c395885d0a9a2e94142872f0d260d340c88b5a974b0b7442c82811749217616e88f910a62174142872f178f06441a64bc58a9a28b42b68bc3074219fc4d5823b15b61b125e1ca49085d2f065bb859317720c9416e86cf103a208c393872b10ba16f45d98bbf90b22e844834bbd844a0d325dcc46d17152ece349828916b5217647c885305121a4a3e7c2e1029e0982093c88b0d2e16fc2e485930d36049c26e8457075a2ec4473885d121623f45d78429120a150430885790f9e1f945a18665054e089445b4bb190fa137c43f4baf97660fee56d86bc824f1a5c2df85c90b262ddc09388751086219c437886b172a1854214881f0fd619941128a4f10c5049e43f888d04921a6c13f86970b7e17242c98b77172a207440d881f10461e0c3e9878d0fd61cac5d78adb17662ec4442861f172e15044ab8579075a115c22d80ff0a160fec5dc832505ba098c55f82bb057a0d3409381f5069e00dc1bf80e312592eee21e843b013a24b25dcc69b08de2ede41482a710f12ec62df85c90b2623dc4298bb111ea11bc30988370cca0a9c11288ac976b10a447f4bb38a9e1afc0f881eb0ae217b42f8839f082e290a5d8c5bf0b9210a447b4baf8d3609fc5c2c44d00922e141314b958d9e1b2c1928b94975b153c2f586bd0d7e260c5d5c0df09a92ea60c081350add2e9e3958822974b2afc0a4856e974717242b74ba1844a0a041a64b9f854e1a7a5cec81d1036208c3c1878d0e562e6e13182bd166a0d3c05f803501c62e6605180550e921d4a5cbc5410c3e1eac40d86ca972b2e4c30a8a4f11612e4e52788ac972315342df8588971f0e7c1c84b8d885e19fa5c5ca4f11652e26206842e970f0cb41958944970b0b6c3624b83813e24da5c0c7490e652dfe5278ade96fb26ac35f4b7b854e1a6a5bcc5f512112dde35686b311b12dd624d86bc8e5b0c9439687c296e71d444954b7196e20a3c142884296e32124144886296df2114144885e96db2dac5a647c385ba1f0a5b5c6ad0d56224a5b4c6ad16992d9e0e185ee96cb113c1c2845a96c7238c25088d496c3141c213c50900611096213842512892d7e033830704ed0a4e422829310512d7644285f911012d6e236884e96b303ec05d419b852600440cd4b5781ea04825aac1d10bd92d4e20a85ea96a31a9c351889a92af15044ab4b4f91be12844684b4d90ee2d2e56f86ce9693221c52d8884968f03ec05c4b45920a17e44794807900e23fc2fc88ec9687210423788e696831074285802b01fe195c2c2845a967f157459ec2530d1d2cee35386a111452cde2ad868e947b28f456bc46d08e620ca51ec8e308de20f24bac5570b1120664ba88de8277094c347813b04e92036422828d1051201e2fb85ff11d520162ff88ee8fff22043e3885e8fef113c06e844a8feb1a9435388928fe3079c2f647ed803a02e23d9c1370f651f862db86928f8f05444c347c584f209dc0f881688f870924140815104c11eee1f083908f6707a40b347b18e0629123d6c55714791e5e1038b3680331e5c00c40078f2e001a3b4c7970ed100a63dd80288eb71eec3ad474d8f761d3239ac7e10e691c8e3f087228ef71f843bd47398fee1ce2390c7f70e411d7e3fb875e8e931fdc3a447a3900e1e8a3b8c8070ee1152e402854a8e8320143a0476f900a1dba345c7ff0d151eae4068ad68f5320343d9478d901a1e323d3c8190f4d04ce40c81328f4320643d847918f421e42204c7ed08111a2e3fa868a8f4f1fc4345454b8f86152a3aec7c70a951d0e3e2854a887f1eb421f47418f5210fa39cc7ab087d10263d3840882671d7409940298e8600a239ac7410051006639c80188e671ccc00c47238e6a0062003c723000d1c863908006836f1ac40db457d8a7215f258dc54f16351b4635686d093c309444f04a478ab2291a4bdc55512f52ce635086cc93a31bf44e84a0985362822561c3f115852cde0f38242966b0434141834e9667037c26d8b31803e0c72597c3df0be12cb627e848e931f190c59547f3901a1fcc4c74b2b87be17aa594c679082219fa593c54d14592c961ef85550c8617aa591c5c70d392c861c2858c963f03c422c4ae995d2230a58ec7f9133a296a3c1c7ff0f051f5e0b0856e8e7b20343eb47318b261a72312c6a116261894014873d100e1cc42fe85fb00312c6e2f583f10ad92c6607d82d28a6310b42984b1783920b4239dc73b00512c5627a86de962712b4588c2f10d712c3e27186ce809f013c1788262961b032c131473780321eec39b40b18162003a585c46d11752c2625088b895c72b8c45e4b07871617aa582c94f0d1d2c0e2e6869c8e3b1c740034b01875a11724a0c01912821de2502ca0505a12bfe0e782d095fb04fc09e82d095f707a41684af98c3e1b2a57bc1d105a12bd612882d095e7137422b4af189fe1b8a577c0ef019e0482576c5cf0d312bae11e867895d317dc4604ae591862b944634ae78aaa17b2572c5ff11792b8e2ff88c295c31b3456fc32510f12b7607e8343820211621a0c34300560d0256dc4d309a20082267c4cd099e00824cdc01d003e0c4a2bec5970d26)) (q (ReplayFast.packedGroup 6 0x11d415a87cf04c601340288b9717322e4c11286130c3a0d343cd878d057a0aec4c4c0a3131206ea5c9cb9310752e662e48678972f2e4c41a4825915606442e486151161088e51c8223065a209250ec8ed0c2623aa111c47510461cac40d878d103a088c43c477b915e184c4584437886e28743bd4437886e1dee51c8ae0886f07d43bd84e109c628e440e87830f9e206c3c6814f0296092423a8b9706561cfc49586bf05b6098c026843716fd2e5e40e87830f9e206c3c6824908ea1afc16d8263057a0134051875110f2208c395834d043e24aa3bdc77b065a1b2c51c882590461cac41088788ef711d40fa86cb103a206c3c688230e56088c3c182490d7e0b6c13180511535088e3c187cf04920c9416e834d157e098c15e82bb043e088c0a5804d01461dd63a987550eea06ec21bc721086e151c34541f5944a1dec26e86bd12a613142618249056a07d430786c91472212416e8b93104a014459a8b9593d6098a5c9c45908ae01cc03880b90932104c1c583e516fb003c5b9c55d038e17b20fac77b0d7a254c0ed84c309c611d40fa8b7d109107d619281f50d991dee51c8849064a1b3c51288230e56206c3c6881d0f060b741928475157e20843bd81f490430b74083834e8ef70b8412481dd057628e4192884883eb20743c187cf10461cac40d878d04920c9416e81f5069a0af415d8abf04c6009c01a812901461d4c3aa875f0ef61c8c0a98601044d1f3e12482e300a6098a0fac8230e56206c3c6881d0f06092419282dd057a0aec131834d006a028c0fa8b728eaf001c3ab86ad104224423abc0070f9e1d5c5ca4b8b84c6030415e4b7f8ea21dc40dd82bf006a028a5adc54f0ae11f662a685bd0add1d5e410871f118a212c144875709c613845ad86bd0ff6200c4a987810f1a1cac3ec88a506161afa3ecc249064a0b743ec478782a216c43c38abe96ef1e0c1318b6d809211323e7c0070f9e222a4f2c8230e56206c3c6881d0f06092419282dd17351f3e3e788218e3e23223e7c24908ea1c7c425875709ba138c27086bd0986254c5128a39114a0c9416e88210f9e1b343ce879b0f061e3413182bd057600d406089a383fe2792410c2dd0492207440d88230f061e3439587d984c60af41a68b35069e00d405f821f00aa1d2439f47cf8d7e0b6c4d581ef114a0c941a686cd044a183c461867d1712115a3abc24908ea28e4452832505ba0a045ce86ce8c1b00d45cc4439882a2b0a093c4390579001e093800710ce118443245df935e200c5ad453b8c5e1622003c00710fd127e2df856c88731e4441143fd88d220ca003c00711190fae2328840800f049c422818b000d0fa612487ce8317118c43d400791162ddc0038b6503150ebe30a8ae08707268c132418b91120ad443d869b08ca20a41538b6c800f20843df881b0f52207412482b50316231446a8435093a137c345846508fe11f429b809b013e02741e1800711de177c4808bad0d7e1af42f880df03d6084c26a81d307f204dc2b8400787061cb429d853f0e3a001c3ab87a5021e14641f583fd079d062e40f87eb0492062c26f84e309c222e424f88cd0d2e164c2df85c9075e233c4698615085219940f0822504421afc453873b13561f641f4860c875f20743e9881b0b2616fc467854114aa255c3d583af08722f1224fc81d0f061f0c24f418b8316118445c4a6b886e10e438c449f914e11945bd8830831729ac0c5849f10f6119454dcbb70d351d361538828893f208c395881b0f521e3440e878304920c9416e8281166a0af455f826305760d3404d809f0296053c10f81bb0eee1dcc3a6873700aa127c21a847d0d160e0c390418b8316092434b869b10f610d45cb846503220a9c41a85bf106d064645585bf1159062e411872b103a1f4c3c1832505ba0a041a68abf032208940c589570d2e22042df85c911ed29ae5128151143b20743c18a1d157d27b6237882e8d0b0144412412790fe049c42f443d887a1c8215bc325051e2a6a093c88d024e2ddc124884513da0a2415b88f1119a137c52788ab064a0b74367881d10461e0c393872b04c22f1c34942b7851216c434987fb0f021f0c15b84df11ae293c45342b782a20a2412485b10d261fec3c082610ff2267436782b714d6235c3c0826500921ea4226884f09361a1423f4a6b82a20a243c08a6a93db22045bb8b650e5a27b42c985ad179e1a5c5e64b6589be21f24f6cb770e5a2f444f6890d116a2dec237883e93db2ddc3968b8b16ee1cb45c9815104921a5c4f6869b16fe09fc3c0884f04ca14dc024844d089e13441d2800d070a2d9422b80ff1682142c2c8802f03012f46445872d171614e40a882490d3609fc4278b7f90362dfc3674bcf8d2e24325e6c8b314a2241a58ec46f1069252e2fa890a909f1f243c0856512960992093c87f109e049c58e84df08da235258ec12716392f2e2a38bc988761eaa5e2c17102de24b2427c127109e2c744734ba585ba098a58ec46d121d217623688e6909f049c5bb885d11ca213c4718867175e0a2446f8b1d11ba169430f8a9d953a1a4a58ecb1d174a2f0640e8bb38e4e2d6a5d2c6cf14b60c944708bc511512c762c985bd0d262c74470485d824e21745cac46d12192d6e2dd869290bb2174236887090bb2ddc42e8b95103a208c3c187d30e4e1cac5ad8859149e22cc19282dd1782) (ReplayFast.packedGroup 6 0x6dc23e81b511fe0f0c2f8477588ea262440e881b10461e34395877517ca2d923bac7830d5a092446188b1064a0b741408821069a098c55f82bd05760fa410f803502961dd43de498988ea1ab4124888717c2138c5b2832505ba0a0411286cd069a1874309879d0f361e0c3c683e904c62afc15e82bb006a03040a5898897c31ab4367832516cb11844524a5994b22d944454a53850e294c1f4894296cb11045cd80070dfa1be42378b65103a206c41187830e562f845f18be5864a2e8616e8ba097c71bf443c4be18f1a1ab412488d311620c9416e8281069e0d341318abf057a0aec1f4810b043e00d40a580550e8e1dbc38c8bcb03752d963568be1064a2d943674be1800e2e6c37e86ad056a229c26f8b4c937f1ab446989bf11612c3619286ce94b3222c5f08475173611043568249000e1bf437c84bf17c61b3440e881f13ca1e0c3f588b10b7211340248a5916192f8e0038b9b0dfa11d422086ad056a183c5f189e510f12f8e25f86cf09ba123c249844d08960fc41c38bcd00c6016c48980b9005a003c5b98ac297c32e6c003888b0dfa2b7a52ccbe114b2099a5f0c18f0c4b10a433242e184920b843124ae18d5a2b823acc759091d2f7e462846111c52f762b88bdb8f6617c25ecc46111892f5e1928b3585ba2cd24f2c6ad050227925cdcb9b10fd2f562ae868e97a7124c5e6844c97a303ec0234bcf979a125a3acc0fb092d043e08787350eb12f36068803d00d12c3652c826285c709241718b0c978f0fb44a14bb792562ece3b881ba94a709241718a52975b0afc0da85ec85cf0b9c0ef82ba973b0cb4195892a800f001c42f4b0987de10ba3c7c2df021a0d3a003c00711190f161e2847c872f12a45844007800e21fa097c78d0f1d001e09782b5000e2cec1cb8b9910f90e5e1cb8b9b88da22225ccc4a109be29ec51086ce9717126c226412f825e22322cdc5390b3615925c0c0e9087d1e3e01a8037057e1eac0fe8576825f04bc43f476384920b9453d83ed0ec62db406180cb057a098c3c1878e96db12cc39187b493472ecc407412f972e11d400382b5167604bc5c089a304fe2dbc34d885893470924172899513461b3c40e881b0f06202c3c68abf04c629ec15e82bb03ba04a401a84ab0e661cdc391875f0eee1d540a980a30bf2008c0dd49a3932a092417284e309c22db440788090f061e2c4ce8263057a0aec366803513452e0615a8b3b170209fc144869b11112e0643d847504920b944ca8b8116ef09241728a7b09362db43678b771039265612482e513292e0640788090f061e2c4ce8263057a1b3c01a84e301461d4c3a4876900a92db62878a7a932b2c4c40788090f061e2c5c547799626249c027476989c2138c12482e50ed2203c40487830f16267413182bd05761b3402589a28ed31384271824905ca29ec255876312861cdc49587db0ed21b3440e881b0f061e3421f82bc8ed30924172862703fe187415d860b0f1e1e0c3e34763849226523aecb8100a904be4228b97056a001c59d812f04fe1a6c00382b516762e5c09787438512222239ccb6d04cd18960a78266825f04bc1cbc46f072d15de2f081ba825f0b94097880f0f062afc0a487c70e4e222434985a50e4e1a4c2c9888114fa220a097c24905ca29ec24d812f0f06098c024846d0ac3113446243c1829624da0cac39f089504be40e878f14f612ac1728b1306560cb423a82490782143c3658625025e0afc0ef89430e6e24ac3bb87db0c3606ec305813113ae1f1a097c6cb064a0cac196824905ca10fc3c2877f0e521e9c2b0814f0c12078409780a30002000c2bb8a010eba1da40bb81948aef00a43a18577032904be3a987550eca1cd45008195025e05da2b0c9430e6e1c8c3b1877912561f6c3aa8a010c36028c114860b000205442b08177032d10fe12483e904c61c8c01a875501450f0640e878f14f612ac1728b1306560cb4124850f0d9618941e082bf03be1cdc3918777037600160008005087d0f06195832d0072028c3a987550eca1ce439a8723000a28040a783e903c205dc3c28729032b065c1e08194972f118443f4b9384920b945a589e7103a206c3c1880b0f1a1f3c1f48a7b057a12bc3de874f0e352d2e12482e50e6a1cec3aa8b4b14f612bc258871b132b0fa40ef89950efd2d2e124880f10121e0c3c582bd0f7b09243e78263009a028a1cbc82916f62b7a0fac1bb057d001e00381f510e60e5c38f8864872f1184433424f8f7a1e9c2b2824f072d1ef629f853d0e3907d60fa887e8e4b1c943de84e895cf238430988de83eb07d44454757827a074a0fac757000e07d4356888c8a270e8c2b841f583ea2232101c1f90406065a21bc7270f1d088e289834e83eb07d4231888883eb07d41118281147221e2111ca3903ea10dc1118b4b09ba1b2415a860f04921afc35e82db1336131455f83130efe1e040f781eb0f161e6c15e8099172e183c5c988b10c2618544578ae711592e4e59a834d044a2e4a5cbc67d085e102c24c4b4b83ea088c15a86bf05b62afc3bf8825933a2d32111ca3904462d2c27181510292183c15a86bf0d7a266c262831303de2e5c4558825173215bc458854d0c2a22b25cbc6bf03de1af426282db0d9213740a8860f056a2e6c3c0879b166a0d345cb822517322e4a5cdc6bf03de1af426282db029e052c0a8860f0492))) (q (q (ReplayFast.packedGroup 6 0xaec15e86030bee1d0c061824905ca261c13187e10292052c40289010e361c8c2a7876f0e9615bc0dd8593004608840fd843f0332128c00883ae879b1d0c19582e50d5a09241e6826307d2012428a881d10361c9c405878d0fc229ec24d82e30c0617dc00b84a30ac114561e686ad0d96222430d83e90fc21fec4058a7b05c614522efc4b1095e2e1a241c4a5094e2e1a1e6c2e50d5a09243bf89af0f16267440a88030d9e1b2c52d8a7b0c0a1f84307861b1202180c402854f170e030c5d643af813e026c02a42b785ca092415b82630092113424d89a314f50ade14485de849f1c9c349407b80f621120ffc11d0a5d044614183cc80f701ec3568249132a04445fc81ff121222d419282dd05021da20ffc8870df6137435682b7144a07fc3c2877f0f021f343d0899d0f362fc44d688a7075e139427388ab125605442d685f50f46178c45284350c02093c001809f079e2dd424145e38df613245cc84590bc6020429749ad864a2efa1d7c6fb13260adc51281ff0efe267435683af1159178e37d84c917321164297803b01ae01a20ffc6fb143e07fc43c87c3110107fe27384e507d21bec3568249132607fc4d6843510f20c9416e8bbf157e1e743cd879902961a2c3c6899d05762fc436685e3176d26b635688a5117e0c945df8615135a1e620ffc2490df607fa50fc6ad114e2ecc1928bbf13261e6450f88ce97f31ec44454bf78e1204745f6c52f0a660fdc2068430974f113422784c7170b0e141d24b778d5a24ac5ce8b768eb712d422641118222221c43c843785022e9a0ffc4c91709044603d899511161c2452240e38e12264a03dc6ad0492265428681ff10b2215c5f6884916e20c9416e807b0d9a183c309861510aa214c2aa85ed036a16d415d84370d2501ee16e8249103a206c41187830e4e1e34395872f04c616a415d82bd069e04a40ee80c101c601ec0a981110eb61d825f6c1ff17da216a5f0c4f709e600c20ffcbf717c21ab412481fe8ed31da45df4bf797da222a5fac46711792fce23388c097e31ab41958bef8c3a1b325f6c7b113292fae233887a97d31fe45f3c99d16912f8e23388c29733132422642b789721af20ffc2b703fe2f8c459832517312f8e3f088030e562b7c5df8878904b119c45241ff97c21ab4124890711620c9416e85bb0d261fec3fc87810f1a26741f4872f04c60af415d89e70d9a052c0758035018207fc014873512561c743bb875503762f2c05142b797c21ab415a82b7174e22cc3f088250ff12e9e3568325177e2e9c36742b78d5a241c45885bb056d2f86144828111652e665cc82dd0ed31e743cd87990f061e344ce83e9157e0af43b482ba977f0b745de4bb3914e2e6e3e188cc973322cc16e8bbe9717170c34e45178a2e0d3a5bbc61d04422dda5c0c4ad05d21ae24cac99510bd2dde54786cc94b315140b7857a94a7112c4f2c38713ab0fc41d249bf8bfe23ca4cac0071119262625f844a924f026415f482180921142409c1f703311efe25f844c8aef04c42bb4007800e21fa00bc7370eee0b941248016821f1ab43bf89af133a20543658a7b0c3612bc258810e8ef317fc46d476993ce1b340a580eb03fe1d3649586131765001e4228007017d18364938a7a8a230a1c1e641b7924e098a05fc46110f5005e4c38b811311001e0db82e50d6a2e6c3568249000e110400b8713017e137c2718adf0a221d344ca8b77101e20243c1878b04c6183415e474d850221e2288c6ad04920a1c3bc84df0ed102fe22082e50d5a092456f8b990d9e207440d89e50f06202c53d849b16ee113413f804904ce054434e85c91155005e5cd81b7000e02fc26f801710f912ae3018a52802f1c1c23787bf110e138427184df05ca1ab4124874d095629ec40788090f061e2c4ce82bd05761b3430e861300521cd43bb875505c2028c00b80c10376052c13342e1800200d417081ba89571cc427084e305ca1ab4124849b095612b4288844d0092204c366881d103e1e0c3f5826304ce063c33248138c3a1ef23dfc4e109ba0ad43a688870c0a145405e85f70bfe115c22c869d10522214440807300e216fc05c89d509320f841dd45198bfe20d228ac603170d043e3028b86818b128453d40bf9736001c38381b705ca1ab423780bf103a206c40f87830fa6202c3c687eb14f62c4c24d84ab018a1ab417286050bee29ec255849b162609240878b770576113402482670326063c24d844d0092099c0a584250a2a1992212c61d03761cdc3bb410f8d5a0b943028a7b09362c4c124832d06561134212804904c6099c0c9818f0cca186c41040c5849220ec153844d00920b8413182670e6e064c0c681510fb623b430589570d3a16fc47b40bf8d5a1b3c195832d0d961c1c1a5888714b6186c410880f1012204c3c1878b0f7e0cac19682e50d5a2e743b8810f095a146400b8249018a02fc1338989857e052c0dd410f821e262428cc4290a31262624d84ab089a01241708942904329ec58984ab0f7b18144a2477580922e2a1e1c5bf0d3906de4228b9b000e29640db8461118d06de35682490dfa1be43ba81b716ca0c9416e8281044a0d343ce879b0f321e0c3c6899d04c62afc1f482bd0d9e1b344f380c1029603ac26f861d0c262dfc49541b78d5a092446188d3116226fc26f8435093a0c9416e881b0f561e343d485370576) (ReplayFast.packedGroup 6 0x534125826496ef173c4c5460d8c1a261a3a6c5550c8a1d325bac6fb0d2d2d2e280845895370eec22f4a8b89ce1b3a522c37106da19c4386453d8c3e2a921cac3950a7a1592521c42b0ced2906247841d0bd5289632385030dc5287e07280e70d9d282e37186670dbd2776405879a939b045c29649af85fe09ea3f9c6a30fe526b625186a50d7118961128624934712a453d49678c621c5a41ec4a90e6120163af8152880b10142bc47e18f36202c3f147cf839e0cec16c47cd85d60d321e0c14f07811e8e3098aa48f231b3c4f387248f0f173c1554771830216423b5c4bf08a10d5613c835504f51da610682408ec71ab41968b0e8eb713bc36f474d839e17b23a1c6ad15151cc635087e28e3b040407d82d48d9301cc091466385521a6a330c02d077510fe27a843e8a7f182429e853f126d197638489e88c03025c04980f10245178e19a86f10dbd177e20a84968b6f019413b45a1861e0c4401043fb86020fea2a5c2d303d60b6229dc2250b6e199228ac68704c103d607a811e8a23155429d44ab8a7e092c3d543c992860f2221fca4108ad108e3788b7a88131bdc58a43ff81ee01da1f4c557079b156400743c9880a0f16076892a856f113422780df13b504b64448467051204b415b887a877b139450043818c5e162a1b5c42b14150b8622c845b0832280a0fac5a50d2504b603e8995025a07d444541fb83da15ba0facadf0e0a29120c6c4e50d9504b6192807d0d5a09244ca818d03ea243445986ff025a0b6c4d584cd085a14ac29a84dd06d6047433e883d0c1e273428841f583ea222c14482db08d61e1c19281fb0dfe22ac41a830b135604742678221885a14d20fdc6ff04920a2416d83250d5a0ad44ee84cd0972037c4d588a7062610d40f581f10fb222b42d286930ff607ec3d588af0a6e2d6c2f885ed082e0e1c52141fb8f021eac130854102921f6445641f5825a222a0eec23b06e5066601d8068832711cc41f418f8ff61a4a0c6c325132a063446387b11149063603e8995111604c637f8a0c825f08ec33e412d8dfe1afa03ec003108901ee4b38262802f04a40ee81ba802304ac0a9400380f626540fa8003110e004400b8281050e01f443c4017802e0b943568249025a04bc00b818d0efe04c20c6ca7b0946178a098c0170a2a29ea096c6ad004a009c2728b92802f0b9435682490a1a005c096812f901e20243c1878b133a261c1f482bb057a2fc4366814b01d61d32096c6ad0c021d8a00bc6ad09ca279c51087628023000c4438011002e0a1c03e8ade802f0cac35685ff025a203c40487830f161f3c1f486030bee2e1c2728016825b137453d849b094617dc56f870903fe1c24297811710fa220444289a10a9e292c34740118006004414386c9105204bc404899d025904be26e8a7b09362b7c38481fe8023000c364888705ca092443d8011101e20243c1899d04c601243ad887d09ca2e74255812d95c201f60878828802321ec26e850d14f6181424d8603002202f403e410f8e122dea03ec44d08b2115c01d806917ee2b7a008cb6d09ca2e1a001c2e50d5a0924443843700fa1b3c40e881b0f061f4c405878d14f6181415d82bd0c0617fc2fb80c30e461cdc4a1871b00221d543bb810f094604b409781bb14d6008c30e81fb0d16028c001854b0b4215fc1de8b76825f1e0c0a5813104ce110c345412d804a009c17080a2821f10dc061871b0fa61ab4124850d025a2db42d0861514b204ba008c78304920b94131898702960524061876b0d5a1c8c39b874b0eee06ec011822103f610fc2518479075e1a2c29b810f0b2600440cc410f8ade1a5c38488aa80fb221c08786ad10122674365861500fa10dc2ff812c821f01f413f832b086e0b94356824914f6181430185ff0bee043c25384830e6e1c6c30d87770d961cc4096881d10361f4c3c68a5903760afc097c09f08f21c642a1868a821f0b942ff85f70c06181453d807d06560cb409784b10bbe043c39187370eaa1ddc356861b0d96207c3f5881b0f1a20743e9827f086e0924398812d14b206ec15f80a3009a099c0c6818f0afe0ffc332412f886e09fc35682490a1a2db406580c30e6204b430a86cb103a206c3c187d30f1a099c52c82bf025e2eda096c28704fe04b454d412f831e064c356861b0d96207c3f584230cc904b634e8709032101f6195832d05ca1ab4124807d101e20243c1878b0f4226744c3826307d21b2c52d814b0c3624ac3b881bb057e030401a894316fe1c742528bbb078901f635682e50bee180c53d8605065609240968b870e461ccc39b861b0e961d943bb86cb103a206c40f876b0f061e344c38263002e052c09784a30e42015421d83c90d160e042a1840902ee1984331807d033104b6195832d0d5a092417180c30f0a1dfc394878b133a0afc365861b0cbe19745db814b025a065a0fac07b03ea0f32300c4e709ca0b94356824914f6181423b84a5094e0af44a187911256208c5f845e385ca1ab4124878b133a0af45f889e701d62d2a0fac88703ea2222212c5f7120107d617286ad04920a243f087fb0ff2202c3c0878d133a29ec302826117e20b8c30185f7029607d415d84250d9907d6171824905ca1ab438d80170ede11dc0fa451584920b942228262879b01ec17286ad0492221c1e686cf103a206c3b587830e4e202c3c68a7b0c0a)) (q (ReplayFast.packedGroup 6 0x35e635086a31209109621289069aef15643474d758d861af417c87149ae712a446d4d7185861b0a656ccad10dd35be2a98c4a8ca3201c3284d6d90de32c6658886c9ad70fd41d14d6991f6128c4674d67812e2c0c00a4caf8e1632ba6b2c46311cd358e0b1829704f935862a6845b08b2106461d462382e2188c2bd42218e1608826afc3f507f214d24d7c251135d35762ef8ac3092d356e33e8677040e079c2e5823e9ab327542f54d57838e17c26aaca0308ad354e32086e29aa3306c4454d4f97fe1a3a6a6c68d04f1352e2a685890b2217040c04ad58a9a170456a4d4982c617042b74d47923a019422683f915b616846a2c15f04f9350e22b84590772350603980309a7f17d44434d3d910e34ee2ff888a9a7316442c7854d0bb534de038845e970715342e0858a8137026c5c14d358bee22125dec28f177934ce2fa88809a632d744454d2f80e2011a4eec9dd174134b644d85f7113934ae1cf8d298aa215b2693c44f0fee01a2692c3b7001d348e1db85909a4313cc2184d1f9216241468ec5f511e5346e3228643006134663af87329a2f0ee40184d1580420e842254d13803a035c218852c9a2317e441c4d0f99aa1132686c7170db5342e0b28570998b00540494bfb89e233125e3c253001d09061048240929319c40f94307860e0c1401047cd8926123c057894883c30bac350879d101e20743e6834f0fc607845fd80c7178d27ae1a689eb04c12c5e1808b16852320a4148887881eb14d407a852a9a131ac43578892988f1afc35e84d10b412fc637e8a4e93af055413a44838f8614e44eb418d8d661fec3fc880b133a2fc462384830c360632241c32d0c0a1acc241873b1839311e3fc899d17e21fec40586050d661b3c4f384e70e7624ac6238c1c9a0f07340184d058d860d6435e466f8a5a19bc2974d0385ae03e405d4d0185ee0bd40104cff86061b0a1e3c3c7128933f635f830115b50ace13a82b304f533ee37f8c149873079461c4cf9838a0b4267bc633132f18d401847f588ea1fd44cb4cf580b61132679ccf310a216944744cf38b2e16c44294aa185ae0b4407c8aa099e3130425e802099df0194676c0d9089933ae142892299d307c40b64ce78a0a00c2672c1f101be0c62671c5f711e9338620b8cdf893226642478cdd81aa323266dc45919b300ec03b4b1982022c6266bc2170301335626384cb0041334e25e849699a3334448886a511b1334635086ab11ad074e2f885eb0426074a666c5eb199a17ba213c41d0c92109a667c013035533362ae821103a5332e37e8a3895db0a943838aec9993104c1c583e2998f00341ee81d4998b0f6401084bb0152124a661c257001d330632686e2991b03dc6464cbf8102035c08f4cbd8b7a162a65dc1c90bd932e6105867a996f187c4364cb58e162baa659c2df135932c62fa8868995f04742994cad8bee21b2655c63d0db532a611d8376994f01d40074ca581fa011a651c6771943102c5844c9f83ce08fa64eca211619326e2fc886c99330fcc1f247ff8ffe211264bc2811089325607e833e9927126424780d50171324600d84da991f22742ff8896991b010405c4c7d8dbe31f436d4c8b872e22ec25188ca99130c5c24c848f01aa0fe426d4c8781b60c72642c2110bd9320e2838c818c8e1b6a63fc6490db931f607e897898f731dc4404b7988ca20a2328cb7911e104b612e812c80070624001407d8d8e01f2003c25d000d193e327802f0ca104b60c4812c80071b1c001472d8d5a1cb203ec25d00f90b9e35382e6800f1b1c0034b69856a2da2586c6ad16192e063538b8097971abc5e54c79883a2d4a0cdc5bb033529562a08a54981f18ec60743bd8d560ef255dc55d157515de0ef8576971f15445c74757841e1d5a628c41318a12ece09b8bb287ff01041ff4c778bfe221a5bccb79120531d602d80468d830be43604c4b84ae1a3a132c04b04c92fbe5f78c4a98e700240344c718b9a3192637c4e1140131b60328c6b853a09e2634c163052e09d2633c44d00761162632c2a90d39318e09f818098c31c1c5cf4c5f826e05a262ec00900d9316e1a7835303ee089a62cc62b167208046294c57801601a262aca730d99314e29c857a98a30e2c1dd4c4f8df21af2626c5cf1349312e30e86649893031c1a74c47894e12944a14c4585da310e25886b8988313d42964c3f8b7e1a6261ec3e1091d30ee1c683ba987307841a64c37816e0b5a61ac03b08b530ce4ee834e9863142c22c4c2f87120ea2616c0b7092d30ae1c483a4985301942264c2785be21da57ac2ff15e9275649289d4984b0894442888d0c220c945528c2390461cac1a64c2181ba28fc005806a983f094413a82fd85f60bf40104bef83ee2fba60ec6b90c060ba438d4c1b8bfe220260cc5010166124a21ec43b0879305e12885b6982b1af42678c1386021afa608c7cb0f0614542b24c0f8b8a30360be858a98172214604c5f7110d301e19c86de980b1bac601c64d18030cdc36e49718aa225c2380c701047a19fa111c2230a1e1ae2111c8150e56088a5ffc25317fb09540074bfb8d9a279c50f81f912552fe600c87dd0c152fde2b185148bbf177c2494bbf81be035416a4bbb87e20f8a5dbc0d301712ece0f481d2975b035c1b94b9d81b20482550c0d50175100614b8aa0878b10041e24b9384ee09ec14f816896ff) (ReplayFast.packedGroup 6 0x27540978031043212d46e286d719e238241a0412f8802275425f86510b260e4c18f86d70802275425f8e0709ba12d41fc810109fa27c47058ac51b8a0d146788031043208440978359129205246824e0b970a25f46158590868b0d143888acf84322b3a3bcc77911c93826383812e9b9300bc1a446d78802275425f84b51c0e140c6e285030db21b5c0808dc90061381e2008e0500160e1c2484e058802380e1fc83a49bcf37840184491892212626f0c02d01f22b0c24c4dd788b61a3c52583411b671bf45bd49d58802267e1fc83aa8923035407c80b88803124420089d51bce159c6428dd7073e36cc6f0899f001d378624982cb142d375e6f0810113aa10046f38567190a37e46eb4df585fa09ea6f3c9d51bc2379c2008db313ca375e6eb8df1883a00c26f3c9d5080208644f28dd69bc327542008491187a25826ebc5ef059a125a4eac9d51b6610042b38c850692375c6d984ff1b31375e20089d50ace32146eb81011b6d375e20089d50ace124461e8c2f9bf233d41d149d5880230bc6d98d9913aa36cc6db4d999b86124a4eac401043227543f64d05999a20744468da70d9d33363e58565110130be18b8d990fda00c42478c79083a30bc00f8ccc99eb007c0e947ed84322d9c66644018fda10042b38d5d186b0b2c3474a6594ca14f2548c95f1baa123a4cfc031082a30b2200cdf11a0a37843f684911bce10041cf899f0b7e0d24017800f077630d4226499f8fda10041d0839f1bce37c46f0856b09220c7c2c9899f06920854105800f1bfe375c26e8a911afa1094349827f089a06ac02d801295af33d456b49e98c2637d24cfc7ed08020e841cf8de71b2e37c42b58491063e164c2e5800f13d213744cf8dff860e299e12a8a6693d337841a4802f15863742200cde71be21fb42b584010b9216fc2e68dff13d213ac4b449e99bc20d240178ac3053637f41ac89e89c03376c367881b101621fc4458ae98d7212a45744dff9bc20d240178d549afb2ee46fb4a919b2e1fe44ce86cf1bb510066f387ed09220c7c54884011afa13ac6fdc4251816364a6edcddb122135f626e8d970b26172c4cfc4eb133d100624887ed1be2379c5488de1069200bc5618215043237ec6be820b042a15ac2ec8297080237f40098307073a003c12a805906a935f66f38de1069200bc56182191be21fb42b58d7d1bfa0d6c2758dc49bfb09f46ca84969bf715ac2b3859108aa34944d0825506aa016451e4a919bc20d240178ac3042a086424a8d550ace16445488d249bf30fc41c383a29bef227c487807d10e137d63fc899d0d9a376a6f9c30704f537c66f383409bdf2dc43494ded83e600826f5c8a1122201f44394de98bee241a6f3c4ff1bad37964578de38bee22c26f0c02d158636626efc24905ba0af2696c38508ad25a64b48ddd195a01f46964ddd932a228a6edc9050bee242a6ecc02f067d375e3f6856709222cb63478493091e01146ea47ed8fda12445968d5c9bab0e1c0074dd39b2a1efa044c089089937466e18494996f32dc4354dcf88da236a6e6c44d1b2a35726e5c46f10713726105867d0ca1371e14e82769b8b0fd421747ed8fda357407c8dc39b2a11326e0c4971b7f02dc0074dbd8b8e1dc23f6c7ed062e124424b8b2d816e0b2c596800e9237246c4444b2d87121a3a3f6c7ed165936ee4ca8db99136225c2fa889c965b0c5c6cc8b2d006136de27e80309b632edc3614d9d81a63232358c6b10d5a1aa444d46b191461ac448247ed862e1fb424b4d95807a36526cbcb5111421ac44814425884a24323f6c02b0fd9364e463846311c91fb61d383ab00161fb26bec20b04320c1c1ac8b4587ea19f218cc01d003e0c62248c4911b6600c46c98d7d1b2e2d126bec5530ad636c25a2cd93092236cc018833b1aba0b0c3618ac3091e137412b820b04320c7c1c98d9d1aee35f42c98b450b9e19426c6c8ab05d621a25a2cd7911162d143678881103a1f2c6c64d7d9aee00346db8db91afa17520acc15903e536e633e83f5074936de34a813a9b3b364c6ae82c30d861244561848f1b6600c419d8331041608640068db70ba20e941fa8d9c9b6f364c6dac2571aed364e2488db31b2600c24cfc88d0d9e267c6d44db3820203e42494dad8b6e28f26c1cd831201364e6c98d978aba32126c9c02b1b2e00246c98d5c9b2f12440068d971b5a154c2b58db1006202d4080849515860f641d14db184ae08546d7c1cb028d36b600683a69b570a443494da38e1e14aa6bccd791b4536a64ca8bb9113d369e59d86ad1141369644f889108d620aa642c219190936864888da111e5368e6c489109b4317fc4854d9f8e1619f26cec67d1b3713ac3884d97801a0e8c00e83f11b2e366608080f90929365e00480b9092d365606880b892d3265445045df932a227a248c49112d200b400485df1b2702e4068844c940f092450344918922104c6c8c41508ad363e4608541117d12464b484fd0921361e4d586c2892300b40068009092202e400e83a29ae735cc45e496984ae25a46c34d8d958a362e2b285f910da054442a4d8789fa361a6c4c6a10d52240a1adc35f06b619f22dbc2990b6d361e24783d1001a0e926c2c90111de360e2fc890c9b0323ac30f88e89acb243c6b288c89aff2d144884d7d853e275a6bdc41308ad06160c28146958b2b14475854111d1)))) (q (q (q (ReplayFast.packedGroup 6 0x123c4ea8496986b27942eb862f14c5244e2498913007a2df25fecd9504f52b36566885e96cb0a6404a4b3582a2211256bcd5d0f7e275607d8d948dab2754200c4010daa27941d283a7092e00745a3803d0f7d275633584eb0cd627941d283a7003a0fe46698b4715ae36124adc91b10bd23d623688948dab123c1a283168cd727941d283f9091d189e45083251169174e44d8325115d107e0a88872880312fc51d4345891e36640168ac28587230423188de848b1fb435c85f915b1076645088e5116a21cc59a883e825f10041fc812f058609141c383891be2189c0ec856b073e1724330834500363854018834713a2136c2768c3486c70d8c30a861311e90d8e47b861f11fd0d1624d831f12a600846bc80af01ba12ec24c86d91bb61374367881b101621fc4458cad0fc6385c5b241d9825e09146f8840113aa12fc328840113aa33c409782c3048a0e246f88627070a2ff42e7820b0d1e0d6c0ec4245858604bc20083f9059a0d8c70285670ad616fc2e6851319e209141a24363825e37841b1424586760cd41228e1286c710041fc82c3059a38341d4435b84a237d2166c5c907490b0e097840107f2174c1c383851be2189c704856b06b6254c25c83010d7e2e7401882c30866107c38a836303e60b3427e8498883f256c36a841e8587174c0978df10c4e38242b5840106b6254c1808b9d00620e141c384fd05850d6e2e98e09073e04bc6f88389070e0d6c3358dfa973b084410581f28cd713ac61a466192b630d21adce090ad604bc2e98df10c4e0e141c3840107f2198425d802106b60b0e24c82cd058607cc339866a8cc3382420083f9025e174c1c383851be2189c1cf866109b602bc24c8b9d1c2f0cc46db466186761984018840f0856126406a84da9c1b12fc3284df187120e1c2f88c85124a0b3424c81011be1256e19d895a9c13174c1c48387025e10044ea8cf1147227547048400986b30d424c4e09897e12d46c28c7588da21fa5cec7111c1a0d1a51cc1c90be119ae4a481f3159e19ac20f80308cc30cec19e80310a0618f420f45d3825e10041fc8e09096a12fc6788a390ba638443868e050ad6170470b866106660bd411b81f303b20b340e28187173a0a8c51e4b9d86ee06ac5ce808518ea003a70bc56b0ace04bc70ac20b1c2707643474e118b960e92707cb250061174e09785d31bc3159c5824627820237822e9c401025e382425f86270ba619446f3c555160932de2b3868e8c4f100470484bf096a28e467881db089204bc1fc849b063e164c702856b0b7a1b646f382f5047607cc0e48d79111a22245dc87fb0ff2202c4ce888b0d9a1b3c4f386b9196e0bc4442853d0c4e138c46e46278bf6189c4a24de78802382425f8e050b7a12d451c87111c1a19866f38661068d38360178dc5159d37d612b816a9bcf0d1c6ebc0fd020211725fecdb708ad28e62008e09097e12d40978335067a28e45fe85cb0e2e304e27f896912f21b6a5fec12f0802382419e8a39002a12d419a84c1024611241fc856b0db20ab404b8a3c947310041fc8b8512d313fc22b46d984a237d21a2cc85039217b42f883df0cad0b2607e80308583304c4a941d985920b040f9412f825e159c0ec8c85068a2b741a4434583b204bc2b38401068a121c36c85ea8923227c53d887086b31a3c59f8bfc868b07640978567190a10043478341147e33c422c80fd00862cbc007434180160f8424841d9825e15ac2b3840107f207641a28385073e379c1ac810109d6375c1a043eb91ce0fac46443418b9a172426d80dd01be25a413e829b06810d6e276851d0a362b3c01843599bce04bc0ec8101080215ac1fc8a3903b213ac6f38e0d025e0d141cf831f06b60d642e58dfa86b710040978345073e0fe40ec84eb09b6037c06e810109fa00c410c8dc51c1a379c2b5827d06820a5c1ad85d89c1b04bc1a2838503b2159c1b249e9897600821b2c10109fa27c401882190b210d160ec8401025e159c70484491bce0d142df810109fa1a3c1dd845b14960d041538b7b06ca359a1a2cde713d2100470484b5097e365c6788449025e076408084dd0ad60fe424d831f09fa37141a285d906820d2411b8211084a07cc44682db0d9e206c40586b906ab11b4472434582020c7c2e5834506aa0d624f4c12f0b7a379c20089e91c11379e27f81d89473254c1a08349147226ac1b1821103e5076669681d89b93037406f827a83b304bc2008e0903b238346f385bf1b91382e2e689689bcf27a46e4cbc11b530eec22b4bc1805a37224f4c4bf096a365c224856b07f20c7c2c985c106820d544ca8da91136228444e89e911450d566ff8bc706a90d666cb89951136226444f88471146218430f828917821b320ecc4011c12130409785671bc238347058de1080233c425f84b5025e15ac2b385bf0d1e383c19b8de713e60d8c1ac81f302860762707c717067e086436d4e0d880204bc2b38e091bc213042de8e0b88ae31443478a9f0931382651f840086bb0d741af85329c0f051c0074b2f838e00c42ae8b2e9a0b0b9416f88628fdb225c3b688aa825f04bc2008d050202121c27e87ed0061341620083f90daf2e1422b412f825e381c08084010dae2754678844907f213f44f88031043234141a08b8518560e942c8868f001600342ea825b054a057c183827c9a0b381c27e81010802) (ReplayFast.packedGroup 6 0x121c2efcc5108ad0c563b68a210e850216093805d09360c5c2b58567025e164c51f85d90982112467884b50e1a0c5411b814305b60d542ec82370b262cec35c880f10121c9c4ce8693147a09fc1ba8113111a021426e813e810b116404280710356003c0bc8b2f1815050e0a1836f054604845ab802d146a2a6a18ac3151c4e1fec3fc880b133a0acc450891111f6242445a86150e850c564468da717fe09ec63581eb1b561c9c596880f103a17b452f860f1c410c365b886930ff6202c6f582b396761ae468288a310c21cc44474127825e049a156c6b91a0a21843f1888e824f25a4578841b077503be6828e3b10c1026635c8ad90bee22743b688b080bb0c5c2c982ad00ba1af436180ef013216f42e082b30e2a361c18483f10bbe1ac46ee8995148a274c42388610c260a247098a9c81330ab407786b1062e017436182db061a227c48088f9121e187c18a88e317b20e846ae85a11356026443888b30492049a18ac401158637e40168d7a861b0ab4077831700ba1af4361859305660c341d08d5d0b4226ac0698c8d0e2a172c5b88314824f0c940938742862b377435889950d26226c44c88010c3e1f5454e8a5509ba2c02186c5671bf2125c3ac8e42856703bc02e82b31aba2b5c2478ac3005a374a159cdf9080103be44482b3164a0c5c2e085bd055a017435e86c30ace164c07787151b0e0c24185830d06d20fc41d081d31c6e2654004831500da33146d240ef8d860b6c35e870301de0e842d0888d16e2291434988030e5621dc03e886310860c945de40ef964a37e41d18c2f1c6e00741fa800901dd27de570887685670c5c156805d0d7a1b0c2b389f70b9638c41d08a4113560eec15949f78d7a1b0c2b585670bb2199c55585ed1bf207ac4fb80db0f7d0ace6ce871480bb0ab418b805d0566370c2e58e1f1af635f40d44e1f911237e42008c749c2713742474dd189ba14ba231c0c706a50b0e161861f117e118c46e4dcd8d9e174c30f89969b8701745964da388b6116420c83ba9af713ac6e88d7b158535f66148a3c97fb30245f94b2d9816222a24acdf91b2e22246ed81a91bfa09fc34987f9133a2d3426e849517fa094c5964b65823a2d92522c89d00fa21ba4e9c89b00fa21b24e6c041001d265e44c832511590c5607f831485670174159445f81ee117a18ac0f709290ace0168ac30eb104fe71486ca80bb0c5418b8567027e0acc02e4315862e159c02e85bd14820eec72480f708b50ace5208997062904fe18b805d0ace37e461785eb0be218cc3ac8d0680bb0c5c2b3805d164a391c09f8b2505660c566e6803085671914018413f8b260c5c2b3856b055a0c5402e85c1164a391c1d08431027e0acc1ac8df691eb265447a42b3964a10c44e6413f827e35f46f587f9133a06a46d184dd1c9506a64ca8876827f2ffc159405d855a0c5418b856b0ace04bc2ec8e310742290402e8e1f027e1c340a18dc30926113406b802116ae08dc151836e828729140d48372827f387c6e189d280bb387c1dd805d17fe04fc021845a827f096c0188143027e355c10681f31c2600842f3c063089901767228031089a38b402e8e2f0042179c10681f294830f7c5204e4d8386389611681f29227341c7034315855a0c5c2b38593062a244c2e08b251c4a391c1d083071bef265447a8df69c8f37e43ac8e369c4b2c9472383a1060e10c46be87f9133a393424984dd1c4a113218dc1ef0635393659280d3063607ac2f68645139a00c2723c3a31c6e0fd44e64913862a0ab418b8567025e176471883a1060e391c3868913147a113427e82a301b60eec18d81ef08b602041ba4e2581b60c6c0f585ed0c1e38944464e479c8e0eec6ce4e319bf20e8c61785eb0be238b400e80091c6200b432b4d9d89d6367218ac3170ace353c18a4e4b96762d344464d9d8926367422e4e1f805a387c724c5010925391e1ef84ed091d39167038d07001d381e2f6893f1c0d273627889cc9c87034c720ca9f0d1d38fe24984970a062b0a71ec2bb01d2028a709c013055e06aa0ddc2bf057a07f40dd43a98d4e384a156c2ad0a0a124c09783a901ee354c01683bb13310ea6282802d1586123a056c031015a0ea40104e3b85d6223a6e6ce2f08990ab6156812f09fe24cc371864900611b5627f86de855b373436a408d855a02325d6c0db175938e6056800e9c6f37e470ece2d00612bbe1b7837305462bba36ac4ff1bf2123a03dc07b0d251006275848e862f1b542e883170802387271ac8811c6734fc44240ef89e203ba718c0b91a0e107424a4d3d9a7a2202717ce2d07b2355c2f681c31bf538b62f582130be138ae14588289c53220c30a88869c4f256c3494e259b4e1b2a711cda71539051e0bc81469c3b1b5470e83170ba138864508ae11221387e01586570165244e24783df089a36644898a3b8056195a1d4c649038617b218bcb250aaa0c5c4f283a50cd617ac669864501f600c218bc555164a28ec1d48317003e17c43ac8d0703a5387636a865081df125429680ef0171386e0af82749c3313ac22b49299252236a1a2c3451aba27542264e17882e2b0a70ac1eb04f5384e17282be9c13116c702c03b001d355e2ae8d070bd91b5670186d4986b15746ab46d58daa38441f883a716fb37c422640b3815202cc5be80208dab30d436a4dfb804237d602e800e9be3)) (q (ReplayFast.packedGroup 6 0x6142e2814504a2068417e82fb05e60fd43328031047e0b320d0c38905a2068410381a6834300340d081d4828b061404483870eb2125c0578389028a1714097822f091b0b14347422f801a05ac1c48385045e00841fa848d0ccb18ec33e82090b2112360068429806206045ec422f8712068411781a703e5068601882cd03ce0b446318bd8830b02241c384970eb20e240908145015e0614128812f0bae13f40188233034e0b4417e8d8507362fcc23388bd0bf2231a0c2c4eb01120e1c24b8759071204840a28d7909ba164c2eb8d7f030a0b6c6c284fd00623714119867d0c1e1b2c40d880b03420e6c6c98bf30d720b1e2fc8d728343340416341858b2605146bf85d71af202bc26e812f034200841fa84fd006208cc33e860f15de06120d0c4dd04720b3401881c1034207ca166c40f083a19f2163cd7f1b0a35e44ad8a9d1106072e30f8884834f07041098b45004106862c981a1034e086c1b7860f030b36144ad8a9c828b02bc2b5839d004213f401881c1045e07cc1628cb682431d645208e1c8113022402e81450242072c2478493152234144b983f115860b1c6bb830103e20b3401786510ace17340c241cb82420514044805d025e164c26e8439185a125c3ac82c5058e072c35e86e50df21bec3478cb7001e35dc0a0864f09fa00c410d821d085222141d3c6a9074d10a61fd83a707f60d8c365881f0fd6221c33285f50852236a1fdc90511be2ed447f8363151e1b2a1d3c94b11e50c763768ad28397017409081450872125c16281cb196e19420e5c14500ba1de404481210872125c0578c2d0b920b341d3801f063a1c1c5bd8069089904860a2805d025e04845488d0504ae33e2090c4390eb2370412b8120828b01740a281cb12be123c24987cd12e602d40f883df001e157448941cb825e01742468dc113ca04bc02e848d129a285a0a2c05d025e107c4b0812f00ba107c1fd8dc08113022402e812f028a123442181cb0ce23702421c12f00ba02240a2848d1b820224097805d028a0fec246cabb091a05e2338c68d091a2a8a20fc25715ed0fee246894d05a5072e0e583f1091a37e40bc894d0396123416c81c90042036c22641cb892e0b1c2f8417984ae210a0a2c08900ba04bc4af848f09261f341ef81c9028a072405a895f12e607c449c8e06828b330c16840899afa33145ab805d025e362c21c84970eb202246c083a70d860fec16386670ce236dc0bc821a811301746c584390eb2331412b812f0112048616881cb1b6d02266be81451c22007c5ab83a71b2235e43bc805d1b1610e424b80af0eb213746178cc5158a04bc1c98593058e0c7411e8d7f1b0a100427e803102f2086c30786670d962a7440e827f06ea04846668149011206aa0a2cd9116ae1de402e8d8b08721d646be8c2f198a095c0978593083e0b4457e87b3028a28d220fcd7f1af213741c98d9d13a6107c6c14d9d8872125c1638d7f1af21d6412b84dd0d1e050427e8031046a086c3078d850d9620743938bb89b172d5c335441f9bde1fec3e48ac513a6362c20f85649b2333145ab805d025e38fc05a8d7d1b02279449880310c7e072c0bc8233043536065ab8c2f0bad35f65ab8c2f0ba10b0e1618a9c9af723242358840946b13f451a4d05891e124c1f880af0041331602e8a9108723702617c05d025e30bc592874d198a095c0e88cd3806202d416c4cc5985e155402e8c9d801e31ae12c868e985f01746ae80b71b6a003a5ecc419083a16425e3c17f00612d5e02e85671aba02dc661868e965f17241758de295f7068410d441f883e216a421c1d105b11de602e812f04a2210c3bc83f9089233c417e8afb0db11de602e884304a2113402f8779160335dc0074779908630a402e877913ca0e943358cd309fa0eec1ff845a95af094417985b695570e8436c4a9b915617d4457484390860e9a52fc4a91181274e4778851115636044e94a359b5e00c24e9c28f1539210e02e87798ace2a1218bc5eb1c5a195a02ec31700ba210a18bc05d074d049e4438845174221e202ec05d0ace049c18b87791a9e274a4eec46f1055274e2e484b50b9a217c6ee88f980fa21da3bcc31700ba17342df8567024e1de41a28a41077638640d448f580fa217a438cdf11aba2b0c42cc02d1b291de618b805d0ef216fc2268c29091e140427e8cd90776116a3bcc05d0ace16fc62883591b222b0a093c05d024e16fc4f283a50ef20e9a421c9e5074a1de61fc8b7c8eb723a442988ad0f8621aa248c77911c10c5e2b38a3f1bf215ac289801d02861a3a186c27b04ea0a840354143892e1d6454f40858dde1d6a02ec05d010a12fc51f408580ba0fe418b856b0ace02142de85c1147e112425a8143061a227c248884313291246483890f113e2164486849b11660c946a7849113ba21c2186c143062e021402e8a3f096a11242e083f90ad6159c186884311e90c362de85c10936164c6a7830c828704bc04289690b0a2bc2042c12700ba0fe418b856b0b2602142e58a3f0892050c44448439bfe2f1c6f94715993a1db20a1c4b5028623d45ff8df28287126c0a189951c4e22843fd880b0565050e24d8bff04f609e416d827f0d261fec405888b16761ae2042c12700ba0c5c2b3812f010a28fc2608cf1096a1c342ec88f9121e241c30a890d113e126c18a88b3046e050c21281eb0be2) (ReplayFast.packedGroup 6 0x105c1f24dc5801a15444fa4dc3897e35fa1edc02d1bb102e6016800b07b602e424c486f91620b744374dc18836105c1c8800e9b6f00b401586529b631bdc6034b5b82c22d6a056cd57015a003a670cce10dbd362e16e807a99c308646c5897919c200c23f6c7ed0d72323c2ff82df116135066a084589b5f08dc1b640b387b202ca6d2c63f066e1b82648c33d192136762a786329b370fcc24c4ad98d4e2b626cac49308a203e46ca49698dea25a26cbc31f0dc1364e14487c6941713fc50548438912210a2efc5df091d12362468902867f00b4017863d067e1b824b4c96909fe364663e84589417282c6098d8b89fe2b426c1c2a306e936065aa800e9aff124c6ca84508243156c1f081208bd302dc2f489509afb13fc36d4d7380e2003a6b2c00f00e21162697c93b001d1e7e3cf853c9a5b07244a84d058bea226a3cbc1f103de06aa115c797045617b42f884170cad317e05b825918bd33e601b8054999b30d40074207840e19f2108c21105a533160e082d08c6b18d45b34cb79a020cc41b94c5b852e057c0d54af98d522be2180c301039228e434682d6818f031c62d4ca5847a0a5c385830706dd32465dc800e98bf016c6974c5398a608043664c4f822a3652624c2fb02be094413a4c438aba18cc01886351aad30de38589b4985f119c4324be9822e149c67b8d9e97b30a8c08e8376977b0c7c16c493d84b224f46528030956f156c55b496592ca17ba5aac55d16a92ee612c893c976f0cc419980308f9b33c43e64159838e0562502c5a10d85080e68081cf140907de1018b3903ee08040cb47bb8ab61eea5dac8030e561fec40582ed18921ae25abc2f118852d1e0f48c5e968b226430f889a965f0f646c34b0b80be114257fc8910e86229257ec4bf00ba112a57dc887108a2ef443c4af7896212bc38d4aef95de2222579c06104f92bbe02e846d08ce21ec22584b510fd2b7e239882895b30b9412482ba957711cc4134aa388e620aa409c17110252a462398840821304244a24a8f875a2bca52fc13f0d42222a520c615110528d61b186cc93d333c4249493187ca30b240fc81f1261274e2818caa92e70b2c1ed849892df18f433e42c185821af24b0c4671191254612c8c36929b0404018494b87c20e442f5894988360c5a49ec0b712be152c169849919e2249406f83f309b5199e2b887b30cce059a49ccc8515fd249625b89e88c670f7c31985ea868b0cc41a2491382ca1b6244fc46d11b9210e2a58cf082df01740a5c4b5089504ce0a5824b02de04ca40fc3db001d1de61ed80308ed3007c648470d94ee0b5c10881d48803177c200435d88560d72338c499016e07140e0800f07660222333c1f105a9033e2df8650811300c405a849880bb02241fc805d019e1b5a289cadf1119023600a808c80bb15ac2b3805d019e02241fc8d2d0a251996482886d0e6222ba117c6d904a207a4117464f8c62249202ec089019e0fe402e86d6892b11b446f405d873e378402e442585be228a067c0cf09d602fe05f887e87f7236c49e88e0858b084c107859084830c044b7412f88ce22fa067c089097e033c1cf8d31019e0e2404484871c5a0d6a067c089025e01741fc83a3091233c4067894d0a95033e12b81c505b10226044800b070e0e141c48183019e115a0c1c6c3092e1d6434782c5176d033e27f818304821374044838707120484067835b005610942758651070e15ac1ce8e0b07f6376c6cb888b10ee2b7c7008ad905be378a1fdc29b060e37f21adc4fd059f1404018421d883a195210dc4f10061060e27f835b09d602241c38497048213741c48121019e04bc24a84250ca235e400685930b7e173465b864f1bb6060c12882cf04362d2410e881b07f6202c445887f195a2cbc5744495870e1d646db435b81120e1c24b80af0eb209041c4812106b636da246ca5f11bd10961cf865086b719442b5839d034334040d08020868b08d41b942c38c7e00c2120c0cf189e033c2e48089070e0e240908d3083970b141ad81f2828b072c36540cf811234b404483870016051406784970eb236c20ebc8ab115e17d445841a588ce2c2a067c4ff025e02240a283870712048424b800b168e033c00e83450755033e006800b070e125c5a3801b03ae033c3ac8bb707120e142c9856b073e0b0c0d285c10482100424a4241892e033c00d84010e1a0dcc3b482410b21069626e85930c9e176427e8031034a376c21283631c4609fc6fe895a834b08c41b681a504350b0e1cf800d00160e1c24b8b470036075c0678759176e137427e8031058610046b28c75113e243446288b311c612a438a42cd9b9a1b2a161c5cb0b7a08d41b986670306086a0a2c089070e125c0a28389091a1b0a0d3c86502a2212a0c2c6c3073625420a2c4ff01120e1c1c48121028a06140d38650845f0bf416841a789ba164c2b585c1073a069c12882fd04ea09fc6ed8425152a2d220d3cddb084a13745f48bb8834307047124185828a02241c38389024219440448387071204840a2864f1af2125c057875909ba04bc2c9839f073a176427e8021006208ac0d082fd1a0210944ad84010586376a0a2c089070e0e240908759092e051405781851a620e746808d9a830b061469841a183822bec0f941858ad60e7427e8021006207044a4414581120e1c1c48121092e02bc3ac8385025e))) (q (q (ReplayFast.packedGroup 6 0x25ce05b8a5712bd24f60e582cb0b8628b40e582cb0b8625cc12b848d177e25e4199893c9b372ccc2494b31803a2cc24b9c1cb0596170c4b986391876162424c83b51b7d25ce165848d177e072c2e18979066603f405a893d09320964007838b13750b2e0e582cb005e25cc2ab85590aaa003c05b895f09320fcc6cd8eb18ed2136e26d81d501be25426cdc2cb005e00b45df89d1068d25fe1ef897e9a5f095c6bb81ca92ff190c4bf497398962efc1658c6b0d1e25cc00742cb83960b2c2aa8d2f1d6202dc52bcd9b14ad36f63898696927b2a1449e49799d5e27c44bc858a85972efc0e58c4b05952a0e10c8654859731ac759868f05961264541800f071636f410c82150b212a0e541800e9d67003c34782cb09322a0c1c582169d5b123c24980b51d5e0e2c007492f876a24ba697c3e903951b0637e86c0977f072c7568eb91a5e2ee464483e91d662c945df4eb3839634bc5dc83e91d5a322475c8eb7177f312c3b4800f1a4a0e441f984db177e0b140ea4d2f83963ae46978e718772115a697c4c31a5e15547594d2f898639c452b8d2e9d73257c1f48d2f8d1e095c6974eb79d423ad63a68030842f16342c482170ca93ace52b83e89d63072c4af83e89b7b19546de4ae795ce239a669c58b02fe04f46694e7189860c0c4a981c91ce13abe2c6893f0b113ab60e5854d1ade1a3c12c8d2f9a4a115a61dc4170826162220dc58b08361632339c499016e0b2c4b8868e8ce31c1471d41cb817e13ac6f88d2f09d6116422b87050d2e1a6c2ef8c510b92173c49284990ce239f40438533085619cc61d81cb0d1d34be05f84eb1be20b047568651017e13ac6f8845718a2126405b85df124a19c45ea8d2e9d5b13ac16084570bbe31444928ea916590206040852c9d570b0432849fd84b227f2710c1cf0a9e17b22ccc5991c4223a262ac6a118a93aa62a78a389d4f198c2ea86969d4b007c4aa45198a3220ea332c5f70cc93a8e50f834e9d4336dc05a8bb902f2003a6dbc02b005a0222160c6fb0581282e50586969b0300b44b1833d1b0236da74fcccb0ca1378e6f188be9d3b2f540074e9b854a2c0a74cc3e1001d3a5e2e78c648bd309443478bd5001e02dc2f4850108aa00c4023826f0423084416b4e958cfe19dc106823e9d270e3422b43fd93da0ff2748c059001d3a3e038845a891b1be416042c78d720b1c2464bd584ae2f520a2c145110539f622b845918a239f2746ce7f001d2da65b488769d1721fc4f6c46113d9237e46f88c09c93392447b85b910a53a260ea82d49933126464c849294b728dc46d88ed11d6214452d88170c4929965328a5491bf118446f4e8782c215ca742c00f00e235825bccb7910fd3a0e4418af911093a0620984988307060c36183d5060539fe1c2856c9cfb0ffc24c4e7b8d6a1a845398a5e9cf31aec18183d9185939c67388a38836f06dc35c45e9816e17a473c84989cef173c34e4a25944a00c2696c2ff1cee34b40074e7987b20bf273bc95313fd39d60b2856e983f094417e8c1f04ee059403080209ce715c402e856e9ce3122c16a4e6f8a960752736c5051cd70cf436f4a25867a36023e7ca2504b202dc3e74d81816a05e4648c02b0a0a3244044c3e10111289632481cf1b02156c1f085f292cb140c51283df0c8e2592643c2591632152c64380469cd31b2c3078b54927b00ac05a849309320fcc599876909b60b5c06e893d1cd20f9400681d49cd30f840e8800e9ccf17344db4e658d4e1ab448841b1836606c410481869cbf0a7c5814c4585d631143f1860507da397a5a8cb5111d938ee2e78e3a9cc71bec35e4c7f866e31fa4f7c6f913dd3986005800d04b5397e38d87330e321d7c026826304ce0a040a94e5d8646377a60ec6051839283637d8a0c9cb714340034365876e0d926a3c29d1a8d381e32d8e06975f1c7c5d74e598dfe286650c84cf0d7930763538c1c96a3196c434493d816e24f204ccb51013109165a882448cc30cf4330412d8d8e04b2386c2510e19344e06e8d1298b3165c62c400384ba000a0b9c54502e508be00f822e90e3112443843658aae0d92311c5410c45337e27f8cde8bcf13042f34d818c9236026d8c4fb1b61316e11b8c5a9c0f15d470341338a8a04ca1d4c24907510d061a08c3c940f1a9c503443f8dee10fa72bc4eb1c51369637a8da49ba7154c6e94cc7805e331a610c4491841369e3638da697770e1c5dd41738c3205cc2bd4e558c2e24aa729c0350375394636180d30625393e33f8b29085d392e37286969c93169c2cf88569c8f1c2434f4e4582ba28ba721c3f90ad9187e30f87f310362a9271fcac30ad92f6e2a7856d0ade37e45ed4e3b85521a7a71bc05904ed38c62a7856f0ada38be6fc8e2d9c5a2ecc2f843db87b61b8a6e2c49309320fcc1f28e1f1b8938a622c84570dde31f2713c2a10d392e7e3848b9e9c4b00f4068806a9c4711a44164e218b4e214270fc00b1b9a1262682cd05112d38762e6807c9c270a1c4144e1190d226fa705ca45121521a62ff807d10d12cf610a8186947700b451d47978aa62cf20a0c25302761a3c0a087969c0f0d8c30889049c03035454f4dff918611844704dfd83da07bc13d4df19be211626f9c00b00ed37c622b8c5119b9378e460861f119133762478cdd093107ce0b081f29bc30cdc6ecc3390061374e0ad85709b9b) (ReplayFast.packedGroup 6 0x386407b83b9076e2604329896d15e11de670684ff091e124c4f285810ef2161422f8d988ef313fc3dd458189fe124c24781230482257c05a87790b0200c43258ac0925f190436d8d530aaa048c25f8b2b0fd2376438b49258a9a30ec71f459f805a167a2d5c5ab11dd1dae24789e509261c7c375876b1b86394401e802d003e0f94006855713e9216e09187e90dc61dc46318031153e3a0469c481f891e00bc0158ac31afd1dc601680f919321264006855707161dc23f4c64d19821b6c19b87168f77365437146679142377c45a433d8d1e09446b7839f00620cf405a86668b03330c34785811ae21b8a1b6c2f5045a0db23c2c48f12be1d6e61d8559103d1bbe175807a8dab10bc33d467382fa2e0a330cd0105a10c766ae844a82470c7427f845908ae0ee41db81230ca619044ac8d530086003c56e8d568ca733741f28c99003a3232091c31d09fe115c1db83b91b6a048c4b9800e82470c74044c95917aa1f3c12c8123001e257404446458a9a1a3c2df8db506cb09641b246398c6e19422f1c2510db20bec0f482d68b3f1b8c07c8c990932163e1c5897487b7192c1ed45058aae1a3a277c54d093d0d96514800e863b0d9437686e50dde0c74277858f116a239428284ff08ae0eb448488fb1206184473e859f14e21f4c3f486250ca231c442d45058f9e2f5428285028b1f13bc27f83650dca1bb46c0858f08ae0eb418e8e7d0bbe31442468c5f093619446b78c7112e2003c347839f0cc2091c2278af10092183c6f28e49110e338c65682eb192e098c0db87850d022a9a2c7c7cf17aa140e01881238a06191c1ef8b2b0932156c6df40d78246035c6764505805a3242277c4ff1be1096e005800d04b62cda26dc05b089d1236150891d00ba1a721d1c6ed0ca10d9624683a30f9e39b41b2448d89fe338436d43eb93ca17ba1d1c3a30a06274c36f86db0e3e105c1f586730ca1106e14f8c4887d70e8c2818df087470e8c505865319ce1b6a1e8c75b11310e8e6be82190da90c7637883a3063a140c4f943a3863a140c2f18df086cb00c42818c80863b0c743788031066e1b5218ec6f10a0a301a160c6451819059e2b7856d02ce007c1d1425798760e2c757421b8c8a17ca0c1c499091e035405c4085839601bc0c18505067a39b42f18d53010a1b946da80b5067a1414015821b04a2124c6cd87691d11060e03781830dda0c744e98030830701bc27f8182843b1b9432842138ab2095c018896d0c9a334a0c1c18300de072c12082c1042616fc1b2821d00610d960e585bf03060b041f481830582072c0378241006201bc0e5864b001e24bc55e8c888583072c0378241001202dc4af80310932192c1ef83d1157a3ac2120c33b1981084e0e582130ab201bc018864b18761b8c33982130062072c037821d8c962af420d421380de072c1f4800f042625e466080308427192c1da8588830701bc0e586ef09de02144f9896a80df072c16081830aae15642aa806f016a04041b2406f839601bc2e182130e0e1a5a109c21300de12340e585c3030615542ac85570d1a0b041f480b7091200bc31d821104820fac2c789f104390fae22a804704de1a72120cb31166624c2109c1cb131a01be0e5806f030615342aa8e9e80df01bc10981cb030615341f485830b8e155416084dd08b601c41f58e33115624f452d4213858213b40e581830d1a0fa405b80310422072c0c1854d0aaa194437d84b90606260c616406f8396060c2a685550ab2155c34682c109ba09041098419001e00c405b84550422011c34e826f01b601bc1548d1f0c72136c49e463983ae296c26dcd3f11bd084e0e581830aaa15642ab868d0582084c017800f016e12261a3821a848313ac1604213842627c4541858e8427084c018858f001e087610789fc8427087410989fd001d060e0e58183156609021b2c02b001e096410d42cf948e00c2120c2c10a020902165c6a114e61b2a120c1cb04821d3470742c58c8a2d52120c18313a2072c06781cb1b6a072c160820d12f200c426d89fd1249060e16081cb0306170c1068241148e0b3a120c1cb0582060c28085c3041a25e4120800f0062136c4fe42418b8608340058924841b106420e85888307312c10682cb058214040e582c118d6003c0188d2506ca0b140c1824105aa254c31c8302830731ac24481828c730f5424b420d839636d40e58a8505960b04106897f0e9a00c405a8639001e0f842f5805d0b0a1eea4bfc20d019e072a492cd251d5d08361068dbc8c7303fc0808c86843739bc16c420d83960b2c16084f11d5e25e410d820d09b619444fe8e8c841b19140e785f313fa3a62104c20d0412162a26dc20f0426162a20dc97f0ca10b2e27e82c183960b2c16084db0aaa106c4b983e889b7072c16085550a9a2872160c2cb0396136c160841b8b861c1431c8a428583072c16584db0582263c067892503960b2c26d898f0582106c09a856f0ca1295e234883a924b072c26d898f124a295c0e549258596072c26d802f083630ec2478499096e249405b800f076a0e440c087d70755136e0e584db0b86262c1654a5785960b0406744db9a5e0b2c16081cb09b6033c26d81cb042e25cc00783850ada287675582ca927b287447944db9a5e072c75a8db719390b2e0e582cb091a24f42ac855507d202dc4af897309321da401783d109b5)) (q (ReplayFast.packedGroup 6 0x233c4208837105620e44acc51314c9233e358888d06c6254407e8ae1103a1f4c2bc88cf09be23724a8cb4d103a1f4c2bc846f11b9224e2e385cd112524d670d802092670a0c5d2493188de2252497c7bf097e2f3a486c6970d36198c2e685c7053e235e3f4889385c201dc42dc02d01fe355203bccd900ee113400584d10749207e2e787f18df21a5a3f4c44f1a4e00ec0058da2893b322c46b88e5093a231a1f2c6fb1829087e61d83e482130d341a7821f02111f8634683908f9f316c01047c5860e36bc01047bb860e3514010426585160934132478581be11323bccc71002a1dc603382a119de025a3b5c6fb14311da626685a08eb72d3451082b28ddf13d471446eb937a31f422b46e385d608943f0834c8c73153c2b8816502ba074c1f9802081fb12fc264889309be2252044c0fd1cae022444445df8fe219e2044c08917d513fe2fd85fd0e650e8e2a68d4e842b044c6c140fd8bbe13fc04481cb01fa190436d86f11aa6021410a8c9508b103f627f85df0112072c04283a30b7e1534492868f091e126470080890bbe072c07e83a30b7e24942a684ff091e12643b480a91c8600821d1c5df01fa02240e584ff074618e436d430d9b920c321d1c0fd0746177a07ec0890bbe072c27f86e5157a1b7c32080fd0112177c0e584ff0dca27cc10a80308dab02d464c46a38a9a16f42c440fd81fa03e40d089988cd7181457b8c1c8ca71b8c4b386de827b04f40c0464f81460afa324c5590f89191e0b1829d04e916ae2a68d488b3f161448385af11d916162da85aa842b13fc04485df0396330432385df09fe02240e5802b0c9a021466082150b0a00bc2cf45df8112177c5ef46478aaa3212319c54d1979177e04481a48b3f194c22c45918ade058401045858016155c2c8838b192516062aa85c705810ab625482ac8a07168c2d788e88917168c2da88f688bf035c047408b86e6022c1b7441f99e61a4a0d0c1a10931104e4f88b850b210d0632485ec841738ac42f41ef807e003a0f6c8710f7d079e0b081ac8343104c1c58c98830726a434941238ab2162a05bc99b0d8502b619b86490dc1022627f80891be213fc05680b7096a24cc4d887cf016a00c2056c4ff016e048c20f863115de06840f381830a9e36745548e751636193c05689e883cf00b40598cf1097a2dcc217867b03ce07bc0f6893b14ce003a0c1c1a1083e117c0918aef016e18c427f848b19e2082c5b9802f07be060c00785ef1502017c5d98e148343107c22f808902462bbc05b863109fe140c578834103420eec10580fd13310686318893307be33c466f840d0341082e05b84ff0c622bc41058030816730f405945038a9e36745e1856f0bda19ec5d982330f65122e61e866b1afd082e1a0820b0cd6365425e86d488bf02dc27f863112ca25da20fc4ff0112107c6f840b3891e02cc249441f88be13fc05b87cd0916160419a82f51d42107c2814581816e13fc3e6848b08be16043238a248b03048c05b84ff0f9a3434245c4bf1269117e04484ff016e1f3c6f844018dd6293a19ecbc30cf506862f781e70cf502de27f8089016e12d420040b782460684480833d121a02dc4b48de8816f13fc0448df10246068419e808909fe1604577845f19e212f405b8d8488bf02242ef433d89fe022425f85de834313fc0448df103420cf425f84bd19e213fc044812308be0cd42458ad7045e360466d445f83420944347833d097a12fc67884ff0112048c2c08aef016e30ac48e8e7c834313fc0448df108be048c19e84bf097a33c426084ff01120cd42458af1177236043288d6f001e15441cf8dc10ada00c42ec81610341117e27f80891be2048c19e84bf097a33c424d84ff011216045778585122a02dc24a845f101e1c9c34985a3113d02de6b780b71a56003a22fc6a30bf2117c4554585867a12fc1aa458182461c5c6c08c130dbd122e19a8aef0dea08ec370863d171902de05b89731c3e1264205867b03ce07bc4a8445f8d721f8c64d8d8c87b7199c439433d811213fc2ef431b80421b0c0f8856e84fb019413e4213850a1bba0adc37106360dd207bc15b145d022607b80890aaa18cc27f8d53190a2b44018408981ee022427f8213096a24ba109cd530aaa24cc2498d9501f201744bc40f789fe03dc2a682130c6e16f45788a2d0b3e25e2109c0f709fe084c325864d067a0f6c4928cdd08b10f6e07b82130c96193419e84ff07b633c42a6805d0b0a337c2458d0b1b890f6e2a6868f091e124c70b8a93008a35fc692845e867b15343478d6f04b2003c1cf8a2b0b820cf2109c0f70a9a1a3c3dd84ff02462bc46be821307b6130425f885b0fd21c5c2e083391a2e16221edcaf10a9a1a3c27f848f0926207c6ca80f9008a00c402e875a84271eec27f81230f0a2b0425f858081ef13fc07b863715e2084c015859f0b8a1dc2109c21301ee18dc578876b097a35f437a87bb07b600c4217877919710f6e27f83da8ef312f43bc85570b060f9466f477995e227c426084ff0b220edc7208c988ed703dc109863715e213fc24789e51b29084e07b863709fe09044b18e71006103de706865109fe124c109848f13ca35fc07b8c1913760edc00783e90d1e094c3b542138f761de427f87850c9625cc1f48e0d09263ab405a82128f0b13fc120812312c62b0401884bf0f091eee27f89a11362) (ReplayFast.packedGroup 6 0x2a424b40b38c5e19ec2928521085600c4059855506b1134e33a84d30a4608cc2e2862f0aaa17ac61d8b1f0061134e11c862f0aaa134c01082330bd60fcc5f0852c89a708e42e2862f0aaa007438684d30bd51c3611985c50aaa28b401846e18b8a18bc37082330e1a290c018470d8dc208e42e2862f0aaa17ac33b83ef09a7134c28846e18b8a18bc33c44d59a020ccc1b944d397f633221c4c8c5094623521b8c70313560dc21c0c55507010c3637b8c0284eb0e240068cf4829b1bcc27a86e0819305340008b7f04c203243ae42058d960814367422f8b86171c03e41c58546278a09bc65f06a501064538b9b109900ee020830d007501660178346807701040e289b9026e1b9437e805904a20bfc2698e25007608441a38b1908b101061288275045e04dc00489b90df61a3c50b84d50082358226ac2ff0e1a006c00f84d513fd134e1178137001226e437d825105fe2e4c00f801b09aa2812186c1c5026e08bc4dc86e50dfa1bec12882ff14ce00fc56e8b47068e0b5c0178041186109d609b82ff00be299c0b28adb089908be09b800b001226e4372806f0cae257c6168b0b1a5a10e20e2c1370012094417f89e1007a08bc5c9413793fe26e437286fd00b2094417f8657154204dc56d84d3038a003c3c7868f16323a4a09bc30d026e07a4007879704ea15443474797801e01ac010827717260fe434a8d288caf12fc0374275803603745c9405985fe1afc12882ff054209dc0308c17010a01643b88275026e07a437e86e50f1e00ac0ea800f0ab6008401686f907ae17ac32b8b2307862d1a3c7c251017608441a38a768ee3094417f8d0315e91da6343824b049a1c845e2873f0c5615ea374c6e913b21da435f475b8a9e2f72364c14d087a1eaa31cc28503c116563078aa48b1b133c36245878e061b12241c2490905144e20c8e7c848b091422744db88de2392246c07300e20b3c00744558b1234dc1f4427188aa03fc75740b784a6292c69280b681270a843b8806504e2024c04b86fd0d91122666b858c81b314ac29980d9023d10964e4869288371a944468415811221f21d6ca8d0f2e2a14007839f0c7206521c6c883111a185426f86ab0d9509c63b8848d123a30a41fc84d6848b0fe4226419f97220edc2a685bf14fe04d40cf816680eb26342e18075048a2704473424588de2e2c15080751592210203ac98d10fe01d45c58245054209c4180c555150909c658e846f1a2109165c582a104fe26342e1899110fe09141c689dc848b09c403a85c31322091428885550c5e2c1c180438d902a1cac41486c704561e3c43c43598a2218bc66485ea84e3170c4d2849b04e2170c3d68bff089a017c580433d884a22da138c2710b86389c4f643018aaa0d62138c5c3131a389c1fe88ba847f21e4613888a8457144c43b407580ea05743ec40758a9a170c03a822b1cfe2e42115c22b00e9076645a84a311490606017823e80eb170c2a68a2d00ea0604018893f041219ec33c8705178506062a68e670056060203ac5c30a9a003c2c5858d0c76345c03a89c30b8607645c5422b8a9a170c2b6863b136e0e140c0858c83b32ffc2a687d9145a0574138800f03b200c431d82090679076603a8bd108b106ae27a852a81fb0b84501802d19b101a603484dd01fa0acc24d8bd3176103f607e881480d31a840348049089a126c3ad40b781fe115a034cacd00d21e743c1885f10f22e9443b40699b4e2d3440e878300d2189c0ec4069959a217c13182eb05ca223a01fc81f121a1b9437e86fb016e1a7463289a504fe06ac115806909a212fc35d803f0d1a15542ab85591856113c0248e051c1211641dc84dd0a162c645668b43169220743c18301104e20b45d2882a860324c42378867126622a201fc68f0602083428580ff08b60edc1d2844f007e349a180c45708b20edc02183a51a4d090e414816d88de21fa034c22b016e319448686e50d3a1bec0d58013134a1bf440f844b089a2794497816d00ee0e141dc83a5003a007c0348c67007e142c0158243035e161c347407788b6115c07f807682db067c0b683a518562c820b6c01d003e01a4004816c845702dc0d5822b0a9a0e841cf8301089a29f40b081571bf50c063eb8ada835702dc4d28c65121a1bec37e86e5103e06ac115839f05c20c04226885b19b10c061ff8adb0d76058407b856f1422003c3468075060208442444301911a0d8c4fb882301fb1cac07e422b816e112c7438ada835702dc63289a511ad050607f8cd881fb21fc42f882910f22f5c43b40b7921a207c2e685c70282351c37e80fd15b6112c226806300b600841cd800f1c6a2f5405b40fd8dca1bec07e845b08ae01c40398e3515fa006c5ac850b082a0c040d540fd803e31445c284db01fa38d461a8a39071a003a07ec01f170a112c4c48c51075a1b942c986fd111a2dac0d5836304562b1407e422b911e22bc4ac88ac81fb03f440e87d30af2220a07ec6cb0e8603f20d5c25b199905062e3890d0d2a17342c986fb0dfa1b9440f889308961fa44c48adb0d76106c70d868d0282116422d84dd16820eb462885eb158a1ac40d58d1f06c625420d5c841106e20d441d882b0a2616520a0c89308962b6c2e387e9121a1a5435d8e1b0d1a057c0098141083626242e685930df61bf4372881f149600ac07f818708ae06ac1d6822b158a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6055800e80af015c007405b80b6003a021c043001d00ce019800e8017002c03640bb801602ea004c009017514164178831135a20fa262c1d9114d130e4a78a16897339ac018449f8996224a243c80d10f10fa6546883687ab35a445f43cd9cca2cec45043cb81ba2b6c25f805f03d21dc21bdc4f50dd5024e00a8093144d0c4626b83f30bd625241e54257947233c212ac47f08fa03041bd8936804b008c012862c80e301c41f44093854230a4049852914e9087e4fd8260842f0fa42c18e8e83db0194300416795f22a3c52a413b8d2e1a74152871281a720a442f828310f102e60398b4a80df1a34035c25304a901160f6806b008a04ec25c80d2808b01ac26184c512a602fc0f681cb011201bc2df854d0ada03dc3478045041a085c1c28a3e808b022402283850172085a022c21f001e011424c41438112223209dcccb02ce01ac4a981ed0396050c187813b0d1a38dc1f4413b80d6254c0a1830f03da072c0b3813b0d1e2a345ff8257133e349422b84870fc1095e2df8e74828701ac25c80bf03da072c044806f119e050a0b3c06b097202240f6806f017e0a9c15482a1028708ac4ca82571bb901ae731806b03da072c044806f119e050c2df854d14c2389c730856f0272059a0a1c08903da01bc0358db3017e072c46783111bfe341468e8a9b07f628dc30985f502850c460f688de84af226c44a889d111e211c30987a3102e16e2069c0bf01a5050e289885080d701ac35e86fb017e07b4069c9ed07f501ae03581ed039615343478045092e124c21c849e80d701ac0a186c301a6125a0a1c06b03da072c044806f0286095c282800e84af01ac0f681cb011201bc0a18d7680d702fc04481ed039601ac12b83d5001e1564361806f1996353c4cd406b811202fc73181ed039601bc2e385bf1b761af434a81ed039616fc2e386c3140a0c441ea806b17fe1924347425784ae163c1e6821e874f0edc4ba4257882e19546e6802b07d2095a16bc0db03e209cc18941ed85ae07b44c442d7910a0b5c3f8438392ba112a16bc4bf08962574699403b85ae02246bc86b10cae1b04354803b010a02fc22587bf072601244ae803f0d5e1a0c34083a711fe23ac42a81510b5a1594140838292bb0e8467f46a9915e1aa445b46af90da1aa443a42d7910a1abc43e41d585ae08440ea48e799fa1af246bc5b910a91fc605f88868f0f18c427a86da8e5b1e6c5f240d98776103401680d88df31a5c3c3869a8dcf141c65543cb88ae116c07f8b4116a6142a12ac2551a4a1222156c8b51676229415688a8878f0f2c1e343fd932a211a05fc3fd0e5a02fa1fecdb307fa1be462380bf817e21ea1fec0bf10f61fc42e189ef11ad02fe05f87b1017e110437c8b7b07f91a2e26689aa89071afc4cd88e6817f1b9c05f8e5916f202fc37c8a26817f1fc42e1888310f227bc4ae887d017e22043f8868b12ba173c422885f111a2ec43558cfb090621da345c95d0d1610d443e468b90f61a2c396c72d13de1be4513869b017e137422c84570106113422784d117091cb637c87f10b8627bc62388d680ef115c22d807701fe3364227468b8df22dec3f885c313de2abc46b40bf93de220437387f10b9e02fc3968876817f33ec34580be92bb1fc42e186f90e3e072a4acc87b12a311a4414468b8df21a2c35f472d90f2217c422872d1119011e023800e926b1b7408086da81a3342444d86b311a100f612882ff135e0b5c01e80d10ee119d608e870b06ed133e2aa867486170c2c26745898c1e3152185c30b1951122624485888bd3094c2f44933853a2bca498c3b7074524be2b6890d873a0082473c6bd17561afa312ca491d2913ee27c84fa8b7316e431247af85420f0a2f4c25104aa37540e945258a9e2e8a289c625102e1d0a27dc4fb00610d962a7856d0ade38b43d983479776105c2f643438a9e2f541b28a1680b300b402c42d184a20b5a137c5ed082e17c207cc0f904a2073c10882d104320ffc137827b04ee00bc1288bd50d1e116c0b4855b0bd2007c1f18b6684df0944108803d166e3a7207cc26f04a203e45a381d104f61a3c2ad800f1c0a00f41698347068600c21a3c02d0a260d1a07cc2d105ae239407c83ff0062144e283845884df094450482f305362d1c13b82d10a4a0b5c1988031007a03441ff80bb08b62c94289424585fa09bc122478580c61e12345c3030df2272a223c6fb1a79097e3e587af0d16261412f844691cb0b5c16880f9068d233e1548b2291271e3c22681951be9213668082d2906f2cdc007482b8c560cac366481f8a862f223d6c557076e1e5e22b84f304e3116c13884568f1f335468a475d81e214b2386c56f0ada05944ed46e180ce132c22640b78a9a298454680b68ceb346c2f5874d07a600c2291c20d1d5d02de05b85228a4b0ccc168452384a6349422d44d38c26241a12cc29716be0c1c49a40a58c5e171405286770166155465085ea814b171431785550bda17ac1c0858902f60e2c00780a5003e31ac3ab40a58b8a134c2aa862f0bda17ac1c0858902f6303c61d8031014a02cc0108239161219ea052c38b001e007400d80a519921d5c2628e790926096458c44d381661c441f7c5c5047a0d64059862f0aaa19ec5c4858886b318bc33d83ef14c502ce2e2862f0dc2134c059842d0cf502ce37084d30b8a155460780b28153) (ReplayFast.packedGroup 6 0x3fc0b740838896113404182e0833f2acc449417f88ae116c07f828c819f10b40674107822e1352067c4c701e901de2f685f1082e0f8a005c077001608bc08386970de2376a005c0cf00160f0c03b800b0d3208740838d1e8017067c0bf86ef0016221444382170bee20fa10bc5f709b5067e0838ddb02ff002c083807716ea392c10b88408017221406780770c1e0e9c44381070552002c0228b751c9617d4479854d1722162c1dc817f00562ea20bfc50b006211640bf8d7280170a840678107033e368400587131325067e30780cf05520054150888500ee0e9c4438c0b0bea23c42a68b910b160ee40cf8073178e35ca067c107110e16e4067858100ee392a067c0cf19c6221a209c5570ab2003a117c6fd0d2d041e083888480ef01dc442421788de2b9a03bc077020f184c443407780ee033e067888680ef01dc44140cf8c22221203bc0cf020e1b9410b822f0b7e289c37780771d15085e067860f020e180455e8b61180a1b9419d85070b8e16fc49a8acd0d7a221c23084d10d3609fc15582170826113c0248cb1019e21dc3078601063e2a6c16e8b9513bd118637286ef008a120a1b1c05b011d0a7e16e89ea820f242c48285b90b7e17d449e40cf819e041a0f6c8a7094222d2083c3630b02221c32885cd0b72022437785831032338c00a803b0c2222bc5a7846f1072041c43681ed08c1041e42a82250fc60bac1408811102a1fac39583530216041c14f41ed85421de40f645b99c0e23f22c1c8870b02160c671446188c223022c1ce070dde206430884231b95159e0698567089d160647d89090c22240a177c62f0bd90ade17781e30a2909de2238165056e113c13b839f17fd111e22382788a5301540008e528a3f1aac30d84e51539142661489148973253c53044298aa2247a187cadb061e10a2069c55301a5117e1d08a0488532b6c0b2842904f6111e346891f17fd10a656d8165089215c46e980d2878321142dc8878833f002c4c983c30a9a11642848b610da62a5c530819f02fe07bc22f400b931a002a19dc6db0dba0cec5b0437989f612e21b3c86508d2209a14fc8d70c2e186430187bc80a707c414f805306ce147426384cb08b2115c0cc8b85089d0d9e14f80530df607c4225844d06ce0e141d2801d18e6381417089c31a2e0de42c0865086f3112c1b38385089a07c414f83a5003a31cc70282e100a61bec3778da10e12112c1c286fb05561a742c18b0510d10d9e0f8844d08ae116c27b8cd880a707c4029845708b613dc1bc8cd90fe103f662b8c731c11014e5d3869b0d2e0a7c0f886ef07820e146108b8501fa00746af83f50b8e160c07a83670d8a2c1402943c18d2e0a7c0f887e90fee160c1db8c7303de1a3a14fc1f1088e1a5c34d86c1053e131c2ea8379045f160c117437988ae116c27b828d99b237cc1d2844e845f0edc6a741f18272289c15081f11852247403285290a3a131c6b386d683e304e451386fb021e221c37781f10f5e072c117888d1482222c4fb881b101621ec11f89ad10f908be51386fb150e2cb20f8c139088e289a09cc00b027207c437d8ea7051a0f9442f822f10ed0a36377888c83e3002c69e416f8e9a10a209cc00b16ea34f2029c88710ee38446f5400b801631c4029408782721a3a029cb750dde25c40298bdb1659014e1a18b2c801731c4443800b0df61c2402986ef02de217c43c888b12e233441758c970bee22142a784c3142e06541cf824709361bac2b840538dde16fc4458971165a130c50b8379048e217c30186ef0396334443c884510fa21ec1758c97094606dc10f8053009a0f02005c5bf18e200543778b7b010e116422d8d6109ba13cc6288a0307760034146800b0a3e15c44aa81f10d8a25c451c8b2c8017221c377808f0a6a126c06e800b099233544b885bf1472222c6ed8e831036202c332428d9d4a10c2043c69b010e0a3426e8968851b217c3778b7b110e31c434d808312e60f942df85930abe21e442288831116223430a85f705d6297c4428e7b103a206c50b84c309361e0c3e9880b048e0de4226887b14b20a324b9c6ef12e321dc47a888c92df129c399496b89ea25a65f6845692cf186472a4965894621ea164c2190591257e5ae88f092bb384c42f4869948a21dc36388691bd5254e03e886286f71bcc1bd494b86522c3a4a4c2ed095a109249bcd9108ad23ae1948ea291bf30cc35c48cf89360506226844b01fa0b840a08456912b05bc4c54893955e1fa241bc4a7162120ae215880c902f1bcc569835189f61b6a113c22706a1203637a896e8cb319e459486588fe3131c226452384763352038c45b08ae01cc0388522891b0edc1dc848c880b280431484048eaf18a41d845df8702177c3ab47e189ce0ca436747bf823a1c2c0e2477185d626b2375c149043d1b8e2b7870d02ca057424f46c18cba112c37080f507ea1032358c5c913150eb62a783ac81a715440074069817e3a5c6268aed0b9e034c4c580688cab011450a84bf13121efc5be82d700ba28444f240d18caa0342357c40703f21cea32bc62b0cad1aa63038c5912891a0630e8657864e1b3232ac0890d61192601080f700b518b6226819500b51036218840d09e6115a300c6e50db90a363508c4482130a3408442c79b120b1a2c7c0891295144e14086e281571a44096405f8d5a20aa007c05f001d)) (q (ReplayFast.packedGroup 6 0x31fa095c6f704ba09fc5b786b9025613ec19b823106ea0474715412b89361bdc0ff8e2a81e30314604409b90161a9c17286b9094e026c27f40c5854a031204dc3ed0f1a1a9c1728249013604443d540c5858e0314078880b0d4e0b9435c83ed0cb61e343c08249050a1cbc3d5826305c60adc5fb812b0e662fe42a385e1057e00d439040c581e2202c35382e50d720fb414386f301121e3412488a70f5614dc0a6809b115e17b40da80c51b2e0aea062c24905ca1a9c3c682870de6202c078814d0d720fb404488a70f56026c45780c50d6a131424d84f91776112a04dc6a70a9217f404d414d8c6218dc45787f3115903c640586a705ca1ae424d82870de602243c6824905de229c23c82bd09ea26f418f81ab0a5e053421580f105850bbe40586a705ca1ae41f682870a1a0224020878d0f0209241778389050a1cbc13182e303c6110c5b681110e650bbe40586a705ca1ae424d82870de613d44de852f01e232fc22642c780822222156c409066e0d42152c2870de60a9419c8337006213ec415842b06c214ca152c2870de61b7c27a8286851b172c57541918b9608f40c88572850f022440586a705ca1ae414388cb008211b45b1428790160b9415a87f510fd069e239852881371e345e585e10135044623c843d02520ea2062c5ef036a29b415d409b81360afa034c7810d4e0b9412482850e5e2fdc3644041808201444058b5d034e1bbc3c681110d4e0b9435c849b03da01a42ff88db018a2332141c1e31a3200420f6c6ed0c621b7418f8ad9036a0fac225404180822232088c1a70082202c172811111b226b44644111834e202c35a86ef0221069e020814283230e84727406991c20314469405180821e0440586a705ca1ad412480510d2e1a7413f86b9130e098c24d8149009215bc2a6854f089a072c117849d0bee1bbc382890a80a30144020878110161a9c17286b50492173444681430d721bbc0348263192e07b445440698d4e1ae435a8775093901463c082e5049201044468ab504fe098c02486ef0112202c35386b50d72126c226849c80830144020870900d21a6c152807c808301a40208781116217dc2ff88af1156153c0c8827f160601f20c8c25d130e05242b785cd12a501a6020887900a21c143c0825d15da2dec03486b10ffd01a612e895d1089014643f806900821e3440586a705ca1ad41248b130d720fb424d80510abe06440a481e31596149439b8761000e0624576815303da04a44938d5c832301a402885c905ca1e045118abe80a3220440586a705ca1ae424d806900a21e0412487390082054443c8aed108901a663b80688277008c051406991021ad436380070b9a04ea028c80b00a201a44d1887e80d301440c880690396202c17286b5056a22ec0d3855f0bfe0b1c46185550c5e1c1c2e185df0bd9069e40586a705ca072c3c082b5117a13bc2df854d0ade052455f827f187e1c1c7178ae880a3064403481cb00a2069c07188bc834f01440c8806903961e042ff88c30b862e7c576882f034e0a1c4254051832201a40e582830bfe1e0402887090d32170c443428383221c2403481cb0f02014461f825d1c8e170c2e38b5080a30b94124827f054a0a9c4c38263034e05240288a7f1069064603481cb00821b1c3c0880b05ca1ad4124825d056a0ab445281910bfe22c42e187050d3e09fc13187c700a22124283882c8323072c2ba82b5115606442a6898d116217dc45784ef1c5e15ba0d3c2e50492098c4c3825d0f8e1a140d3406980d221f2088c49d14f501a643d880b05ca26b2020c78d10161a9c12483250e622b6450381b505060a342af8b5d02220bbc02088bf039614e42c188b88083092440587310f1a0c9456c81b505060a342af8b5d02221e043e18a0701860fb417386c704ba0ad4020847500d22db428683fc8083202c398878d064a2b640da8283051a157c5ae82ef140e0d2c034855f0f021a9c124825d056a01042dc83d080d30a0c15a86c700d104461a5878110160b941248441134604444d683d503960bbe2aa82ee87ab1e0440582e50d6a010446586710a090a36141865b10161cc43c68325140e030c1f6824905ce1e0417286b5051a261c131873702921f6c30585dd16ba1f6430084410886072c30f83d48c03202c141865b04921e3419282e70e620fb450380c30f020a3439b87db0c16261c56c85e10ec204a40a9818900321edc259c80b0e621e341928a0701860fb43538249000e1eac286847909650a36141827f05020a345568850851b0a0c13f8e768507202c398878d064a281c06183ed15b2092417387810d4e0b9414680350e6e1ccc38d87610eee1d243a788870bfe180455f828300aa32cc22180a3004615dc3d546018252054c39880c3064a097415a8189148a17dc5d080170f32008c30e899d014611dc368428d84c6099c1408129110e1cdc2ff828c8b7314e42c1c4790f5516060248267029239cc2b9854f10e1141e3388c768023158c0084347868e1f8a26dc4a70849120e3818a4e88c308d4385811d159e0dd21e6c3eb04ed0d1e24d8452851b1d840a940a981be036c05483e1008d09de02d844e848b00342ae8076810b334404283cc845f234425188c0843b153c50887b30ada0d1c2f840f9848a03e20c2c44d0896018c0c2421780ca09da0b7c555160a2f541db845708b6) (ReplayFast.packedGroup 6 0x29ac09d405590161a9c17286b907da00dc0f1873304920a0c05680170f55013e01b880b0d4e0b9435c83ed03c6000c01180390e461e243a5804100f20d2c3c08249025a0a0c14a82630f56110c67c403980820134483878d0f021a9c17286b50492097415a80bd095a030c17188e3057a09fc385811d063e056a011c34b0f1a1e0440586a705ca092435c80c5004612b406182e3057a0c7c03f402390161a9c17286b907da00dc0f1878d04921c8c3aa804f000e062414180018f56015400b800102520aec15f832d0145005e01b880b03c61a9c17286b907da1cdc3bb87330ebe1c8c3aa878d0492054c2fc81bb0072028c01180e9002d013e01b880b0d4e0b9435c83ed03c61c6c06280030f1a092412e850d0e160474025828301561eac5b781c5063e2b64503812908f229ac5b64003809a010408889071076000c02a846b009d044609582c7000e06240888055106211c44654111825601041638007047a202c35382e50d72126c01b814908ea2bbc0d38573036a06ac0888191073e0e842b787d90026154c0d781b31aba0da40c38e39041e37b20d3c475058e202c35382e502561ae40d381ab036b12a423588328357013c41741a790162d742ee8475058e1a9c17286b907da00dc0f1878d0f0209242208e2b04c60b8c39187370e961ddc294804f90161a9c17286b907da00dc0f1878104920a2c027847116d904ae02088890a1a1e0440586a705ca1ae40258e2b01e30b8c055c6a7049200dc40582e50d720fb414187ab03c614343c08263088601545b6404b806e202c0f186a705ca1ae41f6804d0f1a1e041248d9301560a24503826305c62fe407884430095015601b880b03c61a9c17286b907da02b44b7404b88f22db201bc78104920b941338abf009a1e3440586a70d720fb4065804b0abe00dc02a872317f21d543a582c705161eac2f082bb057e03a401a812b014503c6020878d0d4e09243d5812d0bc22b6202ac78104920b94133880b0d4e1ae4222805480ff097403f8b6e80ab1e0412482e504ce1a9c3c6880b03be0afc01a82e701d20c7c35c80cb018a2afc12e82b5058e1cbc1458b6f00aa1d1c3a780a30fea01fe43f88790f7e38aa01bc78104920b94133880b0d4e1ae4065849b00922afc020878d088600dc07881df05ce0afc074847901461d4c3a4807e81e300dc22180cb09360fb402487230e9601fe02a828b0ac1012e3c0824905ca099c40586a70d72032c55f804b088600dc078807f00a903c640586a705ca1ae41f680690f1a09243a3874b0e9e1c8c30481df05ce23cc15f832d08f2028a025c78104920b94133880b0d4e1ae406583ed157e01043d580f10516012c29f88ee81e309245ae85dd0f020b9413380f1110104ae4d6805481e3202c35382e50d72032c1f6878d0492182425587230e6e1d543a587770a5206ec25180f0818b221c026c78d0f02202c35382e504921ae42fb860507da013422080c5094e04ac55f82670e461cdc3a5877700fe14a2095c0c50f1a202c17280690cb617dc35386050d720fb425387370eee06ac23c876104921eac008800311190316026844110161a9c17280690d720fb4302878104ba0314095818905122654171813b8a1a2db2095c0c50256202c2ff86a705ca1ae430285f70f1a06d2088c54f1ce5031615a880b008217fc35382e50d72126c02684410f02092446a88ef15de16042b0404d901601040d380690cb62314335876f0e9e1a9c5ab890f018a0b9435c878d0f020924001813b04ce110c02680f10f56044415e41a7818a202c034865b0bfe1a9c30282e50bee1ae43c6812b034e232400181b58276030c1d481ab025220143b9413b901617fc35382e50d720fb430285f70f1a0924391873705061d543b087770f56054c0d580390275069e095880b0bfe1a9c17286b907da18142fb878d0f0209245ab866b0e6e1d3c3b78761035603c4131828902a6000409dc1291c7903c640586a716ae0b9435c878d0492110c02687ab014603a4078412b90161a9c17280690d720fb430285f70f1a1e041248abf04ce0a2c06587230e6e1d543a587770a52110c02687ab01e22234088c32b065a15dc32740f195b2281c09d8576818b202c35382e5008201a432d86b907da18142fb878d0f02092423a89ad094e0e2446487230e6e1ccc3a58777000602b455f8267051614a2056c80b0d4e0b9435c84a707da1e34124811101e101a63c6878110161a9c17286b50492022406280ad0d720fb4163812b130e098c17181e30e461cdc3aa877700d213140d385f7035600d40da80a303fb26b443d41b580460c8c00bc01715b1069e46989ad118501a63c0880b01120a1c06280ad058e04ac35382e50d720b8c1f6898703c600643ee87330a1a11045b681a71162026c034860a834f202c35382e5015a1ae43c08089058e04ac171824907da261c0f184410e6e1ddc391874b04c61e342fb81a683571a9c1728249057a0ea40fe801682571a9c17286b909361ad4142828b098a142441640f185061eaa056c041018a03c448382870dee13d42fb8901015a04aa0a6c6f70c820ab2078c287029a03c4095c6f7190636c401840f1850e1e0417282490d4e202c078812b04c6012404481aa829b1e0417282490d4e202c14380f10256098c0248089029a06ae35c849b089a08ba0a6c2870dee))) (q (q (ReplayFast.packedGroup 6 0x2024344824b049a1e0c60887a104aa09a205cc0bf111601ac43d89c10d3a0a8434b8e970abe2d74382899510ee02e45ea8cf7066e24ec1e64337839e07241ad87cc863b1b9c56340e58cbe259c1a680e506a503ce215842d0e16329418389b501e6046c4f887ce85030bb423141a7834e353212fc8230e56145a001c0030511081619b833900620d5c40640a98152310c67b8ab700b5067e11e8bd881431cc440487a10d421b3c194820505d6067c39f8751087a11fc01a81b7049a02820c8c46f1051059e3e8881b02cd02162e48342810721e4001c8830322000c12f8599010a1c1434d86ef111a097418b889510fa072c24d808283970bac3508731110221140a881ca84bf000c0298084832302145bb8053000702140c8825f0b9a153c001425f8d62302a0c7c6a1101e207439881f1094e063a028c0510e59064604286b10dde223403e887704be052e25a814b032206546b78dbe84bf1bbc44680850d6201f443b82eb04be126c2638cd51cf6137422b8cc91d52302a12fc88d00fa21dc0ca894f110e17dc50b888483e31f841de873a83970a0429c880f10121f2c3c187d3133a0e5413084050fc21da2042c87b00d72e5c18e81f104be01ac2a68b97010a19740e5406b810a2e5c32e831d172e07c4035825f863a097a035c085039616fc72f806a83970c745cb81f1063a388c52b8b970dde11040e5887d0946021418e888d18162a1c43b8a4106290d1e0e78bbc863b2e5c0428705144e2542188c5ed193e19f2163c031085613cc657425f88d21462042cb97010a1c245bd8950810b2e5c18e87050df22e5c18e870510be0c4435a84410dde02144c68e3b03961664441888110fa14e421a84a3058e1ae4407839904bd0c761888c7a862f1c1437c4311972e1ac40f8895085df137c4ce87a10d9e0814637847f01d21e52173c62f16b900d601a80c101410b5e42f87e310f10b1e17588788513222c1638a0d05121dac1b342c7858e222c16b86ef10ee223405f8e1d16e90b5e44580bf00a621ec1448950858f0f944454289817e07c2058c0b105a5067e3f08205125505fe0bf819e85070f0c2a682c684fb15342df800284b71a3c4a7839f0b7e163c16b420f8c82162c2f6813d841e04f2129c00d076a352a10ac339042907a6129830909062fc43618adb04b607a451e826d853209f212dc25306121b0c56d840114a2096c3468bff0bda17c451d8387082e00c4726826d089d096e129830909062fc46d6403d861210042418a4f17e229441288a151aea2b6c0e48b17007a0d7c1e58a3284a7120c5f88a51147a0916527840109062fc4129825b15b6134425f86bb00ee09146fb4077839228e403b8cc907ba0a0c22b425b8802120c5f88d750352091612982450d86112c22689ab07360fc4537805a848b094c1228adb09a2071c144825b00b50a26151811304b635cc03b81c3006231e422c42538a9e156c2ae805b04a609da122c4bf165e2df20e3c4d115b612fc0e3824483070a242d8815103050b8e17582690a2a098402485650d060e4c1a341ed850205443e3860d0efe126c1cb878b03d9041e6cf842b085a041c01842bf87160afa16bc54f0b7e130c0ca839f0622037422742c78dc60aaa15fc3b3062d037e35e86bf01be266c18981eb04b601da08fc73f0eca05d207ac0f5023e310438742bb8d5e1c6a15bc9ab0b0d0a9620c8cda852b216c170417f87f22e140bf42878542085a141c71d0a1509661e088868423019456d86bb0421095e2a7870c84a730ac268844c845f094c6bb4211853a35120fdcb9d1989077e26486c283a30edc5c741c580ca0a740b1844683033a547278181085d06d622c8d13033106ce0fd867a835f0b5c2b841ab81fe292a0b4c00d02d105e60058178834f15442a98e9083430bf410840a9815202d4015835b034200ac1ad8456815302a41f0855b04ae1d62054c0b5015227a44a78add0a9502a60d3894f020203fc42180a90eb1069e4a7802d0daa040442180b5063905e62698900815302d4169854b07b205e4054802083230e7c2618d5c831f17f42fd871a830f2dbc444415b91ea21da09dcccb0ca904ae2d785bb10a1044e08980730121031637a86e70189048e7488d7301210446350841a81e313cc73840c59b4a00c2061c4f508b202ac6b9864d02fa048a035c06b0d1d02f62a9855104ed029e0e881c90162029c1eb8020815b328c2f540ab96c2350a051c4c70441026e37b896a80f31bcc40b8ad30c7a0de2036c0d308a101a6036802080ab343c031878e809f1c2c594404d893629e462a404b8b962932020c06518da057c68740398a9e39d201bc0010512063a011c00f0899005e5ff8258800f08dc01040038ada15bc1d0815702c2127c010400180d22234000801710161a9c17280030d721e0412e8e5b16e2001c02580f08003202c35382e50082000c35c87810312000448d82e28003202c35382e50d720fb401b81e30f1a092439182830eaa000200bc80b0082000c35382e50d720fb401b81e3009a1e3412488b3064a2b64503812901861cdc391871b0fb61ed401187ab08f229ac00b81890965008e0f185630bc2182a001c04d0046000c01b878d10161a9c17286b903c60fb401c804f15b204a402a818902a22fe42f0803710161a9c17286b907da078c38d80690492097404d87ab132a) (ReplayFast.packedGroup 6 0x1a42f540bf8dea02fc5b0863f180102fe37a8c07018902e60c2805a815308cc33c85210cf5029e3fd892081431c2c29882b6809708f4025409381da080439240858b4a188c2a084050a7a2be4076879480d3073c0e480a700620f4c6638068800f1c0c4d5837106de046c00340838c06251203bc23d052e0dba03ac6f7055a0c346d8864b006101ae4e7802280bb09cc2264053823a028c53a8307186e0052028c539080a1aa2022c23d0ce900fe2a28720807703fc3ae400b97fe0fa2001c00300a62232001c0450016000c042803f119e00ea01fc00b00a21ad469e8085000605fc0a0403b8076002c44180510d6a34f4382869b04fe2d7444081110d8e00fc4228003105221e418b860900ba156c542887704561c5418a823f0eda237c314881501ce1cac303810880bb00ec00580510d6a34f4001870500ba137406c845680bb00fc028887900761ad469e8003010a0c5c382869b16ba1c5407c887680a3002c029888d00a20214441803f108a000c02e85c9110e18540358567150a01d443c848713ee08fc1158225184501d60358003105219740b6406b80a2222c02e85c9110e002c0428003007e014c44687e902b60e7c2618d3480bb000c01f88290d3a017415589c502d90176042800b000600fc029805d052a0b84525814118420e8434e827f111a220c4228829053621e4035816504f61b6401c82db10ee08ac4428c250f3e221c086898b10fd01ae0018085105233540b6405d8d3a27e43f440538dde00ea028c6b5008b0a2401d400b800620a40058051008a221c0298c1b00a2000c41480e302d9014e5f8888a80a3011401f800300760a24035887b00a616fc1414045807e000c05f85c3111601d45598ab0807f00fc01dc03b10fd00fe144803f131a221c60d803f051201ac13e887a807f00ec43f828916ee1ad469e8e9b1cbe020c42f403b80060642005c87b00d60a24232887e8007002c02286950076217c0018879134e1c1c01f85cd1a7900fe042803b10be000c43c810f00161c1c211888d008a1a544d38d3d00fa21dc01f854f04b500fe00580450d2a00ec42f800310f21c1c4d38b2c807702140498085050e220400580450b9e221c61482111a75000e0228085000617342e78881110e17fc01f888a80070d2c00580450d2a021402885c90786221c441800310fe0174372888d0c2a0f043f2899d00750176443887f192e0d2c445871302220bac044887d09421f8c40888150fd61cac12c8605026e0394301810b1285014612e8045001602144408051111617fc69888870dda1c142e1888d10fe01744414045810a011434e4051908a002c05f88811c66097464b834b110e0894372815100ee05bc2ea403b871a2bf443e400b815221fc0428b7b144e217c331869b04fe1a5c028888b017e1c7c443887d001616fc44085f5110a239c2aa80de8017211443c80bf110e089444185d5175e2214005803b0a820f043f387e50fde1ea439e899d0e560e34473893710ee137409382dd06420c8c1a9810b0d7a126c56d81db078e179415c848080a302a443f8085144e217c331884516f621e434b86b50142172444385f7110a153c05c86c700a2096c43b40b98b92221c088884510f222340a1887d09421f8c2898811063e1fac534825881430284054887f0d2e289c42f8663108a2dec43c88810baa2d7405c888d011207b418e88768173021434b8a2710be2dec43c866301422d7444180a910fe1b1c02ec99510ee2f5405c887d00ba0cdc49d82768173164c25081ca8143028434b40a9944e217c5bd88790d2e0a2400180a18b86221c2df8c1a810b21ec035821e80ef21e442f887704562b3414f40458552211415388790542217c34b8045111601dc04480a10e2602a424d808501722202042c2a710f20a8442f82eb02221ae44058089111a0aa4422899510ee021432288851106169c0b340a18112223438288870bfe2204028814b10ed01de15080a102720aa4150885f054e21e4022888b0222028444385ff110221f4175887f09421ae440887eb110e0f04005834306c901165ba8045027601da022c4bf008901de44080770d2e1aec16d80bf110e0aa442285ad0542217c0a88e4b111a2dd4153887904fe112c1c98c110f3a20745f280c110ed01de725888d16ea2ec443e82a110be0a9c43c82a9108a02fc4408e33110e16b40a8887f04fe1b0c56d81c702d601dc441838d028a14e440d8877109e072412381fb11c901de36181c709a22b6c7258b750aaa1a3c03b8e61074a09da09dce4b111a2ec40508887054e21fc15482a10d2208740bc83c117ce1f92090c195089a112c02d80630742154c18d40a98d2e0a9c04485e7089a112c022888b0e2602a40ca83a10c9102a604482a905422d7405481a8808b1134022812100b62f5409d421f85122e5a0a2c0bf110e389c725885f086e2232060c0bf110e21f443f86c7071a06242fa816f1109028605f888b1d2e211443e811118c21a7434b89c110f209fc1508705111a217c43f8bb109420b5c40788090f0626743d080a10182054444040c1829202fc44581110a4a1f640a240a185d6087c30682690d12092c23f847d0596030420180a0817302fc4458c6110f21a74150885f05d61a5c382887f1382223413f8e97108a04440a885b30c12181c05c887d1762128416b821f101e)) (q (ReplayFast.packedGroup 6 0x6b2092cbe10f5a359207cc23705ea07240f94027804e13a2044c74d0aaa2d542f58287050609f45db80311a020222075c40f08a901fe2aa864300fd02862f58cbb04fa008204dcbe11a8101c6038848d08b102460188d0703c5012e3268672800f000c0c38111041603ac0038887047a172c025888d0dea085437a823d15d62ca4161404b822211b4025407f850e17aa025c1110122222c0c380eb000e221c001823d10be082c13f887f00fe1c2c33a804b063e340443b800110362ce4307828c81231b1c0c38007110e000c11e811110be082c13f837910fe01fc08e80a10ce9001e0888c750222082c001811d0cb6001c04d888c800f001c048888b01f22ce43078615024a220a057c021015e0ada092c0eb0222082c0c3867304a903e6048888b0222082c001811d01d6217c13f881b0002119c43b887b00aa08445f085f7061a2212048c1110416000c08e865b01d61c0c233887b0992112c0ff853507423482003c1110416061c001827f063e0244093811d0e06001c1ba84cd04620dc2048c11118ea222c02b831f0cb6024407c410b850e0a7c15c40f98222082c001811d01d6217c0c3827f08ce21ec04d8055111a007c6d78d0110ee0d0c000810a812304441058003023a222c02b831f0cb603ac2af885f0516061c0c4827f09ba03b4233887b0136223402a81db003e05846d782db1a0207ac566887708520cac2fb888516b603e424d8289089229ec2728091101e202401487351ae61e0c3c587610eee1d2c092815303760ebc13340f98a5a10c420580f90bdd0af617a82f70f1d09565f080f11a8103ae088820b0006049c075818704aa1c0c5ec82370b19095669e8111041609fc0758003030e08f433a8c74840b09f415c40eb8222220442f820b030e000c16d8255070e221c11e85c5110614e41bc887f00fe0474385831f040a2234050805711160be424d804d0d72315468088090c562b3443b899d0f161e9c0d482bd01d611ec3c842f98e16047442f82f909ba19ba17cc31f0d9e0dc440d833106d9028638589ab05f21a2c2168bc1159e25340504205800637842158204870f044463a80031aa226ac34580030e060444105811d1abe112c5f5425584aa34f4088800313560e1c3458c74870f0444105800308ce11b443d887f089604743818d5e84ab0444001818704aa1c044d5842d18e909560c38003047a044442f820b04fe015c445837910fe01fc08e870b16520c7c6f08bb7111a21dc12a800110363744367425585b6126c12a888b0b1219e21bcc46d02210dc65f0852e86db000443b4369815e0afa0bcc2a902f10d9e15882b68397072c3e0436586520c9c39243618776280c214844f02ca315a1afc291052a0082025c70b00950d6e05a82a1056d0d5e48682b086a70c1c2168cae808f24741cf8bff123a30a41fc82e11b9203540ae804685970fcc16543518b9628c21a1c54d0b821f5a072c06501c90ce648e83a10db215ac0b28180854f019434780d3089d0a16153828500610cde19b844c86470aa4191833786720cdc22543398572275415f433788722b0c42c82b686470aa422643218ab22c1218ec4a3138d0c5e2da85bb10ad090627a80f112c6090401843158a8218841d8430f89ea0c3622b84c3032a0e2c7548cd4817b02f42b6430b922e044217ec0b116b9032612580c884eb0edc13a406996aa01a2017c64b005d0b8623a84d685af11d428542cd88ea1362004c475001102ee23a80ba859711d41f342c188ea0f8a15fc49710f90ae6247887c856f124c43e42b19b7e21f2157ce3910f90ab625e887c8557130443e40af815e21f205ac0b510f90aa625f887c854f140443e42a189e221f214fc4ed10f90a6e275887c852b12ec43e4291896e21f2144c4b510f90a1e1ef887c850b13f443e428387c221f213ec3d910f909ee35a8057162509de35a80570fc501361fb804c84eb156c15f41f181a20b32067c6ab03e1007600e80ce84e71034219425f80ae199a12ec05707b5096e57d811084a7172c2c840e5861e0392017c02f04a501fe142807e84b31aac3f042558e060c2a126c2970f8908ce00f85e280a70a6402942278aae348a10fc68d0bd108761f8827484370a5c3dd421186620db20fdc5550581078e2aa821a8023078c00840a5816202920b6c49502d907b65f9816c83970e146b541c7893221f20d5c59d0af506a635686ce808f35cc02340038006256a0c3c003030d03d600180f4814b000c05241918006167a0c2c0030b0905fe0018652811b000c0464179800635d2096c003025905be00188b282db000c480416b80060aba0b3c0030561056e00187108297000c38b4147800617620a2c0030ba1050e00185da8283000c2eb413f82aa051a09dc00f0046380c227413990be286c43f41379872089a058c0b1024f31d4088c0031111036606c8c28821f000c148888881631bcc3c34089929e02c2034c0690bd9015e044887d0d4a222a023c057008d043668b8d4a8113022444586a11119036648e83f901b231b46a382fd19c9042e40d813e8213115c0d5845a81ff104c34740f9883a104429640b981721132073c93911c9039622f845081c7153c2f685eb1942356a06fc32504be143c58640d381a615a4555406d861e0e8403640d980ca371a012c4e3004a1b2a062c3351aa503062ad85ea80d3) (ReplayFast.packedGroup 6 0xa7c054803081b700d406d4037804a00d442f810d032e23b400e88f1006e015e0ad8130806f00744788b5d10a20a2402b812b006e225a0cbc01d004a217c0868197146e242442b88b10d2605443fd87c910161e041714197803a009401a80db02b6046c098cb5d0aaa18bc2f685eb1942081c188411b806a00741aa80db821a032614d80ad8512036a02bc62f00fe03043a68b5502620d9a012c01d004a015c47888ed0b8a08f40cb819a80af009401a885f0192221c02b85c50159032642f8035004a015c044c01d06a9015e0868289019a015c14d816b03220edc34987fb000217e444e88ff06ce0b140fa405781920332012c01d021a00d442f802511e223b402b899503d2225a02bc01d10a223c4144812b006e225c0d68b5c804b007401e803510be15d408d8057146e2424705885711c21a4c0a887fb10021fe44058729133a17e4304860704f607dc47f871b0fbe009439d84e10d96183c04440578236265401a80cd16ba015c43b411b821a00d414482110e160a6c22b84590a5607fc29783b7085a046c1d2819908a5084600e810d006a0a244848e0b0bf223fc0d6c0890e9a346c15081de832f007406488f0814b02945ae40ad847a066a01ac01d019a00d40cb88870b8a06b40ad8b5d0aaa18bc05641ad81662d720cbc0cd006a065c0c5823d0b8a065c0cdc1ad16b9065e44380c98b8a2d743178cb4806b2204446885f021a11040cb80cd025600f430386090aea1a4c3fd87f90e4e202c3c087a90002267441b89430e361d3c06482eb03c20964193892b09ca2a742018845007a054452e8261006a1a2424240c9807a182430386930ff6202c41b87370efa1d9c3fc899d10021ca43c080c91091065e42f8575021a11041a5812b019a21140bbc03d0c121a4c3fd880b106e181c39b877d0ece1fe44ce88010e521e0406440cd803a222a064c15103ee08a40cb817703360322065c0cb019a09a204bc11b012d07ce11a803083d700f44754051807a01420f4c05716b9078e01e862b18a506d601e883705e20a6c212808103c506c601e82f1084a032c03d418781020ada0b6c62f0b8a07ec07d812482330a6c22c409785ee025a02bc62f011100f602b801d803a1ec401e406f80de1a3a01ec111007a007452881a4812f2edc1b9403d807a00743d884010349018614c811900c2025a072c109001500f601e81b110b900f601e81b502da03940f54179838a06920b6c1b1034a05b4154803d030e06c40bc8336830f0aa400e81e90d8626ac1d0827d0eb505b60d881a5042a061c0038211048a06c418b816d03e5061e0038245007a07a40d8801d02da07cc0c3848a82db184c0b64245836221fa0f4c01d030e07a210ac1b1031507ae0d881a4807b06c401e818b88da238201ec03d0362373a01ec215036a00f40d881a5003a0c242db81e91a8e01be0a1806e807b00f40d880070b521fe44ce887f03d62d2426f83230315084610881b4846f2b5c0d2403d807a08560d882368423091400e41f5850a077a01ec01d03d600f45f541eb836a06c400e82450349078e24d82b683bf078c15b80b50061075e1418275072106ee62882b882130edc08441b5848606c63d8801c807f207c01f87aa835f2ffc748827882f7168c44c416f851e07d20b5c29b08ad051630780c082630a840184121855e0ada086cbeb022100760888467003a21ea082c54f02f619044b18b5502190276359809d1cb903fe3fd85a30d250076088801d18e9034622b8459076e0c846b940b984fa0afc040c1bb016a33da036c45113ca0afa00ec4c913b204c4088806d09920074226844b00c6020436180b913360c4c0f580d1032a153c2f8826f058210c414d852d189e0ada068c9e5185617c2040c4c9089a012400e800701fe2b340408875116e242c45185b51b15020603684c901fe08ac00e844b089a0124003810502420e842c98a9501a22d3451a84dd01e210c40408458820b2b3400381911ada36e4349807b0ff20b74437899d0f4622ba07fc4c9070638d206dca53057102e62648bd5017101b60988111099201b407f8b9908960414361854f032a0e8406d802103d617c413782c0820b112c0248013003a05ac00381911b561fec3c086c305b6036c62b8c73074a33a44cd8de7028a06c442f8269166a220207fc01d000e132471a8b990092112c1d081df05b6036c1818199159a03441158d610636164c6d5807b0ff221d44ce8a35169203c426e81b480db00742648b9905362f3415b401d842a16842688c2904861ba410a801d0b421344108401d848608542d0801d042a0bfc068822b0b42134403682db022205bc0c880ff08960fd468f81af146a1374411852d0e5604141a781d681ff08545cc826b01fd095615f8439056d08de23683fa842b1b0c2648126835f36e454a8b0d0ef61b2a036c5a105fe0e8403681af08a101ae035802084232cfc035401d8dfe00720b7c10f1a8e0c2c48c816e8417047405141f38d56137c54e4187830e0d0c1d08adb1b0d00b601682a483c70a1c15c41db85220d7c183823b17d20dda0e9cbff13ae003a0ddc0c116aa0ac2060c283018106b6288835917122ae207dc559153103ae1dc80ea809f171411e87bf196a013c4be82c91385024603f827d03a60afc15c80fb0121061e2a68a8882f7073c1a041618e9a026a0abc15702f6)))) (q (q (q (ReplayFast.packedGroup 6 0x19e43078219021a2eb426e819908b90216385834b023a0154108862d0a6a03dc0df86690b2617bc04286928143049c050803f0a9a16f4096829b12b2046414483ff056d04b63cb848d02310286088813112c202840988c2e8143220c0988229024e02840ee813108ce14344528de31b1e0bac2d1869302ea20043fc88030faa2674395875703be07ac39240a183ba04b4093803f0102153c14d82b7038e126c14a835f050602840e4894f0c1e039c16c82db063e315406641dd825a04c4093895905361c2c08e8caf0a5e10b4215835f1a022edc0ee412d911a0444098812d185d07b60c189c70ff2200c25781e9933a1cac61c853d17f104b6093812d019a03bc28688770456220c000881b0f36017c43c81eb03d104b60988c2f026208a409382230e160d2c14d8131047e0214349859312b221dc0f6811d000214bc40d835f0476211409685950cf102163fd88010ff200043ea899d1132211c042889a847f08f401f85cb024e1c2c575865904321efc4ac422390be04c4111822988ce02b2111c03f1c62164c349821586da1fea098c131024d08461a8862c8417074425c4207815a000444842038b96094c5188e8483ff0aac1568020835319b4296417f89ce06a2023cc83067625b4213817e807f0014088403d807a00fa00ec01d008d07ee01e883683ef007417041f5803a0b3209cc03d0271064e00e8192810b00f404240f5803a03d20f9c03d0ff907a601e879083c700f420241df807a195a0ecc03d0d01073e01e881e837b00f421241bb803a07620dbc01d047d05fe00e817e836b00f40db41ad803a097a0cfc01d04b9066e00e8ae4832f00742484187807a1fb20c1c03d176905de01e8b5682eb00f454e415b803a189a0a8c01d0631052e01e8222826f00f44f34133807a1e9a086c03d0d95041e01e86cc81d300740ad40cf803a22d2065c01d10e5031e00e814a8173007441f40ad803a231a02bc01d11f500ce00e8910805300744504019851200640ef828304fa073c063401985120ae2002c881019a31dc056811b00ae009444f800500ae223400e803d0b2e1a4c3fc899d10021f5400c887310ce218c304894b1292014200cc0cd0cb6006401e85970d261fec3c0880b04f60bc445484250052054406540198b2e1a4c30487f9133a20043ea872700a2006445483290c71006601e85970d2618243fc899d10021f54028894b10f10016066817710be223401e85970d261fec00085390f92202c30487f9133a20043ea87a90f02015c08684410c0e101462c887f04f60144399873700321c8c38d84e30e921d943bb87a50d9e2be40de80e9020e033c43b8033000a2d72019c03d087612841e78480800b00f42cb86930ff22674367831f0882001404080b902ea34042be82d306fe1a340198740819f1a240c180cf19f1041e01e80570b2e1a4c3fd85391016182400087f9133a20043ea887f04f60144271834b0f56041c01e8247021a1b3c18f8acd16ba020405c884c820f00f425082ee819f0544099859b04ca0df438c4033807a2a74734860f00660a0c2f981c7039e0a1205cc2ad0171015e02b8c770199015e1bd80570235031e4a7866080af0334067810d00ae05dc446803d0b2e1a4c3fc899d0ff6196c0c48107051200a443180010bf2223c457835b01020adc15f84dd053e0a0c3678031129e0d1a014c03d0b2e1a4c3fc899d10021f540f186070c12200c3958029143e0ca45da8941026d00a601e85970a7210140f1805100520bb43be80c70849041e2cb86930ff2267440087d503c6181c30480c510f1015e446817700ae033c0668025021a04c401e85970a721a4c3fd880b0c121fe44ce88010faa101411e870b030a061c41b86a901c2139c67b86cf063e065c6cf8107085a080a0cbc7bf1545061e0c2886102822aea0c2c03d0b2e1a4c3fc899d10021f540c282e909b5061601e86090b2e14e420286070d522e1c5454177804a220a0a0c70b033e082c680413185120a6c0dd816a819f2234066805710be033c08dc01d1a79033e012841f0ff6202c3048cf310061cac3fc899d10021f54000810d019e220c08d8847109206d417581eb00a1046e40587810f9205441718878819f00f420f87fb19e61fe44ce88010faa1c2c0678539080a046c0a080da823700f4405860901c2045c27b86a90a5e20dc14440db8e1633dc33b8679085607ca067c34b0cb633cc220885302ee0322062c03d0d261fe44ce80cf0e360bb426d405796ba033201ac29b030d009601a8dcf006a009402b80b111da03140c28692818b0074478864110be1fec0008241112d015e00e895f006b00d402b40a5807a09244d94057819a015c0c882fd0049015e05280cd004a015c0c88025015b0bf4066405790be1a4c3fd80010bf2015c47f889d0c820902052c0cd004a217c20a86930ff6202c00082fd113a23842fc84a111fe09dc458874d16c2031202bc0b100f2226a01bc03d17dd00d62ff80cc804b033460d801d004a242c48880a5003a009406d890b122200d46ee81e900ad009600e803d004a00d442f8037121222c417580ad11c20644212849b01be22745ae874d03e902b600e890910be043401a828903221a4c3fd8001100e2274054c35b00ff01fc75a4037806e00d408d80a90b8a2d74121807103f60a12054c5c5021a2d7431780ad0542) (ReplayFast.packedGroup 6 0xc9c25784b10f021fac3ea873312860f243af83c50af214ec008851480570bac00380030b3a33ac30281bd10021fe440187d5133a1cac301802a80fb122c3494075800e21e2015c2eb03d6076430a859d018a00ac5b68225050100ae0628b6d03621a1c12581ab03c6047a013c29b06be081405740198b82020c492820a800f0444003812700ea0062012c029113a00043fd869308e6164c18b883b0f5a030a003c00701990026196817e800f001c56f804900320094093802b004e21d42da8693031a21840048c2e804f006409380250056012403e85b50d261fec00088a312c200260788009176e009a03ecbeb024e0064012802901e2015404d807d001223e203ec22d054617040be81e68057217c0148127003200940b583b7023235cc1dc809b00560c5c34987fb00fa000404288a280fb00a40938019004a05ac1db81191ae60ee404d802b00fa021443b402b854617041188156801304740788055057a00545db809b0036070401582d5001202ec4e68362810b0a6c068408389860a0c0e8405b8a3e020a013c2bd004d006606680070032217a025ce210a9e17b4031803783920d7a00cc88318ea021402d8019056a01241a58037111a248c3fd880b03f6181430189230ff2267440087d50e521fac42289430f26021a01bc05b000a22340c489230ff6202c0fd86050ff2267440087d50fd61e042ce8603056a157c1a585f70c2a07cc28f810d09ba139c4428795009600dc08e842108ce14b407c8cd510f5012e2ce88290f2a05cc100804b0a8606aa013c11d054636bc02a4019910631d404284150092223415a850d069617dc0f9831f004e006443d402783e6167430a817512461fec405802680330a6c00c8884804f009c302860302ee250a013c0ed0f261ee4013832e810b021442f40878b3a18540f9817509ce0cbc01b817110260efc2bf40858092021410a8922810b226400080a680c70d6c085803080b71bdc19a8b1480af00a45f1404b8e6e1ccc3b0815304ca1c82024c8870053001c014403f90162e043b18050805300a40884033901626b40194029807e0dec014403f807e090a021c209008500fe02b8049034a00fc01486370d4616f424683a7015600ac0258a4701ae016c04640578486033402b80490052105444f85a31bde1fec405813910f1015e044889f034a00fc2e58029009202c405e83a1073e080c00d80630f0a113424d80d5010a253c02b408581de052202bcd6f03a9012605f80288067081c4324029807e00a409380330092256427b802b0b7a153408a8073024a2b542b78015026a023c3198c5d01ba06a42974049807e16f4593854d12fa00c47578209007e010e2de81cb0cf500ce2de854d0f5a00cc27b8459194e021c3ec403394c216f459382cf12fa1eb42a681ef0086343c22684590a3606ca014c111111a00cc6178033025e00cc01480a10452168c34987fb101620943b8887a8067217c441803f005202842af865b0066168c06686930ff61fe4393880b0f0226740fd887905d609dc0ef849b094a063c2268bf9108a01240a782688067049c01f803315bd00f62d1824e8067172c10880bd098e132c1cf8202805300cc01480a1024e00f41998085011635ea01ec033007e049c0148961007a0af466a823b00ae2a42019c0290142049c0198333010a2564045c4f7022e1c2c0398caf0a5e040c21680d503e9021627b81170e16028c297852309a900ce0148127007e00cc11482bd007a335411d8057032500ce014812700662564385811d058e08d41a28cb705b629341108593093606f2019c1270e1600fc15e8033007a3354099823b0b261a4c3fc899d00ae02142938d9f0c1e2ce418f816706dd015e385811d0cea0d141b9803117c20d7201ec2bd0e160dac0ca844d00622edc1dd82350116025c07e40338e16172c0a0823d02660dac0ca844d012e0eec07e4029822200a447e8033013a21d2014c131007a0384050802901b6032c02b80cf02b609242d186930ff61fe43c0878d039e267439780a5035a017c1de8129013e24b206dc0290262028401f855f0cb603fc06d886a81ff00a407f8882805304c40148861111e05ec349872704560782098c85f007a049c43b8199026208a20ccc0cd00021fec349859305ca092408b870b09ee14bc24d81b50092066201ec111007a0332099ccd5047634ac33f8b290a3636a201ec85f007a126c09988fd11460b940a4c5a3037904ce01e849b0142049c01f819f01de0acc0de88090b2605ec30681490ade09243c5899d0a6e153c09981f108f608ac503419f893621dc12482e5036a06f402485930332168c09741998e163354227823b0cfe2ca428d8d54810b059c1bb403d814200fc2af865b010a00f443a80cb10d6218406dc8630b460c9434989c70ff2200c0c184a503d100f601e88fd0066027607f88a2807b021405080db00ae033c014815b0492168c34987fb0ff21e344ce819f013a0ef402f8b0d08f6027c01e873e81b7021406d8877026304bc07fc00101fd036e07780a1089a0124566822b04c606d43bf899d0f162da423b8a0710ed021642f888d019a049c38580a1010a21dc00089590ff6206c08e86930a5e164c26e80db021a04b62338de2810b1c2c01f844d089606541b5804914060e8401882c1046a0214551824900020b9440d807b0b26)) (q (ReplayFast.packedGroup 6 0x1774002857500121db441240098012128c0dd86b715fe0c94586834d080e07e40dc402b801e001405981a4801f0014011862f00160004058862f0b8a02cc1c080fb074e03a433c8bff001e068c0ce82788047017c00285550046050c107802a8047001402f8023191e011c0a681a4808f0644349803f110e011c4df40238002001414b855500561a3c011822f01c900ae02f81910d2600fc015888680bf00141f7862f001700042aa822f0bda002c09e8226807f017c0c88693007e1fe44ce8005000210542aa822f111a002c0a289f6807f0004002805f0aaa01bc000800500be155401f8d4f082a075c10e83aa807f00042aa8003007e1a3c084801680bf0004002862f0aaa2cfc0058227074e0a0c2e2813d12f501762d5800080b706dc12d403b919200ec448403f8aaa007c156809080770634461402b991e17fc0c688f2800f00042a68e74800b00ec0c98007000a00ac01d8229000213d403289bd123a30a422b8d0f070a131c5ff8d73074a01040a380f68077119c43d802b000e001401f805d09161a4c3fd880b00b600044de86e10f1e007c139805f0132126c01d80f480bf0eb4000405b800201740e28007007e122c34987fb101600ac614805b0936026202ec00718f500fe002843f005700ac121403d913a271c458402f8002358c0b182970852074a015c089000a00ac0d28001003a1052015c1a500020014003802b083e1fec4058415005e0a64011402b8002001c002841509161a4c3fd880b005605e4017c187094224a2015c00102f2000414e8005034a008e00080651852247408983f916ba30ac4a38d58800f008c0c980070112008e000802f0056008c002803d0de613d401f84570dc20cfc1b0878e807f00bc4ac403d848600be0178007805600140038bea806300040b185cb053a069c2b7402f8002008c0028415005b00740d2402b817e0012011c2fd0009001e00086f309ea247422b833f14050016066888d000a00b4003889911ee063403e4007806200164468883007e08ac0168005000e21e443b82df004600f440481fc8047000443c865b0abe1774509802b02de2112003c001007e08ac016800500ba21dc01780070d26164c01e88090eda126c6958e45004500be000855f14260124017405d807e21e2003c3250ff61fe4401800710162674395876d077a002402f8c3907da2512015c3250ff6200c003880b0e5600ac3b6402d911a220c0168031807e08ac43c80050abe07cc44e848b005d00b60168961006200b4097403180ba143401885a300d500f64ce853d110900c602e803f045600142a78031007a2072018c29b0a1a27dc5b481370c1e18ac06085ed0bd61c9413e828701c200c468381c306be0484010406b807e00142af869310021fe43ea899d03e201ac2a089570a7a078c049406b8ba601ac44d405d834a00b60008005005a223403a803f0b46017203ac03f00ba08ac07480050abe1a4c3fc899d0a7a041c30780e3168a01ae01788ae80bb2264456899711ba0b7c06f814b0e29016e00086e1028e095a016c289185200b202bcb65000101262d185bb10a5011e0c68886807f2fac002803315bd00b614d8289032a113422b802d077500ce0008299042d00be0f98693138e1fe44018007133a1cac29e802b98720fb45fc4007864a060a002c007019a0014115802b11d223cc4558897117a140c019402b911a0334002822b000e21dc015802f115900ae066800510ee08ac003859710f600ac43c400591022234003812f000a001c2ff8877110e06145ae895900020a6c385811d0532076c297403383e607b4349402f917e140c015c2df0d26271c3fc8803030612bc4ce872b0c122c343a181eb05760d32012c02516b900a6233819a804b33dc33e4007819a223400280c9000e21da00cc00102be055466a806a8023000411e8053052e329403b8a0f085a131c02e811706d6367c49f8cce800f220c0c28880800b033443b8503111a220434987fb0c121fe44ce88010faa21fc01f8882800700040328c2905560ab410d40018222217c066802f0b6a00440178001003201d417580070006001434981bd0ff617dc4468415094600cc08288c0802300bc2da802b005e006403a82eb000e000c00080290d2606f400887fb0936202c43d883d004a302a017c01900ad0096054887e8033001c00180050002009400c802f00922232017c047097200bc1cf81d10596112a012c049111a00942da8075000e000c56682eb037a1dd403d4025800e000c0008029004a062a024c02b0032016c2da804880b700a400888868033001c0018005000201d417580290032298418b8247129e06f403d839f09362082015c0490b6a001c363822b00ea000c349872703c1004603a82eb000e000c34981bd0ff2200c253899d0e5618140f581d900b500060888011000208a2008c00100ea001c001801110be105401482eb010600ac47b40838022217c03a82eb0002001c0018415009216744b281bc8003033400380030002001400880490bee011c442400191060004566885f00ea0bac00380030b3a06f43ba82128003001c001800110bd011e18780070052031c023402b917e128c2da81bc800300a444e80010ff601f2008c111111a01d402480cd10be049c286888305d6001c00186150b3a33ac30281f3005605d40de87fb1002) (ReplayFast.packedGroup 5 0x54000800315ae0bcc0d2811d0e16015c1a28073058d0016000800315ae0a6417980450349000e0028003021e0044000800f001100460028003123100260668c7b00120332001c003087e31d2004c2fd000700140048919000a002408780010006046c007c1c517d500260048bea8017000408e80391c8a153c030892f024500260048005052600cc0008003185224744f283f9060e30ac066826d1c5a201a004c00b0452256400180050012002c007827f0022000c5fe40118002058c0d3811d0022007c2b883f507f20e7410f852d035e2f840e6813e802300040b1830718d224cc5ff8021049a09d47268dd70691003e00580030051002e0048003000a09fc08d800102c6111c033878f060a00ba004c243000205e4001846d032d000e0018009001600040028919021e03340b685ab16b9002e001800901d200040028919019a043c2d582e7000217141d380fb17fe3a4400581511b8d002e2e2867701d610ba001c001000a09fc0018293111a00540668c750e1604740084003800200242e2823d0006002c385801301e619fa001c009000a09fc01181a500ba003c00140098012001463a8919021e03345f58001008207140328c29123a2ffc687838508ae08e427b851d0a360092006c0d9000100260068009011200360008c750e16001413f800d0526223408e80150023025403982c7046a0ddc1ba82db060e0c7c0268220801b31d4002827f17d60004011823d0e161b8400c8011199e2f0459e89f1001a045c0518016804700043df8045004604041a48307085a1182011c00106a60112005c001034a001413f8243000630a4032891d02260fe4183801703ee0e1467784570e8a2f0416b40098002119c23980ad00a602e2002c0cd0002008c002802b001216ac0058c0a805700ac0048005007e008c03587fb1016013c01d89ad067a00040028009007e008c035804f0076128c01585ab062e011c01e404f800a002401f804f0349016e0748625030100fe000803f001200142d583170d26200c395802b0456016a01fc001000a00242de8d2b074500ae01f802b0046001402f814d17f901ae000854d0d26164c4db831680bf00040158023001200142d583170d26017c233803a80bf0024002803f009f0004498816a808f063443b403f80560692005c641001500ae00480330002002405b80048047000400280090b7a3914000805d0b7a15344988488801300245ae400f8002171414b891d1852013c03283f900e2044c615820d05ad002663d8023016200fc007802b025621dc00488b7063a2322004c03f004600ac09586930ff6202c007887710061cac3fc899d0cb6))) (q (q (ReplayFast.packedGroup 4 0xc4002800d0a9a16f473a87d90f82016c0ae801506be37e401a825506d20d5a006c003001200c400289190d261fe44ce800b002a0034083860f009604b2006c50d12321a4c3fc899d10021f54001831f110600344428e8310f20c541b2400d80020944040854b004d002e002800901d2069400080030062001403283388013033400b89610002005c002800b0256246434987f9133a20043ea8011000600244b281bd16ba0b6c0f2800d0aaa18bc0348a7700b20582006cbf5000a2094097825900190026000812b000a24640018009002606f200bc001000a00440018065001e00041288cd516ba0bec6fe81c902b22394073813b071e18d200ac001051230a2009cb5d05b6020400980348013000c000825109362d740408008802700dc1684011834a002c008800100ca000c226891d07f207dc36c83a5003605a2008c1a50002000c032800f00020aac1568b5d00420204119400f98520002006c2ed00a1002e0058001000609440208bea801706940008003000a09440064009857e018c13e81a0800b0004001800515ae08a2002c00100060bcc128800f0c8e00140048015023a0a6456b809517fa000403982f304a2191c00a8299183e002c2678146801f00040018ad704520004001800515ae119c5714009800208dc0014005800a) (ReplayFast.packedGroup 3 0x38d200ac1a5000e0014001801700160004226844f028e0aac00c8014800f31ec002c005000601e40034001803a000200dc301000100660698000802f071400040158e1a0002008c2330001003636c800080170194000400982ca0002003c0010006094400382a70349001e001800500f2022417e800580060024002800b08ce0044464400580020024018800d0b26012400a800900620034024854d0b26001c0024015802a39142de854d145a0494138863b00850056000854d0b7a39d40328d0e800b001402d400d80060024006801397d600460008065123a01541d08912801b0034004802d0001003600080030012)) (q (ReplayFast.packedGroup 1 0x2400080048013000c00a801b16b900160058003000a003c15682ab001a00240104005800a000c0058015002202d400b4011802207fc036401780fe) (ReplayFast.packedGroup 0 0x2222b7c06680030002004c0034001834a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438600 : (runProg 6 (evenMask 217) (s2438600,get4 s2438600 0) p2438600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h100 h105 h107 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438600 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R u54 Z2765 54)⟩,⟨⟨Z554,(R (R Z4070 u27 27) u91 91),Z554,Z554⟩,Z1386,Z2300,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z732 71),Z4159,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R u107 Z2421 107),Z3305⟩,⟨(R (R Z945 u67 67) u91 91),(R u1 Z1656 1),Z2621,Z3564⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3885,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1170,Z2011,Z2818⟩,⟨⟨(R Z601 u5 5),Z4088,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,Z2332,(R u57 Z3106 57)⟩,⟨(R Z787 u72 72),Z1536,Z2469,Z3321⟩,⟨Z981,Z1736,Z2654,Z3620⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4031,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1212 u72 72),Z2117,Z2843⟩,⟨⟨(R u6 Z638 6),Z4118,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1455,Z2362,(R (R Z3208 u118 118) u125 125)⟩,⟨(R u65 Z834 65),(R Z1582 u91 91),(R u57 Z2499 57),Z3386⟩,⟨Z1032,(R u44 (R u36 Z1819 36) 44),Z2677,Z3763⟩⟩,⟨⟨⟨Z459,Z4049,Z459,Z459⟩,(R Z1291 u58 58),(R u44 (R u36 Z2234 36) 44),(R u54 Z2871 54)⟩,⟨⟨Z686,Z4143,Z686,Z686⟩,Z1486,Z2390,(R Z3262 u123 123)⟩,⟨Z884,Z1621,(R u54 Z2542 54),Z3495⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1895,(R u54 Z2707 54),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),Z1979,(R u54 Z2771 54)⟩,⟨⟨Z564,(R (R Z4074 u27 27) u91 91),Z564,Z564⟩,Z1390,Z2306,(R u57 Z2928 57)⟩,⟨⟨Z751,Z4163,Z751,Z751⟩,Z1520,(R u107 Z2427 107),Z3309⟩,⟨Z951,(R u65 Z1676 65),(R Z2641 u123 123),Z3585⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4017 u27 27) u91 91),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1187 u8 8),(R u36 Z2028 36),Z2823⟩,⟨⟨Z610,Z4094,Z610,Z610⟩,Z1421,Z2341,(R u57 Z3116 57)⟩,⟨(R u1 Z798 1),Z1544,Z2477,Z3335⟩,⟨Z995,(R Z1744 u66 66),Z2658,Z3697⟩⟩,⟨⟨⟨Z421,Z4035,Z421,Z421⟩,(R u57 Z1223 57),Z2161,Z2847⟩,⟨⟨(R u6 Z650 6),Z4122,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1465,Z2367,Z3231⟩,⟨Z845,(R Z1586 u91 91),(R u57 Z2506 57),Z3415⟩,⟨Z1039,Z1863,Z2684,Z3776⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4056,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1295 u58 58),(R u44 (R u36 Z2238 36) 44),Z2891⟩,⟨⟨(R u7 Z700 7),Z4147,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,(R Z2404 u43 43),Z3293⟩,⟨(R Z894 u66 66),Z1626,Z2577,Z3506⟩,⟨(R u70 Z1089 70),Z1905,Z2745,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3877,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2807⟩,⟨⟨(R Z576 u108 108),Z4079,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1394,(R Z2324 u105 105),Z3052⟩,⟨⟨(R Z761 u8 8),Z4167,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1526,Z2437,Z3313⟩,⟨Z964,(R Z1687 u105 105),(R Z2646 u123 123),Z3596⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4023,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1194,(R (R Z2060 u72 72) u100 100),Z2834⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,(R Z1425 u91 91),Z2348,(R u57 Z3123 57)⟩,⟨(R u1 Z811 1),Z1562,Z2485,Z3373⟩,⟨Z1001,(R u36 Z1752 36),Z2662,Z3733⟩⟩,⟨⟨⟨Z437,Z4041,Z437,Z437⟩,(R u121 Z1249 121),(R (R Z2168 u105 105) u122 122),Z2854⟩,⟨⟨(R u70 Z664 70),Z4135,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1476 u125 125),Z2372,(R Z3235 u64 64)⟩,⟨Z860,(R Z1612 u64 64),(R u121 Z2522 121),Z3443⟩,⟨Z1048,Z1880,(R Z2694 u100 100),Z3786⟩⟩,⟨⟨⟨(R u107 Z504 107),Z4060,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1309,(R u44 Z2242 44),Z2903⟩,⟨⟨(R u71 Z717 71),Z4151,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,Z2412,Z3297⟩,⟨Z905,Z1636,(R (R Z2592 u118 118) u122 122),Z3519⟩,⟨(R u70 Z1100 70),(R u70 Z1938 70),(R (R Z2751 u118 118) u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3881,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1156 71),(R u71 Z2002 71),Z2813⟩,⟨⟨Z580,Z4084,Z580,Z580⟩,Z1413,(R (R Z2328 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨Z777,Z1531,(R Z2459 u64 64),Z3317⟩,⟨Z976,(R u36 Z1707 36),(R u36 Z2650 36),Z3614⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4027,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1202,(R u57 Z2074 57),Z2838⟩,⟨⟨(R Z627 u69 69),Z4114,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1442,Z2358,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z826 65),Z1570,(R u57 Z2490 57),Z3380⟩,⟨Z1022,(R u107 Z1789 107),(R u36 Z2666 36),Z3752⟩⟩,⟨⟨⟨Z450,Z4045,Z450,Z450⟩,(R u121 Z1261 121),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2858⟩,⟨⟨(R u70 Z674 70),Z4139,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2380,Z3257⟩,⟨Z876,Z1617,(R u121 Z2529 121),Z3472⟩,⟨(R Z1056 u69 69),Z1886,(R Z2698 u100 100),Z3810⟩⟩,⟨⟨⟨Z527,(R (R Z4064 u27 27) u91 91),Z527,Z527⟩,(R Z1319 u122 122),Z2283,(R Z2907 u118 118)⟩,⟨⟨(R u71 Z726 71),Z4155,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,Z2416,Z3301⟩,⟨Z925,Z1640,(R Z2615 u59 59),Z3546⟩,⟨(R u7 Z1120 7),(R u70 Z1949 70),(R u54 Z2758 54),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1129 7),(R u7 Z1974 7),(R u54 Z2767 54)⟩,⟨⟨Z556,(R (R Z4071 u27 27) u91 91),Z556,Z556⟩,Z1387,Z2301,(R u57 Z2925 57)⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,Z1517,Z2422,Z3306⟩,⟨(R (R Z948 u67 67) u91 91),(R u1 Z1659 1),Z2623,Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3886,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1174,(R u36 Z2017 36),Z2819⟩,⟨⟨(R Z602 u5 5),Z4089,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1418,Z2335,(R u57 Z3110 57)⟩,⟨(R Z789 u72 72),Z1537,Z2471,Z3327⟩,⟨Z982,(R (R Z1741 u66 66) u100 100),(R u36 Z2655 36),Z3663⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4032,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1213 u72 72),Z2124,Z2844⟩,⟨⟨(R u6 Z642 6),Z4119,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1457,Z2363,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨(R u65 Z835 65),(R Z1583 u91 91),(R u57 Z2502 57),Z3388⟩,⟨Z1034,Z1852,Z2678,Z3765⟩⟩,⟨⟨⟨Z460,Z4050,Z460,Z460⟩,(R Z1292 u58 58),(R u44 Z2235 44),(R u54 Z2875 54)⟩,⟨⟨(R u7 Z688 7),Z4144,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2392,(R (R Z3263 u123 123) u125 125)⟩,⟨Z886,Z1622,(R u54 Z2548 54),Z3500⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z1900 u69 69),Z2713,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R u54 Z2776 54)⟩,⟨⟨Z565,(R (R Z4075 u27 27) u91 91),Z565,Z565⟩,Z1391,Z2311,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z755,Z4164,Z755,Z755⟩,Z1522,Z2432,Z3310⟩,⟨Z952,(R u65 Z1679 65),(R Z2642 u123 123),Z3589⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4018,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,Z2045,Z2824⟩,⟨⟨Z612,Z4095,Z612,Z612⟩,(R Z1422 u91 91),Z2343,(R u57 Z3117 57)⟩,⟨(R u1 Z802 1),Z1549,(R Z2482 u108 108),Z3339⟩,⟨Z998,(R (R Z1745 u66 66) u100 100),(R u36 Z2659 36),Z3701⟩⟩,⟨⟨⟨Z424,Z4037,Z424,Z424⟩,(R u57 Z1225 57),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2849⟩,⟨⟨(R u6 Z651 6),Z4132,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,Z2368,(R (R Z3232 u59 59) u64 64)⟩,⟨Z847,Z1587,Z2511,Z3417⟩,⟨Z1041,Z1866,Z2686,Z3778⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4057,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1301,(R u44 Z2239 44),Z2892⟩,⟨⟨(R u7 Z701 7),Z4148,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,(R u107 Z2409 107),Z3294⟩,⟨(R Z895 u66 66),Z1627,Z2583,Z3510⟩,⟨(R u70 Z1091 70),(R u6 Z1909 6),(R (R Z2747 u118 118) u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3878,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z2808⟩,⟨⟨(R Z577 u108 108),Z4081,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1395,(R (R Z2325 u105 105) u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z771,Z1528,(R u44 Z2442 44),Z3314⟩,⟨Z966,Z1693,Z2647,Z3608⟩⟩,⟨⟨⟨Z368,Z4024,Z368,Z368⟩,Z1196,(R (R Z2063 u72 72) u100 100),Z2835⟩,⟨⟨Z619,Z4099,Z619,Z619⟩,(R Z1426 u91 91),Z2351,(R u57 Z3124 57)⟩,⟨Z814,Z1563,(R Z2486 u108 108),Z3375⟩,⟨Z1003,(R u107 Z1783 107),(R u36 Z2663 36),Z3735⟩⟩,⟨⟨⟨Z440,Z4042,Z440,Z440⟩,(R u121 Z1251 121),(R (R Z2169 u108 108) u122 122),Z2855⟩,⟨⟨(R u70 Z667 70),Z4136,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1477 u125 125),Z2374,Z3245⟩,⟨(R Z868 u2 2),(R Z1613 u64 64),(R u121 Z2523 121),Z3445⟩,⟨(R Z1051 u69 69),Z1881,Z2695,Z3787⟩⟩,⟨⟨⟨(R u107 Z507 107),Z4061,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1312,(R u44 (R u36 Z2243 36) 44),Z2904⟩,⟨⟨(R u71 Z720 71),Z4152,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,(R u107 Z2413 107),Z3298⟩,⟨Z911,Z1637,(R (R Z2593 u118 118) u122 122),Z3521⟩,⟨(R Z1105 u118 118),(R u70 Z1940 70),(R Z2752 u125 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3882,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u71 Z2003 71),Z2814⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,Z1414,Z2329,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z781,Z1532,Z2463,Z3318⟩,⟨Z977,Z1724,Z2651,Z3615⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4028,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1204,(R u57 Z2081 57),Z2839⟩,⟨⟨(R Z628 u69 69),Z4115,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1450,Z2359,Z3200⟩,⟨(R u65 Z828 65),Z1575,(R u57 Z2493 57),Z3382⟩,⟨(R Z1027 u5 5),(R (R Z1795 u67 67) u100 100),(R u36 Z2667 36),Z3756⟩⟩,⟨⟨⟨Z451,Z4046,Z451,Z451⟩,(R Z1263 u91 91),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2859⟩,⟨⟨(R u70 Z676 70),Z4140,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2381,(R (R Z3258 u123 123) u125 125)⟩,⟨Z878,Z1618,(R u121 Z2531 121),Z3473⟩,⟨Z1057,Z1889,(R Z2699 u100 100),Z3816⟩⟩,⟨⟨⟨(R u44 Z540 44),(R (R Z4066 u27 27) u91 91),(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1320 u122 122),Z2289,(R Z2908 u118 118)⟩,⟨⟨(R u71 Z727 71),Z4156,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2418,Z3302⟩,⟨Z928,(R u1 Z1647 1),(R Z2616 u59 59),Z3548⟩,⟨(R u7 Z1122 7),Z1958,(R u54 Z2761 54),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1130 7),(R u7 Z1976 7),(R u54 Z2768 54)⟩,⟨⟨Z558,(R (R Z4072 u27 27) u91 91),Z558,Z558⟩,Z1388,Z2302,(R u57 Z2926 57)⟩,⟨⟨Z739,Z4161,Z739,Z739⟩,Z1518,Z2424,Z3307⟩,⟨(R (R Z949 u67 67) u91 91),(R u65 Z1670 65),Z2626,Z3568⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4015,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1181,Z2019,Z2820⟩,⟨⟨Z607,Z4091,Z607,Z607⟩,Z1419,Z2337,(R u57 Z3111 57)⟩,⟨Z792,Z1538,Z2475,Z3328⟩,⟨Z986,(R (R Z1742 u66 66) u100 100),Z2656,Z3670⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4033 u27 27) u91 91),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1214 u72 72),(R u44 Z2130 44),Z2845⟩,⟨⟨(R u6 Z644 6),Z4120,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,Z2365,(R (R Z3210 u118 118) u122 122)⟩,⟨(R u65 Z837 65),Z1584,(R u57 Z2503 57),Z3390⟩,⟨Z1035,Z1857,Z2680,Z3773⟩⟩,⟨⟨⟨Z463,Z4052,Z463,Z463⟩,(R Z1293 u58 58),(R u44 Z2236 44),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z694 7),Z4145,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1488,Z2396,Z3291⟩,⟨Z889,Z1623,(R Z2565 u58 58),Z3501⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z1901 u69 69),Z2726,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R u54 Z2778 54)⟩,⟨⟨Z574,(R (R Z4076 u27 27) u91 91),Z574,Z574⟩,Z1392,Z2317,(R u121 Z2943 121)⟩,⟨⟨Z758,Z4165,Z758,Z758⟩,Z1523,Z2435,Z3311⟩,⟨Z953,(R u65 Z1682 65),(R Z2644 u123 123),Z3591⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4019,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1191,Z2051,Z2829⟩,⟨⟨Z613,Z4096,Z613,Z613⟩,(R Z1423 u91 91),Z2345,(R u57 Z3118 57)⟩,⟨(R u1 Z804 1),Z1550,(R Z2483 u108 108),Z3341⟩,⟨Z999,Z1746,Z2660,Z3703⟩⟩,⟨⟨⟨Z431,Z4039,Z431,Z431⟩,(R u57 Z1226 57),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2850⟩,⟨⟨(R u6 Z653 6),Z4133,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2369,(R (R Z3233 u59 59) u64 64)⟩,⟨Z854,(R Z1609 u64 64),(R u121 Z2516 121),Z3418⟩,⟨Z1043,Z1869,Z2688,Z3780⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4058,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1303,(R u44 (R u36 Z2240 36) 44),Z2893⟩,⟨⟨(R u7 Z706 7),Z4149,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1497,Z2410,Z3295⟩,⟨(R Z896 u66 66),Z1634,(R (R Z2588 u118 118) u122 122),Z3512⟩,⟨(R u70 Z1095 70),(R u54 (R u6 Z1925 6) 54),(R (R Z2748 u118 118) u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3879,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2811⟩,⟨⟨(R Z578 u108 108),Z4082,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1400 u27 27),(R Z2326 u125 125),Z3096⟩,⟨Z772,Z1529,(R u44 Z2446 44),Z3315⟩,⟨Z972,(R u36 Z1696 36),Z2648,Z3610⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4025,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u57 Z2070 57),Z2836⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,Z1428,Z2356,Z3158⟩,⟨(R u65 Z821 65),Z1564,(R Z2487 u108 108),Z3376⟩,⟨Z1004,Z1784,(R u36 Z2664 36),Z3746⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4043,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1252 121),(R u107 Z2214 107),Z2856⟩,⟨⟨(R u70 Z668 70),Z4137,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),Z2377,Z3246⟩,⟨Z873,Z1614,(R u121 Z2525 121),Z3446⟩,⟨(R Z1053 u69 69),Z1883,(R Z2696 u100 100),Z3789⟩⟩,⟨⟨⟨(R u107 Z513 107),Z4062,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1317 u122 122),Z2276,Z2905⟩,⟨⟨(R u71 Z721 71),Z4153,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,(R u107 Z2414 107),Z3299⟩,⟨(R (R Z919 u3 3) u27 27),Z1638,Z2594,Z3522⟩,⟨(R u7 Z1113 7),(R u70 Z1944 70),(R u54 Z2754 54),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3883,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u71 Z2004 71),Z2815⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,Z1415,Z2330,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z784,Z1533,Z2464,Z3319⟩,⟨Z978,Z1725,Z2652,Z3616⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4029,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1207,(R u57 Z2083 57),Z2840⟩,⟨⟨Z633,Z4116,Z633,Z633⟩,Z1451,Z2360,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1576,(R u57 Z2496 57),Z3384⟩,⟨(R Z1028 u5 5),(R u44 (R u36 Z1804 36) 44),Z2674,Z3757⟩⟩,⟨⟨⟨Z454,Z4047,Z454,Z454⟩,Z1269,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u54 Z2860 54)⟩,⟨⟨(R u70 Z677 70),Z4141,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1482,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨Z880,Z1619,(R u121 Z2532 121),Z3477⟩,⟨(R u6 Z1063 6),Z1890,Z2700,Z3817⟩⟩,⟨⟨⟨(R u44 Z542 44),(R (R Z4068 u27 27) u91 91),(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1321 u122 122),Z2297,(R Z2909 u118 118)⟩,⟨⟨(R u71 Z729 71),Z4157,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R u107 Z2419 107),Z3303⟩,⟨Z931,(R u1 Z1649 1),(R Z2618 u59 59),Z3550⟩,⟨(R u7 Z1124 7),(R u7 Z1962 7),(R u54 Z2762 54),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3868,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1139 71),(R u7 Z1978 7),(R u54 Z2770 54)⟩,⟨⟨Z559,(R (R Z4073 u27 27) u91 91),Z559,Z559⟩,Z1389,Z2304,(R u57 Z2927 57)⟩,⟨⟨Z749,Z4162,Z749,Z749⟩,Z1519,(R u107 Z2425 107),Z3308⟩,⟨(R (R Z950 u67 67) u91 91),(R u65 Z1673 65),Z2636,Z3570⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4016,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1186 u8 8),Z2025,Z2821⟩,⟨⟨Z609,Z4093,Z609,Z609⟩,Z1420,Z2339,(R u57 Z3112 57)⟩,⟨(R u1 Z795 1),Z1543,Z2476,Z3333⟩,⟨Z992,(R (R Z1743 u66 66) u100 100),(R u36 Z2657 36),Z3684⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4034,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1216,(R Z2142 u58 58),Z2846⟩,⟨⟨(R u6 Z648 6),Z4121,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1462,Z2366,Z3211⟩,⟨Z840,(R Z1585 u91 91),(R u57 Z2505 57),Z3412⟩,⟨Z1037,Z1860,Z2682,Z3774⟩⟩,⟨⟨⟨Z466,Z4055,Z466,Z466⟩,(R Z1294 u58 58),(R u44 (R u36 Z2237 36) 44),Z2890⟩,⟨⟨(R u7 Z695 7),Z4146,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1490,Z2398,Z3292⟩,⟨(R Z892 u66 66),Z1625,Z2570,Z3505⟩,⟨(R u70 Z1086 70),(R Z1902 u69 69),Z2742,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3876,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2806⟩,⟨⟨(R Z575 u108 108),Z4077,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1393,(R (R Z2323 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z760 u8 8),Z4166,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1525,(R u44 Z2436 44),Z3312⟩,⟨Z962,(R u65 Z1685 65),(R Z2645 u123 123),Z3593⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4021,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,(R (R Z2059 u72 72) u100 100),Z2833⟩,⟨⟨Z616,Z4097,Z616,Z616⟩,(R Z1424 u91 91),Z2346,(R u57 Z3122 57)⟩,⟨(R u1 Z808 1),(R Z1555 u27 27),(R Z2484 u108 108),Z3372⟩,⟨Z1000,(R u36 Z1749 36),(R u36 Z2661 36),Z3710⟩⟩,⟨⟨⟨Z433,Z4040,Z433,Z433⟩,(R u57 Z1234 57),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2853⟩,⟨⟨(R u70 Z661 70),Z4134,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1471,Z2371,(R (R Z3234 u59 59) u64 64)⟩,⟨Z856,(R Z1610 u64 64),(R u121 Z2519 121),Z3441⟩,⟨Z1045,(R Z1875 u5 5),Z2691,Z3784⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4059,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1307,(R u44 (R u36 Z2241 36) 44),Z2902⟩,⟨⟨(R u71 Z714 71),Z4150,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,Z2411,Z3296⟩,⟨Z902,Z1635,(R (R Z2589 u118 118) u122 122),Z3517⟩,⟨(R u70 Z1097 70),(R u70 Z1935 70),(R (R Z2750 u118 118) u125 125),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3880,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2812⟩,⟨⟨(R Z579 u108 108),Z4083,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1412,(R (R Z2327 u105 105) u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z775,Z1530,(R u44 Z2448 44),Z3316⟩,⟨Z973,Z1701,Z2649,Z3613⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4026,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1200,(R u57 Z2072 57),Z2837⟩,⟨⟨Z625,Z4101,Z625,Z625⟩,Z1431,Z2357,(R u54 Z3178 54)⟩,⟨(R u65 Z824 65),Z1569,Z2488,Z3378⟩,⟨Z1013,(R u107 Z1786 107),Z2665,Z3749⟩⟩,⟨⟨⟨Z448,Z4044,Z448,Z448⟩,(R u121 Z1260 121),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2857⟩,⟨⟨(R u70 Z670 70),Z4138,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),Z2379,Z3247⟩,⟨Z875,Z1615,(R u121 Z2528 121),Z3470⟩,⟨(R Z1055 u69 69),Z1884,(R Z2697 u100 100),Z3803⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4063 u27 27) u91 91),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1318 u122 122),Z2280,(R Z2906 u118 118)⟩,⟨⟨(R u71 Z723 71),Z4154,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,(R u107 Z2415 107),Z3300⟩,⟨(R (R Z924 u3 3) u27 27),Z1639,Z2607,Z3524⟩,⟨(R u7 Z1118 7),(R u70 Z1946 70),(R u54 Z2755 54),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3884,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1168,Z2005,Z2817⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,Z1416,Z2331,(R (R Z3104 u108 108) u122 122)⟩,⟨(R Z786 u72 72),Z1534,Z2465,Z3320⟩,⟨Z979,Z1727,(R u36 Z2653 36),Z3619⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4030,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1210 u72 72),(R Z2086 u43 43),Z2841⟩,⟨⟨(R u6 Z635 6),Z4117,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1453,Z2361,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨(R u65 Z832 65),(R Z1581 u91 91),(R u57 Z2497 57),Z3385⟩,⟨Z1031,(R u36 Z1806 36),Z2675,Z3762⟩⟩,⟨⟨⟨Z457,(R (R Z4048 u27 27) u91 91),Z457,Z457⟩,Z1277,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u54 Z2863 54)⟩,⟨⟨(R u70 Z679 70),Z4142,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,Z2385,(R (R Z3260 u123 123) u125 125)⟩,⟨Z882,Z1620,Z2541,Z3491⟩,⟨(R u54 (R u6 Z1067 6) 54),Z1892,(R u54 Z2706 54),Z3818⟩⟩,⟨⟨⟨(R u44 Z543 44),(R (R Z4069 u27 27) u91 91),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1375,Z2299,(R Z2911 u118 118)⟩,⟨⟨(R u71 Z730 71),Z4158,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R u107 Z2420 107),Z3304⟩,⟨Z937,(R u1 Z1655 1),(R Z2619 u59 59),Z3563⟩,⟨(R u7 Z1126 7),(R u7 Z1965 7),(R u54 Z2764 54),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438600 ok2438600)
