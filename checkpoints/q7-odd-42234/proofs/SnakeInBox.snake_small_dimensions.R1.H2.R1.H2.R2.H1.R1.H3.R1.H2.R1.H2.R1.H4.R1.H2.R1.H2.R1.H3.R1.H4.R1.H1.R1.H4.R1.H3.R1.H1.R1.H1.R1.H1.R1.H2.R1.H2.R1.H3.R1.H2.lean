import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s394788 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 5839151123) (lf 141304358969569) (lf 9518817198302440767492)) (node (lf 6715326495144419672198) (lf 8265145767599913156766) (lf 3375461) (lf 6715326495144419672198)) (node (lf 15772016811) (lf 57731273498665) (lf 15033491552) (lf 15772016811)) (node (lf 1432213954964602910) (lf 140203773452463) (lf 1432213954964602910) (lf 1432213954964602910))) (node (node (lf 1613957) (lf 12617996333166656897046) (lf 3416479) (lf 1613957)) (node (lf 6241361941) (lf 6913040483) (lf 3424627) (lf 6241361941)) (node (lf 16174686377) (lf 15638257833) (lf 16644186232) (lf 16174686377)) (node (lf 15235326147) (lf 203416228479026) (lf 15235326147) (lf 15235326147))) (node (node (lf 1695903) (lf 138003676373211) (lf 3162407) (lf 1695903)) (node (lf 11208532131) (lf 13134568226422340206660) (lf 3473789) (lf 11208532131)) (node (lf 11437233557518980268054) (lf 9224444023324234498250) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8486466157489704943750) (lf 206716306915384) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 12013756563) (lf 69825498701911) (lf 3342661) (lf 12013756563)) (node (lf 100617059377319) (lf 13208364209916567371814) (lf 14362386518) (lf 100617059377319)) (node (lf 12416639129) (lf 69826572574827) (lf 12416639129) (lf 12416639129)) (node (lf 7449747535) (lf 3113068) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 1204359) (lf 1728659) (lf 17249067233) (lf 1204359)) (node (lf 13745439023113) (lf 53332690051153) (lf 3359079) (lf 13745439023113)) (node (lf 3288719399) (lf 66528037642341) (lf 16644104312) (lf 3288719399)) (node (lf 17114325151) (lf 1974385) (lf 17114325151) (lf 17114325151))) (node (node (lf 581639) (lf 122609976631447) (lf 3383707) (lf 581639)) (node (lf 4228112407) (lf 7181492323) (lf 3408249) (lf 4228112407)) (node (lf 1499315) (lf 16712016101) (lf 1499315) (lf 1499315)) (node (lf 1459208065340948484) (lf 2007219) (lf 1459208065340948484) (lf 1459208065340948484))) (node (node (lf 139273) (lf 9224371956933029675162) (lf 3424565) (lf 139273)) (node (lf 55528088969251) (lf 13134568226422339960868) (lf 3408255) (lf 55528088969251)) (node (lf 855784546461073558) (lf 1941613) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127556637982856) (lf 140754200461544) (lf 127556637982856) (lf 127556637982856))) (node (node (lf 10268876947) (lf 69825364451415) (lf 3342673) (lf 10268876947)) (node (lf 8486285992611741450374) (lf 131407277777063) (lf 15436128358) (lf 8486285992611741450374)) (node (lf 136901614297241) (lf 69826572574799) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040730831) (lf 2089087) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 1597603) (lf 134155184259268) (lf 17248952545) (lf 1597603)) (node (lf 6789122479188201341064) (lf 12986944728738332016672) (lf 3285391) (lf 6789122479188201341064)) (node (lf 7449468967) (lf 136904835916005) (lf 12215001142) (lf 7449468967)) (node (lf 1564857) (lf 13577312605488242360368) (lf 1564857) (lf 1564857))) (node (node (lf 9740061023700435124228) (lf 118211594469526) (lf 3244301) (lf 9740061023700435124228)) (node (lf 10671579287) (lf 15369789603) (lf 3506553) (lf 10671579287)) (node (lf 1466515) (lf 136905372803241) (lf 1466515) (lf 1466515)) (node (lf 1630279) (lf 1859763) (lf 1630279) (lf 1630279))) (node (node (lf 1319057) (lf 6510321755) (lf 3408183) (lf 1319057)) (node (lf 92370051022980) (lf 9003074085041039229124) (lf 1106053) (lf 92370051022980)) (node (lf 66524279136309) (lf 7584194661) (lf 66524279136309) (lf 66524279136309)) (node (lf 129207314768067) (lf 140754200363192) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 30238650343447) (lf 140202833862875) (lf 3490135) (lf 30238650343447)) (node (lf 89464347826477860678582308) (lf 131407143297191) (lf 17046741118) (lf 89464347826477860678582308)) (node (lf 1466539) (lf 69826438291503) (lf 1466539) (lf 1466539)) (node (lf 62128917192781) (lf 141304358985967) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 565253) (lf 1098999269451923604) (lf 3219847) (lf 565253)) (node (lf 828750302635262088) (lf 1013431976714698912) (lf 3457393) (lf 828750302635262088)) (node (lf 11745452199) (lf 16175145191) (lf 15302008932) (lf 11745452199)) (node (lf 1153025970560958624) (lf 9445818463007429755056) (lf 1153025970560958624) (lf 1153025970560958624))) (node (node (lf 1302673) (lf 66526963769369) (lf 3211535) (lf 1302673)) (node (lf 53328528793625) (lf 15772442819) (lf 3375485) (lf 53328528793625)) (node (lf 1387139475112755220) (lf 130307900334283) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 12027736546106338197510) (lf 2040053) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 10134659219) (lf 1826911) (lf 3277119) (lf 10134659219)) (node (lf 56628540153895) (lf 9003074083391570215076) (lf 10201636888) (lf 56628540153895)) (node (lf 66524279119913) (lf 15906717924) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241787981) (lf 16846250203) (lf 6241787981) (lf 6241787981))) (node (node (lf 47832447049751) (lf 140202699612367) (lf 3318163) (lf 47832447049751)) (node (lf 8560081976655523119240) (lf 1071983720075411622) (lf 11275395112) (lf 8560081976655523119240)) (node (lf 1564735) (lf 140203907735727) (lf 1564735) (lf 1564735)) (node (lf 1080987069898670224) (lf 1153061709118554302) (lf 1080987069898670224) (lf 1080987069898670224))))) (node (node (node (node (lf 1204357) (lf 1761491) (lf 17249067257) (lf 1204357)) (node (lf 7895918115861830975622) (lf 9371954918371161129118) (lf 3391845) (lf 7895918115861830975622)) (node (lf 15771984035) (lf 66528037642343) (lf 15436144742) (lf 15771984035)) (node (lf 1564855) (lf 8855513644349823500462) (lf 1564855) (lf 1564855))) (node (node (lf 73735) (lf 12617969311018801217558) (lf 3449251) (lf 73735)) (node (lf 1302559) (lf 7181475939) (lf 3473779) (lf 1302559)) (node (lf 3691421747) (lf 136905372803301) (lf 17046839422) (lf 3691421747)) (node (lf 13624729795) (lf 2056437) (lf 13624729795) (lf 13624729795))) (node (node (lf 1695919) (lf 122610245066955) (lf 3457321) (lf 1695919)) (node (lf 15235063971) (lf 13134568226422340206628) (lf 3539325) (lf 15235063971)) (node (lf 855785096552530086) (lf 9224444023324234498218) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15637995717) (lf 1693419987324829752) (lf 15637995717) (lf 15637995717))) (node (node (lf 1220629) (lf 53332690001951) (lf 3211591) (lf 1220629)) (node (lf 127005875314855) (lf 13208337187768711561254) (lf 14630821978) (lf 127005875314855)) (node (lf 16711622839) (lf 69826572574823) (lf 16711622839) (lf 16711622839)) (node (lf 6375989319) (lf 3113052) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1335431) (lf 14698602707) (lf 141303956250849) (lf 1335431)) (node (lf 84628054252200188107210772) (lf 53332555800657) (lf 3408231) (lf 84628054252200188107210772)) (node (lf 4228259887) (lf 62129454227497) (lf 10201735192) (lf 4228259887)) (node (lf 12819292335) (lf 62129856946225) (lf 12819292335) (lf 12819292335))) (node (node (lf 1237127) (lf 122609976533143) (lf 3211529) (lf 1237127)) (node (lf 6375858207) (lf 15504023779) (lf 3424633) (lf 6375858207)) (node (lf 12282388643) (lf 136904835899561) (lf 12282388643) (lf 12282388643)) (node (lf 1614019) (lf 2056419) (lf 1614019) (lf 1614019))) (node (node (lf 401425) (lf 9224362949183415074970) (lf 3473717) (lf 401425)) (node (lf 55528894275619) (lf 130307766132963) (lf 3441023) (lf 55528894275619)) (node (lf 1515577) (lf 62129722712165) (lf 1515577) (lf 1515577)) (node (lf 127557309087880) (lf 1153058410180968632) (lf 127557309087880) (lf 127557309087880))) (node (node (lf 83572884127876) (lf 69825364418639) (lf 3359063) (lf 83572884127876)) (node (lf 8486322024707295297670) (lf 128108608413863) (lf 15704563818) (lf 8486322024707295297670)) (node (lf 12416524441) (lf 69826572574767) (lf 12416524441) (lf 12416524441)) (node (lf 16040714439) (lf 210015244632158) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 873787397950718084) (lf 120960373522580) (lf 3162371) (lf 873787397950718084)) (node (lf 720660063086346376) (lf 12986944727638820388896) (lf 3375473) (lf 720660063086346376)) (node (lf 7449600047) (lf 15638257893) (lf 14362484822) (lf 7449600047)) (node (lf 2105529) (lf 8892402629997261095088) (lf 2105529) (lf 2105529))) (node (node (lf 9887797121271134814212) (lf 66526963769431) (lf 3293453) (lf 9887797121271134814212)) (node (lf 14966579351) (lf 15772475619) (lf 3539321) (lf 14966579351)) (node (lf 1387139475112869924) (lf 16175145129) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 56630687883331) (lf 1728691) (lf 56630687883331) (lf 56630687883331))) (node (node (lf 1450129) (lf 6510321693) (lf 3424567) (lf 1450129)) (node (lf 125355399856260) (lf 9003074085041039229092) (lf 1187845) (lf 125355399856260)) (node (lf 66524279136297) (lf 7315693645) (lf 66524279136297) (lf 66524279136297)) (node (lf 119860593516738) (lf 17114816747) (lf 119860593516738) (lf 119860593516738))) (node (node (lf 47830836387863) (lf 140202833862871) (lf 3539287) (lf 47830836387863)) (node (lf 89464347826474012186542088) (lf 1071984270166999238) (lf 1187847) (lf 89464347826474012186542088)) (node (lf 1466523) (lf 132507192090855) (lf 1466523) (lf 1466523)) (node (lf 12396644407632502292496) (lf 141304358887647) (lf 12396644407632502292496) (lf 12396644407632502292496)))) (node (node (node (lf 1122437) (lf 134155184144532) (lf 3227907) (lf 1122437)) (node (lf 1269787) (lf 1153045214564843680) (lf 3482023) (lf 1269787)) (node (lf 16040452263) (lf 132506789404841) (lf 15436226662) (lf 16040452263)) (node (lf 4765294659) (lf 811091) (lf 4765294659) (lf 4765294659))) (node (node (lf 1433745) (lf 12765570287955625001034) (lf 3260687) (lf 1433745)) (node (lf 10805829785) (lf 15772442787) (lf 3391869) (lf 10805829785)) (node (lf 1499191) (lf 131407411962059) (lf 1499191) (lf 1499191)) (node (lf 15503777987) (lf 2007269) (lf 15503777987) (lf 15503777987))) (node (node (lf 10403094675) (lf 53332690034775) (lf 3350935) (lf 10403094675)) (node (lf 56628540137507) (lf 9003074085041038983332) (lf 11275378728) (lf 56628540137507)) (node (lf 66524279119897) (lf 16108069092) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755205) (lf 2056427) (lf 6241755205) (lf 6241755205))) (node (node (lf 118207768879251) (lf 140202699612319) (lf 3408225) (lf 118207768879251)) (node (lf 8560118005452542083208) (lf 1908841) (lf 1105972) (lf 8560118005452542083208)) (node (lf 69823216672815) (lf 140203773485287) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728595) (lf 1153061709118423230) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 1335429) (lf 1794259) (lf 141304358904033) (lf 1335429)) (node (lf 7896026205551422750854) (lf 9371954918370892693662) (lf 3424613) (lf 7896026205551422750854)) (node (lf 7315234853) (lf 62129454243881) (lf 15704580202) (lf 7315234853)) (node (lf 2089151) (lf 9372026984762097385646) (lf 2089151) (lf 2089151))) (node (node (lf 188423) (lf 12617996333166656798742) (lf 3482023) (lf 188423)) (node (lf 4228128799) (lf 6778806339) (lf 3252619) (lf 4228128799)) (node (lf 3557187619) (lf 16175145189) (lf 128658296356966) (lf 3557187619)) (node (lf 15235342531) (lf 2007267) (lf 15235342531) (lf 15235342531))) (node (node (lf 927837191354318982) (lf 120410684874907) (lf 3309873) (lf 927837191354318982)) (node (lf 15235080355) (lf 13134550210374361710628) (lf 3359103) (lf 15235080355)) (node (lf 855785096552530070) (lf 9224435015574619766954) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 114362498449544) (lf 1693419987324829752) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 29138736029715) (lf 69825498701903) (lf 3342663) (lf 29138736029715)) (node (lf 127005875298467) (lf 13208364209916567142438) (lf 15033475168) (lf 127005875298467)) (node (lf 101717107875993) (lf 62129856897103) (lf 101717107875993) (lf 101717107875993)) (node (lf 14027448519) (lf 25502253148) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 1597575) (lf 14698569875) (lf 17249018097) (lf 1597575)) (node (lf 84628054252200188107210760) (lf 12986944728738600517712) (lf 3424615) (lf 84628054252200188107210760)) (node (lf 7449485359) (lf 66527500738601) (lf 11275477032) (lf 7449485359)) (node (lf 12819292319) (lf 13577312605488510992464) (lf 12819292319) (lf 12819292319))) (node (node (lf 1368199) (lf 122060220809414) (lf 3178765) (lf 1368199)) (node (lf 10805829787) (lf 15772459235) (lf 3449251) (lf 10805829787)) (node (lf 12282388627) (lf 15638241449) (lf 12282388627) (lf 12282388627)) (node (lf 15369543875) (lf 2056403) (lf 15369543875) (lf 15369543875))) (node (node (lf 663569) (lf 9224371956382669815962) (lf 3522869) (lf 663569)) (node (lf 55528894308389) (lf 128108474425541) (lf 3473791) (lf 55528894308389)) (node (lf 31339772813353) (lf 7584194667) (lf 31339772813353) (lf 31339772813353)) (node (lf 127557309071496) (lf 140754200461496) (lf 127557309071496) (lf 127557309071496))) (node (node (lf 1237015) (lf 69825364418591) (lf 3408215) (lf 1237015)) (node (lf 26940786663461) (lf 131407143526599) (lf 16107217008) (lf 26940786663461)) (node (lf 16711622825) (lf 69826438324327) (lf 16711622825) (lf 16711622825)) (node (lf 1712209) (lf 210015244632126) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1089541) (lf 134155184259220) (lf 3187075) (lf 1089541)) (node (lf 828746454143238280) (lf 141302345490653) (lf 3408241) (lf 828746454143238280)) (node (lf 11879702695) (lf 128108608659625) (lf 14630920282) (lf 11879702695)) (node (lf 2105505) (lf 9445818464107209818288) (lf 2105505) (lf 2105505))) (node (node (lf 1179780) (lf 53332287348761) (lf 3326221) (lf 1179780)) (node (lf 8191210140627843104918) (lf 15504007363) (lf 3187075) (lf 8191210140627843104918)) (node (lf 1387139475112869908) (lf 16712016041) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 56630687948871) (lf 1126034062429536434) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1712273) (lf 15101305051) (lf 3506487) (lf 1712273)) (node (lf 1368103) (lf 8707908163813707907236) (lf 1089553) (lf 1368103)) (node (lf 66524279136281) (lf 7315693613) (lf 66524279136281) (lf 66524279136281)) (node (lf 128656686538946) (lf 17114816731) (lf 128656686538946) (lf 128656686538946))) (node (node (lf 47832447000599) (lf 140202833862815) (lf 3359067) (lf 47832447000599)) (node (lf 128105521160359) (lf 1071984270166999206) (lf 1187975) (lf 128105521160359)) (node (lf 12013887643) (lf 140203907735787) (lf 12013887643) (lf 12013887643)) (node (lf 12396716465226540220432) (lf 141304358756543) (lf 12396716465226540220432) (lf 12396716465226540220432)))) (node (node (node (lf 1220741) (lf 1761367) (lf 3326211) (lf 1220741)) (node (lf 14698143899) (lf 1153045214430625952) (lf 3359091) (lf 14698143899)) (node (lf 1450033) (lf 16712016103) (lf 15704662122) (lf 1450033)) (node (lf 13356277955) (lf 811059) (lf 13356277955) (lf 13356277955))) (node (node (lf 1695889) (lf 12765570287955625000986) (lf 3326223) (lf 1695889)) (node (lf 15100813465) (lf 8634112179769926238370) (lf 3416479) (lf 15100813465)) (node (lf 11437260579666835947558) (lf 131407411765419) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14430101703) (lf 206716307046488) (lf 14430101703) (lf 14430101703))) (node (node (lf 12013707411) (lf 69825498701915) (lf 3547567) (lf 12013707411)) (node (lf 56628540203047) (lf 1892455) (lf 1089588) (lf 56628540203047)) (node (lf 66524279021593) (lf 1957999) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315497029) (lf 2056411) (lf 7315497029) (lf 7315497029))) (node (node (lf 118209782161559) (lf 140202699579599) (lf 3490145) (lf 118209782161559)) (node (lf 8560118009301034123400) (lf 62129454243941) (lf 14362402902) (lf 8560118009301034123400)) (node (lf 69823216672799) (lf 140203773485231) (lf 69823216672799) (lf 69823216672799)) (node (lf 6107619411) (lf 1148555359906676926) (lf 6107619411) (lf 6107619411))))) (node (node (node (node (lf 1597573) (lf 1728707) (lf 17249067249) (lf 1597573)) (node (lf 1253401) (lf 9371950412022486253726) (lf 3457381) (lf 1253401)) (node (lf 1433647) (lf 66527500754985) (lf 16107233392) (lf 1433647)) (node (lf 17114325175) (lf 9372022478413690945710) (lf 17114325175) (lf 17114325175))) (node (node (lf 319495) (lf 12617996332616565440534) (lf 3547567) (lf 319495)) (node (lf 6375612447) (lf 6778806307) (lf 3375481) (lf 6375612447)) (node (lf 3557187603) (lf 132506789388457) (lf 3557187603) (lf 3557187603)) (node (lf 1613893) (lf 2007251) (lf 1613893) (lf 1613893))) (node (node (lf 1187857) (lf 9224371956933029675210) (lf 3391797) (lf 1187857)) (node (lf 1351717) (lf 13134568224772871192612) (lf 3383707) (lf 1351717)) (node (lf 855785096552431766) (lf 9224444022773874507946) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1044949476048404616) (lf 141303956185273) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 29139004497941) (lf 69825498701855) (lf 3178833) (lf 29139004497941)) (node (lf 127005875364007) (lf 131407277777123) (lf 15301910628) (lf 127005875364007)) (node (lf 136901614297257) (lf 62129856897071) (lf 136901614297257) (lf 136901614297257)) (node (lf 14966989007) (lf 25502253148) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1597587) (lf 14832672917) (lf 17249018081) (lf 1597587)) (node (lf 101715094462613) (lf 12986944728738600517664) (lf 3457383) (lf 101715094462613)) (node (lf 4228243495) (lf 66528037642281) (lf 1187892) (lf 4228243495)) (node (lf 17114325175) (lf 13577312605488510992432) (lf 17114325175) (lf 17114325175))) (node (node (lf 1630343) (lf 122060220809366) (lf 3195149) (lf 1630343)) (node (lf 14966595743) (lf 15369789635) (lf 3473785) (lf 14966595743)) (node (lf 1466531) (lf 16712081641) (lf 1466531) (lf 1466531)) (node (lf 1876165) (lf 1859795) (lf 1876165) (lf 1876165))) (node (node (lf 1187977) (lf 1810525) (lf 3359031) (lf 1187977)) (node (lf 125905424130211) (lf 130307497681093) (lf 1089543) (lf 125905424130211)) (node (lf 31339772813337) (lf 7315742821) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663051) (lf 136905574121656) (lf 1663051) (lf 1663051))) (node (node (lf 47830433718291) (lf 123710025195735) (lf 3424599) (lf 47830433718291)) (node (lf 57727112241189) (lf 127008828350631) (lf 16644087928) (lf 57727112241189)) (node (lf 16711622809) (lf 69826438291535) (lf 16711622809) (lf 16711622809)) (node (lf 62128917192783) (lf 210015244501054) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 73733) (lf 134154513055892) (lf 3195139) (lf 73733)) (node (lf 828750302635278472) (lf 141302345474209) (lf 3441009) (lf 828750302635278472)) (node (lf 16040468655) (lf 136905372803303) (lf 15033573472) (lf 16040468655)) (node (lf 17248428193) (lf 9445818464106941382832) (lf 17248428193) (lf 17248428193))) (node (node (lf 9961593105864873607174) (lf 66526426882073) (lf 3162383) (lf 9961593105864873607174)) (node (lf 1318945) (lf 15504007331) (lf 3219847) (lf 1318945)) (node (lf 11363446580124630417428) (lf 9150666052579048063144) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12027664488512300269574) (lf 16712114405) (lf 12027664488512300269574) (lf 12027664488512300269574))) (node (node (lf 1204243) (lf 15034196186) (lf 3522871) (lf 1204243)) (node (lf 56628003282983) (lf 9003056068993060733092) (lf 1187973) (lf 56628003282983)) (node (lf 31339638497305) (lf 16108069098) (lf 31339638497305) (lf 31339638497305)) (node (lf 5436448837) (lf 2089211) (lf 5436448837) (lf 5436448837))) (node (node (lf 47832446984211) (lf 140202699612375) (lf 3391835) (lf 47832446984211)) (node (lf 6789194545579406164104) (lf 1044962122311188646) (lf 10201653272) (lf 6789194545579406164104)) (node (lf 1126004372394033306) (lf 140203907735783) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16175079633) (lf 1153061709118554334) (lf 16175079633) (lf 16175079633)))) (node (node (node (lf 1351813) (lf 12617996333166656897094) (lf 3350935) (lf 1351813)) (node (lf 14698111123) (lf 1859683) (lf 3391859) (lf 14698111123)) (node (lf 11216124826914795126800) (lf 136904835915945) (lf 16107315312) (lf 11216124826914795126800)) (node (lf 13624713411) (lf 679987) (lf 13624713411) (lf 13624713411))) (node (node (lf 1433759) (lf 122610379350219) (lf 3490073) (lf 1433759)) (node (lf 1335331) (lf 1876069) (lf 3441021) (lf 1335331)) (node (lf 11437260579666835947542) (lf 129207851638955) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 15503909063) (lf 206716307046456) (lf 15503909063) (lf 15503909063))) (node (node (lf 10403111059) (lf 53332690001999) (lf 3227973) (lf 10403111059)) (node (lf 88858040197222780681601030) (lf 13208364209916567371846) (lf 12214902838) (lf 88858040197222780681601030)) (node (lf 12416639145) (lf 62129856929895) (lf 12416639145) (lf 12416639145)) (node (lf 6376005711) (lf 25502253148) (lf 6376005711) (lf 6376005711))) (node (node (lf 118209782210711) (lf 140202699579551) (lf 3514795) (lf 118209782210711)) (node (lf 8560118009301034107016) (lf 66527500755045) (lf 14630838362) (lf 8560118009301034107016)) (node (lf 1432179319744348190) (lf 140203773452495) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 5839151171) (lf 141304358969585) (lf 5839151171) (lf 5839151171))))))
set_option maxRecDepth 524288 in
private def p394788 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x145c11983bd05f60c0c248c5970a35114e29483bf08731464213c2fb07c908ae0ef840703be05c4289824f04550f9602a804f0aa90e16244842909720f7a11fc3330a1908ae0c2823f0a22143c091805300a206640a583e3097208ac2148521089e05b40b785b70a1a142c1bb80750a3603640a042718a3a0dd41ca422b829612e425d8429084208ac2548515078209c41198516847f014c02881870332052c0b181610a42142c11b856a845707f4115849d0b5e0e82115c22b06ee0dd428d82a90a3908ae02a8053072e0c64192851b054214620efc171007a00e41428255050d05c60b8822b03be160c29041df82e2077c28885ed0a460964127828d047d08ae0b881df0a2217b42918259049e052c1158521047f0e1428f82e50a32080c11f438580aa014c1c282fb077e129c25484290842131425d83eb07be0d741a48394870b0154029849085cb14a41a883e4847f015402984f509ae0eec11f8429098a0fac1ae83e30a1e12ec25f81230842108c2548449077e04d417d8063072e085c28f81ad026210e211fc055009e129c1df82fb0aa908ae288820307720f2417d823f046206c4115851906460c44195851f0a3614341b180d907d61774172422b8456143a11fc3b90792052c288806d047e1464120c32f0bc6147c28d835106c60f7c2f0854f097108fe17d832306220cac28f851b0a1a0d8c06c83eb0996108c229848d02820e74170422b8246052c0b6850d07c603342618427026505c62f6820304b2093c01e8039052a0a0c11f8241045614841dc81708683131c2494171881a064c28f8523079e0d041ef84b9085213140b843418a3e00f401d834906a20d3428c851d06220ab41c28340860b0bec1e7840d02da147c28683050ba3178c28d422b852a145c0c9822a88f7015402782fb061a07340d785188457077c288828d049e15a41e082390456142a146c1510a1d077e2f6852304b2093c2e8814b0bde0a542fb851707c604ec2798047097212ec2148421098a11ec1f583ef051a0a3c08981df014a05fa2f7c05300a206640bc85ef07dd17462fa85d10a3e17b42f885210a460964127805500a60f041df82fb0bee12461cc839706920d741ef849107d517de2f88521052a145c2ed82390a1517d612785688b97015402785ca8ba317c4290824f0ba20eec28c850f06120d442ea83e5077d17462f685230406096412781290ba117ce2b483be8ba3174421484c508720faa2f8c5ed0a46080c12c824f007a00e41dc8163079e0f3414a8283047e090419785f10a3d15fe2bf85c48be305c42f7c4c5085217420b8c3eb0b8a0d741b1851d0a360acc1a38171076910e62e283630a3a146c1ed843884570154028804f012e0264115820f038917b6139827704ad17ae066854c8bd3069c0e245e7862e0e5a2f2c1bf0a35178e02a804f037e0c740e545e185f60ca419a85190a1a0a8406c82e0889b03641d082e1089a127a2efc4ad08a5177626584ad0919176e028804f0bb301f40b080968bab0144027814b02b617522ebc2b306811756285807d012d151e06c850c856b13d426b82b50a8d174e04b850a8ba312e41f145cf834e17360d881c48b970bec0e645c988b2129a2e3c07504411656029804f02ce16522e2c36107d5170e0bc83ee8b83162416145a780a6013c0a581550b4d16fe2a182c28b7b075412645bb80a6013c17d830d01fe14322dcc26107d516de1eb83f88a5b14b424245b585fe0ef21b6c36d05c116ce12c82468b63052c0a085af8246143a25bc2a306960c241604417896e105a2d6c1bf038d10be21780368b5704d4287459d80a601440a8859c885b10b401945a98726147a2d3c0fd01c614422d2c32102ba14322d1c15b078116861a783e08b3f12a420ac42109760f82209c41508250f96254842109760f922cec511030e06622cdc2c10a5f14bc2424599840a09222cbc15f0b2b038c07e459380aa0d641cc459189d2139c2c7c2ab05ad16361d782168b170c6417a45898a860ef22c3c3bb05ad161612783e28b070ee41e64581890a108c25f85368aff0f7c248c55f097111ae225813888b3131c235417f806e05fc21dc43b092211620f0c2ad0769077e0ef81e0887b0f541fd441f806e107c21e457d86de0faa2bdc55f090115e61b182a105bd15de19a83ca8aeb038c17a457384c20fba179c1bf05e507860f083ea888f12f42234483897a120a21fc47f087d15c619783c88adf108c2554443895e03741704425884a110a2b6c33507a115ae1e0856987c612a42b3c4bd0975159621084bb07c5158e1dc83c8889b10842454427884e1132225c48708951586253855f898e13122aec54f094d0f0e2a183c28ab712ac25684968ab304b409580128aaf058c1e54555835e07322a9c1bf0aa3080c118448f891e111a2a7c4c70911153615082c28a97040c1a3454986e60d1a2a3c2b70025151615782b10025150e241848f897a12a206dc07900ee036a06ec49b091d036e06d80dd0a6714cc0004487884a121a21cc2b3076904c60978131002510be21c8419806610642174413882600022a0c2b903a20d1229fc2b90576004a29ec0010066104c25a842c8a77129c29cc4c7089d14de1a883e08a6b06fc1164533806e105c25b84388a6310e401b452f87be14b621184be8a570c0c1df452986120efa293c1af0421) (ReplayFast.packedGroup 6 0x6e200cc019035107ce02681f2806301340fa4017802e00c20fcc31f0b29070601781c0810701540fc406b803a01aa015c02b01050216015808481d700b407540e9805a03a2069c01f01a5034600f80d088f308dc2e3443b88761322224c59f0781077e2568448814302841f1403783be00da09ec27307f504460898111027911be12f8180886700cc23c8432882f105c000445f894a117a084c10b021204f221dc4bd097614da16dc34905ab0b541d282da830300dc21d818084bb0974237445381aa03da228c09d0169112e0f681c487970edc19583ca86830d042444439882207dc1cb43d987c2159c24a434387b20d0a21bc2a106c60b82214c0e302850fde25f838584a60f8a19fc48f02650c1617f83bf0aba0b8a15ac49f0741090600e8021042d074606681d10bd508ee15082a30a49077e25a843683a3112c099419f833e07520d1c01d00420862077c1cf01de12e20bac3510a3e0c6420040ef8102148428d851900be08741278233085214840298051009e00e427a82fb06120c3428f850d08020f7c25f8597095a144425583c102960554077850a82e7063c0a440ef812e026402c8084810303bc28f805f01020874197847481df073c1dc80810a3603b40b983630a8203ba0b9c24f00be020428d821d02e214d428c82a106a205cc09881a70b3505ce040851b0542017c10e817105be114c245417185f611d2098c055009e1732077c35d06be0d8c28e852307b20fda040c3b90a6a020415981cf07b203b426b84f5040a0ed409882b307b20744126817503be15241ad4081863a158c206851d00be073c1278255077205c428b851f069a148c130857e80f712b4242405f80be073c076851304160f7411684d709ea04c40d181730499017e12781cf08721484182851101da144c105822f07720f7402a80530076135c27a803d00be01ec1da82b50a7e146c28e85350a320d641a783df097e12b40408523070e090407785a8810310e4290817104760f2202fc5110a1e048c1dc820b045e01b401c84f50a1602040a7805f067e04fc2b28450867f00f40bc83dd001e05dc1da833f04990c1628984390a42073c10580ed049e08b41dc8163079a103418284930a46178c28f81b10a360e1422ec5350a310e161a883850af110e628980ed08ba130c2fa83bd08720b4c28d44c584aa073a261c1cf041603b4117807d0a1608e425cc2550a2d117622e80ed05a51176288828d0a36093c21c85f288af117422b443985fe10e21b0c36306c2146c159851c891b135c27a855888eb015402784f5007a072c0e681ab038111be1de840b8ac20faa11dc3350a1a0bec24285eb0a1d073e076805500a2095c14d81cf041f103c29041cf81da015402882570536130c28c824f039e104428f835107be12fc256848d00a6013c184820f0a26080c14685110812176c291822d0a1606c40ae85790a1a146c113c3210b2d083e261851904ae03b402a80510536073c208851f0612093c28a835107be12fc25684ab08de052c02781fd077a08dc2858097013201b410781c50362089c13484090a45073e076805500a2095c14d84c30a2a093c11d81cf08ea14820e7c5190816073c28f851305fa174223ac23b05f603b402a805104ae0a6c28a84c30a32013c12785cb05ca0bfc107851f0a36072c20281b1037e148c289826903fa10041ef84bf095a11bc10f8227046e01b4049850a880301540298349069e0e4c1b9851c847703b402a805104ae0a6c28a84c3049e155428985a7039f07f428c840b0802147c1ad852306a209a41ef84b9098e11d4262823b07d617140e785bd86ba0d8c28e851b07b6175a2d3c5f30a41155610180ed00aa014412b829b0986146412785550a42102c200851f0a4608b41a881b107be12fc256848d0af217422aac24f0be5130e12b84c301da093c2aa8521084e143c2f98585851a1754288455580aa0144207829a8a8b0ab41ed83b4898703b402a805104ae0a6c1dd84c30a8305c429144c38a2a093c261453586520f92261c51304d20f8c25c84c7098a0fac1f28313064a146c1b1851e8937015402782fb060617940e544998936126223ec03b007a0ab41558382889f0d2c15182c2885315a41de442382ba169c286442188fe11f20b8c18502e10b4e1018534852b0d441f3422b869a0f7a077c20501da093c01e80ef001f003c04f85bc81df0a7c27a84d7056a146c07785450a3103be28e835f069a015402782fd07be12e425f84290846122424280ef05bd077e1d981d10a8205d4126417187ae03b4127803d007613d426b817107620ecc0948131025e05cc1fe85110a1e101c20184090a3e148412b8151049a07440cf838306ae0b9428c82d905a20c54068417187ae03b401e84070812095c102817083330d44160417187fa0ed40b8800f013e09340bb833d03a905c601e803b09ea135c15a853f070503be2e782c081db077c0c281710a26077c14a85210926144420183b90456147c02980510332052c0b6816f0a1e143428585b7024601d41ae8585097212ec25f84290842108c22784950892050409980d9018e033407780ed0a3614641c7831105560d2416944938806014c028818702c60662248c4910a190a5628785f50529114e21084bb0b090a560b885130456147c0ef8053009e114c0a5815102b21674288850d052a)) (q (ReplayFast.packedGroup 6 0xc20483f309ca12541e084a9094e11c422c80a3044201b405a809b013a012424f823c814702ec0a881230146001c002800304b6097c02480af00da1142057c4d5099e14540c0813e8123001c0028003009a123c0a881230312028c1f484d5099e08dc03a8515027e02441fd840907821394253845908de171a048c25904ea11e42728435096204b2026c189000e0014001840307f6096413a827f016602bc27284e1012211fc11a85c708e6115c1dc80750036001c0028003003e1214091814f0282035429580050006001c24281230042007c06c84e906ee0dec00984eb0766163c273830b0099024600e801b02de0242058c3ad016102b60fd80ad01630e8c12040ad89be0d7408b80a302a607ec0c4803f00820ea4003800500060fec2038013015a0b4c08440ad800e001400181170312054c26f83fb080e004c201848f081207ec020801d0036138424a81fd009207841bd84eb03aa0d34126849707be02b405884bf0ade0f040a581550a49078600380050006045c0c4815309be0d7405183fb080e004c0fd803f00820ea4084c4770706042427383bb03c1054e0038005000609ec13f852c82130bf41cf84cf000e001400a80030812100c272848f06a212140a8852905ca076425484af094e094c2b384990a7206dc1c7810903c9045e26f81e906f20df41c0811702a60eec0fd824082a713ac1ab8527000e000c00284770042007c16a8153065213ba0a9c2fb055214f41df8431094d045e26f81e906f20e0408b811b000e0df42758003000a11dc15483d7057a054c293835d09ce001c001800508ee004c26f83a1089a13ba0a9c007000600141ae83a903f60ed41dc848f000e0014001801308ee139c17e801b003e054c26d80f702960b9412783dc82a703640a98443061d07a602281eb03d214ca29ec15109b914ce010801b038914b602481fd09c1113617e801b003e1134295c4db02da0cd407d45278246137224bc007000a000c1278247093d0e861a582fd0552006c00f83a10862113424b84a709b60e3c295811d029603da226c35f0552113205ec01d003602f40494525812213620f1c381008905ee010801f03c504460bd811107d9068e12781a28a030ccc1ec448b883e0b621ecc01b003e0f62233c4e508cb07dc0e6443b861a03342df83be87b3048407f41f3803a006c04a41df87b2004a09ac13503be07ca20fc34907c1105627383d9805211da1d9c007000a000c17d8311062e0c7c2738013009a116a006c0210036072400681cc87530ecc1d4824086830d44009428986a2139a0f1c34906a20b64273400188b210c41118221024e04940cd81e3000106d60d981b50a6507ce25f83e083a3048c0e841d9871a156c1df41d7853e0ebc28082c0805f0f6c1da805d025e00ba026c2a3009a10720dbc35507c102ae1538125056900a61a882a105fa0d8c01482df00971054245402986a20f641b1843b07d6078c01483ed068202ac17e82a106a2012c1c68037083e119c23281b70582121c26083df03b20a240f941b783c6066c0eb81b704c207ca1a0c36305fa0d44087810b03ea0d041c7427d84fa0dfc1fe413d881204f228ac13f021e0502284c0e302ce03ea283c40d00f9141618683be8a0702f404c421b803a008410d4501834e0842227c4a9077d1076066844e872312dc2bd85c4809b121c20e404b809a012c1c8429b8536014402a80ed053913fe05e85d88537014402a829a89fb095410284f489f70b7c1cd821e88bf117c20d42d1835e0eec16843b7876e0ca40d7858d05ad13e60d784b5840608420f7c1ff043d079602681ee801b0794041400b80b601aa004c50f0012003400584848647080c10b4301877212d20a3c2a106020b12096c2390b4504ae29683e080fb0edc1918556805b01f40a28551028e0ea4095812d0422067401644f782c6160a04ac07d012913d61dd852689c7029414744d786a614f2179c31905e5134615382a5082d130e06682a103720dc426144c7819a0b22261c2c50a62077420c44bd840601f411744bb85f60b0a25ac169079912b618e83c883e31454006800900160122000c1a9000211920f7c1f103de10ba255c07504490a0e01e803905050db6154836c847708ec1a782c0894b02cc01544a383560712250c0b30109125624a82330939127e024825109290f7600e802104250c3e18783be879f0ee418e83ce83a30c040e8400f87ba003a009c4ed0025127627084a0892b139424f448f89de1272244c4eb0929121626e848e88ff1364244447789d2121222dc4db08fd01262718476808b135c022402389ae116a00bc0490046005a022c4d10089003600680448017002c022400980120112009c5070025128627e8012893f1404009449d8a12004a24ac5050025123e27d8012891313dc00944858a06004a23fc4f9002511de27f801288b713d4009402f805e004a016c02d002500ce22d80328003116c000420d894a0832220c4b508810e8625683a0856b12f415a4471897a11da218c4c7086110d623f8470874312841d04431893a0e8220ec4a3074100ce21a8032883710c40194001883a0002106c41b0001036e15d83db0a95009601280da801f0834007430585420c1221bc0530b2507d617e843683730c042f5411f8296167206fc04b023d009e01380de836f00a40db41a98052) (ReplayFast.packedGroup 6 0x1c00280030306050c06a813d091e03dc25484a70ace157c24280df0212139206fc04309ce0c34212848709aa00540668117036e0e140788433088a037c086810b07d9007e02184e70082006c00380050006007c07d83d901c6035400981f508ed054e0f9804082a30f840218288809701040f3804a823b01040c6818b0089046613483ee81ef01f402184e700820ea41e285b5061a13a421484da816f07f412d822080fb010c2738007000a000c08c848f00fa11dc17f85b5095e03740a5848502b2136c150801b003e056c26c811d02a203dc06a82e3036212c4210815309ca008400e8099016a02dc127844b0525054600e801b032e026203ec14b000e00140018119091e12140ac84db00820ea403e8428823b001c00280030232123c02184e70b6a12c42108003000e001408c848f029612140ac84db02b613640a984e50082007400d809903e602d405b84e1049e0a3c12c826104b613c40248187087904660a58041000e00140018485020211fc0ab84db014a036423b801309ee010c2738403005213c2080c3b90082007400d8301013202d414b8180815f00140c98168814f100c1e840a58082006c00f831f0a11010e1dd80428147029405383ee80fb060c020404b831e0ff2021c0050006001c05184ef00820ea4010801f00fa13c4080801302ce05ec17d832b062211dc1b181630306050c06a80e90086046c08c804b05b20d5c0578545068e05dc12281d280970a7c02582e08203028c2778507008101f602080a309de040427683ff00f9040608e8005014613bc1c481670622054402083a90042007c08082d90756058c201814307f205a608d80e88203059c188815100820ea400182cb06ae0f4c1da8101028605240b483c707f608a4252410187a6001c00280e90086046c08c83fd02020d1a0b3c021003e0b5416b82ad06ad0546020816708060f2a080c24303a502be1ed83568147001c0028003015e116c08080a30042007c0e3815105b107262cf83be838f0ebc12041a381d2052208ec18f008104060ac84dc815f010400380050006057c0d1811d002602bc1de84af09320cb4080408381060f7a08ec04102be0c9c1ec4101800e000c002810108ee008400d801f05aa0b5c07f8349055a0474275835f071d068e05d8195800e001400184e1092a08dc0a984d88203008400f810082f7001c0028003069a0d440bd8489055a139a0c9c37f03c50626152820c830b008400d833308c902d6010801d016905f6010801d0406084a041c007000a000c041849e8137008400e83b90645010604d84ef008213c41dc817d0303008400e82170436081412b417d8772103c1e4801d003e0edc2738155800e0014001832f063a077a09ec40d065e0f4206cc33107b1026e26e84df008213c400380050006026c22d813d09ce0eec06c4151877e12a42b3841e81b30544010801f01460efc254856701b213a4155848a81b3054405183bf095e037425485670042001c0028003003e03641b68489055a122a051c021003e0bec18380a2827b0334186812182a2048c19f83be822f0d4c26380eb83b60f7a04dc4df008213c404d80ea817b05f4038813e8137093c00380050006045c009809b02a611fc05e8321065a105205ec1510042006c00380050006007c0e681c903da06c405e849d037e11dc01483630606139c16d81d8817b048405e82370279054e0b58090827b0f042e48222817b01b403a80bd09b10486010801d03f6084a04dc24f0042007400380050006127c04d8082822f093c0a881230042007400d8007000a000c00f812106660f6407c816b01aa11fc08b84a70a72050403a849d0212127c10582128213008400d846481d7137c010801b000a007c09e81210212139419981f701f210e40e3811b05e203aa084c13d02a608e426c83330211054e0a8856a827b054400380050006004c17284e70042007c19682d506ae0ab42c341178042006c0968466821305ac1ec4101862a163a05dc203048102d610d809b874e084a048c01d0036140a041c205034501060c28003000a001c041804109be02441d183f90812100c203848f0026026c13b8495000e001400183bb090a139c0a8809d86a2112204dc003000a001c24f8007000a000c242815105ca0eec273409180060014003804109be0244247853d013610242038013015e0efc2548567013a020c0018005000e137c0208091091e14f404d8407002602bc1df80b503f6129c22c8259003a006c13b84e1094211e40ca81930a4902d605783bf0952159c1d48007000a000c0d1822b0912151414a84e6815b0404022409b808216da048c4030b6d020e020818507ae0ff2026c26309c5010626e84df000e00140018117015a0f5c026848f031201040a88091093a04f413f83fb080e004c04180b5077e12a42b380bb0136027624f83e281370ea4105809d0136093205dc007000a000c27581d50456127c1058496816b008400d82fb060616b4274409189be045c05683d7012102be17d8021003e0c2418185908147163c274409b867a05da048c21d000e0014001804d091e05440c4809108ae12cc04d840904ea0fea04dc007000a000c24a83c08123087400380050006013424781510312024426c809b07f609d413d84950006001c002849f0ad5026e05d821d02a206241f48007000a))) (q (q (ReplayFast.packedGroup 6 0x2c020824f009a145a017c2dd043a11d419281af0a3e04c41b1802e80fb0fa410e805500a200e401e82330a2e010403f404387d2087402a8051007200f403e82330a2e010c03fc51909fa0a1c0e7829880fb08741de802585ba05c200fc2610a2e00e401d803d04d207c4028825900aa095414c400b8a32010428b82610a32010428b82330b6a129c25780dd0952120c17f800b0a160a8400f82c50a1e031c16e821d00a6013c066850d08ea0ccc28f81f502d6114a00fc45900a2013c02384d3034e0084098822505c600bc036836f012e00940b085108017021c28c85b5094e11641f4821d007600e401e8517050a01f403f801f034e04c4108821f074607f4005859903e1007e2da84b10842129c2af84a9090615bc17f82a109e6011c26982c1058a04142dc802907ee0d4c00f8371006610642348531014600c6018829080ff14642da84a70abe12a424182ff05420154029803b007200f403e8213034e002416082c50b7200a41a480cd06ba147c11f839280fb16d425384590abe0bfc2798047007600e4269803d03f608241028207003a088401181f100e601bc05f811904ba044c0da404d89e6011c26985b50952129c258856f0ace157c21083f707be16e400f857306aa0d4c1b8804d085d012e02284a90ace012a033c2c5073a04da025c411009314dc28f4045843a014c028804f007600e401e83bf077a052c11b850b0132025c0348009010a0564113850c80870bfc1de82330a2e010614d803f882200d6014851e805f153c22c84fa805b07dc208829c805714a42a184b68043066c0f7401d807600e401e81fb040a087c12d81f080030004017401b800200b2009c001006900360a681d0800f0d442a640058196049409b4003819a11aa000c4dd0002000c0a5800709de001408084d8800b0034270800709de010411a800509c9003602280078296010400e801b02b2056c26d84d9012a0652001c001008200ac00184ef000b058c1dc840f0799000e0018005000e000405a824f0086139c00683df097e15bc28284db00420b940094021830a00aa006c04309ce00041a884ed001a13840158041000e0014001841109ee123c11b84d902c20242006c003000e001400080b5001a122402184e706a213b41a4802b04aa008400d80bb01620e94084818503ee0c640e281bd023a074c01f80ad068900ae0208007000a000c27281810772123c24a823909b205840a9400d80860d3c273400180820034000816109b1000600084dc802b0c241e240018006001c002804309ce010401584e9001a01f4267801502c6057c247845b061a03341e284a9095e129c2418567088e109409c8133073a0e7c16182c50b420d4424484ed05660dcc18c82f305ea138406a8001011203ca022c09b09dd00ae02184e7001a010400380050006058c24785b50952159c015849d07c6093c0be403f80820ea4002803f00fe068a015c04309ce001c0028003001a01040b1848f0542121403e815f08b610ec06685b50952129c22c84af01ba109417f816108fe087402284f10056012c024402b8082061c02184e7000e001400183d5005609ec1fd8407068100ae0208187000e0014001845b0086139c15083a90056052406a80af05c203c41fc838b080e13b2025c041030e010c27382a103fa02ac15a812707ae019c11080730095019e020818704b2096c1fd840909c9012e16e8041075213542678005002a088410f806d036a052408380e8808b010c2738007000a000c006804102c6123c2da84a70abe12140b0847f02be116c06682a100fa10ec254801f0106120c0a381dd096210fc22c84af01ba111c2b384d5002a011402580730146089404581b30032019c22f40838086139c0038005000600340208163091e16d4253855f095e037425484470ace120c03e815f02c211fc135826d008b010c2738007000a000c24782a1090a116c17f804102761354267804b008a0b841f680d702fd012e02181b709cd011626a84cf0086139c06680150986019c09c401f84d615f2006c0410752007c2788187028a050c0258045001a0f5c1fc83fb016602ba006c40708120032022c041003e13c40c38007000a000c02580a7091e03dc25384590952159c1d4814500da050c02184e7014a101c2048013066e13941a880e705d2020c1fe80b3008a09f413c84e1016e0122041c3a301050296020801f09e2061c00380050006012c053848f01ee12a42b383a90286054427683190149029e00280410752061c0a18403014e0c74052c0e9023616da025c01f09e2012c27784030ad9012e02184e7000e000c00283a90082007c2788187085211dc280801305fa0a840a180d5028a01f407b8305095e06c406e82e106ba010407080210036001c002800306be12241e983fd0166011402581c4803f010c273807d000e001400180df014a123c1e084af01ba007c199832103bd029602184e7000e001400180a501b2077a06fc04309ce001c002800301be004c01484e901f60f3c27740fb800e0014001804309ce037c009835100fa112206fc007000a000c22d807d0086139c02083a9071203ec17d81550632123c23b83c5054212a425784a70ace157c242843b0692060c0a180d501d2037c08d811509ca10440fb839481f703ec2578041030603dc09e84ee81f70e2403e80410752) (ReplayFast.packedGroup 6 0x5bc0e681cb081a098400485110a1a142c0d381b10a3e08d403c830b09560084263402d80060bec186802c80b30164069407b85420b8203cc3510a3e0c5c2004073819a048202cc053009e03fc06080fc8087040c02c403f839606fc289400f8536083c02884c500aa0a6414d804f007200f40398523001e0a1c10184f50a32010c1468511007e13fc28d850b00ef169421140438536010c262805100aa0a64039803d0072148c0078287040613d428c8259009e0e24014852906b6146c25381bf0abe128c2e283eb03a616f2039c4090535019e03185aa80c300f41028209040e074c06d802280b7015402983770bcd016604f8022809b01840978022801f0154028800f053100b62ba850c801f09bc002851280170d2c2e0400380060ac41578023001603b40e7803d055a003a001c0030a42002c026824f0a36146401685690b69013616e82ab01dd00b60e7805f046612e2005c0030a420ebc1d2805500a60144027800b0532145c02d802d046608e4289850b09ea0b4c116822f096a12f403485190a3606c40d281c3011e1444011828d01860c1407f8546805b000c29080670a32016417f83090a36147c026802c80b3000c2908589075e0e94108800b00ce14640d081a700b60a7c01d8039007a0b141608351069e147c28e82b30576008c02c822f001211d4037c0cd047d019e1d784f480b70e941d7821480830cb407f401b86a2147a006c4470ace028409c400b800614840058523000a144c12c800d0a3a016c28b801b0a3e0d842e2849b069a132c26484cd0ade159c24c83bd07be0a2c1c6401b801a002c02a8053007600f400d851905560c9403780408037016c28b800d0a3a0e9415f834f06b200b40eb80030a42002c29180050a2609641d78481090e157c25783ef077a0efc0bc823902960a34285801b0a21016e006851d00061484005852304b20ebc1d2829b042213d40d385190722010e208851e805b000c290805500a6013c17d82ff0726072c176851a801b002c291805105660ab428d85190052147c01682b30a36002c29182ad0a3200a428f82b90576008c0018521000a144c1d783ab074a015402982830422085402d80590496154419c833b03860e4a005c0030a420e940058349009a146c033806f0a320d6417f82bb05720ce4011804300e600341f384bf00f6075a039c3af07560e9401c803d0502092c02d821480df01540278325059e0732033c357055a0d6a026c2b305560d62005c00b075e0e94108400d807600e401e827704e607c41288516801700ec01c803d001609dc13981f10a2e003428f8251034e000c290829f0936012c28c82cd07c9012e1a8859a801b002c1398517007200ec01e827703e209440d081a7075e0e9400682fb059a14640e18319042a08c402c8023057614741a7852f0475002e0d380030a420a7c28981af0a32002c28f800d05f60c64199851b0a1a010c28b82330b6a12a424182c5008b03342874043880a0a6a005c0030a42144c0d081a707620ebc1d2829f06120d441608487095e0ef41df82370466052c10a850b0a2e002c034829b00460fd40628142801b0154029839307e60e62001c081075e0e9402a8053009e00ec01c803d042a018c006851f0086146402282b3056e0c741e7851d0396052c00480d305de03e4286830b00061072022c3af074a020410880430a32003428f81a7053e146c17e83510b020b02021c3af010213d2006c40d001901061c38392805f091c0f8400d874a0f24194800d0a4600bc28f8519074a00a4256851a805f0e942b8400d874a0f24006832f0a3d009602a805306920d3c138400d87120e941e683c9075600ec01c803d004a0fe4173847d0a3614641a88009092605b4288800d0a1900961d2819107990086241846c80170144027803900410016028800b0a36001411985170536007c28c80ef00960c24016851e8043026404b805901090016005851b09e6015402784d3004a14640778041005e0bec1908319008a143428f84a9094e120c22c8005044a088420581b1073608040ff8369038a06a40d38463058a032420b40058016146c012802f05f6011425384590abe12a4223848306421434028804f00da00140a5815d0ba50016036851b0632147c190850d05f603bc020851909e601440278047007600e4269803d0086142c0498063009a144403c807700ce00841f5836b06d214c40048005082d019e031803b007200f40338008809b013c028809300c60c8428682fb00aa00ec01c803d009a071400481a700cf0334033404380da146c07780410a320154027807500e601bc288804d00860712026c2eb037612342e1814880870c6428f82fb034e0fac279804709a60dac1b4853109a20662017c00b004a03bc02085190a360874279805500a6013c02384d3039607340d8819d034e00bc1e084a9094e120c223855f08b2087c112839b073e08040ff806d07d60fbc1ae8179022602a4021850b09561444246814901c6143418682c1058a0d240648393082e147c1b4853080870144027803b007200f4049809700c6002409b80cd02d61432020c05500a2096413082990a2d00be0298051009e00ec01c803d0296108c285809701320164042802301ca002407e81590a190096005851b003f0c4c1f2400b843a009400f8043094e01f4017807d0a32)) (q (ReplayFast.packedGroup 6 0x147c20380050a46009425d800a802f001c28f80050a4600ec01c803d080e002c0378008802b056c224400d83820712005c0050a460afc02a8053072e0dd421b400780160ee4003400b800a148c1eb800b0002146c1a882fd001e145c00285230806148411c83bd0952159c1f380010a360a841a882fd0582069c0078517010e00ec01c803d049e09440f882050432000c1da805d00d5002e00580078a42003c28b803d007600e400480010a3608e417e83bd0952159c1a882a1058203ac00785170002146c11c82fd077a12a42b38385036e12bc06e82a106a20b0402384d30066118400382df03360062003c3510002146c0dc800f0a2e08e417e83bd0952159c0ad838509a6011c0db84190856005c0198461085a110400380cb096210fc25780dd05420b04279836706ca00dc05c8019011a066c038802705c5002e000851b06a20bf400380c7007600e401e800903721434006800b0aed0036029804f066a03e2005c0f5079100060078517007600e401e80010a4208e4006851d0016005401080e30a1a0c3400483c3019a0a8c002852300aa014c20e82c30a3e0d241bb83190725002e00085210016144400e8029094e14e4017850e80530074007851704720f02006c00f0a2e0004290823900160014291803b007200f41bd800902b600a401581a7001a14441e0853b005d00360ad800f0a2e08e4279804709a60054072802d01c6008c1de850d00ae12a406684830ace003416282c9036e0a9c15284d680570004290803d007600e4004815b001e145c11c800b00aa013c01583c1094e14e40178511002a0bac0e6402f8062048c0a0402b80aa013c0e2402980aa013c0dd84a280030afc16e80ef000a148c0018055009e0c741dc81cd039606ac014837b00c2000410a4029800a148c1dc831d00aa013c0e681ab034e00a428f82bf05ba03bc0078517000600ec01c803d0a3a067c151802b0a1a0c2c025825103e20f54102824b009a0ed2015c0050a460f3c0a580290a3e002c01d8039007a07e42888009006214dc09184bf0bbe0502014c3ff00b500860ad850e801703540058511002b00ac2908077001e145c00180050a46008428f802b0a4208e400a84a9094e120c22c802f037600a4246806d02e500be00180050a46008428f8055009e0be41bd851d0bd212da014c2bf05ba03bc0028523001e145c001803b007200f40d881bf0376144c11280b7005209640f881fb07aa092412381d506b60dec02183428057001424985228017000c002852301aa008428f82bf05ba03bc0078517007600e401e801d0062002c22a8457086a12cc00a85210bc60c7428982f505ee08d405b837b036206ec01481f1095607540fd83d50b65005611c8014801700742d7800a805306c40df82230a2500760a7850e8017035400180050a46008428f800f0a2e04fc0bc800b003a148411c8015094e11640148055009e147401581a7039a0c84022850c803b0014291831d0772100c1e4400b8006001429180210a3e0afc16e80ef001e145c02a804f007600e401e800b0a42178c18e83b90a260f240e681cb05ea08d41f883f3034e06ac0d8837b0a3a07541a882a3058e120422c80b7003a00ba005c003000a148c010851f001e145c11c8015094e1164005851d00530f4c1bd83fd05f209640d881bf0956144a005c3090546002a010c3770b15001601d8039007a0084290800900fa12a4223800505f60bfc01a80590a3614442858423024600a4099403180da01d42a985128053001402c850b006a1444010852105fe146c186850d05f601f4253853900aa014c02780c70b7603e406a85b100ea00fa002c07d0952111c01e803b007200240108521000a142c0ad80730a1a033403d80290a3600f401d8039001201cc28680210a420014285815b00620e740ba843a8063134c02380210a4200f401d80390012003c28b80050a16056c03e84a90ace06dc1c2848300e6143408b841b0156033422384f3026e0ad40328188805301fc03e84a9090600f401d8039001201cc28681b9019a0084290814703ba0a84002850b001e145c11c84b1084212bc06e856709e6011c2698385036e00a405582b5085a00cc093841308d2066c16f836f0062130a03fc07d095200f401d8039001201cc28680cd00421484002850b02b6111c03dc39f026501ce01e803b007200240108521000a142c0ad800f0a2e08e403e84a70abe01cc132857d07d6146c1b4851f0636100422440738042148401e803b007200240078517000a142c11c807d0952159c0db83850962108425385390abe12bc06e84f3008e134c039808306a600cc20c846900fe14440af8183025210a428d807b0a6200c605c8267006101ee1b883ed021e01ea03fc15b09e6011c03f4083801e145c0ad8239089101fe09180bd022214c2039c0210a4200f401d80390012003c28b823902b60272002c07d0952111c01e803b00720024010852100a2013c00285130bb21614288812300fe05ac039850c80ff01440278067013101f601e803b007200240108521001e145c096850b00b20ef41df80798466161428940598042148415f82fb061a14340b580590b7500d6010852100a6013c17d830d05fe1242010c0210a3600d41dc840d0ae100861dc800f0a2e0154027803b007200f42f183cf063a12b4289816302da) (q (ReplayFast.packedGroup 4 0xc4c1968007000606bc00482d900220342002c0050692000428c800305a10026000851900aa013c01e83bb035e003410e805f000213e428c4007869200160008519001600e401d803d001e145c002850b047200540044005800a05ac0008519000e001400c80cf004601a400b4019807a00ec01c8009000a000428c8053009e006402080010a32052c0b284270a220efc09184a9088e019a00cc00502d6005e028804f0131001e0008519077606b4003821d00be12d2003c0010a32001c002832d08e9001e000801f0a3100162868007000a11ec290400b8a6a1482003c0050a42143428781590391001622e8001800a148c0038403007a00ec01c8009002e001c04080010a160ee418083cd0a22002c0a5812300c604d200bc017000e001429183ff0035002e028804f007208540058092800f001c1a8859f007a00ec01c8009000e0074290800f0a2e0ef403c8528800f001c00280190a4500760038521000a148c1848019880e147a003c52100320bec1848006803314840028523007a00ec01c8009023e113c2b3801707c1002e10482030109001e005851e8003000400b812b000d005e002852306a2009428f4001800e121c26084af0002146c0028523001e145c00b852107fe012200bc2390b69001e0028523002e000428d82a1000e) (ReplayFast.packedGroup 0 0x980010a320eec0008519000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok394788 : (runProg 5 (evenMask 217) (s394788,get4 s394788 0) p394788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h58 h59 h61 h62 h64 h93 h94 h96 h100 h102 h106 h108 h123 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u90 := (R u96 (R u94 (R u93 Z1508 93) 94) 96)
  have u86 := (R u96 (R u94 (R u93 Z1509 93) 94) 96)
  have u78 := (R u96 (R u94 (R u93 Z1510 93) 94) 96)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s394788 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2080 57),Z3296,(R (R u1 Z18 1) u5 5)⟩,⟨Z521,Z2430,Z3775,Z521⟩,⟨(R u93 Z1045 93),Z2651,Z3964,(R u93 Z1045 93)⟩,⟨(R (R Z1558 u29 29) u32 32),Z2850,(R (R Z1558 u29 29) u32 32),(R (R Z1558 u29 29) u32 32)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2193 u59 59),Z3331,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z651 6),(R u57 Z2490 57),Z3837,(R u6 Z651 6)⟩,⟨(R u96 Z1207 96),(R u100 Z2683 100),Z4010,(R u96 Z1207 96)⟩,⟨(R u65 Z1676 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R u71 Z312 71),Z2305,Z3498,(R u71 Z312 71)⟩,⟨(R u65 Z821 65),(R Z2562 u58 58),Z3877,(R u65 Z821 65)⟩,⟨(R Z1346 u59 59),Z2747,(R Z1346 u59 59),(R Z1346 u59 59)⟩,⟨Z1798,(R (R (R Z3075 u58 58) u59 59) u64 64),Z1798,Z1798⟩⟩,⟨⟨(R u65 Z411 65),Z2388,Z3641,(R u65 Z411 65)⟩,⟨Z929,(R Z2616 u59 59),Z3920,Z929⟩,⟨(R u96 Z1407 96),Z2808,(R u96 Z1407 96),(R u96 Z1407 96)⟩,⟨(R u7 Z1968 7),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R u7 Z1968 7),(R u7 Z1968 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u106 Z2100 106) 121),(R u96 Z3300 96),(R u65 Z25 65)⟩,⟨Z529,Z2437,Z3784,Z529⟩,⟨(R u7 Z1116 7),Z2658,Z3974,(R u7 Z1116 7)⟩,⟨(R u96 Z1570 96),Z2859,(R u96 Z1570 96),(R u96 Z1570 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2209,Z3341,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z703 7),(R u57 Z2499 57),Z3859,(R u7 Z703 7)⟩,⟨(R u121 (R u93 Z1255 93) 121),(R u100 Z2687 100),(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,⟨(R (R Z1715 u36 36) u42 42),(R u121 Z2934 121),(R (R Z1715 u36 36) u42 42),(R (R Z1715 u36 36) u42 42)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2325,Z3566,(R u7 (R u6 Z316 6) 7)⟩,⟨Z849,(R Z2567 u58 58),Z3882,Z849⟩,⟨(R Z1374 u123 123),Z2753,(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨(R (R u100 Z1849 100) u108 108),(R (R Z3099 u108 108) u123 123),(R (R u100 Z1849 100) u108 108),(R (R u100 Z1849 100) u108 108)⟩⟩,⟨⟨(R u106 Z451 106),Z2394,Z3696,(R u106 Z451 106)⟩,⟨Z947,Z2627,Z3928,Z947⟩,⟨Z1411,Z2814,Z1411,Z1411⟩,⟨(R u71 Z1994 71),Z3211,(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u106 Z2164 106) u108 108),(R u96 Z3310 96),(R u65 Z33 65)⟩,⟨Z574,(R Z2460 u64 64),Z3823,Z574⟩,⟨(R u7 Z1129 7),Z2675,Z3986,(R u7 Z1129 7)⟩,⟨(R u96 (R u94 Z1614 94) 96),(R Z2884 u64 64),(R u96 (R u94 Z1614 94) 96),(R u96 (R u94 Z1614 94) 96)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z2220 u108 108) u123 123),Z3375,(R Z164 u36 36)⟩,⟨(R u71 Z723 71),(R u121 Z2523 121),Z3863,(R u71 Z723 71)⟩,⟨(R u121 (R u93 Z1261 93) 121),Z2691,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,⟨Z1746,(R u121 Z2943 121),Z1746,Z1746⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u62 Z2332 62),Z3574,(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z892 u86 86) u90 90),Z2588,Z3898,(R (R Z892 u86 86) u90 90)⟩,⟨Z1379,(R u62 Z2764 62),Z1379,Z1379⟩,⟨Z1895,(R (R Z3103 u108 108) u123 123),Z1895,Z1895⟩⟩,⟨⟨Z480,Z2411,Z3722,Z480⟩,⟨Z973,Z2639,Z3938,Z973⟩,⟨(R u94 (R u93 Z1459 93) 94),Z2824,(R u94 (R u93 Z1459 93) 94),(R u94 (R u93 Z1459 93) 94)⟩,⟨Z2025,Z3239,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u106 Z2168 106),Z3320,(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z579 u108 108),(R Z2483 u108 108),Z3829,(R Z579 u108 108)⟩,⟨(R u71 Z1148 71),(R u100 Z2679 100),Z4002,(R u71 Z1148 71)⟩,⟨(R u96 Z1638 96),Z2911,(R u96 Z1638 96),(R u96 Z1638 96)⟩⟩,⟨⟨(R u71 Z301 71),Z2242,Z3384,(R u71 Z301 71)⟩,⟨Z746,(R u121 Z2531 121),Z3873,Z746⟩,⟨(R (R Z1295 u30 30) u58 58),Z2732,(R (R Z1295 u30 30) u58 58),(R (R Z1295 u30 30) u58 58)⟩,⟨(R Z1769 u36 36),(R u121 (R u106 Z2975 106) 121),(R Z1769 u36 36),(R Z1769 u36 36)⟩⟩,⟨⟨(R u65 Z396 65),Z2382,Z3610,(R u65 Z396 65)⟩,⟨Z907,Z2592,Z3904,Z907⟩,⟨Z1390,(R (R (R Z2804 u86 86) u102 102) u126 126),Z1390,Z1390⟩,⟨(R u6 Z1920 6),(R u121 Z3148 121),(R u6 Z1920 6),(R u6 Z1920 6)⟩⟩,⟨⟨Z493,Z2422,Z3756,Z493⟩,⟨Z1000,(R Z2646 u123 123),Z3946,Z1000⟩,⟨Z1534,Z2841,Z1534,Z1534⟩,⟨(R Z2061 u102 102),(R Z3259 u123 123),(R Z2061 u102 102),(R Z2061 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u106 Z2093 106) 121),(R u96 Z3297 96),(R u65 Z21 65)⟩,⟨Z522,Z2432,Z3776,Z522⟩,⟨(R u93 Z1048 93),Z2652,Z3968,(R u93 Z1048 93)⟩,⟨(R u96 (R u93 Z1561 93) 96),Z2855,(R u96 (R u93 Z1561 93) 96),(R u96 (R u93 Z1561 93) 96)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2194 u59 59),Z3333,(R u7 (R u1 Z89 1) 7)⟩,⟨Z686,(R u57 Z2493 57),Z3839,Z686⟩,⟨(R u57 Z1220 57),Z2684,Z4014,(R u57 Z1220 57)⟩,⟨(R u65 Z1679 65),(R u121 Z2931 121),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u71 Z313 71),Z2313,Z3512,(R u71 Z313 71)⟩,⟨(R u65 Z828 65),(R Z2563 u58 58),Z3879,(R u65 Z828 65)⟩,⟨(R Z1370 u123 123),Z2748,(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨(R u100 Z1828 100),(R (R Z3076 u58 58) u59 59),(R u100 Z1828 100),(R u100 Z1828 100)⟩⟩,⟨⟨Z421,Z2389,Z3644,Z421⟩,⟨Z933,(R Z2618 u59 59),Z3922,Z933⟩,⟨(R u96 Z1408 96),Z2811,(R u96 Z1408 96),(R u96 Z1408 96)⟩,⟨(R u7 Z1976 7),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R u7 Z1976 7),(R u7 Z1976 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2102 121),Z3307,(R u65 Z26 65)⟩,⟨Z550,Z2446,Z3786,Z550⟩,⟨(R u7 Z1118 7),Z2660,Z3980,(R u7 Z1118 7)⟩,⟨(R u93 Z1571 93),Z2863,(R u93 Z1571 93),(R u93 Z1571 93)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2214,Z3352,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z706 7),(R u121 Z2516 121),Z3860,(R u7 Z706 7)⟩,⟨(R u121 Z1257 121),Z2688,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨(R u106 (R u100 Z1721 100) 106),(R u121 Z2939 121),(R u106 (R u100 Z1721 100) 106),(R u106 (R u100 Z1721 100) 106)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2327,Z3568,(R u7 (R u6 Z318 6) 7)⟩,⟨Z854,Z2568,Z3883,Z854⟩,⟨Z1375,Z2754,Z1375,Z1375⟩,⟨(R (R u100 Z1850 100) u108 108),(R Z3100 u123 123),(R (R u100 Z1850 100) u108 108),(R (R u100 Z1850 100) u108 108)⟩⟩,⟨⟨(R (R Z468 u78 78) u90 90),Z2399,Z3716,(R (R Z468 u78 78) u90 90)⟩,⟨Z950,Z2630,Z3930,Z950⟩,⟨(R u96 Z1418 96),Z2815,(R u96 Z1418 96),(R u96 Z1418 96)⟩,⟨(R u71 Z2003 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z2003 71),(R u71 Z2003 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u106 Z2165 106) u108 108),Z3317,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z575 u108 108),(R Z2461 u64 64),Z3826,(R Z575 u108 108)⟩,⟨(R u7 Z1130 7),(R u100 Z2676 100),Z3996,(R u7 Z1130 7)⟩,⟨(R u96 (R u94 Z1626 94) 96),Z2908,(R u96 (R u94 Z1626 94) 96),(R u96 (R u94 Z1626 94) 96)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2229,Z3378,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z730 71),(R u121 Z2525 121),Z3864,(R u71 Z730 71)⟩,⟨(R (R Z1291 u30 30) u58 58),(R u100 Z2692 100),(R (R Z1291 u30 30) u58 58),(R (R Z1291 u30 30) u58 58)⟩,⟨Z1760,(R u121 Z2944 121),Z1760,Z1760⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u62 Z2345 62),Z3575,(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z896 u86 86) u90 90),Z2589,Z3900,(R (R Z896 u86 86) u90 90)⟩,⟨Z1384,(R u62 Z2770 62),Z1384,Z1384⟩,⟨(R (R Z1900 u69 69) u102 102),(R u121 Z3142 121),(R (R Z1900 u69 69) u102 102),(R (R Z1900 u69 69) u102 102)⟩⟩,⟨⟨Z481,Z2414,Z3724,Z481⟩,⟨Z975,(R Z2641 u123 123),Z3940,Z975⟩,⟨(R u94 (R u93 Z1460 93) 94),Z2833,(R u94 (R u93 Z1460 93) 94),(R u94 (R u93 Z1460 93) 94)⟩,⟨(R Z2033 u36 36),Z3245,(R Z2033 u36 36),(R Z2033 u36 36)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u106 Z2169 106) u108 108),Z3321,(R u70 (R u65 Z62 65) 70)⟩,⟨Z580,(R Z2486 u108 108),Z3830,Z580⟩,⟨(R u71 Z1155 71),Z2680,Z4004,(R u71 Z1155 71)⟩,⟨(R u1 Z1644 1),(R u57 Z2926 57),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨(R u71 Z302 71),(R Z2297 u61 61),Z3386,(R u71 Z302 71)⟩,⟨(R u96 Z771 96),(R u121 Z2532 121),Z3874,(R u96 Z771 96)⟩,⟨Z1322,Z2738,Z1322,Z1322⟩,⟨(R u100 Z1775 100),(R u121 (R u106 Z2980 106) 121),(R u100 Z1775 100),(R u100 Z1775 100)⟩⟩,⟨⟨(R u65 Z399 65),Z2383,Z3613,(R u65 Z399 65)⟩,⟨Z913,Z2593,Z3906,Z913⟩,⟨Z1391,(R (R (R Z2805 u86 86) u102 102) u126 126),Z1391,Z1391⟩,⟨(R u6 Z1923 6),(R u121 (R u93 Z3149 93) 121),(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩,⟨⟨Z504,Z2424,Z3759,Z504⟩,⟨Z1001,Z2647,(R Z3948 u90 90),Z1001⟩,⟨Z1552,Z2843,Z1552,Z1552⟩,⟨Z2064,(R Z3260 u123 123),Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u106 Z2096 106) 121),Z3298,(R u65 Z22 65)⟩,⟨Z526,Z2433,Z3778,Z526⟩,⟨(R u6 Z1076 6),Z2654,Z3970,(R u6 Z1076 6)⟩,⟨(R u96 (R u93 Z1564 93) 96),Z2857,(R u96 (R u93 Z1564 93) 96),(R u96 (R u93 Z1564 93) 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2195 u59 59),Z3335,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z694 7),(R u57 Z2496 57),Z3854,(R u7 Z694 7)⟩,⟨(R u57 Z1225 57),(R u100 Z2685 100),Z4153,(R u57 Z1225 57)⟩,⟨(R u65 Z1682 65),(R u121 Z2932 121),(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2320,Z3550,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u65 Z834 65),(R Z2565 u58 58),Z3880,(R u65 Z834 65)⟩,⟨(R Z1371 u123 123),Z2751,(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨(R (R u100 Z1847 100) u108 108),(R (R Z3078 u58 58) u64 64),(R (R u100 Z1847 100) u108 108),(R (R u100 Z1847 100) u108 108)⟩⟩,⟨⟨Z424,Z2390,Z3651,Z424⟩,⟨Z939,(R Z2619 u59 59),Z3924,Z939⟩,⟨Z1409,Z2812,Z1409,Z1409⟩,⟨(R u71 Z1991 71),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u71 Z1991 71),(R u71 Z1991 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2109 121),(R u96 Z3308 96),(R u65 Z27 65)⟩,⟨Z552,(R Z2456 u64 64),Z3787,Z552⟩,⟨(R u7 Z1120 7),Z2662,Z3982,(R u7 Z1120 7)⟩,⟨(R u93 Z1572 93),(R Z2880 u64 64),(R u93 Z1572 93),(R u93 Z1572 93)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2217 u108 108) u123 123),Z3372,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z714 71),(R u121 Z2519 121),Z3861,(R u71 Z714 71)⟩,⟨(R u121 Z1258 121),(R u100 Z2689 100),(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨(R u106 Z1727 106),(R u121 Z2940 121),(R u106 Z1727 106),(R u106 Z1727 106)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2328,Z3570,(R u7 (R u6 Z319 6) 7)⟩,⟨Z860,Z2570,Z3884,Z860⟩,⟨Z1377,(R u62 Z2755 62),Z1377,Z1377⟩,⟨(R (R u100 Z1851 100) u108 108),(R (R Z3101 u108 108) u123 123),(R (R u100 Z1851 100) u108 108),(R (R u100 Z1851 100) u108 108)⟩⟩,⟨⟨Z474,Z2401,Z3718,Z474⟩,⟨Z952,Z2632,Z3932,Z952⟩,⟨(R u96 Z1419 96),Z2817,(R u96 Z1419 96),(R u96 Z1419 96)⟩,⟨Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64),Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z35,(R (R u106 Z2166 106) u108 108),Z3318,Z35⟩,⟨(R Z577 u108 108),Z2464,Z3827,(R Z577 u108 108)⟩,⟨(R u71 Z1142 71),Z2677,Z3998,(R u71 Z1142 71)⟩,⟨(R u96 (R u94 Z1629 94) 96),Z2909,(R u96 (R u94 Z1629 94) 96),(R u96 (R u94 Z1629 94) 96)⟩⟩,⟨⟨(R (R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86) u102 102),Z2230,Z3380,(R (R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86) u102 102)⟩,⟨Z735,(R u121 Z2528 121),Z3866,Z735⟩,⟨(R (R Z1292 u30 30) u58 58),(R u100 Z2693 100),(R (R Z1292 u30 30) u58 58),(R (R Z1292 u30 30) u58 58)⟩,⟨Z1763,(R (R u121 Z2945 121) u123 123),Z1763,Z1763⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u106 Z2356 106),Z3578,(R u71 (R u70 Z345 70) 71)⟩,⟨Z898,Z2590,Z3901,Z898⟩,⟨Z1385,(R u62 Z2771 62),Z1385,Z1385⟩,⟨(R (R Z1901 u69 69) u102 102),(R u121 Z3143 121),(R (R Z1901 u69 69) u102 102),(R (R Z1901 u69 69) u102 102)⟩⟩,⟨⟨Z484,Z2418,Z3733,Z484⟩,⟨Z986,(R Z2642 u123 123),Z3942,Z986⟩,⟨(R u93 Z1471 93),Z2834,(R u93 Z1471 93),(R u93 Z1471 93)⟩,⟨(R Z2034 u36 36),Z3247,(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2170,Z3327,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u93 Z622 93),(R Z2487 u108 108),Z3833,(R u93 Z622 93)⟩,⟨Z1163,(R u100 Z2681 100),Z4006,Z1163⟩,⟨(R u65 Z1670 65),(R u57 Z2927 57),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u71 Z303 71),(R Z2299 u61 61),Z3390,(R u71 Z303 71)⟩,⟨(R u96 Z784 96),Z2537,Z3875,(R u96 Z784 96)⟩,⟨(R Z1344 u59 59),Z2742,(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨(R u100 Z1777 100),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u100 Z1777 100),(R u100 Z1777 100)⟩⟩,⟨⟨(R u65 Z402 65),Z2385,Z3620,(R u65 Z402 65)⟩,⟨Z916,Z2594,(R Z3908 u90 90),Z916⟩,⟨Z1395,Z2806,Z1395,Z1395⟩,⟨(R u6 Z1924 6),(R u121 (R u93 Z3150 93) 121),(R u6 Z1924 6),(R u6 Z1924 6)⟩⟩,⟨⟨Z510,Z2425,Z3762,Z510⟩,⟨Z1002,Z2648,Z3960,Z1002⟩,⟨Z1553,Z2847,Z1553,Z1553⟩,⟨(R u57 Z2076 57),(R Z3263 u123 123),(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u106 Z2098 106) 121),(R u96 Z3299 96),(R u65 Z23 65)⟩,⟨Z527,Z2434,Z3780,Z527⟩,⟨Z1110,Z2656,Z3972,Z1110⟩,⟨(R u96 Z1567 96),Z2858,(R u96 Z1567 96),(R u96 Z1567 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2196 u59 59),Z3339,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z695 7),(R u57 Z2497 57),Z3858,(R u7 Z695 7)⟩,⟨(R u57 Z1226 57),Z2686,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨Z1693,(R u121 Z2933 121),Z1693,Z1693⟩⟩,⟨⟨Z315,Z2323,Z3564,Z315⟩,⟨Z845,(R Z2566 u58 58),Z3881,Z845⟩,⟨(R Z1373 u123 123),Z2752,(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨(R u100 Z1848 100),Z3096,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨Z433,Z2392,Z3689,Z433⟩,⟨Z942,Z2621,Z3926,Z942⟩,⟨Z1410,Z2813,Z1410,Z1410⟩,⟨(R u71 Z1993 71),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R u71 Z1993 71),(R u71 Z1993 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u106 Z2161 106),(R u96 Z3309 96),(R u65 Z32 65)⟩,⟨Z556,(R Z2458 u64 64),Z3789,Z556⟩,⟨(R u7 Z1127 7),Z2665,(R Z3984 u90 90),(R u7 Z1127 7)⟩,⟨(R u93 Z1573 93),(R Z2881 u64 64),(R u93 Z1573 93),(R u93 Z1573 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2219 u108 108) u123 123),Z3373,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z721 71),(R u121 Z2522 121),Z3862,(R u71 Z721 71)⟩,⟨(R u121 (R u93 Z1260 93) 121),(R u100 Z2690 100),(R u121 (R u93 Z1260 93) 121),(R u121 (R u93 Z1260 93) 121)⟩,⟨(R u106 (R u100 Z1733 100) 106),(R u121 Z2942 121),(R u106 (R u100 Z1733 100) 106),(R u106 (R u100 Z1733 100) 106)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2329,Z3572,(R u71 (R u70 Z342 70) 71)⟩,⟨Z875,Z2573,Z3897,Z875⟩,⟨Z1378,(R u62 Z2758 62),Z1378,Z1378⟩,⟨Z1852,(R (R Z3102 u108 108) u123 123),Z1852,Z1852⟩⟩,⟨⟨Z478,Z2409,Z3719,Z478⟩,⟨Z955,Z2636,Z3934,Z955⟩,⟨(R u96 Z1420 96),Z2823,(R u96 Z1420 96),(R u96 Z1420 96)⟩,⟨Z2019,(R (R (R Z3234 u59 59) u61 61) u64 64),Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u106 Z2167 106) u108 108),Z3319,(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z578 u108 108),Z2477,Z3828,(R Z578 u108 108)⟩,⟨(R u71 Z1146 71),Z2678,Z4000,(R u71 Z1146 71)⟩,⟨(R u96 Z1633 96),Z2910,(R u96 Z1633 96),(R u96 Z1633 96)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2233,Z3382,(R u7 (R Z298 u5 5) 7)⟩,⟨Z739,(R u121 Z2529 121),Z3868,Z739⟩,⟨(R Z1293 u58 58),Z2695,(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨(R Z1768 u36 36),(R u121 Z2974 121),(R Z1768 u36 36),(R Z1768 u36 36)⟩⟩,⟨⟨Z368,(R (R (R Z2379 u78 78) u102 102) u126 126),Z3579,Z368⟩,⟨Z905,Z2591,Z3902,Z905⟩,⟨Z1389,(R (R (R Z2803 u86 86) u102 102) u126 126),Z1389,Z1389⟩,⟨(R u6 Z1918 6),(R u121 (R u93 Z3144 93) 121),(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩,⟨⟨Z490,Z2420,Z3735,Z490⟩,⟨Z998,(R Z2644 u123 123),Z3944,Z998⟩,⟨(R u93 Z1480 93),Z2837,(R u93 Z1480 93),(R u93 Z1480 93)⟩,⟨(R u100 Z2054 100),(R Z3258 u123 123),(R u100 Z2054 100),(R u100 Z2054 100)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2191 u59 59),Z3328,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u93 Z625 93),Z2488,Z3835,(R u93 Z625 93)⟩,⟨(R Z1187 u32 32),Z2682,Z4008,(R Z1187 u32 32)⟩,⟨(R u65 Z1673 65),(R u57 Z2928 57),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u71 Z311 71),Z2304,Z3437,(R u71 Z311 71)⟩,⟨Z792,Z2541,Z3876,Z792⟩,⟨(R Z1345 u59 59),Z2745,(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨(R u100 Z1780 100),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u100 Z1780 100),(R u100 Z1780 100)⟩⟩,⟨⟨(R u65 Z405 65),Z2387,Z3635,(R u65 Z405 65)⟩,⟨Z919,(R Z2615 u59 59),Z3910,Z919⟩,⟨(R u96 Z1406 96),Z2807,(R u96 Z1406 96),(R u96 Z1406 96)⟩,⟨(R u7 Z1967 7),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u7 Z1967 7),(R u7 Z1967 7)⟩⟩,⟨⟨Z519,Z2427,Z3763,Z519⟩,⟨Z1003,Z2649,Z3962,Z1003⟩,⟨(R (R Z1555 u29 29) u32 32),Z2849,(R (R Z1555 u29 29) u32 32),(R (R Z1555 u29 29) u32 32)⟩,⟨(R u57 Z2078 57),Z3295,(R u57 Z2078 57),(R u57 Z2078 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p394788 ok394788)
