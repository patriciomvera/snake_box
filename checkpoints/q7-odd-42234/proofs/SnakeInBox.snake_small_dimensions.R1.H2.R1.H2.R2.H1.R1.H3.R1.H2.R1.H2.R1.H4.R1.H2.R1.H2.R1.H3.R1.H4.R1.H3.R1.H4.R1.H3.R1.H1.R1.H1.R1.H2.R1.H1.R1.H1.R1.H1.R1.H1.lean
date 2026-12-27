import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1822003 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1679557) (lf 140754468831420) (lf 141841429446674)) (node (lf 10537361557) (lf 6107586627) (lf 3424615) (lf 10537361557)) (node (lf 129205167022243) (lf 68725987057741) (lf 139652339056726) (lf 129205167022243)) (node (lf 1515701) (lf 15839543492) (lf 1515701) (lf 1515701))) (node (node (lf 1812111379) (lf 118761216049288) (lf 141304291885280) (lf 1812111379)) (node (lf 14966579355) (lf 12544200348022960848916) (lf 3391869) (lf 14966579355)) (node (lf 16040452267) (lf 139103053717661) (lf 16040452267) (lf 16040452267)) (node (lf 855786745484361882) (lf 1071986469458690218) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 98966516703378) (lf 5436448843) (lf 3162395) (lf 98966516703378)) (node (lf 8338730055520019054755) (lf 5973401685) (lf 119858847760436) (lf 8338730055520019054755)) (node (lf 12148170899) (lf 140202833862875) (lf 12148170899) (lf 12148170899)) (node (lf 851282596235411612) (lf 1957999) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 10330573028832359645192) (lf 13893198023) (lf 3342661) (lf 10330573028832359645192)) (node (lf 100617059360931) (lf 12765570287405265141786) (lf 1736788) (lf 100617059360931)) (node (lf 846777897163571348) (lf 141302345490649) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 4765294659) (lf 1859763) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 13020446866) (lf 5839052867) (lf 210015244632158) (lf 13020446866)) (node (lf 14832378013) (lf 14295916739) (lf 3457387) (lf 14832378013)) (node (lf 7315234859) (lf 123709890978005) (lf 139652607492186) (lf 7315234859)) (node (lf 105016045559987) (lf 15839297700) (lf 105016045559987) (lf 105016045559987))) (node (node (lf 12013707411) (lf 12175328513094859710530) (lf 3227907) (lf 12013707411)) (node (lf 8191210140627843104918) (lf 972894631594852500) (lf 3506557) (lf 8191210140627843104918)) (node (lf 3691421747) (lf 9298167940976408625308) (lf 3691421747) (lf 3691421747)) (node (lf 68723570860085) (lf 1941613) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1237015) (lf 14027432139) (lf 3375413) (lf 1237015)) (node (lf 11611185315) (lf 14564384981) (lf 139650057355316) (lf 11611185315)) (node (lf 12550824099) (lf 140202699612375) (lf 12550824099) (lf 12550824099)) (node (lf 1135011022027194524) (lf 1040495) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 120407194837147) (lf 16040714439) (lf 3424597) (lf 120407194837147)) (node (lf 101166211170440) (lf 999920078253867210) (lf 1917034) (lf 101166211170440)) (node (lf 11437260579666835947542) (lf 8302034753247350751392) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 13624713411) (lf 2097368) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1679517) (lf 14430101703) (lf 141304358756543) (lf 1679517)) (node (lf 8117414157133615939732) (lf 14430134419) (lf 3424627) (lf 8117414157133615939732)) (node (lf 15906218155) (lf 121510733455565) (lf 138554169589866) (lf 15906218155)) (node (lf 105015911276715) (lf 13355938164705535475786) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 14161207443) (lf 129206375243971) (lf 3514795) (lf 14161207443)) (node (lf 6644080675) (lf 12617996333166656897046) (lf 3408255) (lf 6644080675)) (node (lf 3959873587) (lf 69825498701915) (lf 3959873587) (lf 3959873587)) (node (lf 68723570810909) (lf 16980484331) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 5838921751) (lf 14027432133) (lf 3408183) (lf 5838921751)) (node (lf 1482917) (lf 1777877) (lf 128655075131446) (lf 1482917)) (node (lf 11363464596172608782372) (lf 140202699579599) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 105015911309471) (lf 139654017663182) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 102815008776339) (lf 6510223439) (lf 3424599) (lf 102815008776339)) (node (lf 58827831894059) (lf 999919527894007962) (lf 119860995244116) (lf 58827831894059)) (node (lf 855785096552530070) (lf 811075) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8338874188302428700867) (lf 2072701) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 1433759) (lf 118761216065732) (lf 140203706269886) (lf 1433759)) (node (lf 10805829787) (lf 1744981) (lf 3449251) (lf 10805829787)) (node (lf 11879702699) (lf 139103053766813) (lf 11879702699) (lf 11879702699)) (node (lf 855787295844221098) (lf 130307900137643) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 5704425491) (lf 129207314800843) (lf 3244301) (lf 5704425491)) (node (lf 12013838499) (lf 972895731106496662) (lf 102266661453876) (lf 12013838499)) (node (lf 3959840787) (lf 69825364451407) (lf 3959840787) (lf 3959840787)) (node (lf 139100906021037) (lf 139104127639725) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 117658348609682) (lf 15906480325) (lf 3522875) (lf 117658348609682)) (node (lf 3691372583) (lf 51133398278219) (lf 117660227125306) (lf 3691372583)) (node (lf 11363464596172608667668) (lf 9371954918370892693662) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 140200551833775) (lf 811091) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 837756402579759250) (lf 6107603027) (lf 3490139) (lf 837756402579759250)) (node (lf 129204227498147) (lf 51133398294605) (lf 139652204838996) (lf 129204227498147)) (node (lf 3825655861) (lf 1859779) (lf 3825655861) (lf 3825655861)) (node (lf 1614019) (lf 141304224653533) (lf 1614019) (lf 1614019))))) (node (node (node (node (lf 1335443) (lf 1745093) (lf 140754468700348) (lf 1335443)) (node (lf 12684861595) (lf 6107586579) (lf 3359083) (lf 12684861595)) (node (lf 837765199746654370) (lf 68725987057693) (lf 123159932829786) (lf 837765199746654370)) (node (lf 1531963) (lf 15839543460) (lf 1531963) (lf 1531963))) (node (node (lf 1812127763) (lf 1663051) (lf 3162371) (lf 1812127763)) (node (lf 12819095703) (lf 121510330671253) (lf 3416479) (lf 12819095703)) (node (lf 16040452263) (lf 9298167940976811344076) (lf 16040452263) (lf 16040452263)) (node (lf 1548349) (lf 1071986469458493610) (lf 1548349) (lf 1548349))) (node (node (lf 116558702747794) (lf 5167996997) (lf 3178789) (lf 116558702747794)) (node (lf 1351717) (lf 6510288983) (lf 123157382692916) (lf 1351717)) (node (lf 12550856883) (lf 123710025195679) (lf 12550856883) (lf 12550856883)) (node (lf 1135011022429913260) (lf 909419) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 1269787) (lf 14966972619) (lf 3162443) (lf 1269787)) (node (lf 100067236438178) (lf 122610379350219) (lf 1753174) (lf 100067236438178)) (node (lf 828761849185206420) (lf 141302345490593) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5033730115) (lf 1728691) (lf 5033730115) (lf 5033730115)))) (node (node (node (lf 2162697) (lf 5839118407) (lf 210015244632126) (lf 2162697)) (node (lf 12684861589) (lf 14295916691) (lf 3482023) (lf 12684861589)) (node (lf 7315234853) (lf 123709890977997) (lf 128657893703776) (lf 7315234853)) (node (lf 105016045559979) (lf 6644359207) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 14161191059) (lf 113813212455107) (lf 3326211) (lf 14161191059)) (node (lf 15033704606) (lf 990909030104334484) (lf 3539325) (lf 15033704606)) (node (lf 3959857203) (lf 1826911) (lf 3959857203) (lf 3959857203)) (node (lf 68723570860077) (lf 8389501035) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 3691175955) (lf 13758980293) (lf 3391797) (lf 3691175955)) (node (lf 12148056227) (lf 15101272279) (lf 102266795671606) (lf 12148056227)) (node (lf 12550824083) (lf 122610245099679) (lf 12550824083) (lf 12550824083)) (node (lf 1564735) (lf 8523735147) (lf 1564735) (lf 1564735))) (node (node (lf 102814874558611) (lf 16040845519) (lf 3490133) (lf 102814874558611)) (node (lf 101166882259080) (lf 999920078253867162) (lf 2064508) (lf 101166882259080)) (node (lf 11437260579116744491030) (lf 9445746397716005126304) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 13624729795) (lf 2097336) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1679533) (lf 117661570228418) (lf 140754603065566) (lf 1679533)) (node (lf 2214846491) (lf 14698569923) (lf 3506547) (lf 2214846491)) (node (lf 12684992677) (lf 139103053766869) (lf 139653681234026) (lf 12684992677)) (node (lf 105015911276699) (lf 13355938164705535475754) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 12013756563) (lf 129207314784459) (lf 3383707) (lf 12013756563)) (node (lf 6644129827) (lf 12617996332616565440534) (lf 3441023) (lf 6644129827)) (node (lf 3691405347) (lf 69825498701911) (lf 3691405347) (lf 3691405347)) (node (lf 103916399665325) (lf 15906726093) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 47832446984211) (lf 14832771277) (lf 3424567) (lf 47832446984211)) (node (lf 12148121765) (lf 1843417) (lf 139650191573046) (lf 12148121765)) (node (lf 11363464596172608782356) (lf 140202699579551) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 140200551866551) (lf 139654017663150) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 120407194820755) (lf 123159329751244) (lf 3539287) (lf 120407194820755)) (node (lf 10994736874783114616866) (lf 1810525) (lf 123159530176596) (lf 10994736874783114616866)) (node (lf 828762948696850582) (lf 811043) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1613893) (lf 208915598770268) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1695903) (lf 114362498449544) (lf 17249067261) (lf 1695903)) (node (lf 12819112095) (lf 12544200349672429731908) (lf 3187075) (lf 12819112095)) (node (lf 11879702695) (lf 123709890928845) (lf 11879702695) (lf 11879702695)) (node (lf 855787295844221082) (lf 131407411962059) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 46732801122323) (lf 129207314768067) (lf 3162383) (lf 46732801122323)) (node (lf 11476983971) (lf 999917878962077846) (lf 1474612) (lf 11476983971)) (node (lf 12282405043) (lf 69825364451359) (lf 12282405043) (lf 12282405043)) (node (lf 139100906021021) (lf 16980484301) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 117659959222418) (lf 15906611405) (lf 3350935) (lf 117659959222418)) (node (lf 11745419427) (lf 12765570287955625001034) (lf 123157785346106) (lf 11745419427)) (node (lf 103916265447573) (lf 12986944728738600517712) (lf 103916265447573) (lf 103916265447573)) (node (lf 860289795624386718) (lf 811059) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 981871590655615122) (lf 5704933443) (lf 3408225) (lf 981871590655615122)) (node (lf 129205167038635) (lf 68725718605909) (lf 119861129461846) (lf 129205167038635)) (node (lf 12416639157) (lf 1859747) (lf 12416639157) (lf 12416639157)) (node (lf 117111747289283) (lf 141304224653501) (lf 117111747289283) (lf 117111747289283))))) (node (node (node (node (lf 1597587) (lf 14295867589) (lf 139104060407996) (lf 1597587)) (node (lf 14832345243) (lf 14430150867) (lf 3391851) (lf 14832345243)) (node (lf 1053937981860438178) (lf 68725718556749) (lf 128657491050586) (lf 1053937981860438178)) (node (lf 11584834534455804051498) (lf 15168209060) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 10134659219) (lf 58829979623499) (lf 3187075) (lf 10134659219)) (node (lf 14966579351) (lf 990910679573217476) (lf 3441021) (lf 14966579351)) (node (lf 16040583343) (lf 9298167940976811344028) (lf 16040583343) (lf 16040583343)) (node (lf 33539064504365) (lf 1062978719843958954) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 116560313360530) (lf 5436448837) (lf 3227941) (lf 116560313360530)) (node (lf 160531650748450) (lf 6510288981) (lf 128654940913716) (lf 160531650748450)) (node (lf 12282388643) (lf 123710025162911) (lf 12282388643) (lf 12282388643)) (node (lf 1135011022429913244) (lf 8523735147) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 10404224882845128286226) (lf 16040714443) (lf 3375445) (lf 10404224882845128286226)) (node (lf 12416491657) (lf 121510733439179) (lf 1785946) (lf 12416491657)) (node (lf 846776247694688404) (lf 141302345474209) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6644359235) (lf 15168323762) (lf 6644359235) (lf 6644359235)))) (node (node (node (lf 147339658756124) (lf 13893165251) (lf 210015244501054) (lf 147339658756124)) (node (lf 14832345237) (lf 14698602707) (lf 3359091) (lf 14832345237)) (node (lf 11611234469) (lf 139103322218715) (lf 138553498501216) (lf 11611234469)) (node (lf 103916399648939) (lf 1612349146315407398) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10403111059) (lf 120410416455883) (lf 3416479) (lf 10403111059)) (node (lf 15033704604) (lf 990910679573102740) (lf 3359103) (lf 15033704604)) (node (lf 3557187619) (lf 53332690034775) (lf 3557187619) (lf 3557187619)) (node (lf 68723570860061) (lf 8389501005) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 5838659603) (lf 14832738507) (lf 3424565) (lf 5838659603)) (node (lf 12148121765) (lf 1777879) (lf 1490998) (lf 12148121765)) (node (lf 6863008549520194945170) (lf 140202699612367) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 69823216705591) (lf 140203773485263) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 120407060603027) (lf 8781650092566125297862) (lf 3359063) (lf 120407060603027)) (node (lf 1400875) (lf 999920078253801626) (lf 2080894) (lf 1400875)) (node (lf 101717107957911) (lf 1859683) (lf 101717107957911) (lf 101717107957911)) (node (lf 15235342531) (lf 1769656) (lf 15235342531) (lf 15235342531)))) (node (node (node (lf 13691617436) (lf 14564253833) (lf 140754603065534) (lf 13691617436)) (node (lf 2214846487) (lf 14698569875) (lf 3539315) (lf 2214846487)) (node (lf 15906218149) (lf 121510733455517) (lf 15906218149) (lf 15906218149)) (node (lf 105015911211163) (lf 131407546245323) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 7748434236364146507923) (lf 120410416439491) (lf 3227913) (lf 7748434236364146507923)) (node (lf 11208532131) (lf 999917878962176198) (lf 3506559) (lf 11208532131)) (node (lf 3691405331) (lf 69825364451415) (lf 3691405331) (lf 3691405331)) (node (lf 103916399665309) (lf 15906726061) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 118209782145171) (lf 15906513101) (lf 3522871) (lf 118209782145171)) (node (lf 1368103) (lf 1794139) (lf 1523770) (lf 1368103)) (node (lf 11363446580124630417428) (lf 9371954918371161194702) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 140200551866543) (lf 131407344681134) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 120409073901723) (lf 1728595) (lf 3359067) (lf 120409073901723)) (node (lf 102816082665643) (lf 53332555817045) (lf 128657088397396) (lf 102816082665643)) (node (lf 855784546461073558) (lf 7181459523) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 178125984538690) (lf 208915598770236) (lf 178125984538690) (lf 178125984538690)))) (node (node (node (lf 1695919) (lf 118760544960648) (lf 17249067233) (lf 1695919)) (node (lf 10671579287) (lf 12544200349672429731860) (lf 3219847) (lf 10671579287)) (node (lf 11745452199) (lf 123709890928797) (lf 11745452199) (lf 11745452199)) (node (lf 855787295844155546) (lf 131407411962027) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 5704687637) (lf 981897982156300482) (lf 3211535) (lf 5704687637)) (node (lf 12013854883) (lf 1777753) (lf 116560312827956) (lf 12013854883)) (node (lf 12550840499) (lf 123710025195735) (lf 12550840499) (lf 12550840499)) (node (lf 139100905971885) (lf 16980484269) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 117659959279767) (lf 14027448523) (lf 3547567) (lf 117659959279767)) (node (lf 12282290339) (lf 12765570287955625000986) (lf 128655343566906) (lf 12282290339)) (node (lf 103915996881045) (lf 12986944728738600517664) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144019321196232862) (lf 203416228479026) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 2214830107) (lf 6107619411) (lf 3490145) (lf 2214830107)) (node (lf 102816082649251) (lf 53332555767885) (lf 123159664394326) (lf 102816082649251)) (node (lf 12416639157) (lf 15772442819) (lf 12416639157) (lf 12416639157)) (node (lf 13758931139) (lf 141304224522429) (lf 13758931139) (lf 13758931139))))) (node (node (node (node (lf 1597603) (lf 1630279) (lf 2089087) (lf 1597603)) (node (lf 12684894365) (lf 14698586323) (lf 3441003) (lf 12684894365)) (node (lf 1053944579064430763) (lf 68725718556701) (lf 138553095848026) (lf 1053944579064430763)) (node (lf 11584834534455804051482) (lf 129757540286628) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 10403094675) (lf 58829979607107) (lf 3195139) (lf 10403094675)) (node (lf 14966841503) (lf 990910679573217428) (lf 3473789) (lf 14966841503)) (node (lf 1466419) (lf 9298167940976811278492) (lf 1466419) (lf 1466419)) (node (lf 33539064504349) (lf 1071985919098699946) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 116560313417877) (lf 6241755205) (lf 3162411) (lf 116560313417877)) (node (lf 1351843) (lf 14564384981) (lf 138550545711156) (lf 1351843)) (node (lf 12282388627) (lf 122610245099727) (lf 12282388627) (lf 12282388627)) (node (lf 1135011022429847708) (lf 7449960495) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 10404368998033204142098) (lf 14966972615) (lf 3391829) (lf 10404368998033204142098)) (node (lf 101166882275492) (lf 121510733373595) (lf 1835104) (lf 101166882275492)) (node (lf 11437260579666835947558) (lf 141302345375905) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 13356277955) (lf 17248755897) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1417373) (lf 14430036163) (lf 141304358887615) (lf 1417373)) (node (lf 14832607389) (lf 14430134467) (lf 3391859) (lf 14832607389)) (node (lf 12684992683) (lf 123709890977949) (lf 139653010145376) (lf 12684992683)) (node (lf 103916399648923) (lf 59930565173291) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 12013723795) (lf 120410282221763) (lf 3449251) (lf 12013723795)) (node (lf 1335331) (lf 12617996333166656897094) (lf 3383707) (lf 1335331)) (node (lf 3557187603) (lf 53332690034767) (lf 3557187603) (lf 3557187603)) (node (lf 68723570810925) (lf 8389500973) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 5838725143) (lf 15906480331) (lf 3506485) (lf 5838725143)) (node (lf 1417381) (lf 15101272277) (lf 123157516910646) (lf 1417381)) (node (lf 1482805) (lf 140202699612319) (lf 1482805) (lf 1482805)) (node (lf 105015911309487) (lf 140203773485231) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 120409073885339) (lf 1712209) (lf 3408215) (lf 120409073885339)) (node (lf 32438747488291) (lf 990912328639266970) (lf 117661971955796) (lf 32438747488291)) (node (lf 855785096552530086) (lf 876643) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14161633475) (lf 17181638840) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 148439304618014) (lf 14564237449) (lf 140754602934462) (lf 148439304618014)) (node (lf 2080595991) (lf 8043744303020015894674) (lf 3252619) (lf 2080595991)) (node (lf 15906349229) (lf 139103053766861) (lf 15906349229) (lf 15906349229)) (node (lf 102816351084699) (lf 131407546245291) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1220629) (lf 129206509461699) (lf 3178765) (lf 1220629)) (node (lf 11476967587) (lf 999917878962176150) (lf 100067638165556) (lf 11476967587)) (node (lf 3959840803) (lf 52232909938719) (lf 3959840803) (lf 3959840803)) (node (lf 139100906021045) (lf 139104127639757) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 100066162565266) (lf 14832738501) (lf 3391803) (lf 100066162565266)) (node (lf 3691307043) (lf 52233044189259) (lf 116560715481146) (lf 3691307043)) (node (lf 11363464594523139899412) (lf 9371954918371161194654) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 140200551866527) (lf 139654017433774) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 120409073868947) (lf 5839167571) (lf 3391835) (lf 120409073868947)) (node (lf 102815948431523) (lf 68725987057755) (lf 138552693194836) (lf 102815948431523)) (node (lf 1515577) (lf 1925347) (lf 1515577) (lf 1515577)) (node (lf 14295802051) (lf 208915598639164) (lf 14295802051) (lf 14295802051)))) (node (node (node (lf 13825851550) (lf 118761216065672) (lf 17249050849) (lf 13825851550)) (node (lf 12819095707) (lf 12544182333624451366932) (lf 3375485) (lf 12819095707)) (node (lf 12819226795) (lf 139103053717709) (lf 12819226795) (lf 12819226795)) (node (lf 846779546229620890) (lf 1071986469458690250) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 117108525670547) (lf 1053955576194228418) (lf 3522841) (lf 117108525670547)) (node (lf 12013887651) (lf 53332287348821) (lf 117659824472116) (lf 12013887651)) (node (lf 12148170915) (lf 123710025195727) (lf 12148170915) (lf 12148170915)) (node (lf 139100905971869) (lf 1135037413930401964) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 2214780949) (lf 14966989007) (lf 3178821) (lf 2214780949)) (node (lf 12282355879) (lf 12765570287955624935450) (lf 139650460008506) (lf 12282355879)) (node (lf 846777897163571364) (lf 141302345490653) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1144019320927797406) (lf 1859795) (lf 1144019320927797406) (lf 1144019320927797406))) (node (node (lf 1946378261) (lf 5839151171) (lf 3514795) (lf 1946378261)) (node (lf 129205167055019) (lf 68725987057749) (lf 138552827412566) (lf 129205167055019)) (node (lf 1515703) (lf 15772442787) (lf 1515703) (lf 1515703)) (node (lf 14295802051) (lf 140754468831452) (lf 14295802051) (lf 14295802051))))))
set_option maxRecDepth 524288 in
private def p1822003 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x520dfc2090416109a0dec1bd037e0052200c40107fe0e0c047856e8c1f11dc237460d84f20bd4212430384ee0b04181444f80de0bba14fc277058200f4227829e8c170b04231442d885a1142304c19b021e06822e8c553033e047c2e8459b83a60662246c09d00ad02c605880c488e7030c2cd443f887e11ca218c4310919181e271833509c918161438309054d180e20f83e88c030b4c1f4454587761512181c03d053d0c060d58303086e0c041d683f286070c0c0d683f6835706ac1d7c3af07e9017e238846900be176a064c37b01920e0a21ac435001903ce1438313054d02ce05980f28bff10bc2cc45fd885e054a2fdc285050e099a2fcc203055109fe13f82ae88f7166423d835a828f09dc1574145828e051400445f7866213922fac2d10bcd17be2f782e88be70a540a383e48be30dfc1f242e188ea0b822f7c0a105dd17b60408027008117ae04082aa8ba70ec4202456583560fd40848184871f04c42e9406785fe1592011c0970046019a079c38f01e517a610183888bcf080c15245e583fe0a922f1c40308020ef428b45e18666176a29dc451096205a420680490a75177e1d885dd86ee0e0a1bac3c509d109ee13d83750871176e13b82b08a4f100c1ff852705d517661db8400890707cc24145d788d20a6a29cc03d0a72109616284248bab030c1c141e5857e09dc25984b508d211c40f284388a6314c420445d3839a05a22d9c36f079611dc230c4b10811079623e82af00760d6a000c1f50002118201dc1e5053a0a6c01d82450b6516fe0958476812b0254011807d00c916ce0fa845f06e6108a287c49908ee12c2284c4c1065a12fa133c2670a12140c19a84fc8a130cc419984fa84cf143c280832d0a11097e12f8267043d12be08085be8937126c26a44a3839a133224dc49909990e461e1839089330734206449780320f5a1acc01906b10d5e09f83e486ab0d5c00d8354892b0a241be83e48927124419382a489230aa404682a488ff050414583e488b70e7c08883a68003116c0004429892e10a2222c497088910d624b8434888f126c2234439893210e223bc4a30b6511d6251847688af128c22b442b895e10aa22ec4af08e9116622e8458887f117421f447988fe11e21eec49507b9123624983dc887312441ee442b891a0f72006c439001900062158000885310a4000452b86fe14aa2bec2950af9153e09e854e8b5b092c2d6452f80260722247c4a3091e14ba245c1790a3512262458488889b126422644858946121221dc2010711005e21d80168ba3044408241b1860606c41fb45cf87560fd22b2c2f709e102f62b28198817702f405d81988b9b0bdc1f945cb8a6211b22e4c1010331171e10782b88b8b07e41c045c3851a0f922e0c27d09e116fe0d08199010612722dec131039a061a11ac2350999149e17481170106149c00a45bb8146029c296431f86420c7c00a422181ca08822dcc011002607020eec0a703b916de15f85688b6b058c0af808b008516ce24783dc8b63031c1c145af825604a42654587850a0b2415341ef85d60bb40f7823e8aef15dc2c3846c8877126c21d45ad83d208fa02fc05f0b0116ae20d84128b530fcc2d3c55b053511a624c84688b4b050c1f2445588ba11522bec005005a15f2019c03300f1168e09d83e48b4305341f2459f827a159a235c2850569113e235844f02a50a5e0018007052d11f623f847c8b3b0eac1f9448381860e121c9c4830725166e1d483828b3306a41fb4597879210222cac3f30ad610222c9c35d07ee11ee250847a8b230b241f4439d873a06822c7c3d7073d163616683ec82ab00f40aa458b82ce162625984538932114a240c4990901161e23784a3091d11b602882b088671194028843308da0ac2224c44902a515a613b829a889315a422443c5878a10222c2c29500f1160e0c083ea8b0309dc14e457f861a100a10dc207043515f611f82f08af70ccc204457982fa04ec0af457782620f722a4c03d0a9110de21b800c88c709dc212c03d0539108e2128422838b126c23141c3838a003c0e14575850e0baa256c3f7093e10cc25682348ae700bc02b45178632145a2b8c3a9070115be08980148adb0fcc2b5c535093d11c624c84708ad312bc236456786ee0f922b2c3e10741158e0db84048ac305fc1f6455f87520fd22aec203070110be217844c8ab710bc23445598286074c0cd444b8946112a2abc2030709110624d84408aab0bcc0d184028aa704f40cd455185a20fb22a7c1b7033515360be83ea8a9703441c1454984ee0a7a2a3c13b02fa05c22a2c3bd0029128625184a08a8705f41f64541859a0fa229fc2cb0a7b10741f4453b86560ada218c43108d514e60aa846b089f11fc22744678946119a29bc18107d914d625784ac8a670b441f4453188e21264259452f86de0f720a8c12b03520542293c24d0a4d14b614282c9056d14a613485288a5704041d34483893e12bc2414529824a007a293c24f07fd149601e84c28a4707cc1c0452183ae0d4c20c451f8336029c175451d80ee0baa28dc05102d1146628c846c885b10b422581528a3310cc2324517862e005228ac1bb076d12761d083a7022e093c00a4423884600021dcc37d04760e921dbc3b9076e005211ac1cd08150836106823503e110f606b80d9084f000400b8427093a10f2217c42f0949) (ReplayFast.packedGroup 6 0x1be61d4820b072a0fcc03482f305d919c611d86450ce219e237bc22307230dbc1c8445b8472116a37ac48d05d51616008825b0b091ba60eb8009011f0a5404746c184721ba2288c6c10a211bce0ea84af00111bc634f83f48c3b0df411d861c8ddf054425d431588220c5417846ed8a2a100a230c2770b7e1182375c077001108b6119866881bb0a3406e4213845a08bc10946e988b619ca06ec293052a0372363c1490d8d1b9e0a4819e8337047c0cd458585d2161417646e5850e0a9233cc00706fa19e2371c37d0476116a370c2330b35073609e81cd002912be1bf8149095d023e0a5808e8ce705d433946df80aa083c00441038206034c28b85d28207044c1d88377019606f411981028dbb145c20246db80360d0c0f746d986ea139c19984e28ce30bc4042820a873319c417683e30732067a36bc1750ae903de1bb81130d4e03dc2e946418296190236ac56301a6145a2b6c56d0815154e09e80770aa61472352c29305d60ba4037822f0029023e03b851d0c12066c17881750616023c1268328841b0834004430b86161a920d7c1af07ed195600986548aa70bc412686390aa6067c08f81048da70de41bd80088da30a4c00f807505e11b3e25184ec81ef1aac17380f70d92182214fc4fd053e130a07bc14901ee068234ec69d0b9e142a366c13d07c91b06360850a8c3b0a4c2f7861d0d5e007a365c197074917260a485c88d93052c00446c582921b12363c0f701810e4e1d583930b9d1b0e1f183df0d851b1608081a08d87007c06d86908d830bfc27a46bf80ea0d0c17646918d22007a35ec59b00110e7e1cf86af07ad0d6600e83588b5f0a1c2d7867d0b5a006c344458f8d5e18742c746bb87ee1ae634f84d48d6f0fcc1d584e88d6b00b400446b386860bb404c836a8c3b08e430e46b189e613f42a484c28d5f0e7c09083a48d5b01cc004465985720096012800881f30dfc07c83a48b5f0ba435682ee82df16bc32c40e182de0024070801e8d5b028434446ab81f60e92354c1df0497029c125468786921a1a353c68b01f60e841d2823907ad0b8e171839f04d60f5a03cc293000a08ec03c46a5861e0052351c14100111a862ce84c48d3f06a425d407980f20bc2125c01b013e16b41784079810a027c03c418b8ba606e40dd818b002a092c1d241fd852a07f234ec3f705fe173c27a469b8756144a1e5c3cb09d11a6600e81da8d2f07a400446958276058a344c0270d111a4e14982950011071e0088013038d1a4607e80c08d1f07540eb801e8d1b0f24205468b824a047c1d04689810201e2343c28d05691a1626c827709ad1a0e0c0815e8d031a0416082c309e51a0627e82c509dd19fe17f84e6839b18e40e646458526191233ec28702e616b4177467b8032006c1ea404185521244020436186c20d7c1524445888a003233cc23b020505ee09d817b01bd19de00a8205054904fe0a0813f001119d62c384270116096400a46718ce20baa339c2870aea19c6174806f04660052337c2d10ac1037602c80dd0011041e08781068cdb0a14271466b880a19a60dd81b90029199e20183ff0376151224bc01b092d19860dc831e8aaf031c2ab4315832a19820bac31506220052091c415024605d231ac0d10c69199614880568cc7023c0e34503876e0e8218ec0850a050c6e18d831d0029040e1d2839f0242040a330c11f0205197e10185e707020e14248825b022a005232ec26103d608f2281c09d0a050736037819e82d70734098816a8cb70b2c15a4659897204c425b4657849a08fa32ac00f065118ee01e85fc8a0700b403c43d3882e0f4c209406780ce13cc17d85028c4f0974124827281bf037c0b7452981160722224c12507a910b6216851a87a7028c29441238246007a01dc3d9007507c61be81f087a304a4224432581020052191c3d1003a0f4a115c32300220c9202fc2c100bd07c611581f0889305e4224404f8582013a2cdc37f0c7504260a1859a8167042405940b7816e189a246c02d0919189601686248ca7000c06585b48ca305241f243c586660f12327c003008117f60d485fc82a700f40bc81528c9b06a41fa464b82020e82245c1290915192600280408bc30afc2f0464785260f9228ec2950a3915c625984b108d2128414d83f303e615c20b2c04302c9191611d82e88c870f5c1d041ed83da084a320c077033d16a61d585a88c7f0bec1f9426985fe16720fec07705dd07c61d981fd073e09a40f8463d82fe0faa31dc101074918e60d981b5002918de09f837b0c6b058c0af8383070a022c12c8117002906b61f983f7075a06b421b463380de0242318c4790969109e14282c9054909fe12d808f002905ce14384270ae901661f1816f02e6028c02c402b805601120f0c1e104fd18be0478085033918b619a84088c57093c11f4629849608f2313c10d020517fe2ff81508c4b027402c4337883e1802027c04f066e176a311c27d0c450f2e1e5840a8c470cd41584621866a103230fc27d065a0ac22b4c2ff0ad11876174826b073d186e1e6834d08311866160846c8c2f0bec1fb4615824a077a309c0ff03aa0682231c2cb0c0510ce13c82c108c60cd421945fd8bfa0fd21d7c1af075d10fe05380a10339018621f8060889309dc160803d089211b2308c42b093d15be15f827708da1464212442784c60bba105c3b50766)) (q (ReplayFast.packedGroup 6 0xf241d8837707020e0c0fc81f3012e17cc05a814500b20f9204bc4e10d0208d425984e308d211c42a480c0810f139c271833308c101e61bb83b102060e0a021c08700860a3417580b300f200b436985c302da163203cc2cd056d010e0438097008601e426a404382fa16d4175804301a21a5203cc4e300f2008c20f805509c2036413b86d902c612ea02ac05509d9025e0118079083e015406a809709bd03562718055004601e420f86cf09da1a34259847109c2133402885e109cd034e1fd843b0379030626184b700a21782059c28d038d025e34084db09b21a1426584dd0666172c1e24087810e01e401183f907fa145c069838307c21a0a043c07900460fe428b82f3083e025c0678086815f0b3415b86df0569025e26a84bb09c21a0409580cf07060e241b681f30d321aca043c28d07060de416682b7056a08440a040798046021c31e8078810f0c342c2857f07fe045c2dc8087038101e602a802300f20ffc293840307be09d41f1828d03460fac1f482bd0dee1c042a2808303de00743498107015e05bc0bb84d5018e1b3c27083850182138c0f980d5053e13b41e48235066612cc258845308e2115c0b385e1055e061c0c284d1009a025c07881be80f3015401182f3062e0c64380854508020db41f482cd02de1a0426a84e10d9e138c13b8477085612c4232868d053a00f426440558046106c31e8023083616ac20b812500aa076c04f836b062e0c6428b80790bb20edc08780f90736100202ac02308361122011c02302b20b2c1f681810046056416583ed051a0adc059816d00aa1b4c1f240b380460a340ac82cb056e01241f680b302d20ddc1f2802f029a02e41c183b506161bd20b4c17709d605bc0b482e985ca13520b4c4f90992137c34d863a82b305640c0816885cb128c26683cb047f16241c7414182820c720b4c15902ee008c14682cd07d20adc15a80490422083c210831d02820ddc1f2812702da00bc00480b907060ea41ca8419039613ac26a86f1094a114c0b484cc828315f42d6823f0da605020acc58d004505061278380827f032c31b403985fe119c25084770b020c041b883730072108a089c38503f204fa076c5990ab6182a056c03d02f210b2015c2bf04ee0bfc2b883c90af5008e275802b004602361698536811300f41608469089a15242418158804700ac011808582fe01ce16983ec804701cc26a82d50d3e138427184cd097613b41e48277094608d425684b309620c1c18284a108ae0ebc32684370882111c0114073805601a620e8600805700ac27540338d5e02dc1d2402b89aa01a4019868100561384276867f0946138c3468277096215c425083770d6d01a626a84e109ce0bfc35d8703094a0f642348425097500ae26a802b00661a7c270807307be09d414a829300d202d402cc17f00b101a63408385070607cc1d4806907ea0bfc25284690d6101ce03983770ce205141f240738d3e1442019c17d0276194c08985b501120ddc2d1402b8b42138401983ed030200aa034c5a70d7500ae340802a806713842d082bd07ce00ac01983e3052a0a4c329800880670d5c01983770ce21a8c1f2403386ae01a4044811307c205040198011001e02141df807305d1022617582f10caa09341948663077e02340b083e1028201ce34b838080d3006c33d8419013e092c17582f10caa09341df823f06f20e02015c69f00e60f7c13a82950526016c2eb802b0396106430d83cf003e0024063838304160e5403482ed011202a2015c69f00e609d42eb802b052a0f7c22c816f038606140c380ed00c60b9420c861b079e007c0b784590d3e061c031805b015202b404482ed072a0e040f984e709c60bfc2b4855b0d750b961ef840f074e0e84172820b0122026c05545d782de1a7425284ab887203661b784e880e71a7c25581cb0832036403985110c3616f61e7801e8a231a7425284a708d2122425d85110b7901ce33d806900e60ddc338820b00120f9405c838281b3072c20c82eb05e209341948265011203641bb83cf07ca007c054802f00b512ae22c816f0d3e061c03185d688b31164255867f0d75175e17582f30d76129423484bb0b7b182c27145a187d20fac20b841308920af409284e103b6026c04f818106ee05dc0e185a104ea0a54149802b0012031c1c1838504161be40f98091094a0bcc2eb45a186ee0bac17882f3072a1aec1c184a50186113437740d985d60bc4126823f04ba1682059c28d05960adc32d841d07a5008e22981310b7a10e40c28023016603640b545bf840e09bc10c41c7859a123415b41638b7e12c2089c04302c2058c0e381128b6b04ec14a829300b202d42da4043804e02040214703897604ac27586bb094a10e434cc27709c50dae20d85ab07fe0e5417640f981f20f7c1d2425d800a0a5434c82f0810f020c04381ef05da09741b547018bc61bdc0de46b388620a6a2c2c41f061a15fc1ff81bd049e0954359858486af0dec1ab4449882e104c2bc84488dff0f241e185128dfb0a1c18482cf054902d605a80088df7001402b46f787760c5c1ff431d85d20c7417846ad89c2055425d469984ca08fa2d0c00706f216822bcc01b0d31044e08980830029033628b83fd019a15e207cc2f101f21ab2288c2f30a220ba41d586f68afb00b42be82f1049a0baa338c6450caa19c2086c10d0771) (ReplayFast.packedGroup 6 0xf7c1d0413f89f2140426983d1099104c61bb80fb04160e92056c4f90a02134c05684c88113107c044840281cf191428e86bd01ce0bb208ec49f0a6a1a3208dc62502e104561c281150701011603a80450d7d04660a5856680f301e403a808f0d8a002203cc019003601e2022c36904921b6a015c02b051a01141a48023059a1a1c15b8211041e0f4c20d8087003e075404780f90011021e00d852103ae021c33d4117806a011c07a40fd84b60efa07cc37b0ca103d60cd819e80af002402b85c681d305242f840d7851a0ad415b80f9042203d2025c21f043a09441394045808a045c01582cd0a6e13b4011832b0b1a0fa40bb804b084103161c784d48097126c25980fd07921384226816f09aa133427484bb05ca1ab425180e904f6054c02580d70846069422180c481fb177c061816f01fa12ca08bc02b021f0b342b0404580560b3402240f5891a037e178865705d5011602280cd88420fa2055c143039e037a022c045059a00aa048c0cf0711011e0458046808b00ac066804506f20dec004807701560d1c1a5801f065602441f683e902ee05fc07a81fd0c56043a07ac51707fa03d4320410f83fa16b41c480c309da0dd425980fd099a04a425d40fd889a1ab2055c28d056a0adc2be826105e101160158091059a0a341f2814b029216941f48009008a03e41a580ab00ae0ae40f383810a8a0fec1fc863281f30a3415a82b703d6123417840f7822e0722075c5350b2d033606684210a8200aa066c0e106ee0ec433480cd080903a62c5840a81c710c421240e181c60382073c06f0415038634980e081c70ecc370404d81a21a0a015c0e30056013407580e901ee0dec1ef802b009a1b4c03b813d0d0606041f581b30aa60d341a78411003e068408c811d01cd03de068804c81db004400783be81d30134074802a81d704f406ec37701b903a609e80dc81c700ac02680910842160a070c377076608cc357839f0b1e0b8c0f882f100ee1af206ec1810c69024609e8701036e024406e80e101c60fe418c85170daa059414a80770c82153c07a86a90711038e0db85630a8a0eec1de806f039a153c07c80fd03be029c00d81ee81c303740db813d02fa04fc0af86d50a8a01bc07c40dd86ee0ec436a8382809b013427140cd8a2e03ec35586a705ce0672026c02b009a033406e80e1078613a206ec3c909d9033604880cd0dfd0136270802b009a129425984e701ba13ac17f857b09da1adc070c37701c21a3c1a683cd08b608e4209852b074e1a4c18a40e180e6186c043801e81bb139c04884ed078a13a4066c3b106ee02442ef838103f2080407b86690db902d63048104809b1384015846908e212ec27382bf04ee182c18182ff09d6024427683330bc218640f0804d099a04b40a1817f01ba16cc2b384e8809b182c181804d05fa0002048c41b0bc6022637b866880e701cc0a580770c25021e03a86c500320d3c374807984761b42039c3cf01fe02d41be805984760e9a029c37d0c8d00ee11d8101001100360118341001a12e434284d709be01cc19584d90792102425984710c32132a006c4bb001a107c380400d80e600ec011805909c2138c1a084eb0d9e0cac2cb84b108ae1284259847108a60f6c2b2837306e2133403c8053084610a40878305060e003203cc3d905660e2c0b5403b807601ce0be80728077008c195805909c200ec271405980460d04276403b84ee1334098850e8073034409f80eb01d2046c071402b89aa00ec1b783db07b2008c195802f007212ec01580790a260dd425584b280570db427084e309ce13b401584ea807312ec01c841b0e0100e6011834f069a0cac27183db07b20db4270805909ce13ac26682bf08da00e4237405982fa04ec2d185f3052603840ec801e80771354011802f09c200ec1ac81dd00b2022425f817d0a8e153409f84210d26021a044c03b00460d640ee84bb0a8e139c024827706560afc15884710966165c2764087814a0d6400f82630b06033431282ee80b3138402c80228077008c195803b00460d3c1a684bb003e07640bd403b89c6139c15f803a80b30cac34084e3007709dc0a0402f804600bc01d84d5066e0cac1a084e1029e070c1ed836d09da165c25984b1089a128402c836306be13ac0a781a90de20ea41c08383040207e406180cf018e055c00a8009006e01b4048405985a60fbc0bb84e309d606a4044403b89aa008c017834106561384271827702b213b2017c023005e1354271808706de00ec0a784ed00b213a201dc4e1065613ac01d84e6810f0d3c1a6808708360dbc1b6801f09d20ec41e7868b0829021e270808709a900ee1ec814f057e0bfc35d847b094a11a4238803b055d021e27584e309ce0bfc076402f89aa1384017808682b3058c2cb408789da0f24043402f804600bc270832b09d6138c20d84e7028a053631e84cc828b0f442aa856e828315dc266402f89aa13842718277005e139a087c1ab0359041e1d8818a815b04a405640b3808602ca081c6810d6103e609e85d081e31a4c10640d9854616ba06ac1490d21030609585fc816b0f3c37940b3822e19d204bc3130dc901560f486288087045c13f402f82560bfc30885988047008c02180790046010c19b8055051a0b3415b83ed06ee0ec41c185c3005e05b405c814c80ab008c021807900aa008c021805989aa))) (q (q (ReplayFast.packedGroup 6 0xa820abc3c909ca035c2b640db8396055c06d418589ca09e4270417d88fe125400440dd86ee037409d818101a200e20bdc00d076a05d414385f480db01b4004416d801a082c03783b5050e05d40b5c2ef047605962b3814982921b220a9c40306421762091c091024310842c8410982d6133204bc00d0212025c06c82d101e50426084809785a2025a084c3130cfa01bc10285450cd5026e0cf80f5020900b60a181d301361054135867b07aa048c0908109034206ec016807a829711a403380eb89c2109427340a5814a142a06ac3cd0b7902960b284f48093012402bc28f000e00142c682cd041e05fc15a82b9014a015a024c10f01d601240a980088093059c0a5816f018e177c274816900920f2406a827509660dbc21c415381d60a440a9416b82f212ea0a9c1670296024400684630b1a0b3402483770762177c1c080e50066080432e804a809302440b4800d0b1a05dc166816f05d213a402482b70656054c2d94167830216320a5c09109c103ae0488463024a199c0a580eb09c1052e23184e681d70244006814b01d6183427240eb812200342728167066203aa0b4c54102cf106c27641658a0a1834262416389ce138417a84e4806b00d40044117897e142419980230991012e08b804b056a0aec00d866482c318c416d40bf852e03e201cc03907da085c1c240a9815203d405f86c881130b44044415982020ddc1c0815500aa166a0abc0830d89007600d801c82ab0f7c1d08265074905361d083a7049e08f209cc291051e0022097c12f0272130c08e84da829716340c084ba824b0034115811d0976139c00684e5001a0bcc115812509c2106c27685f704f21094075c0eb08c9051627184bb0ade1332092c14d0a821384092800d0456047417980b50296138c0a284ba8297130c27e860b0a321862098c353003d0496006812509e613c4196854109dd0496195800d04560474179814b0826026c20b81250396075c00f83cd0a8202d409884c3099e142c27e812906de0f7422a848a826302d4098850882a709e42724131899a13a41b78130829713b409fc00d09ca0cc427341318252038a056c2cf015a0a9c2f2803f807e0022030c2c100c2176a093c1010dcd0316145828900120f7c2ab40ad863619da02ec4ed00461392020c3ed030212ec0bb8561099a049c1f183e10a7a180c09884ed09d60314271804109aa037c02e853a8083180c27584bb024e0f840a58149015a0024272804103ce13841c083850752030c31f842f02a903161f681810a7a13b430184eb0ac205dc2668051018a0f2409f40c589760f8426a80c508a20176250844b00b904c61f681810a7a13b4266817702620f242718051027e03142c480d4827f13b40a58149015a0024272804101da0b04270413187c6196c15c83450ae501061f181ff008102b60a4814b0012003418480ac803b00740ef411f82fa058208ec1b7027a013208cc2a5054e0964192411784be012a086c3b7080903c617a82790a7103b631183350a61039e15482570b0d0386167860481b7072c0cc80de816b036c05a84ee81bf1b3c26a40db816a170206bc4eb05f61382060c0c109a902461018591084e0c7c1fc809081ab08d426a40bb859e180a033c0670a0e143417a84f6816b09e413b84fa815f0a241458008815b0f8c2f240ab821a19e2011c0230019026e0e98416810f021c134408f80ea037a046c3770a45021e1d584a709120e42042c3f309d501e6123824506b501de26285cf098d01ce1bb811480bb1bc42398150804719bc03c85330836008c1a482c9010e035c143807301d2021400f402380f214cc20e828705a2080c32f805d069a1b4c03b82f10c4e008a042c287069a0f3411c86c105e20df4375407980f20a1c04282c901ae02261bb865e810b0b4403c8533083a0a1c2fa820300ba197c18882a9003615e41bb86d30d12097420c4079869a0d24299841d00bb0a1c16885f50406197c18881ed04e6086202dc2d10a6d011e00c80090296011605a81a080771404264848b09a500ae008852e801b0034034802a805f05fc055402384c20862006c02b001a0cf4011828d067a196c16580f9041e02bc06b811900110036015803b005e003201dc03b011a00aa01dc02b0112021402d81cb05a613ac01d84ed015a0bcc02281df00ba047c0478079029601dc3208047006901161a1809b008902b634684b109421ada01dc02b00b6072c042808909d60ddc01d8125023e1a2c1d383a9076a082c11d830b00de023c175832b0152068c0a0813e815303d432081490011023e00c801d0d26031c361403b81c20ddc015805b0396021404484eb03be006c1a1807507ae00ec1d483b506160e640d180ad023a0fd201dc3430d4e0c2c01d4085810a00aa02dc02b05a6158402d801900ba01e414a814b00ee045a03cc6d30032007403c800901b6031c06a407983f2045418586a5065613b42cb84b308e2138427184cd04ee186202dc02b05a61584044807900b6007c19f808f0da602a407880c701da039c1c280bb04021b1c00a40f18b6202a2073c0ed01ed02a607881f90011016e04482d3068601d4047805b01520fa41b283670db61afc1008213043101e603c801f067e039a03cc34300f10226186808881cf08e4073830f02620c2a0a0c40d0ad60fd201dc0750a3a1afc36d82eb0076) (ReplayFast.packedGroup 6 0x1d2027c4e1002e13aa01dc4a5093e114c29a840d0075013605b8313009a05240d6404d862601bc1fd861c80730f3c04e4037844a0be416d4033806e15840194037802e0b44270403387e2005c270814f0146080c04d855d022a022407e402180420b3c2b08032805704042e4802b00d900ce266812900420b3c03484ed029e022408484e9075600e42728605006600dc060403989d20f2402683350072138a026c3ab0b2e16cc2ca80d7096100e61b7832b06760ce4056846b090210e4103838d05020a0c21e4033859e0c2437e8287011e01ac07c86ea8043138400bc2990192005c16980690a6e158427682d505f600cc02b80390d760fcc2ce83a909d200840b24039802e0a64169853705f612ec13c83ed02ee129424f8469089a00e4094842b0d5a0db401e81868073005c1698561099900ce25d82fb09c610cc2664017802e059c019402182b204e200bc03303020a6434084e701ea008c272802100ba033c06881a300720db400b404b85321a041ad84e304de086c0a3403389ce013c01084b7009a03d401184e504f20bfc1628033098a1a841b780870b52127c2158225044e04cc09a80008067015c2c682cd004602141bb80a70702031c07282010272012c32e8032809f013401080f50046139413c84e705fe16340bb84cd0252013c25281b107e6038c07883ad0161013e07a802309ca09e427382ff053211a4075404d8042017427382ff0289008607a802309ca008409d804f0c2e068c026404f8216043c15e805d09ce0bfc02f4021821618f41f380f5021e0af402e802309ca09e427382ff009e129401084690119013e30b86bb0346050c0e9811b0ab1008613c82ff0532129424f846908e2117414e829b014a0b6c16e80210486078c0fa836f00fe000422f8439088204b409b84bf009e019200bc27905fe185c2c984a5093e12a4234845d08fa0a7414d82db05ba02e403c802103c6024c0fa800108be11040e28017020a08a41e380ef0725042e085810f034603d402e802309ca09e427382ff021a119422e82dd00c615642a186b8821b068c07a802309ca09e427382ff0c1a0b1414e811f0975042e07a810f0046139430b84a908fa139c02e82ff094a11c423485430c1a067c25f408d8536021404640f587e203d4210863c820b008403f806481eb0fc427382ff084215042c1805d0289032600684e4818b0cdc27540ad8756121c25280ac814f0ddc042838280df0a1c189810d00de113c08580f480670ddc020816500660e0a03dc13d020201ea051c0c50be901d605782aa80e705ec2ee40478406096c12982210bd101160a1801f03a2011200cc28700e6011c00c816d0772187407d8174803307fc1bc800700e601d400c8045027a045436b800700320a1c0ba81050bde0aac21f822f0cd214a2023c0f902ca011a047c28703fe059433e407380ea029c36b8287011e01cc03a80a70dae028c143824b03fe05b40a480c90069023e03a80a70aea1b5c14382a300e7006c08a807306f2023a0afc6930dd60bba07ac28701e9054e25f827d09810176273805d09c505462cd824d00d9001600282b882270b1c2fc400b886a002a067c0d102be0f840894067818e033c033410b84760522058c10b088a02c2014c15300520b3c22584a10352053c32685cf075213a41bb81510ac20422098c179047e1262014c4a107e219341d481a907ee054c0c184e70262173c01484e882a7003427284e1094206a430b41518baa0542079c6490551033601184ec817309c4197835a816f02ac330815281571bb41ff406d800e0dfc0ab402986ee0e0c055806d050e008c1f280b9005203cc066406d85920ddc1c18033015608cc05b80c7019e005403686d6816f0ddc1c180330472008c1ac80b70c8506b634986eb05de08b407a41ab8c0e10220cfc5b7057e07cc1ad85bf028d066e0a483e4823f00dc08f418b813e000a0bec13d02fa040424e812682af0e841d282650479052e21085328263062c272411185960a3c32d82b9068a1bea07ac11101ea0bac1778263003d044603a851e81870f8c152409b89760dec1bc83df054a0aa42488037004e042404d838907c20ea4021825b0a8a00542758111033e030204dc37906f60f7c1548109004e0a94179849109760ddc1f080c3019e0c7c27581c90bfe026c26a405d865a0ccc02e411f8276047a08bc2f7035d0376209841503aa0272038c6490c9e01c206dc08b0339035e24282d9072102761a88130800b001404e8002800b1ad404e8004815b0e4416b83f280f702bc1f2402d804600b2033c0af0159011e033804680e304e432c406b85121792004c06b0011019e0388008805300a40044027804e0022018c03100110016002807a8007000c03d404182f60ec41d480dd01120104033808505a6158425d84e109da133427284e301ae10ca042c3a9076205ec06e8089008201a4033c4e100ce021406d83f3094a11a405a8681053a1494212811681b7141c286832d09fd02160338085094a11a403380b50d020a74292868100bf1294254847d06ba017c2714041876213ac1d483b102f60374044804109c212ec27284e704f217340a584a4808302240bd820b07620ea429f82cb0ac213b402083e3027213ac0cd810101b6055a0cdc0df02ad010616580410acd062e17b84ea8113031404441878906)) (q (ReplayFast.packedGroup 6 0xc00280c50002135403484ed059e15840b780df099a19b408484e30a7600a435c84a107e2022403b4005859e14da001c2cf0a6e0b3c03484ed0002158426680df02de042400184e50c4212cc229851a80070b3c000860506121bf4033807301b100060088001099a003c09480070006004c275809709ca138c02e84e909ce0dbc00240138066003a008c00f00420312007c4bb023a13ac00b805b09c100161618004800f001c004c049009d001e00381ff06f20a14164849105521b343244007850a03e40038285004a044a003c00702920b24142852d006a00fc2998551040602441b080090046052a004c5e7008e0c9a003c285000e009c0894007850a03e2002c051003d000e0208377000a031400b80030a9600b2002c00509d6005c00184e0800b001c0018009000a13b4007811d0b2e12cc234800d030a03ac25d4005883603740028039082d001e1958011000e13b2008c003027d003e001800d02c50026001800d02c60024001811d000213840a284e68013000c006832b04ce001e2d5841b082e00161e6868e8007001c00883c1000a002413a828709ca02bc2e486c50106018c009800300de0edc27685fb0b3606ac11182e10961000e0038009015e0a1c0078007001202bc2e486c50106082c1688007001202bc36282870b36172404180030036015401b82ad02b60fb2009c007001202bc36282870b92020c0018099006e017c16780bb06d2003c31c82550492166a007c6c50b92020c015400982ca0024003849506fa065c00983a503d2003c31785ea801f002424a819706fa004c1d281e90462088c074800f027a018c00a806d09ca001400883c105e60c9c03784ed04ce0b7c3188408802b002424a819706fa004c1d281e9027a0b3c0794013801212540cb800500220f0400383a9002618bc12d83b7003213ac179801500d2038427686070b2900660038009092a065c009862f0075005627582f300ba0c9c2ca80cc8027125409e800903ee0aac040864880130044003804d092a04f40048397033a010c0ff82ab01161922004c0070022013424a80090032004c16882a8802707ec00980148033001c008804d00120112007c019077100260038011009a07dc1688490800b0044003828501d2001400780090099003e14282c900390016007828501d200440038005002a015c017804b009b05241ce819a80970a14002801500ae011624a803b827a1922017c027092a0df411886ca800b003c14280e90592001c07d8005054a161c01d801387c205240f486aa800b001c14282c9001e00140dc80fb00260004017860907c2052435583b903d60444193402f800e0a14164800f000a063c2b3400581f606640ce83e102921aac1dc81eb0009003e14282c90022001c1cb80b3033a082c007862f023100760fb84908023004400e818d027a001c02080650061007600384af0039007e13e860f0561006607f80fb003219cc0ba801f04c605cc0af819700a5004600384af002200bc1f08059029100be24a86eb0341004600384af002200bc01dc495004e0682017c011000e04f40a486490bda036a008c02f0022096c12683a28023001c017862f002100be00384af015e0b441534011800e12bc05783770336140c0ff82ab05520b3c1934007800e064c008801d815e159a008c007032a03a41438193092a0dfc0c5801102ae027c000804b029a021400e4007805e03a41bf8101000e01ac34581550d1e0f5a003c02f024e14541d481a301d20a140e58007010a13ac02e814109d9001e017804502020dfc003800100d200740a68497009500de080804302a100be0268001015e01d424a837d032200bc16485bb00960e9c0f481eb092201c4154402f80ea12540c8818906fa000401780b700de00742e983f90d16190a017c075092a06441be80af009a011427281cb000213ac01b83a7074a0f0402583a903ae13b4017856d05e6179201bc4eb00ea12540c8837d015e013402284e5039608c40f482370d1e13b401780c309260bcc11184e5004212fc0a9833502c21882017c00109da13ac0c182bd059e017401d802f0752139c1d082f709760f042718117006d01d6057816480df106c05b4031806213aa02bc2c901cd0136022811d039600042cf83df015e01ec09381a3036a05f41e0804b03ae13b420584b1094201340a88056809b157c275404b81aa1852022c2870032008c0e5800103be18540b5802309da0a1c074804d09d60bcc18481750dc602a40d183f7093e14d4206812100b900ae07b802a806f0cc413e862d096a11e416d82dd08fa03b41ae835b00fa02541208441086d00063378000806300cc25d402f8b9a139a016c021097900060278049009e0fc40628125001a00b40008143005e159c05f804106ee1714018402f809e0fc40628125005a0034000817f028605c40208377020e0e02016c41b015600b2000c4e509da0fc408e80c50646158402482bd017e099c1aa80b50b2e000427084b508fa12c423a84b308e211a415e802f09ca0bd416e82db05360d6c031822303e609bc022804b042a09b2000c597096211d4259847108d20fc406284c30a1613cc27e848f006e051c097812d02060824000406d8c920aaa016c41b005901ae1bf864a80cb101405e80fb063d017e2e486c50142020c00140578c7208141c380cb02ba) (q (ReplayFast.packedGroup 2 0xa4237400b80a20f442b7803d05fa06940d3800b00c10026004840702d2003c01840098012000c0914007821e19bc001800109aa003427280110256001400384ed04ce13842cb82f503ca138a003c66f000e18f2008c4bb001f060402d8583019e0344069804e800f106c027400589ce000e062801709c2) (ReplayFast.packedGroup 1 0x426a8003000a003c00384cd001212ec271805d02120144161800b09c214cc09884ed0046139420d861f09d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1822003 : (runProg 5 (evenMask 217) (s1822003,get4 s1822003 0) p1822003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h32 h52 h58 h59 h61 h64 h76 h96 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u12 := (R (R (R Z4019 u32 32) u76 76) u96 96)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have u50 := (R u56 (R u52 (R u51 Z2648 51) 52) 56)
  have u60 := (R u56 (R u52 (R u51 Z2652 51) 52) 56)
  have u36 := (R u56 (R u52 (R u51 Z2653 51) 52) 56)
  have u20 := (R u56 (R u52 (R u51 Z2654 51) 52) 56)
  have u84 := (R (R (R Z4035 u20 20) u32 32) u96 96)
  have u100 := (R (R (R Z4090 u32 32) u36 36) u96 96)
  have u114 := (R (R (R Z4095 u32 32) u50 50) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u114 (R u100 Z1731 100) 114),(R (R Z3206 u122 122) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z664 70),(R u57 Z2081 57),Z3787,(R u70 Z664 70)⟩,⟨Z1048,Z2343,Z4131,Z1048⟩,⟨(R u124 (R u84 Z1416 84) 124),(R (R (R u114 Z2588 114) u116 116) u122 122),(R u124 (R u84 Z1416 84) 124),(R u124 (R u84 Z1416 84) 124)⟩⟩,⟨⟨(R u1 Z373 1),(R (R u100 Z1851 100) u116 116),(R (R Z3314 u96 96) u120 120),(R u1 Z373 1)⟩,⟨(R u71 Z727 71),(R Z2142 u58 58),Z3874,(R u71 Z727 71)⟩,⟨(R u71 Z1152 71),Z2374,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1480 u125 125),(R Z2748 u125 125),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u6 Z1909 6),Z3441,(R (R Z468 u66 66) u76 76)⟩,⟨Z840,(R u12 Z2227 12),Z4054,Z840⟩,⟨(R u121 Z1252 121),Z2411,(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨(R Z1528 u96 96),Z2806,(R Z1528 u96 96),(R Z1528 u96 96)⟩⟩,⟨⟨(R u12 Z551 12),(R u71 Z1997 71),Z3641,(R u12 Z551 12)⟩,⟨Z935,(R Z2302 u61 61),(R (R Z4091 u32 32) u96 96),Z935⟩,⟨(R Z1318 u122 122),Z2467,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨(R u1 Z1644 1),(R u121 Z2943 121),(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u51 Z1760 51),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z674 70),(R u121 Z2098 121),Z3806,(R u70 Z674 70)⟩,⟨(R u6 Z1067 6),Z2356,Z4139,(R u6 Z1067 6)⟩,⟨Z1455,(R (R (R u114 Z2593 114) u116 116) u122 122),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z402 65),(R Z1875 u5 5),Z3321,(R u65 Z402 65)⟩,⟨Z735,(R Z2167 u122 122),Z3878,Z735⟩,⟨(R u57 Z1220 57),Z2381,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨Z1488,Z2753,Z1488,Z1488⟩⟩,⟨⟨Z474,(R u70 Z1935 70),Z3563,Z474⟩,⟨(R u114 Z878 114),(R u124 Z2252 124),Z4062,(R u114 Z878 114)⟩,⟨(R u121 Z1260 121),Z2420,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨(R Z1533 u96 96),(R u56 (R u51 Z2811 51) 56),(R Z1533 u96 96),(R Z1533 u96 96)⟩⟩,⟨⟨Z610,(R u71 Z2003 71),Z3710,Z610⟩,⟨(R (R u84 Z1001 84) u116 116),(R Z2323 u125 125),(R (R Z4097 u32 32) u96 96),(R (R u84 Z1001 84) u116 116)⟩,⟨(R Z1345 u59 59),Z2483,(R Z1345 u59 59),(R Z1345 u59 59)⟩,⟨(R u65 Z1673 65),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u100 Z1777 100),Z3247,(R u70 Z278 70)⟩,⟨Z682,(R u121 Z2106 121),Z3837,Z682⟩,⟨(R u70 Z1093 70),Z2360,Z4160,(R u70 Z1093 70)⟩,⟨Z1465,(R Z2721 u61 61),Z1465,Z1465⟩⟩,⟨⟨(R u65 Z409 65),Z1884,Z3337,(R u65 Z409 65)⟩,⟨(R u1 Z802 1),(R Z2193 u59 59),Z3882,(R u1 Z802 1)⟩,⟨(R u57 Z1229 57),Z2385,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1500,(R u114 Z2784 114),Z1500,Z1500⟩⟩,⟨⟨(R u12 Z484 12),(R u70 Z1944 70),Z3574,(R u12 Z484 12)⟩,⟨(R u114 (R u84 Z886 84) 114),(R u124 (R u100 Z2263 100) 124),Z4072,(R u114 (R u84 Z886 84) 114)⟩,⟨(R Z1291 u58 58),Z2425,(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨Z1572,(R (R Z2853 u115 115) u120 120),Z1572,Z1572⟩⟩,⟨⟨Z618,(R u56 Z2019 56),Z3719,Z618⟩,⟨Z1019,(R Z2328 u125 125),Z4114,Z1019⟩,⟨(R Z1371 u123 123),(R u57 (R u51 Z2502 51) 57),(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨Z1687,Z3158,Z1687,Z1687⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u100 Z1846 100) u116 116),(R (R Z3263 u123 123) u125 125),(R u71 Z311 71)⟩,⟨(R u71 Z714 71),Z2117,Z3861,(R u71 Z714 71)⟩,⟨(R u71 Z1139 71),Z2365,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R Z1476 u125 125),Z2736,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u12 Z425 12),Z1892,Z3375,(R u12 Z425 12)⟩,⟨(R u65 Z826 65),(R Z2220 u123 123),Z4049,(R u65 Z826 65)⟩,⟨(R u57 Z1235 57),Z2396,(R u57 Z1235 57),(R u57 Z1235 57)⟩,⟨Z1516,Z2788,Z1516,Z1516⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u70 Z1950 70),Z3596,(R (R Z522 u67 67) u76 76)⟩,⟨(R u51 Z916 51),Z2281,Z4080,(R u51 Z916 51)⟩,⟨(R Z1295 u58 58),Z2433,(R Z1295 u58 58),(R Z1295 u58 58)⟩,⟨Z1578,(R u57 Z2926 57),Z1578,Z1578⟩⟩,⟨⟨(R Z627 u69 69),(R u57 Z2070 57),Z3739,(R Z627 u69 69)⟩,⟨Z1037,Z2334,Z4122,Z1037⟩,⟨(R u12 Z1378 12),(R u121 (R u114 Z2522 114) 121),(R u12 Z1378 12),(R u12 Z1378 12)⟩,⟨(R u114 (R u100 Z1722 100) 114),Z3198,(R u114 (R u100 Z1722 100) 114),(R u114 (R u100 Z1722 100) 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u114 (R u100 Z1733 100) 114),(R (R Z3207 u122 122) u125 125),(R u65 Z31 65)⟩,⟨(R u70 Z667 70),(R u57 Z2083 57),Z3801,(R u70 Z667 70)⟩,⟨(R Z1051 u69 69),Z2345,Z4132,(R Z1051 u69 69)⟩,⟨Z1428,(R (R (R u114 Z2589 114) u116 116) u122 122),Z1428,Z1428⟩⟩,⟨⟨(R u1 Z379 1),Z1852,Z3317,(R u1 Z379 1)⟩,⟨(R u71 Z729 71),Z2161,Z3875,(R u71 Z729 71)⟩,⟨(R u71 Z1155 71),Z2376,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1481,(R Z2750 u125 125),Z1481,Z1481⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u6 Z1912 6),Z3488,(R (R Z469 u66 66) u76 76)⟩,⟨Z845,(R u12 Z2230 12),Z4055,Z845⟩,⟨(R u121 Z1255 121),Z2412,(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨(R Z1529 u96 96),(R u56 (R u51 Z2807 51) 56),(R Z1529 u96 96),(R Z1529 u96 96)⟩⟩,⟨⟨Z580,(R u71 Z1999 71),Z3661,Z580⟩,⟨(R (R Z950 u67 67) u115 115),Z2304,(R (R Z4092 u32 32) u96 96),(R (R Z950 u67 67) u115 115)⟩,⟨(R Z1319 u122 122),Z2471,(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨(R u1 Z1647 1),(R u121 Z2944 121),(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36),(R u51 Z1763 51),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u70 Z676 70),(R u121 Z2100 121),Z3830,(R u70 Z676 70)⟩,⟨(R u6 Z1076 6),Z2357,Z4142,(R u6 Z1076 6)⟩,⟨Z1456,(R u51 Z2610 51),Z1456,Z1456⟩⟩,⟨⟨(R u65 Z403 65),Z1879,Z3327,(R u65 Z403 65)⟩,⟨(R (R (R Z790 u72 72) u76 76) u96 96),(R Z2168 u122 122),Z3879,(R (R (R Z790 u72 72) u76 76) u96 96)⟩,⟨(R u57 Z1223 57),Z2382,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨Z1490,(R u56 Z2755 56),Z1490,Z1490⟩⟩,⟨⟨(R u12 Z477 12),(R u70 Z1938 70),Z3564,(R u12 Z477 12)⟩,⟨(R u114 Z880 114),(R u124 Z2255 124),Z4063,(R u114 Z880 114)⟩,⟨(R u121 Z1261 121),Z2421,(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1534,(R u51 Z2817 51),Z1534,Z1534⟩⟩,⟨⟨Z612,(R u71 Z2004 71),Z3713,Z612⟩,⟨(R (R u84 Z1003 84) u116 116),(R Z2325 u125 125),(R (R Z4100 u32 32) u96 96),(R (R u84 Z1003 84) u116 116)⟩,⟨(R Z1348 u59 59),Z2485,(R Z1348 u59 59),(R Z1348 u59 59)⟩,⟨(R u65 Z1679 65),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z1798 u67 67) u115 115),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70)⟩,⟨(R u7 Z688 7),(R u121 Z2107 121),Z3840,(R u7 Z688 7)⟩,⟨(R u70 Z1100 70),Z2361,Z4161,(R u70 Z1100 70)⟩,⟨Z1466,(R Z2722 u61 61),Z1466,Z1466⟩⟩,⟨⟨(R u65 Z411 65),Z1886,Z3341,(R u65 Z411 65)⟩,⟨(R u1 Z811 1),(R Z2196 u59 59),Z3883,(R u1 Z811 1)⟩,⟨(R u57 Z1231 57),Z2388,(R u57 Z1231 57),(R u57 Z1231 57)⟩,⟨Z1512,(R u114 Z2785 114),Z1512,Z1512⟩⟩,⟨⟨Z490,(R u70 Z1946 70),Z3575,Z490⟩,⟨(R u114 Z889 114),(R u124 (R u100 Z2266 100) 124),Z4076,(R u114 Z889 114)⟩,⟨(R Z1292 u58 58),Z2427,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1573,(R (R Z2854 u115 115) u120 120),Z1573,Z1573⟩⟩,⟨⟨Z619,(R (R Z2061 u72 72) u120 120),Z3724,Z619⟩,⟨(R Z1027 u5 5),Z2329,Z4115,(R Z1027 u5 5)⟩,⟨(R Z1372 u123 123),(R u57 (R u51 Z2503 51) 57),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨Z1693,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R u100 Z1848 100) u116 116),(R u124 Z3291 124),(R u71 Z312 71)⟩,⟨(R u71 Z720 71),(R Z2138 u58 58),Z3866,(R u71 Z720 71)⟩,⟨(R u71 Z1142 71),Z2366,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R Z1477 u125 125),Z2738,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z431,Z1895,Z3382,Z431⟩,⟨(R u65 Z830 65),(R Z2221 u123 123),(R (R Z4050 u32 32) u96 96),(R u65 Z830 65)⟩,⟨(R u121 Z1246 121),Z2398,(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1517,(R u114 Z2796 114),Z1517,Z1517⟩⟩,⟨⟨(R (R Z524 u67 67) u76 76),(R u70 Z1951 70),Z3613,(R (R Z524 u67 67) u76 76)⟩,⟨(R u84 Z925 84),(R Z2297 u61 61),Z4082,(R u84 Z925 84)⟩,⟨Z1307,(R Z2456 u64 64),Z1307,Z1307⟩,⟨(R Z1581 u96 96),(R u57 Z2927 57),(R Z1581 u96 96),(R Z1581 u96 96)⟩⟩,⟨⟨(R Z628 u69 69),(R u57 Z2072 57),Z3759,(R Z628 u69 69)⟩,⟨Z1039,Z2335,Z4123,Z1039⟩,⟨(R u84 Z1403 84),(R u121 (R u114 Z2523 114) 121),(R u84 Z1403 84),(R u84 Z1403 84)⟩,⟨Z1724,Z3199,Z1724,Z1724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u114 Z1736 114),(R (R Z3209 u122 122) u125 125),(R u65 Z32 65)⟩,⟨(R u70 Z668 70),(R u121 Z2093 121),Z3803,(R u70 Z668 70)⟩,⟨(R Z1053 u69 69),Z2346,Z4135,(R Z1053 u69 69)⟩,⟨(R Z1450 u61 61),(R (R (R u114 Z2591 114) u116 116) u122 122),(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R u65 Z396 65),Z1860,Z3318,(R u65 Z396 65)⟩,⟨(R u71 Z730 71),(R Z2164 u122 122),Z3876,(R u71 Z730 71)⟩,⟨(R u71 Z1156 71),Z2378,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1486,(R Z2751 u125 125),Z1486,Z1486⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),(R u6 Z1918 6),Z3491,(R (R Z471 u66 66) u76 76)⟩,⟨(R (R (R Z868 u2 2) u20 20) u50 50),(R u12 Z2236 12),Z4058,(R (R (R Z868 u2 2) u20 20) u50 50)⟩,⟨(R u121 Z1257 121),Z2415,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨(R Z1530 u96 96),(R u56 Z2808 56),(R Z1530 u96 96),(R Z1530 u96 96)⟩⟩,⟨⟨(R Z601 u5 5),(R u71 Z2000 71),Z3707,(R Z601 u5 5)⟩,⟨(R u84 Z991 84),Z2307,(R (R Z4093 u32 32) u96 96),(R u84 Z991 84)⟩,⟨(R Z1320 u122 122),Z2477,(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R u1 Z1656 1),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u1 Z1656 1),(R u1 Z1656 1)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u100 Z1773 100),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z677 70),(R u121 Z2102 121),Z3833,(R u70 Z677 70)⟩,⟨(R u70 Z1089 70),Z2358,Z4145,(R u70 Z1089 70)⟩,⟨Z1459,(R (R u51 Z2620 51) u59 59),Z1459,Z1459⟩⟩,⟨⟨(R u65 Z405 65),Z1880,Z3331,(R u65 Z405 65)⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),(R Z2169 u122 122),Z3880,(R (R (R Z791 u72 72) u76 76) u96 96)⟩,⟨(R u57 Z1225 57),Z2383,(R u57 Z1225 57),(R u57 Z1225 57)⟩,⟨Z1491,(R u56 Z2767 56),Z1491,Z1491⟩⟩,⟨⟨(R u12 Z478 12),(R u70 Z1940 70),Z3566,(R u12 Z478 12)⟩,⟨(R u84 Z882 84),(R u124 (R u100 Z2257 100) 124),(R (R Z4064 u32 32) u96 96),(R u84 Z882 84)⟩,⟨Z1263,Z2422,Z1263,Z1263⟩,⟨Z1547,Z2846,Z1547,Z1547⟩⟩,⟨⟨Z613,Z2005,Z3716,Z613⟩,⟨Z1004,(R Z2326 u125 125),(R (R Z4101 u32 32) u96 96),Z1004⟩,⟨Z1351,Z2488,Z1351,Z1351⟩,⟨(R u65 Z1682 65),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u100 Z1834 100),(R (R Z3259 u123 123) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z691 7),(R u121 Z2109 121),Z3841,(R u7 Z691 7)⟩,⟨(R u70 Z1102 70),Z2362,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1468,Z2729,Z1468,Z1468⟩⟩,⟨⟨Z417,Z1889,Z3353,Z417⟩,⟨(R u65 Z821 65),(R Z2217 u123 123),Z3885,(R u65 Z821 65)⟩,⟨(R u57 Z1232 57),Z2394,(R u57 Z1232 57),(R u57 Z1232 57)⟩,⟨Z1513,(R u114 Z2786 114),Z1513,Z1513⟩⟩,⟨⟨Z516,(R u70 Z1947 70),Z3579,Z516⟩,⟨Z898,Z2276,(R (R Z4077 u32 32) u96 96),Z898⟩,⟨(R Z1293 u58 58),Z2429,(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨Z1575,(R (R Z2855 u115 115) u120 120),Z1575,Z1575⟩⟩,⟨⟨Z622,Z2064,Z3733,Z622⟩,⟨Z1032,Z2330,Z4118,Z1032⟩,⟨(R Z1374 u123 123),(R u57 Z2505 57),(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨(R (R (R Z1716 u2 2) u36 36) u50 50),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z1716 u2 2) u36 36) u50 50),(R (R (R Z1716 u2 2) u36 36) u50 50)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R u100 Z1849 100) u116 116),(R u124 Z3296 124),(R u71 Z313 71)⟩,⟨(R u71 Z723 71),(R Z2140 u58 58),Z3868,(R u71 Z723 71)⟩,⟨(R u71 Z1148 71),Z2368,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R Z1478 u125 125),Z2739,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R u12 Z437 12),(R Z1900 u69 69),Z3384,(R u12 Z437 12)⟩,⟨(R u65 Z832 65),Z2223,Z4052,(R u65 Z832 65)⟩,⟨(R u121 Z1249 121),Z2409,(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1525,(R u114 Z2797 114),Z1525,Z1525⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R u71 Z1988 71),Z3620,(R (R Z525 u67 67) u76 76)⟩,⟨(R u84 Z926 84),(R Z2299 u61 61),Z4085,(R u84 Z926 84)⟩,⟨Z1312,(R Z2458 u64 64),Z1312,Z1312⟩,⟨(R Z1584 u96 96),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z1584 u96 96),(R Z1584 u96 96)⟩⟩,⟨⟨(R u6 Z635 6),(R u57 Z2076 57),Z3762,(R u6 Z635 6)⟩,⟨Z1041,Z2340,Z4124,Z1041⟩,⟨(R u124 Z1405 124),(R u121 Z2531 121),(R u124 Z1405 124),(R u124 Z1405 124)⟩,⟨(R u114 Z1725 114),Z3200,(R u114 Z1725 114),(R u114 Z1725 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1746,Z3211,(R u65 Z33 65)⟩,⟨(R u70 Z673 70),(R u121 Z2096 121),Z3805,(R u70 Z673 70)⟩,⟨(R Z1054 u69 69),Z2348,Z4138,(R Z1054 u69 69)⟩,⟨(R Z1451 u61 61),(R (R u114 Z2592 114) u122 122),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R u65 Z399 65),Z1869,Z3319,(R u65 Z399 65)⟩,⟨(R u71 Z732 71),(R Z2166 u122 122),Z3877,(R u71 Z732 71)⟩,⟨Z1216,Z2379,Z1216,Z1216⟩,⟨Z1487,(R Z2752 u125 125),Z1487,Z1487⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R u6 Z1923 6),Z3517,(R (R Z473 u66 66) u76 76)⟩,⟨(R u114 (R u84 Z875 84) 114),(R u100 Z2251 100),Z4061,(R u114 (R u84 Z875 84) 114)⟩,⟨(R u121 Z1258 121),Z2419,(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨(R Z1531 u96 96),(R u56 Z2810 56),(R Z1531 u96 96),(R Z1531 u96 96)⟩⟩,⟨⟨(R Z602 u5 5),(R u71 Z2002 71),Z3708,(R Z602 u5 5)⟩,⟨(R (R u84 Z999 84) u116 116),Z2311,(R (R Z4094 u32 32) u96 96),(R (R u84 Z999 84) u116 116)⟩,⟨(R Z1344 u59 59),Z2481,(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨(R u65 Z1670 65),(R u124 Z3097 124),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u100 Z1774 100),Z3246,(R u70 Z277 70)⟩,⟨(R u70 Z679 70),(R u121 Z2104 121),Z3835,(R u70 Z679 70)⟩,⟨(R u70 Z1091 70),Z2359,Z4146,(R u70 Z1091 70)⟩,⟨Z1460,Z2707,Z1460,Z1460⟩⟩,⟨⟨(R u65 Z408 65),Z1883,Z3333,(R u65 Z408 65)⟩,⟨Z792,(R Z2191 u59 59),Z3881,Z792⟩,⟨(R u57 Z1226 57),Z2384,(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨Z1499,(R u56 Z2768 56),Z1499,Z1499⟩⟩,⟨⟨(R u12 Z481 12),(R u70 Z1941 70),Z3569,(R u12 Z481 12)⟩,⟨(R u114 (R u84 Z884 84) 114),(R u124 Z2261 124),Z4069,(R u114 (R u84 Z884 84) 114)⟩,⟨Z1269,Z2424,Z1269,Z1269⟩,⟨Z1571,Z2847,Z1571,Z1571⟩⟩,⟨⟨Z616,Z2011,Z3718,Z616⟩,⟨Z1015,(R Z2327 u125 125),Z4113,Z1015⟩,⟨(R Z1370 u123 123),(R u57 (R u51 Z2499 51) 57),(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨(R u65 Z1684 65),(R u124 (R (R Z3104 u116 116) u122 122) 124),(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u100 Z1840 100),(R (R Z3260 u123 123) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z697 7),Z2112,Z3854,(R u7 Z697 7)⟩,⟨(R u70 Z1103 70),Z2363,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1471,Z2730,Z1471,Z1471⟩⟩,⟨⟨Z421,Z1890,Z3372,Z421⟩,⟨(R u65 Z824 65),(R Z2219 u123 123),Z4048,(R u65 Z824 65)⟩,⟨(R u57 Z1234 57),Z2395,(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨Z1514,Z2787,Z1514,Z1514⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R u70 Z1949 70),Z3591,(R (R Z521 u67 67) u76 76)⟩,⟨(R u51 Z913 51),Z2278,Z4079,(R u51 Z913 51)⟩,⟨(R Z1294 u58 58),Z2431,(R Z1294 u58 58),(R Z1294 u58 58)⟩,⟨Z1576,(R (R Z2857 u115 115) u120 120),Z1576,Z1576⟩⟩,⟨⟨Z625,(R u57 Z2067 57),Z3735,Z625⟩,⟨Z1035,Z2332,Z4121,Z1035⟩,⟨Z1375,(R u121 (R u114 Z2519 114) 121),Z1375,Z1375⟩,⟨(R u100 Z1721 100),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u100 Z1721 100),(R u100 Z1721 100)⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u100 Z1850 100) u116 116),(R u124 Z3302 124),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z726 71),(R Z2141 u58 58),Z3873,(R u71 Z726 71)⟩,⟨(R u71 Z1150 71),Z2372,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1479 u125 125),(R Z2747 u125 125),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z454,(R Z1901 u69 69),Z3439,Z454⟩,⟨(R u65 Z835 65),Z2224,Z4053,(R u65 Z835 65)⟩,⟨(R u121 Z1251 121),Z2410,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1526,(R Z2803 u120 120),Z1526,Z1526⟩⟩,⟨⟨(R u12 Z528 12),(R u71 Z1993 71),Z3632,(R u12 Z528 12)⟩,⟨(R u84 Z929 84),(R Z2300 u61 61),Z4089,(R u84 Z929 84)⟩,⟨(R Z1317 u122 122),Z2464,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨(R Z1585 u96 96),(R u121 Z2942 121),(R Z1585 u96 96),(R Z1585 u96 96)⟩⟩,⟨⟨(R u6 Z638 6),(R u57 Z2078 57),Z3763,(R u6 Z638 6)⟩,⟨Z1045,Z2341,Z4130,Z1045⟩,⟨(R u124 (R u84 Z1410 84) 124),(R u121 Z2532 121),(R u124 (R u84 Z1410 84) 124),(R u124 (R u84 Z1410 84) 124)⟩,⟨(R u114 Z1727 114),(R (R Z3205 u122 122) u125 125),(R u114 Z1727 114),(R u114 Z1727 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1822003 ok1822003)
