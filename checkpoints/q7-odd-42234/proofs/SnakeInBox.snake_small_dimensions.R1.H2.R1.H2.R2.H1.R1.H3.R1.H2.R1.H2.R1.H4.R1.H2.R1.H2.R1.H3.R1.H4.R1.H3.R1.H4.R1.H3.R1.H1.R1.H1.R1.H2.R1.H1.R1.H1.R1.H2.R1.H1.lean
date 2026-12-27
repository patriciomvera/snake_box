import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (lf 16040452263) (lf 7315628109) (lf 7315693667)) (node (node (lf 5838725143) (lf 138550679928886) (lf 5838725143) (lf 5838725143)) (lf 66524279136297) (lf 14698569923) (lf 139104127590605)) (node (node (lf 4228112407) (lf 139654620758136) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 1117012018962530504) (lf 69826438225983)) (node (lf 100066833784994) (lf 125908377182403) (lf 69825498701855) (lf 3359031))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 5302214727) (lf 1062975421309026468)) (node (node (lf 10330573028833030750228) (lf 125357748158536) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 1116994424628740264) (lf 990910679573102740) (lf 16040960177)) (node (lf 6509830173) (lf 140200551866551) (lf 990912328639266970) (lf 3326211)) (node (lf 58827831861283) (lf 118211393167559) (lf 140202833862815) (lf 3227973))) (node (node (node (lf 3422773267) (lf 117659019165736) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 1777753) (lf 1859795)) (node (lf 15235113123) (lf 104466222612656) (lf 68725718556749) (lf 3244303)) (node (lf 1417261) (lf 972891882211819716) (lf 12986944728738600517712) (lf 3359063))) (node (node (node (lf 3557007381) (lf 125356405981236) (lf 3557007381) (lf 3557007381)) (lf 1499191) (lf 6107603027) (lf 68726792429613)) (node (node (lf 14832345243) (lf 136354475212896) (lf 14832345243) (lf 14832345243)) (lf 12685107381) (lf 66526963769417) (lf 16712122552)) (node (lf 125905692598437) (lf 13624729795) (lf 139103322218701) (lf 3211553)) (node (lf 1433647) (lf 129207314784459) (lf 1013431976446263456) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 26941189365801) (lf 15906480331) (lf 7315693637)) (node (node (lf 10256777044239291965458) (lf 117660227125306) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8120639541) (lf 12544200349672429731908) (lf 69826438324303)) (node (lf 10805829783) (lf 11732412989545260630046) (lf 51133398278171) (lf 1720444884026638398)) (node (lf 2751782949) (lf 125908377247941) (lf 69825364451359) (lf 3522871))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 3691405331) (lf 7449862223) (lf 6778593321)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 12617969311018801217558) (lf 15973843120)) (node (lf 15100813469) (lf 9371806279240076607646) (lf 53332555817037) (lf 3514795)) (node (lf 102816082665643) (lf 117661570236615) (lf 140202699612367) (lf 3424585))) (node (node (node (lf 12013707411) (lf 1376296) (lf 12013707411) (lf 12013707411)) (lf 11363464594523139899412) (lf 1513254010252525640) (lf 131407411765419)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 53332287348809) (lf 17114800375)) (node (lf 55528894275619) (lf 103366442483872) (lf 123709890978005) (lf 3227927)) (node (lf 7315365933) (lf 972891882211803272) (lf 123710025212113) (lf 3539287))) (node (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 11437233557518980268054) (lf 5839151171) (lf 15906726093)) (node (node (lf 12684861589) (lf 128658162139236) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 123709622509781) (lf 2072701)) (node (lf 1026915284316102818) (lf 8338874188302428700867) (lf 9298167940976811344076) (lf 3211559)) (node (lf 4228243495) (lf 129207314768067) (lf 6778806339) (lf 3391845)))) (node (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 14832738501) (lf 13134568224772871192612)) (node (node (lf 100066162565266) (lf 1523770) (lf 100066162565266) (lf 100066162565266)) (lf 136901614297269) (lf 121510599237829) (lf 16040943823)) (node (lf 12819095707) (lf 17114325179) (lf 12765570287405265141786) (lf 140204243140798)) (node (lf 6789194545579406164104) (lf 1026937276964864197) (lf 123710025195735) (lf 3522875))) (node (node (node (lf 13825851550) (lf 3473791) (lf 13825851550) (lf 13825851550)) (lf 12550840499) (lf 14966989007) (lf 59930565173323)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584825526706189451290) (lf 119311441649815) (lf 15839396016)) (node (lf 6644080675) (lf 12819308721) (lf 51133398294557) (lf 3178765)) (node (lf 129205167038635) (lf 40136939708425) (lf 9371954918371161194702) (lf 3211601))) (node (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 103916265447573) (lf 15101206735) (lf 1071986469458493610)) (node (node (lf 2214830101) (lf 1785946) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 5973401673) (lf 17114783927)) (node (lf 10773348923201055662114) (lf 5570617411) (lf 121510733455565) (lf 3424537)) (node (lf 15906218155) (lf 58829979639883) (lf 123709890961617) (lf 3490139))) (node (node (node (lf 98966516703378) (lf 116560447045686) (lf 98966516703378) (lf 98966516703378)) (lf 9076626847213796245654) (lf 102157552558725185994768402) (lf 130307900350637)) (node (node (lf 1302559) (lf 1917034) (lf 1302559) (lf 1302559)) (lf 12685058221) (lf 136904298930391) (lf 208915598639164)) (node (lf 25841275035683) (lf 55531042054213) (lf 9298154428528259072156) (lf 3309867)) (node (lf 11879702699) (lf 5436448843) (lf 13060772240729089523746) (lf 3457387)))) (node (node (node (node (lf 1638537) (lf 3219847) (lf 1638537) (lf 1638537)) (lf 1450157) (lf 1695823) (lf 130307497435301)) (node (node (lf 2214780949) (lf 139650460008506) (lf 2214780949) (lf 2214780949)) (lf 12416622761) (lf 990910679573217476) (lf 140203773485263)) (node (lf 14966841503) (lf 17114325167) (lf 122610245001371) (lf 3187075)) (node (lf 828759099802157192) (lf 47834058006599) (lf 123710025162959) (lf 3277119))) (node (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 12282388643) (lf 16040714443) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 138552693194836) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 9076798002144061571222) (lf 203416228479026)) (node (lf 15235063971) (lf 12685090977) (lf 68725987057749) (lf 3293453)) (node (lf 129205167022243) (lf 99135164195684672269221896) (lf 9371954918370892693662) (lf 3391829))) (node (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 15101206729) (lf 68726792478821)) (node (node (lf 6241624093) (lf 139652607492186) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 6510288981) (lf 8120901689)) (node (lf 99517413499043) (lf 13356277955) (lf 139103053766813) (lf 3195163)) (node (lf 12684992677) (lf 120410416455883) (lf 1013431976714764496) (lf 3318163))) (node (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 14295916691) (lf 15906676941)) (node (node (lf 6375612447) (lf 136355146301546) (lf 6375612447) (lf 6375612447)) (lf 16980091037) (lf 136903762026697) (lf 16980345020)) (node (lf 100616656707747) (lf 117111478853827) (lf 69825498701915) (lf 3391797)) (node (lf 11745452199) (lf 5436448837) (lf 15772442819) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (lf 16040583343) (lf 14027432139) (lf 6778806309)) (node (node (lf 5838921751) (lf 139650191573046) (lf 5838921751) (lf 5838921751)) (lf 8120639543) (lf 14698569875) (lf 139104127590573)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 1117015867454570696) (lf 210015244632158)) (node (lf 100067236446375) (lf 117111747322053) (lf 69825364451415) (lf 3408183))) (node (node (node (lf 13691617436) (lf 3473789) (lf 13691617436) (lf 13691617436)) (lf 3557187619) (lf 7449731147) (lf 129757741613220)) (node (node (lf 10330573028832359645192) (lf 1638472) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 1531963) (lf 1761367) (lf 16040730801)) (node (lf 1297089471455674396) (lf 140200551866543) (lf 999919527894007962) (lf 3350935)) (node (lf 10994520702001000833058) (lf 118211393151171) (lf 122610245099727) (lf 3342661))) (node (node (node (lf 5570256915) (lf 119858042454056) (lf 5570256915) (lf 5570256915)) (lf 11363464596172608782372) (lf 1712209) (lf 130307900334251)) (node (node (lf 120409073901723) (lf 1753174) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 53332287348821) (lf 1859763)) (node (lf 8338730055520019054755) (lf 104466222612640) (lf 68725718556701) (lf 3260687)) (node (lf 3020251173) (lf 936859236700815496) (lf 12986944728738600517664) (lf 3408215))) (node (node (node (lf 5704491029) (lf 1474612) (lf 5704491029) (lf 5704491029)) (lf 34638441930775) (lf 5704933443) (lf 13429720636300764741676)) (node (node (lf 10805813397) (lf 138553498501216) (lf 10805813397) (lf 10805813397)) (lf 12685107373) (lf 6510288969) (lf 136905708208312)) (node (lf 125906229469349) (lf 15235342531) (lf 139103322218653) (lf 3277089)) (node (lf 3154468903) (lf 120410416439491) (lf 1013430876934635680) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 14027432133) (lf 7315693605)) (node (node (lf 100615985488019) (lf 119859250413626) (lf 100615985488019) (lf 100615985488019)) (lf 8120639529) (lf 12544200349672429731860) (lf 69826438324271)) (node (lf 12819112095) (lf 12819325111) (lf 52232909905947) (lf 140204310388959)) (node (lf 2751782921) (lf 954875284611965122) (lf 69825364418639) (lf 3359035))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 100949364644900102929465414) (lf 8120770601)) (node (node (lf 50031738724379) (lf 117661971955796) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115739) (lf 12617996333166656798742) (lf 130857723101360)) (node (lf 123156108132508) (lf 12819341497) (lf 68725987057755) (lf 3547567)) (node (lf 129204361732267) (lf 117661570228418) (lf 140202699612319) (lf 3162443))) (node (node (node (lf 14161191059) (lf 128654135607336) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608667668) (lf 14027448525) (lf 129207851638955)) (node (node (lf 2214830107) (lf 139652339056726) (lf 2214830107) (lf 2214830107)) (lf 846779546229620890) (lf 66526963769431) (lf 16712130775)) (node (lf 29140078370853) (lf 1597507) (lf 123709890977997) (lf 3277079)) (node (lf 11879686315) (lf 1663051) (lf 123710025179345) (lf 3359067))) (node (node (node (lf 117108525670547) (lf 139650057355316) (lf 117108525670547) (lf 117108525670547)) (lf 7010591510958326464662) (lf 5839151123) (lf 15906726061)) (node (node (lf 14832345237) (lf 136354743648356) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 119311441764553) (lf 68726792364093)) (node (lf 1026919682362613922) (lf 1613893) (lf 8265136760400524181660) (lf 3162411)) (node (lf 7449468967) (lf 981897982156300482) (lf 6778806307) (lf 3309929)))) (node (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (lf 1450159) (lf 15906480325) (lf 130307497681093)) (node (node (lf 117658348609682) (lf 128655343566906) (lf 117658348609682) (lf 117658348609682)) (lf 12416639145) (lf 121510599237781) (lf 16040943791)) (node (lf 14966579355) (lf 12819292335) (lf 122610379350219) (lf 140203706269886)) (node (lf 828759099802173604) (lf 1630279) (lf 123710025195727) (lf 3277117))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 16040730831) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 1736788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559979) (lf 122609976631447) (lf 811091)) (node (lf 87650737709102135901454371) (lf 12819308705) (lf 68725718605901) (lf 3195149)) (node (lf 102816082649251) (lf 4899528713) (lf 8265145767599913156766) (lf 3342673))) (node (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 101716973625493) (lf 123709085556937) (lf 1062978719843958954)) (node (node (lf 4093911069) (lf 128657491050586) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 8120901719) (lf 16577650871)) (node (lf 95119098552483) (lf 6644359235) (lf 139103053766869) (lf 3490073)) (node (lf 11879686309) (lf 58829979607107) (lf 123709890961569) (lf 3178845))) (node (node (node (lf 116558702747794) (lf 117659958689846) (lf 116558702747794) (lf 116558702747794)) (lf 9076653869361651826838) (lf 14430150867) (lf 139104127639757)) (node (node (lf 2214846491) (lf 2031736) (lf 2214846491) (lf 2214846491)) (lf 12685058205) (lf 136903762043081) (lf 1711436585126035516)) (node (lf 30239321546787) (lf 55531042086981) (lf 9298167940976408625308) (lf 3440943)) (node (lf 11879702695) (lf 5167996997) (lf 15772459235) (lf 3309933)))) (node (node (node (node (lf 147339658756124) (lf 3375485) (lf 147339658756124) (lf 147339658756124)) (lf 1450153) (lf 5436465223) (lf 129757741859012)) (node (node (lf 3825393685) (lf 116561655005256) (lf 3825393685) (lf 3825393685)) (lf 16711622837) (lf 990910679573217428) (lf 140203773485231)) (node (lf 8191210140627843104918) (lf 17114325151) (lf 999920078253867210) (lf 3195139)) (node (lf 1400875) (lf 1468216364308684866) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 12282388627) (lf 14966972615) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 9076770979996205891734) (lf 2023651)) (node (lf 11476983971) (lf 12685025441) (lf 53332555767837) (lf 3326221)) (node (lf 837765199746654370) (lf 114912455614661) (lf 1843297) (lf 3424597))) (node (node (node (lf 3556941843) (lf 117659824472116) (lf 3556941843) (lf 3556941843)) (lf 828761849185206420) (lf 1008921229322191048) (lf 68726792478797)) (node (node (lf 10805813403) (lf 125359358771296) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 66526426865737) (lf 206716306915384)) (node (lf 125905692565667) (lf 13624713411) (lf 123709890928845) (lf 3244315)) (node (lf 15906218149) (lf 129206509478091) (lf 8302034753247350751392) (lf 3342687))) (node (node (node (lf 3691175955) (lf 1490998) (lf 3691175955) (lf 3691175955)) (lf 3825655861) (lf 14698602707) (lf 15906676909)) (node (node (lf 2080595991) (lf 138554169589866) (lf 2080595991) (lf 2080595991)) (lf 9298010295745849426076) (lf 136904298930377) (lf 139104060407996)) (node (lf 100617059377319) (lf 125907571876035) (lf 69825498701911) (lf 3424565)) (node (lf 12819226795) (lf 7315529805) (lf 15772442787) (lf 3309935))))) (node (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 13758980293) (lf 59930162520133)) (node (node (lf 47832446984211) (lf 109963645616186) (lf 47832446984211) (lf 47832446984211)) (lf 3825639465) (lf 1744981) (lf 9298226494919463764140)) (node (lf 6375858207) (lf 69823216672815) (lf 1794139) (lf 210015244632126)) (node (lf 100067236438178) (lf 125907840344261) (lf 52232909938719) (lf 3424567))) (node (node (node (lf 385055) (lf 3506557) (lf 385055) (lf 385055)) (lf 3557187603) (lf 6375989319) (lf 8121000009)) (node (node (lf 10330573028833030750216) (lf 136352864600136) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 34638710399003) (lf 12617996333166656897094) (lf 15906513073)) (node (lf 10805829789) (lf 140200551866527) (lf 1810525) (lf 3416479)) (node (lf 10994736874783114616866) (lf 113263121064130) (lf 140202699612375) (lf 3162439))) (node (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782356) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 128657222615126) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 66526426882133) (lf 1728691)) (node (lf 1351717) (lf 104466222547104) (lf 105180088500219139439820828) (lf 3293455)) (node (lf 7315234859) (lf 972888033719779464) (lf 12986944728738332016672) (lf 3424599))) (node (node (node (lf 5704687637) (lf 128654940913716) (lf 5704687637) (lf 5704687637)) (lf 11437260579666835947558) (lf 5704933395) (lf 15906726117)) (node (node (lf 12684894365) (lf 139653010145376) (lf 12684894365) (lf 12684894365)) (lf 12685107357) (lf 8120967257) (lf 136905708208312)) (node (lf 125906229502117) (lf 14161633475) (lf 139103053717709) (lf 3522851)) (node (lf 4228243499) (lf 129206509461699) (lf 1859683) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (lf 11879702701) (lf 14832771277) (lf 6778560549)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (lf 12416639157) (lf 12544182333624451366932) (lf 1648378493627121710)) (node (lf 14966595743) (lf 12819325103) (lf 12765570287955625001034) (lf 140204243271902)) (node (lf 2751766537) (lf 1026932878649893058) (lf 69825364418591) (lf 3391803))) (node (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 14027448523) (lf 197920146882632)) (node (node (lf 50031738740763) (lf 119860995244116) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 130857723101360)) (node (lf 1335331) (lf 12819341489) (lf 53332555816989) (lf 3383707)) (node (lf 102815948431523) (lf 1646665) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 123709085573321) (lf 1071986469458690250)) (node (node (lf 1946378261) (lf 123159932829786) (lf 1946378261) (lf 1946378261)) (lf 855786745484361882) (lf 6510288983) (lf 16712130743)) (node (lf 55528894308389) (lf 5033730115) (lf 139103322218715) (lf 3375385)) (node (lf 11611234469) (lf 58829040083011) (lf 123710025179297) (lf 3391835))) (node (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 9076653869361651925158) (lf 6107586627) (lf 139104127639781)) (node (node (lf 14832607389) (lf 138553766936676) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 136903762043093) (lf 208915598770268)) (node (lf 1026919682631049378) (lf 46734412128323) (lf 9298167940976811344028) (lf 3195179)) (node (lf 7449600047) (lf 1053955576194228418) (lf 7181459523) (lf 3359083)))) (node (node (node (node (lf 145140367032329) (lf 3539321) (lf 145140367032329) (lf 145140367032329)) (lf 11879686313) (lf 15906611405) (lf 130307497681061)) (node (node (lf 117659959222418) (lf 136351925076026) (lf 117659959222418) (lf 117659959222418)) (lf 16711622839) (lf 119311307415701) (lf 17114718415)) (node (lf 12819095703) (lf 12819292319) (lf 122610379350171) (lf 1148553160883421374)) (node (lf 792726454291169416) (lf 43435608825923) (lf 140202833862875) (lf 3162431))) (node (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 13893198023) (lf 59930564976683)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 9076798002144061571270) (lf 811059)) (node (lf 11208532131) (lf 12819243169) (lf 68725718605853) (lf 3244301)) (node (lf 129204361715875) (lf 5436416069) (lf 9371954918371161194654) (lf 3277139))) (node (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 14027432137) (lf 1071985919098699946)) (node (node (lf 4093878293) (lf 136354072559706) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 53332287332425) (lf 1144050661371592886)) (node (lf 99517145063587) (lf 5570650179) (lf 121510733455517) (lf 3522841)) (node (lf 12685025453) (lf 12175256455500821782594) (lf 123709890896033) (lf 3277149))) (node (node (node (lf 116560313360530) (lf 119858981978166) (lf 116560313360530) (lf 116560313360530)) (lf 9076653868811560468630) (lf 14698586323) (lf 139104127639725)) (node (node (lf 2214846487) (lf 2064508) (lf 2214846487) (lf 2214846487)) (lf 16980091061) (lf 123709622493385) (lf 16980476124)) (node (lf 1324083581899038754) (lf 11953868503918762827842) (lf 1826911) (lf 3457327)) (node (lf 12819243183) (lf 6241755211) (lf 15369789635) (lf 3342701)))) (node (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 1466419) (lf 6376005711) (lf 129757741858980)) (node (node (lf 3825475607) (lf 117661166649416) (lf 3825475607) (lf 3825475607)) (lf 136901614280873) (lf 972894631594852500) (lf 1144045712696787118)) (node (lf 1318945) (lf 105015911309487) (lf 999920078253867162) (lf 3219847)) (node (lf 58827831877675) (lf 113812943986883) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 3422740499) (lf 109962437656616) (lf 3422740499) (lf 3422740499)) (lf 12550824099) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 9076798002144061472918) (lf 2023635)) (node (lf 12013854883) (lf 12416589985) (lf 68725987057741) (lf 3162383)) (node (lf 1053937981860438178) (lf 119310502125765) (lf 53332690051105) (lf 3490133))) (node (node (node (lf 5704425491) (lf 119858847760436) (lf 5704425491) (lf 5704425491)) (lf 846776247694688404) (lf 1728595) (lf 68726792478765)) (node (node (lf 10537361557) (lf 1835104) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 5973385289) (lf 136905775325369)) (node (lf 125906229436579) (lf 14161584323) (lf 139103322218709) (lf 3277083)) (node (lf 15906349229) (lf 120410282221763) (lf 1013431976714764448) (lf 3375457))) (node (node (node (lf 5838659603) (lf 128655075131446) (lf 5838659603) (lf 5838659603)) (lf 66524279136309) (lf 14430134467) (lf 16980484301)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 1008925627905638600) (lf 139104060407996)) (node (lf 100617059360931) (lf 117111747289283) (lf 53332690001951) (lf 3506485)) (node (lf 16040452267) (lf 6241755205) (lf 1053967672365564066) (lf 3482023))))) (node (node (node (node (node (lf 141841429446674) (lf 3539315) (lf 141841429446674) (lf 141841429446674)) (lf 1450033) (lf 14832738507) (lf 59930162520101)) (node (node (lf 47832447049751) (lf 116560715481146) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 51132995624981) (lf 1957999)) (node (lf 10805829787) (lf 69823216672799) (lf 51133398278219) (lf 210015244501054)) (node (lf 1384489) (lf 125908377215173) (lf 69825364451407) (lf 3506487))) (node (node (node (lf 647199) (lf 3539325) (lf 647199) (lf 647199)) (lf 3959873587) (lf 7449731143) (lf 8120999977)) (node (node (lf 10330573028833030733832) (lf 138551887888456) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 33539064487963) (lf 12617996333166656897046) (lf 15973843152)) (node (lf 15100813471) (lf 140200551833775) (lf 53332555817045) (lf 3449251)) (node (lf 96218878664867) (lf 117661167575234) (lf 122610245099679) (lf 3342663))) (node (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 53331750395977) (lf 131407411962027)) (node (node (lf 837756402579759250) (lf 136353804124246) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 5973401685) (lf 135255098540210)) (node (lf 29139809902627) (lf 104465954111648) (lf 105181121531399715726917660) (lf 3326223)) (node (lf 7315234853) (lf 972891882211819656) (lf 12986944727638820388896) (lf 3490135))) (node (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579666835947542) (lf 6107619411) (lf 16980484331)) (node (node (lf 14832378013) (lf 1867876) (lf 14832378013) (lf 14832378013)) (lf 16980091067) (lf 8120901705) (lf 16711876792)) (node (lf 810742502202319010) (lf 15235375299) (lf 139103053717661) (lf 3227941)) (node (lf 7449468971) (lf 129207314800843) (lf 7181475939) (lf 3260771)))) (node (node (node (node (lf 13020446866) (lf 3424633) (lf 13020446866) (lf 13020446866)) (lf 11879702697) (lf 15906513101) (lf 59930162274341)) (node (node (lf 118209782210711) (lf 125356808634426) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 12544200349672429617172) (lf 17114718443)) (node (lf 10671579287) (lf 12819325087) (lf 12765570287955625000986) (lf 140204243271870)) (node (lf 97318121824421) (lf 1026937276964839618) (lf 105784551419033653416149022) (lf 3440955))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 12282405043) (lf 14027448519) (lf 1925227)) (node (node (lf 50031738707987) (lf 123159530176596) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051482) (lf 122610110881943) (lf 15973613744)) (node (lf 2885984291) (lf 12819341473) (lf 68725718605909) (lf 3227913)) (node (lf 129204227498147) (lf 44535120453701) (lf 140202699579551) (lf 3457359))) (node (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (lf 103916265447589) (lf 14027448521) (lf 1071986469458690218)) (node (node (lf 4093878299) (lf 125358956118106) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 66526426882121) (lf 17114783959)) (node (lf 55528894341157) (lf 5033746499) (lf 123709890977949) (lf 3408153)) (node (lf 12684992683) (lf 58829979623499) (lf 123710025113761) (lf 3440987))) (node (node (node (lf 117110136348821) (lf 109963377180726) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651925142) (lf 6107586579) (lf 130307900350669)) (node (node (lf 8117414157133615939732) (lf 139653278580836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 123709622509769) (lf 208915598770236)) (node (lf 1368103) (lf 55531042021443) (lf 9298167940976811278492) (lf 3244331)) (node (lf 91277957943850287122169894) (lf 1679437) (lf 7181459491) (lf 3391851)))) (node (node (node (node (lf 1376393) (lf 3187075) (lf 1376393) (lf 1376393)) (lf 11879686313) (lf 8707854109071898132676) (lf 125909316706469)) (node (node (lf 117659959279767) (lf 138550948364346) (lf 117659959279767) (lf 117659959279767)) (lf 136901614297257) (lf 121510330671253) (lf 17114718383)) (node (lf 14966579351) (lf 17114325175) (lf 121510733373595) (lf 3162371)) (node (lf 828759099802173576) (lf 47833655337027) (lf 123710025195679) (lf 3211583))) (node (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 14966972619) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 8191327264458147414166) (lf 679987)) (node (lf 11476967587) (lf 12685090993) (lf 53332555767885) (lf 3260685)) (node (lf 129205167055019) (lf 44535120437257) (lf 9371954918371161129118) (lf 3375445))) (node (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 15101206733) (lf 1941613)) (node (node (lf 6241361941) (lf 138553095848026) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 66526963769429) (lf 2039929)) (node (lf 125905424130211) (lf 6644392003) (lf 139103053766861) (lf 3162395)) (node (lf 15906250925) (lf 113813212455107) (lf 123709622460577) (lf 3342685))) (node (node (node (lf 116560313417877) (lf 123157516910646) (lf 116560313417877) (lf 116560313417877)) (lf 1515577) (lf 14295916739) (lf 16980484325)) (node (node (lf 4228128799) (lf 2080894) (lf 4228128799) (lf 4228128799)) (lf 16980091053) (lf 136904298930389) (lf 16980476092)) (node (lf 96218610196643) (lf 11953940561512800755778) (lf 53332690034775) (lf 3375413)) (node (lf 16040468655) (lf 7315497035) (lf 15369789603) (lf 3211631)))) (node (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 3691421747) (lf 7449747535) (lf 125909249589412)) (node (node (lf 10330573015638220111880) (lf 123158724870216) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 16711622825) (lf 990909030104334484) (lf 16040960209)) (node (lf 6509830175) (lf 105015911309471) (lf 999920078253801626) (lf 3227907)) (node (lf 58827831894059) (lf 118210990497987) (lf 140202833862863) (lf 3178821))) (node (node (node (lf 5570224147) (lf 116559507521576) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 9076798001593970114710) (lf 2023603)) (node (lf 15235080355) (lf 855787295642878112) (lf 68725987057693) (lf 3211535)) (node (lf 1053944579064430763) (lf 119311039013061) (lf 53332555735073) (lf 3539285))) (node (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 5839167571) (lf 68726792429645)) (node (node (lf 12684861595) (lf 128657893703776) (lf 12684861595) (lf 12684861595)) (lf 11658617006051033448476) (lf 8120901717) (lf 16712122584)) (node (lf 99517413531813) (lf 15235326147) (lf 123709890928797) (lf 3178785)) (node (lf 8707709976289488486564) (lf 129206375243971) (lf 1013431976714698912) (lf 3408225))) (node (node (node (lf 3691241495) (lf 136351656640566) (lf 3691241495) (lf 3691241495)) (lf 3825655849) (lf 14430134419) (lf 16980484269)) (node (node (lf 6375596059) (lf 138555109113976) (lf 6375596059) (lf 6375596059)) (lf 69823216705591) (lf 1117015867454570708) (lf 2089087)) (node (lf 95668787273890) (lf 125907840311491) (lf 69825498701903) (lf 3522869)) (node (lf 12819226791) (lf 7315497029) (lf 1876069) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88412147bb90221eea555c2370d8d1d4640887508f5320443d447898f3a1e22029c053018d2aa611786c6954f0d6c30d4a2394461222552c4730969261e3de898704892a8e367870c8e831d040144aa18cee1bda4f8c9f10b851f8e3f287e2953f0e0430d4a9d8d8a0fa449282c30a452a6e23387c093bb1b244ee4a9985aa1bc254bc64d0d860b1a392c725103a1bb254ac6cb13652a263658a88952728743784a918dda28743814a8f8152143a546c06d04b92a2e3678a8989da1b7a543c64705991b9636584f30dc92a160328246950720bc3c2c8110f092a0603287b98f72122a53fc7c70fca1e1a2fec009001617f2407c7c3103e2002393c727101d29f616786f094f71b2436f47c18106129a396c7b701061cb43e084a694e729cc1224a7986e2122253bc6870d5529d622f848894e7285c3bb4a718906031a537c29d0dc129b622f848a823f047c2e2497d8d9e25f2535c5fd0d8d29a62bd87028f0311a438b474d8f0220ac3a64a678cb21bba532c2270d710ec625483b101451c6e40c871a924f249c0144a638c7e18ec1fb83d494c3018412249c980ca2722398c7310035297e2ba85de94bb18342464a5b93721b6a489c913101d296622f8a5780ca122a38cc2890db51c5e38c871694ab0bf4167834494a7196437649c588f627123fdc0290d1a1d143ec87fa833b06740d0850f0a1a02ac05783d387a60f3c49147ab902e1eaa528c35b080a0e3a527c4750a3926ee526898f0cfa26ea526c6f90dee159c4fd49fd88ae27f2525c04f0121263e17c898e9493103c205861a948f11ec239857093830a4c13646819382158434086f49383270437a86f70ac6263a522c70d0e220c6c4ac4a41882a008c2b18684947b10441c74683947a1a043418a40948728f433f867d148324bc0118a3f85f21be251ec6f50dee0bdc49740a7850a004c0534a3b914618a4424492f8ab224ba51cc439085a1aba51bc695089e1aba51ac3170e2128ce2cc85d893cf039c20a89e69463086c1a04a2f86f6187a516c201032d28ae35881f70d4d28a60ed8022944f195c30d4a2585fe27ca511c985101928860ec8022943f1bb450ec97f1035286e3478950943320443e24a1790561f023ccc02906121d0c3fc879892e711644b94a158be61b1a20fc5f30cca187220ec41d083d269614c89a494270a644d14a1184620b8412b47db8532086c19f47478fb61c8e01487230e8d283e16a82ae941b1b0c3274a0b8d6e1232504c21f048d281e2ba8706940b0d641d24a038cf2008a500c3870c3527fe33e86b093fb19e435849fb8cfa279a4fcc6d1062e269a488c9110ef527de48887ba939f0c2c4e749f5846e0c8416349f38af61c1a4f8c97f0fb9265e38789970e2127be13b86e093db07fc01847278e4e1f824f5c57f0b8a107e20f87028ef3207c3bc496f8d9625ba4f4c45904361aba3f4c81f0fd1279e33f802293cb0a7c37247538fca1d4a4b0c6cb12c1278e1c3861e93c30e0c24c49df8e4e203a3abc8170ead277626086de88531c1c214870493b708c416349d9805202cc39f875990321d624eac23713a9275e27c86e493ab0b9c16349d3894a109c38149d19016160c414c72d10521c1a4e7c23704dd27360b1861c93970e2401149c988be1232148c6cd045e0a4413749c78d721ddc41587fe938b168c1f3852293870df424c49c18d06008a4dfc7770e5a20a438149bd84360d124ddc5650de926e640689b7903e20724dac4f10dbd26ce27686e293631b2c37049af8622246a4d6c4f113571b2c36f49a98af21c1a4d3c22f051a09ba4d2c21b068d268e10d83488eff11d43bf49a1852e267e36686e0933b1cb441487048eff152428e472b8e561dfa4cdc29f0436065a4ccc29f0dc1265e2d789938d2e00c23dcc9930f7126563bc89938e4a264640686da931f0bdc011498d93021b6a394c7290f79262e12389898f7a261e3f2877c930b207c3dc49838532058c0c94981901625fe415882892fb169425f497b8a561bc24bbc6cd12ed25e627b86de92ef0a543704975855a1e2e396878a92e70e1c1e4497189f21b7a4b7c4f30dbd25b63e28811105d25ae14d86e092d311cc27584ba929325243bc496785ea1bda4b2c22105aa090a4b1c4610d71253e203894e92c311cc27684b892bf0d341f983d506ee1eac40b879e92bb187c30e84130cf6008a4adc61f0c3a104c1c54959887a254a4abc1b90ca925562f386590c711fb641587ec92a7080c01849518d921c324a7c4090de925362fb86c692971a543864949903e20324a3c06510bd251602c848a9287013c363494180ca091249fc2c70232147249ec0c50a3924ee18782c69273020c133493192621f0249bc4150c9924d63928779048924ce35d864c92631cb43db4921800e053c490492f8aae008a496c2ef0ce524ae327865503ba24a62048022924f1cfc38ec01b0e3a1cca38bc717000d24962fc83e90ca5248e003892180361c5c40b8730923f202c33ac82b0f0119ce33a8673004524761f385a90a35246e11882e1058d246617f8704922f001c014871b10321cfa48ac73f0051244e37689118e4e2082487c35f06b61932486c47d08fe003a485c90b117e138444e490b8996133c44f49099182132c46d4907920e242445584cb115d242626b84c5117d241e45b88c709862382482c0dd0045) (q (ReplayFast.packedGroup 6 0x1224287850d06e20dbc05680af0f4e12943b988330e0e1c0c18082ab084624543da85eb0e351e9e5b787b504561e9a5b7c5eb0f4d267e42c885f10b6130c23085270f861f7c41684a70b86207c03c811d16de214a3d2c22116921e9445d88b1107e22bc45588b9099a22b4233899f0f5e1ed42f485eb0bce22d458e85250a1e143405680af0e362d94252877310661c1c3818301084624525b2c6290f4d2c7637a86f905f219ca4cfc8ad08ce1f0c41684a5094e207c1c98079163a21c23d2cb49133e236c47788c1119e149c2618b6516e11e7e210839b86ee1e7c3d2839a96e320b440f8b6992ee21e24cfc99f16d221225b7c6cd052a0d1c135826f03e608e40bf4b6996d2131c26c88be96db207c5b5c7b510592da65a488c316ce237258ec6cd052a09bc36186c5047208ec0078b69131e1be458e834296d3253c1b4841308221bd25b3c4610a4e2d9c3e187df094a1704142841b029a11845b485e90bd6001c3db87bf0f3a1cac287850d155a02ac05783f116a5001e2f585e9091229b41b8805f000d2da623082210eca1ca452c4b678a4e2d964c28a588f4f1084003c39b000e1e9a4cfcb4911b2233442188bd16ca09dc13c899f10e92d9622f814d09862d84416881f16c725dc43a4b61844226143bc87b5048e2ab42f485eb00ce017c16887170e622d7e29b837309112d764798b5b91ce2d66313884896af189c4204b5591a2230c2bb88dc96a70b444914b518eb224525a7c2f913f52d3624585c30132129a5a5c467094d2d265a48b4b119a160c45f4b4b8af215ec45e4b4991ca232c2bb88d8968f238429588d4925706e449549098db624243138845099621025a2c3bf0d552d0e03782f304b112ae04184aa85170a0c14588389683239429588d8967f04340954b3d9406008c1c48620967706e4589864e96732c4c3264b37805e10dc32a87cd03752cd621d843706d1275608b80969057044c063481f85fe1c1a40cc02b0b7116d62fd82330d8d16c62da802d0b61205e23b85f90d8d2026404881189ce139444f480991c2138c45247e78ff21f9a403c4e511b5201646d852b119d200e43c87e510a5200604188748ff3139426988be8f8f1f1c3fc86ec8fff127407584988a27154428947fd811a09ba3fcc6ef05aa217c295885c8fcf238426688c68f9704dc3e547e5829a2592289c5130aaa1f3401147d984b609640ec81688fa311d41f483e10a260e3424c47c78f8e1bb23e6c64d03a219523e5c1cd02cd1f1e446852b11151e6e18589d480371e6c00d40078f36001a014c7d9005117c63fc85f08e6f1fe439b47218ff21c8238fc8090e3d1d9e40487668e9320243a4472f90121cba3d6c8190f591db640c876c8f2b205c3ca476b902e1daa3a2c8110e891ed640f88008f5f207c3e6478d903e1e323a1c82b0e851e7641587ca82671e7409947918f3a1e423aac79d0ea91dd63f287d08ee71f943e3442b8ffa10aa0f7c7fd03dd1ae640386b88ecb201435c474590061ae23a1c7ff0d7117c63f385f088e31ed4238442b8f5e10aa0f7c77503dd1cee3b981ee82671d9409940298e8a00a239bc7430051006e39d801a8e6b1cd400d47218e6e006a003c721000d1c7e38f800692af17ec4ab4b3385362842573c29915cd28d63688a34956710145594b3182aa057c0de4b2f8032065c0cc813503092cb614188709657199c37b4b2985ce2c9e4f38348964b0f9c3264b23887e10c43574b218d5210cc3584b1f84f624e23f8c7fd0fe1207640e86da963b039c2b54b1b931a29a23bdc8110ef51fbe40f87ee960b036c1a1473f8d921c3a399cb090d1200a439f88190e662c1432e865b00352c661bd8368903b20744064b1782260b1a58ac4671155028602d80a093cf1bdc4f386f8962719a43358022962306c4162473d8e7a00a2587c1d103792c36367859b0e212c2e08e85c6961314fc583c2dd0de12c1637786ed05ba0b6c29e801a960707b40f5826496030c1c57fc5810e0d018603082dd0489035e06b82448e73006c3ec873895fb14ac4564afb8bae1ac2207c6a9081e1aba57cc10d068d2bde09483448e371c6c0034a0d941a0b123d0c8090f412bd617386f68f8b20443e284a6827b04f409d82c495e71b0c2f985f7037a0b12578c52b0dd9207640f881d0ddd2bbe0fc82cc95db06e416244b78d7a12da575c39f09752ba61bd861a95cf058c5084ae585c20d0a571c39f09692b862d2871495bf041c06d812a95bb049c061811a95b7134c4554ad988ce22b256bc4590d5d2b561c2861a92570b3416280df1255280e33d8a028f4b205c3d24ad3844e0bfc15742738a36077406f894f004509ae13986bf04d52b4641087e10a7e1bc406985c2959f0c1c2c68706959b07f40de4acb8ace15940114ac98ac2158c0114ac7898629d255fc25b04ae03a40394abb881e116a4cbc6cb157e265c3658abf12de2b1c34b81f51546166c55d480190021ae2563c6cb157e2b1618d80309587055c30e49639476239a3dec7bd12c61f944024ac18d2e0c8c3874abf8b5a252a55ec2110d2e1aba442c887110a22344458a7989aa118453c4abb8d521abc33e845a9573088410f886c956f11cc276849a956b103437a43658a3a147c1b283ec94cb179c478480f94ca203c3e0473d902e1cf2559c35b07d92ac607489fa955f1ae440784a4955b) (ReplayFast.packedGroup 6 0x203440589850ef225fc3cf89150e822d4c5ab8a570a7614dc38e4b57850e14a6110852896a722b4143822108c6119438f814715090a9642482871166135c36d880b12fe23441528706933f2d4c4cf8b568f3f0c0438286870d161e7c4694b5791a21c1c5ab82a5116d2d5e3838b57054b149c2308221050a019452b87b70f7e1e74395850f054a09125b0c14d16b30a144c5c0651316295a5abc81f10e325dc4384b5396a623425aac46308ca1c5a5a9c82f0f7622cc5a6c461155f149c52b4a8193be1c6252bc4d914ad11be237871e93bb189c31588a0933f15e446849818bda11b43da4909823a0d12445c8f310ca2122427c61f0c36076c0b348479492116a294c2d10296090a065c29510dd001e5a480070bfe0fe406588b911ae238c43488c9109e240c22f8527098608841d7881f110225dc42388fe875f130c22f882f10661eec50c83af0e890fce4bb8880819717fc5a48529120e032c48088e510a2232c45d88d907e621aa065c529120e032c45588c7108222f442d88bf08c2149c423c2871501032e4318b490a52241c46888dd044217fc4238467105e20cc3dd8a1913be1d143f184a511161b6c14380cb107d222e06588b690cb0a1c36d48478e061a1c47988b310920a1c29386770d4e1b6c22188130fc61702065c52701951e7e2f9866d0c9a1bd437b894f0f3d14a647b88c3169214a442c885f10ba117c2618527108e20bc41987bb14321f8c5a6484b8132170a423c81f12ee214a294c5290fbb22cc26188dc8a53234429488dc8f4f25dc43b479f81da15aa294cb490a521dcc419873a8a53119c2ff84a5044222cc29385290e77207c391c97710f514b64b687028a5320bc41987bb0e8a1f8c06543f9937623d21cdc2ff04cd08b614a86e684130e1c454419f88ee0e041b4417188ce2342003c8e70b620a8c0038b4902e2067c46b88e310d223fc464884f1206119c2658207029a08220cfc19f16ae231a0cfc39b033e08b41fc441b86060c04493422d909208842338743101623cc103c2871211067e0cf8b490bce211c103842111a5081e2f382070842212a104c80d10161de43d78a1712fe1294253879f0e0d081e2f38209050e132c4848981040d082621088f8840f05342f386b308421c1c47c82871212203440587790f5e285c252879f094d067e1108845119a238423382871212108440688df0bce1ed20b8cb49118623440cf817083df089c5b5419f899a23720b8c8dd02e223d417e8467083621ac41b89f3040e20bc4168831106628643a287af0fc61294253821d0456089c116885303de14342e0850f07e202ac0cf41ef8a5a14a40cfc6cd00f2108414a88650dc609c427c816f0102215c1cb83990e3e1d0439a82090d16067c0f7441b85fa119c110841b0f6a20b438388f6883721242f38847029a17ac2f482fd08ce27cc417888b0ef628642968529133e129a0b8c17110c50d3e03c826e840f179c2108864833b02bc491417182e226ec42741718442119c3d3872302e2240c4f9882f11161d120b8c22108ce27743a187650f6a1d1455787dd0ee61dd43c1882d0f1e17042e184a70a1e1434383841b07e2047407a80ab015e0d3c423819d055a0b3c1688343068a1cc413b8295040e1cf438b8883160605c439d49dd8bce222c3838846911717ac2f48467105e20b450c87af094a143c28680af16c91c8e11084670e461d943da8773105a1c1c44547238a4a1c8c47a499f850a01f45a98aac8e47179c423814d13e620bc3bd86f9059e1c8a3d3c14d0442119c3d387430eca1ed455787770ee61dd441684a70f3e222e2338977110b1f04441479f82020c0438184270e7a1e7c29685290e620b4439147a78f4e23d23cfc79f0a1d211e21088fc8f4f179c21088f08f3f0a94391c2851559108658e85670aca02b63398035931e1bda003c0ad05fa001c4488b5500690fe6421862711a900d601a890706e222c4475884711b6218446088cf07e70a1c110845f0a4e1b6c406880b102626143da8a17075f1f8c25280cb819617021cdc8370c4e219a1b8cb5911e500d64ee803511cd032e1a9841b09120ebc1fc839a806b22cc46188d111ba218c5b38848800f001c5a4888d110e226444788551116222429384c30e0e032c230882f130a1ebc50c8885158e29b4287850d075a0dbc033805f0e45001e4598b491186117c00388d9119a233c421885d0e0e130c0a6882d050a2d82003c45f000e236c43088ef0a4e130c1108707105e20b441987bb14321d143d787e3091212941a9850d0b820fcc1d7879e800f131c22f800710d6217c3838527105e20b43dd8a190f5e122453684a5094e14341b8836f006a1e9a003c0070e0e23945b38850800f088422f882f105a1eec50c87450f5e129446e85270a1a108400340ad96ba02b43d2c6c90e2102b65a480ad111a221c44c888f10aa222c444852708c2130c06589850f5e22142448a6d0a1e14341d6836f00ce017c3918773142e20cc3ee87070e06170c07b842303da2d440584723894a129c5b780fb0f6a02c4111871f0eb5032e443888d0986222c23085270f861f7c41684a5094e17042e187070e06106c07a81ed0e461cdc3d9875d0196143c3e787bb110a12241d683730891032e07a803b019602c2056cb490f4a21ac42c885f10c2217442d852708c2130c4cf89850f5e))) (q (ReplayFast.packedGroup 6 0x1dec4ef82450db6016426084e10412127204fc62711de22ec54c8525013e1cac40a86db098213844e988a8813f0b5445d862711de08841228059093e0e1c5b5408981122372001c5450e421f52000c40104420b542a287d30fae1f543ab801b0a52071432e8777056202cc0008003008617c43a14089813e001c0448849050a22cc23a8505088a16f4050c44504420b5454c86ef0a4a14f4050862d0e0e20bc41688330ea21dec3c687e3048a0abc02c849b09821c743d387b1004e03ec07984468c5b0e54222c22105aa11122dfc4e50e3116f640d897f079a1c1a223c5c5014a004c22444459612208440d877b0f16262a215cb09122201821e6c57f0b02088416a83951042206c3bd878b12fe091415782ad0e0a016c3cf43958afe160411082d515321bbc29e80a10e3a1ce448a87f3072a1c14417882d0ef61e343d382ae872b088416a868b03ce0ab4331878f0ef61f92050c2210eb1022600382ff011220e4050897710990286282828906020c0c11082d509ca1b6c406880b102626dc3bc878d12fe1d4c54c8b090dde2ab4122853d038e016c05087210e621ce4381875d0ed61fcc39980b30cc60ac40a481a48113001c04f8285072a0f340444351899a138c1a843cd8982133427182ff06a321ec36688c30dc625bc06540898a0a16f4014c2d504421dec122805b00c22ab40a387e50a521b5c18083030112208c40d88250fe21e2c4bf87e306a21c0c01487a70e620ac43b584450e7900a618083030a7a10742e08029088e1fac316435186020c0c11082d50afe1c043a089150e3e1c743b683cd0cb617b431c408985aa08843bd824500b601843f28529155a0c0417f830315321bbc29e87a70e621ce44d5873d0fe615fc04482b10f2220d438187330cc502263bd80610a7a1cc439e857f0ed61c843a581470ea21cec0d287450e6618d423483510e060224418842b0b7e0634052473b8c6606922dec5050f1e208441783b90efa1d4c54c853d05aa1bbc58485050e76028618082ff060608842bf857b0b7a1cdc48a875d0e961c740e282b101662ddc05043b990422a021cac2d504420ee4410877b048a01643f288250fc6206c4bf878b10461fc44ef87a9072a13945c24b87870e188a5c2c4c1116e23ac23a888b893a0e1c40444458d1206921cac22100c21b6c16a8aad028e1f9411082450a52141422285250a7a0e52222c3010606088416a841d00521d0448a87eb0e3a1db432d84450b82111c31644458e02016c38f85ed079a18e21dcc22105aa2a6458485250a7a222c3bd87a913be091402c83950982139445b847509350e56110852905aa091402c871d0fca0c0418186db116e23ac23a8915093e0dac1c388a5088a016c00989ab072a0ee25c1c77d0ea6028a445c88b09ca23ca445c50515021cac40a888a96af08e411d800e950320bc3c78a990a7a2c24180830304420b5455685290f4e051c38e8739056224543b8857f034a1ccc38149d3870e12624d5caad0a5225d60a38922907b0e0424c47a7844214a41228721006e1d740594005800200142384749932a2d5a04fc007013e23945bf8850813f001c04f874911b91b9611082d50e6e1cf43ae86e515321bbc2a085430e621d6629481c512ea1dda372c2211042206c3bd878b0dca0aba3a4c4d90a722a6440d897f0e0e15fc2c0870505aa08843c582ad03ce0abc410877b0f7614141db8737122a1d7405980670492122c0978b788dcb08844d5824500be02ca1dbc46500be122a1b6c539153220843dd88250fc6206c4bf877b04420b5455689ab0a5209140a3805f06d9027e00382ff1502027c3d341218b16274a04fc30105fe0c0c28282d50a722a64410881b104a1eec3a8877b0f1625fc3f18b7f09b220e414a8221083a24543a087590e92019452b8249091e29b42328b791082022409782b101661b94090883d0b8e0edc04f4a8197062114426853909ae2a64540882097072dfc46e4b81850e088416a880d101626dc3bc878d15321bbc5ab8aad13560914200814700be121c39887350e3e1d0c3ab876b0bda02cc0d282b096ff0a145bec539153220843bd822105aa25021b6c36d083b15fc20e436d8e7a0db448a40af8aa61bd437c8475015e09ca1b6c73106da1c6a5bdc57b13b12de623184650e352dde01d808896eb04ec0dd4b738be618725b8c45f1195271e12385e7138d2dbe4c38a6c96d718ac454436d88c60db4244441d883a17025b3c4d70db52d962f388c496c3118c2f6874496a717ec0d7864e93b3117c25349ab84420b4c0338244933f04341a2498b848a0334157476d8eb21db40d282b1006e02ca057c2f9131e253c2098521015e127a4adc77b13be091436d80590982126a003c0070f7f290c47a479f83ce2762139c6f90dea09cc28e40ad963a155c2ac80ac87f319cc37b42a5886e2aca057c0471055001e43188dd07f2001c1528851117623642308527015e240414384d70db620344c28a56815f22ec293846110a20884365879f11de136414280651316295c05781450f6e1efc2ba87430eaa17944d584f31152004c05180790c3e256c23e8359097d02be2938461044213644c58a57028e052c3db89850f3a1d0c3ef850f0a1a170405580af06ae0fc4491479f84422d82152c3f91092267c14382a50af216042bf88ad11ae189c26b88cf0db6) (q (ReplayFast.packedGroup 6 0x219622c85e290a3131c52c483f926a1e0a418c2c7039e0b323e8c4750e8e15241cd851d0fa21482413c32105891e9e0a489208e030b6c33086ee8d0317ac11187b48c53291425a439785aa14bc122898909150cee087809083d3099c0f48268860311a41cb84a8838b016c1128244814f126c24e80ed139501f61c18700800301f400380a711e60b542608865101a26dc3778657101625fc0e285bb0c561164353868700021c0a053c629000e01f416a8301060608842dd8285002e1a043f980650c721ddc3be872b142e1d4c4138a99067614942978543114a235426e80a7023a048c2ee875f0aea164439e88c707321512340c8f30c56001c00b897311650cee16a800715321bbc2928657067518ae31588a28c53001c03e862913ba229c45246298d0218a42928821153118a6142877b0c511a0622c82d50bb215d434087770e5625fc41387030dde1a1c32b86a68d030a14314c7e511cd174e2288a3287e712ec21d8a04867711641e385e30d621a9c21e82f9824e02be109803080fb0bfc003807d015e0fca065c4f7045902be05782f905ee2b244fd86f4815f0bfc05782fd09f6032c2e986fc81972a844fd812906860a54065862910f102be17f822d10f501f6110800706761e9c167807d11fe0a1c41887f3117101f647982cf098208841438865101a1de41228065059e0a1c11084c110ca20343bc8243028e202c4bf8a170c4e0a8c34088b109d202bc46088cf10a201f438147a78f4e23d2418c4f510611e9e110883f11521e9c45b48a989ea157445286fd0cee229e31488ea8ba7174c1a282191591214645888cf09d220d62c188c086770884003883510a223fc3d382cf131e158422b867d0bb2178c2ba833b0d5a1a1c4df86388f4f01941428a430f4e235447c8461154223ac0a689c690a308841438851059e1fca445c4570bc521c633b86f490a323d441fc627107d210610c8344907f2a844734835906a23fc4dd88b6906b0bf40038627106a22e445886770d021bf45648219068a17543584835800e26ec31388ed002e25cc418c62b114d109e10c86ac80fb134c23384a7094a01f4213809e8fe7137c0328719129209123f5c4c513b1070e09781c3034904c609881508fab019405147d3808a01c22c3c0a50eaa1f22000c80d136e2a6416a86ef08021de414380d70f1a189c18183010836161c5c080008f8f1ca43b2474788ea152424d458f8e8e163a3d8c5ef0e3d1e9e58e85630f4d1ea6239849a8f4f2c741fc82f715911a0617c86808f3f0194246453f8a7e1e4616c86f08f1f0d6c3c5c40507191db61cd849e8eb317dc0ad861c8e5f1cbc39a474b8bca18723a4c46109111cee2f6871e8be30e5c2f8470188e613ac24c46e592222a6231cc285128118d648882448c5b0e1c24e45f188d212922f3c6cd10f516f614a89b28a8b117c2524529886a0fb21a9c3530a35111e332861a888b14e45b389b9153110ae3e5865287e323e42f388ea879b08e41dcc5fb0d8d0d4e089852080fb01f438d84690f6a0d4c252439b81ba011c038439581ba127a06bc22105a6035a1abc361086a0e921a8c147048d082611082d314c10716143874881430b5c37781c50559027e181830112290276113839a800f001c43140898e0e0c0418186f10dda170420e82d707f6249a014c40308b5001e0038089005221441428851013a22ec5a08a991042277c50c88d911ca027c48080a112ee220c1a884cd04110d465448a9b1195027e45d809f0db611cc26588ca813b2dfc47240298112001c014827706a22114421852b0af20db454c82ff1042209441c87bb14321f8c1ab883f0512213436686e3098213b42e18841013a2d2a1abc46114ad0d461428028840f26dc54c40fb8a722bf2014c0890442001c16a8029108a210c295857906da2a6418182ff0602208440d882510721dec50c89df0f3a25fc3f18aad048a1c0c103884d0d9a0a5407d883f0dc6130427685c3108202645a540fb88c2017c3a2850d026203ea103c545108900a601488dc81432a245a440298112001c014844506da02843bb872b12fe209c1ca870681430db4222835704420b541518aad0a52051c1e68707105e20b44db878d0f8e2a6405082af055a100422e87390f4e1d143b880250e7500a617f820700521cac4138a990a562d8a014c20706020bfc181822105aa2ab42948245028e00a42958a99103620943ce897f0fc610ac02d83f109820d42014c2ff10ea0ee436682950dc61304014420786020c0c1ab822105aa111c2958a991042206c412877b13be1e744bf87e3155a14a412287e5028a051c02c820711d610ac02d83f1098220243f3838708e612721f8c579083a170448a871d0e360fc4236850c840f1b6c2de86c108e6081c4f1890a8b7b130444588e6888f2354223882113be1512223c627119e0a8c3e38657088e1cac40a854589ca1b6a223ca990a4a088416a8aad150205144ad86c10c390d5e11082d506ae0db445685391532206c3c5897f055a1c14383842903ce1604372436d8a5615e454c8a1d0e0d0d5e17f835716fa21c21abc8b306020c0c11082d50a720db454c84d71042206c46a877b0f3a25fc2bc8461155a0914381850d0e8a051c02f80fb88460d5c48b403b81f600ec0594089811223da104ca891195027e45d822105aa189c477809f1042) (ReplayFast.packedGroup 6 0x8a1e7c3cf124d32861768aca993f11cc46149e382ae278a64ec70508521fea64dc1c905bd2e0622f8b81171532662aa85510045325e0ec816c992b16a42d58030939b058c4e6861f08262f8a649c6bb0d7a28a2648c1dd03b6097a647c6730c9d11fe64684b908e611fc0394c8d808a024258bc119162d322e2ad855f004532262a88520990f194c32681fd0375321632686510bf6320e0fd81ba94530e1c4e9861b0c3e1ffc20a8a2899030a7c3734c7f801a0f940de4c7d87c2008c2a780b70a3931ee141885298f30c6c63bc319006131d64c786fc98e7045402b47258d5e1aa422186570e4a1702014c42d005131c600388548b9f173c0948b130d5931be0bd89c098db13cc1ab4c6b89e212d2634c7b518cf20b43844c6583b20b12631c97f0f3a1c1c381850d03da108c3fd4c6188b213ec37385d9053e005c1e483c706b228f262fc855044e214a62ec40707d9316e22f8c59930e1bb262bc88f029a20ea401c80310713156291851b01c2031a629c01d0ae503ee07d88af0a5e2332628ca510a46146c07084110ae5313e0bd826c989b1a643864c4b8d361c3a41fc83f127131261008030938f023c25c4001848200023fec241189115b610f89c6847708ec3fe45698ad2007c2b6479585ba1e52000c18700011fce26f87f298931bfc003439784420e5a4e3c27b138d276626389d8966f10fc59b47fd8da61ff25f4c5fb17d12a061498a80904f08dc4134c478d9223da0cfc5f5033d2dd60fc8b7497e7184c5f94bb9826e2ee219dc04d067531161e2842f07912eb60268bac935717b44d54c43870e127a4d3c70705fa269a620c28d062e09b261fc539158d2afe004815d157d30f611e86c6987715e429585c098731f2c1624c378da208dc190826c986b00240384c33845e2afc5058009172d244e26b853912252e4616a8b909863019413d8244985f20844ef85be985b0b543774c2b826e05a2614c1b90c9d25f623d897c984f05e41364c258d1e308e188870e9843002409a8abe983f087c1344b1f843e2c7a60ec38d1837002c0384c1995261c1260bc5390dd9305620083fb0b8d2dee2618b7a982714ac5294aab8da62aaa608c009018d303e38381018202129a606c5430de1302e28686ed180b0f2c602429180f20a42604c4810d8d048650b897f024124f6241893c980f057412e4c058cae1932601c82f105a1eec4db84890dda289e1b58a2693ef27dc488491392261b6a600c3e90a350d761ae86c69417096c0228abe8fe70a243f9806514152ffe06282ca97fb1b0c35d829304dd2fee29786ec97f30d7c1c74bf7818a14825fac35f07192fce1af8bbc92871ed43c1893880a301444a1435184460d425f8c3c7114e0f225f7c30b17da037448d4bed851a09625f5c21b0d511e2e487878a972f2e5c1384be98372194a5f1c25b04ae03a45f14be785d20bac0114be5846617dc12d82570c3a187c074841317c707740114be1847a08fc0074bdf8d76193a5eec6bf058e0b3407681cf00452f6e14e801697b30a6c42888528eeb1dd44194bd588e62f525ebc5f70c412f56276849888df1054076802288db11b42374bd397a2158c56489fb05da1bda5e8c6f90dea0bbc4fd4bcf88b213d42ec4bcd979a0d0c0928022979b08641a0479585aa0b6c18487950e612f2e2d78b829793086c3584bc780361fd4331495b88ea256c5274bc5809601d25e1c93911852f0612d804b157d2efe07680e105912ef6209838c9777160c3814bb9839a06ea5dbc2f501ce1be25dac0e306891e9e073812a86e7096412e829d02d10dbe1b9836f0f4d10962548425094d2ece0a48223048d2ec6149826a972f2e5c1374baf811e09ba372c6e512c92eb6087809297571a7c2ef4b0b88862c2a4ecc0810b0a27625d4c127068d2e9e0f983469747119c5d14ba5887a0eaa5d1c583094d2e861d583c2973f13ec3734b9d8b061c1a5cdc4670aee129a07cc51b087e193207bc0f701f21c1a5ccc06512212e5e0ff817e88cb0c5c3874229845211943da4b95898e1f024bac52f0de12446230852f09151df629c8a988b1706dc32a414b829625d2252c58b073212921d8c45f098e019448882450eee1df450b87530761296603284c716dd1cb623084c714b2160c3964b938f8628644db87af105e1bc41678b8c8e9b028c3a68268972318d437743078d121cf2081c30704ce040c383407f860e01fc133460d8eca1ae4394872b091a18341234b8f88ea127a5c6c5790e0e143c17e80a9058d2e2e26286da888b09f4222439788c20e5a5c4c6bd0e191e4e36486e0810f021c25342df8e421e4c16f4b858b421c421cbc065072d2e0e18d871097031d0c4054b7f85c20b1257fc30315fd2df614487f296ef036406a8a6c96d716543884afd85aa2072540c17b062609aa539c30516061c12530c1b70c9d18164db86ed130a1ed43028488948b091c307848e9467046408982c89443167c4a546298d7e1b142cd862893bb2e0c12349c788be131c0328a730f8126fe27d86de93670c4438847258e4a1f7a4c5c37306de248a4c3c743103525ce261845f0f8224c452b495b886e14823d4c4e90f5119be338866f0045252600f801d0d09250637b86f50c3a03b451049358f6a1f0a3cfc45f098e1e7a490c6650d4d244622f84c700ca261c24648a988b20f1a453c3590755)))) (q (q (ReplayFast.packedGroup 6 0x37c66a8b8e9bc3329418683449bbf002403941918532057c0c845fd8bfa08fc3634ddd8da60a4c6edcc270476003a6ecc88d0442217a613c239184d37063308dc09baf086c14c8cb70681375629e865f0dd937363358dcc85d30ba40af823104ad198633082d70ddd077e2fd8da503be00c2662c00d0bf233120efc693036906be4468a9910bd054e0a981af03bd374e2fc83e90f9936d605e8d251b6a03942ef4da781d6008a639c23f1b4e31cc0184dd18bf20fa46d28a611b21373e05e85229b9b0ba410b81b102be077a6e5c47b018a08fc6d389c5059a169c0db8030925717ec11e892a8f672fa457683e11949112611f8da6823f006c38e87b3122a112408f4dc9861a371e1878030996732646594dc584622f9c6df4dc38cd20f8422a83830aa2105a6e0c53f083536fe16382c5017a06c40114c0d85ba3032615c1cd185536f622c84ef0bb136ee2a48bce9b531fbc4db8a531b522552273c4df09ce226a6dccccb04dd0d96016859706c921be07085228edb366c64c876c90af215c13e886e9b5711d40378daa855b0b5411082ac9b6f32946664db59962147c3628645059536ce17181d10589333611b8ccc9b3732645274d019b3634026d8c5a9129536be01882bf07c6148a6d6c6950d5920a6676882897ff08fc5ff4a1f943e1c126d5cc99093d1206240851d0a3602f41ee80229b5314941e5851a9b4f031449e8831058e148c64c8d2501da101c2b94a618d262982692c54b1a49319663281669b4b0f9c348864c9b470e6c1664d83861a360a6d0c2db0de1367e28184989b3b20c464c4d9b87c6003a6ccc3e30061314e0108c5293b7276c16581fb0379365e21380229b2b04844934d938bea17dc00747d985361f626c8c4810062030c2914d8f8d9612fa420c841004531ae3658c6a9b1b17541a24d3388a234ca6becd15046207346be4d8b994a0b226c4c6d31551361e2d185a7006122d645a88de9b0b08c4170829b058a07c41a04d8384260d126c0c21b05260cfa6bfc0af068935f65f382c49af710c421f86ac841f12041a980f91aaa00c20bbc20f02ed35e63648ac09aeb0b0c3294aed847a2bb2102c23d1ae905de0bb82049a731a5c69c44058a3614742028d77817a008a6bac1b9059935ce1c48d14916b14e445a4d719146133c4614819805e20626b7c4751a8a3354559802d19e935b64598d579aae23d25b5c6c916d535ae041809c9ad310ec1d24d67985a218a6b2c04d001d33ae35e8352920333ac4804b7196e222ea07cc3e701f1358e117828f04ad014e06f80529ac30f9c2c9851a9abf1f044614adb95b6231c26388b695b7137c56d42af85620abc0f281a4835700c405d81ab004535763478712960b037c5824bb581d22ed26adc8bf0a7222aa6accab31a9a16a43894d578a7223726aac64d03fa194a6a9c891103e21ea4e4c8c91172272443441ab8d3606ac3274d518182003a6a7c15f04ad353621c8ab29a970b541584d498976351e022800e836b17ec0da864e96a702dc0608b530045351628d8d430a412d4e5a9800e98bf2ae462f4d43822633d26a0c6d3097534fe47084d9116d34f644b82ff110134ee3c7838d0822146a69cc2130d5934de56f83449a6b0a6c12c4d338b261102698c2370d9a1b1a67cc35f06b612043298cf9121e0b042918d1f8232347a697c87904fa2182696c1b10ca5346608c8d1896cb2d944604d2b867612da694c8c910d22c7c4404d1584623452693c007112134962a78022846b08cc11a800e9a470cbc2f04d1b805a346a690c28f1a090cce19985e099e708bc6794d1f887e00c268eccb704b107d610181f49a3700bc1944d19805a044455985229a2f038408880c69a2b2f9c12e4d13927a341c28d4bf789062fda546ccb7046a2a32688c33b097d343e26784c511353436202835b0715342e65b825c9a1322544338221055d341e1ad800e9a0b08bc12d4c5798ae2152681c6d309722a94018808d0746003a0b5c16b03bd34062d4851b19ff1204241800e99eb011c67a4cfd8dc60ccc2f14cfb86460c940184cf9840607ec3274cf78232044428f4cf581ba031a485c90b114a231c26488e0941f08845074cf3996e0a3412b4cf19112117c4434ce999d222c2677c903119215ec4714ced91ba15ec4614a6594ca239a675c8c70af62382674c53911b51f763ee88bf09b222aa673c3a70881339664f89d299c702f407482ca99c30fec64d4cdf80460f8459c4cdd822a043c1664cdb91ea14bc4684c018902300266cc40b0822178a66bc12b0689335623a895b156614823c5c6bb16722c4c3c54cd394ea122423088bc833b057c12f40ab815606723abc7570161334634b870e999f12743ff8070999b0c2c16341f583ea1ab2665c315062600c2664c4430d5d331e3b38734998b0fa46434cc385e604aa660c697097932fe0118389093132f64db8af099770e8425b4cb986421c5263ec59718f90c1e3458306897b1a5401844b7896e12f238cc4df0e3132de17982f1004532d655b8bd501d2104c0114cb199621472659c475149e32c628d80bd07c2008a657c6cb09da2a92588c2ed162106fe0e781be995b157c5894cab82aa095a654c15d0c412e2635e8b890d2e1a54653c031170b0c6c5c241b5836a00c25c4c6bd17121c3c63bc1190b3e31da652c2e505c6008a651c2ef05da) (q (ReplayFast.packedGroup 6 0xc447b845f0f7e29940f7422d85361b34116822f199609b42e68ba700611efe10986930b9e0d242078cb68f2713ec22c86e717b62fc2056c0ad11e51c8e1138b6c8d6b111c6d88c9518f23342223cc510e210a462f98446815b1c8c0638575157e179435986b5015a1efc14d88dd1166230c6ab88f509861e4c47b8291130a26dc3028c3f182e289c47342918f8620b45bd8d5305221c1a55fc0c70aea22cc461845f1afa23dc4bb81ef912221ec0f78d5294fb0efc30d4945853625ac35386bf0cf22afc501485585361e4a3dfc0c710aa35f46c74777930a26dc3da8a7d12891c8e479856d996a1ddc44880ad11ea0b5446188b30aea15b43914777996a15d43df88b31186117c44882210e861ddc16a80650ada09142f389ee988f311c36f4da589f611646c9cc81002e2fc20b6c29f02da3202515c4591455363e0038d85853e086c59185b902322be2056c683015a299255dc6af15761aa26bec5a90b5635be688803098970c646254d5f943a207a6a5c9a1000d34463648d038632334267ac1d50d5932d606388f29913076431149ff88aa27fa399c68b0e652a0e2a68df2944b11bc54142eb85d62892639c0c518e531fe00e8db480031bfc00049db8462276a636c4731a052f6614a8bd890df16a44374c57861a36125f7c0211af92f9624b8d6e97231b2c6884b6b84422e42571c6c515c5064610a819096b319fc2134b3b8442352a541c1dd1969296623a8c8886a30a1c1a84a25845e2fba4e4c5fb167526c60178c7e80a70ae4029446f83ba11ba079c0f30165225e3328da4910329943da48698d9612e46368d8e907f357c43d47818d622c8422d40c79486031a168c0831155031e06386cb136a0b422a3c08d1b261b1a168c2d1018e2d6436582d385a61b7a27eca8301390b4e3658aa30f4a36c434b8a5885a326c4063c0c705a20a6c169896b0dce1aec35e86bf09f613f465b854b0a363434204861a89fb095c12c816500e6385a235c46b0f010ff60ae8be485a7031c168829b0f2625ac27e86bb1c4e280c2b984110c350b464bb850518be28942dd8b6b112e22e446488691102131c13d808318ae240c69e809d107e1e0c16882d3130a21444e483fd0a8d2dae461889116d623dc62f88b310c621ec16a82ff107f019413d883e96d71b246288b6a944b317c06385ff18ae22444598d6d11ba230c47b887b0af60ebc5124cf19902086c1df86b0885717cc332861b0c3a34342154c978cf6186a51dc5f30cca186c30e8d0d02ca057464348a19aaa2ee4329488f81ce046a063c0c711e90ec61c984430781031e0638c9704ee22cc14a8c6105360a7c4d68c5f1476223c43c88c110c2228404182d50761325e4bb8cf082db086c0cb8199026a325c0b6834903b62bea678c0c70dce13ec00c8963198b086c0cb8199026a061410081ff0d5e175c1a340c7818e315e36487a518a336c463c4a5988f613cc0188111022a387c29140c7818e13f452c88dd018e26c437384c109fa224447a88b311ee239c6b688631a4e230c676822108be086c3028725105a1a1c53444fd92d60a6c35e86cb0dce147428d84fd00e6380465b83e1081211541ec86a70d6207dc34e4073808e03740394945843a1adc4a28258930f089c4c340c7818e2d6614d8a59853e349a063c0c7043620ee3ec8c570ae51f6620a8b58818f1b84365852510761b8435f86bd14b2389c2b98415080e103429186a70d6207dc34e802d19ea031c00487d894b3296410d829f18a2315e07680e706913146589857316b310343584a5998a2349a41dc97718be20ec47188af111a217c42288bf05aa0a1452c483b98be33140038cf11076215462b8b58998b001c4434c5198a625ac14d86bb0d7a1b2c3738c511c4a005c7138b130ae6381c66284551741389e17980eb1c0138964b586cb09f937ce49785590aae0a5c4c782151be60d2418a812a99231f1c244404983b6324412b804900e50a4617e82909c471b2c23d851d0a360d5c6884e2183fe061270fc3571b1d387623a854909ee126255fccb71bd20d0a28fc233157d06d600f802107c2152c0da851e9c37002c0484e1983a607641a24dfd9c321c4a033c0671bf9316e29c8c5a9a43058c6904d6382be358a70cc5491c11385e692851c964b1a6459241b59a4a31f428d41ab836a06ac0074e1587ce1f3268ec2991a3924de1f089369c27085419f4e118d2e0c643894449890611226d2c5f31b49383e28e85df1c1b041c0184e0b87b2008a704ca4f171e044467a486f87ce381c437891c8faf0f9c3eb41cf8d1e199c0e7870c9c0f2c4c6d24d9d9b6200c2570c6cf15c11196368846491f70a1c3f245158a2a367245ac8b511f532e63688cb89c0b0c9c3874e038252177a647c4750a3a33d424f41cf839e24bc37a420f8bf20fa410741cf803a1a3c35d8c8f039e1bda6d5c01d1b55380635f82589bff0c6c2d587129bfb017c1b74dfb9a8a2e3a496c92d0df137e61cd8cd49bef139426f88ae9beb139442f4df3925e08541a04df1818a003a6f7c3d907ba0eaa3ebc7cd1965151e00d87d70a8d37b60dc81429bd714f43764de981c6039412c4ae38d7e2b8c11a4de78a96114c2ec4de5847a0b2a4cfc119133d378e6e482c6956307ec1634a7184421d0a2e7c2130d26173a28fc51b14e2147a526c553149a2c7437a89fb1562) (ReplayFast.packedGroup 6 0x32046f38ca506be0b1405e87cb004636cc30e41ef802e0f2203bc45f172901d602986d700ea15b4431822d03dd01d6029807504622ccc170829b04b201dc18582d3003201cc165838b18550b4e1708b3312d605740b286bd00e634944ed85211a1a0a4203bc073123501d60298075061e0c3403b8053006211442c9816d08720b4c590867b140634940948baa82db11442c986af04320cd469285de80eb014c0b680770426014c03a89fd03fa32946f082c502521afc5018afb0dbd05b6029816d06ce01de03b896286cf014c4bb8019071610ac34e84510b2610e416989fd164232941b1caf714050b4e10c8d250bbe146c19e860482db014c03a8bd312ee05b422482d3012a2b7401884510d5e1a9c10c8d250d0a12041ec836685a705b4062803108a20d8c353416d8b26165c0184077803205b203ac05312ee00641c5842b00ea115c65282d30d5201dc10c87cb02ce08f416242d388ae329433d8a030d4a349409480bd176a03ba03bc62305a6187203ac6af0d4e086433c8a031a4a329409480bd01de177c1b28075191a2f142c9807687170a7c6628c8086ff28743774367874e34ca1b1cc7f16250d7e35e8bdd0a390b4e1af838a8417082c6f042978be606c43378652852b00640cc4263992e24a430d423b843e30c209fcd251961031606280c30892081400740c5805600b4513405384c61b2c02985a505a5014e13186cb1332014c4b58d268123084c189863480a7098c4b78263148608ec02985750122168c47a8d8704262aec186868703fa03141678d370591031647b87b10e050246131829500a6169c2d186cb08f61a0c4b586df095e01dc0078d870bea0c34109884f108e1abc1bf81fd1bc22b7c6c54077847e0314018805700ee162a029ca4304c604fc7118c5304761b2c23d82970bfa014c006823d0d8e05041b1830f061a02440188869097e10bc2918959017a15cc20a86a686c70b141668ca508de2e4420683a5087a1a9a029c6cb08f6003c1b186c700a60c3c1868dae80a711ec365800f116a1e9c0488869097e148c1d180531afd0a5e1318e230d9611ec37089c506620c3c18687d9006215cc51c8dce8477098c521823b06ce0a5c2d384f3027e1b2c23d83b90f650d9e27986cb08f612d425c83a1073e0ee423d800f1a8e372c1868c728477290c09f826308f608ec1b382970d960ee400742978b4e168c6e5830d006108ee13186cb08f60a5c1dc823b0cd23744007423b84c611ec11d8e22947709ec54249c584c611ec365868318a6112445a809110d212fc291800f017a0d8c1ac8573082a186a45ac02d0056030c0078d91037a101c6c542979b960314187830d138a00c214ac2630d96266211dc573017a148c1f4800e827f0c2c11d8237052a098c5d3847b1a6204fc0bf81f303f20b3456f83468477098c3658295139e023c185823b08f60a5c3a08c270062003c1f185230a3602f45418573081a10545e4483b842205ec0cb47b1943a1ec2341c5f71879162e55882ca86cf17e41f48d870d26162a1b1c36706c61a0a3e3c08f00611ece007809115d51ec637886ef116a1964674468388f62e4429143b9847a0ee214bc6cb052e1d046c344e388f612d425c868307421ec226cc4e309b2226a3d8c33b0f2b148c62e851c8e8308dc18e8c4e80ef03a403b468388f612d425c83610676148a1c8c413072118d61a3834101ca04aa302c6bd0dc1098e13188c2875f18d4378434f8f8e295a131c6d7015a0ebc131823116660b841a7831114de30ac162434f84c60a6c36b80ad04620b8412c8c5716660ebc1a7860500e60b2a302cb3118550d3e14d823105c20964599807312d60b2c35e86051855098e36b80ad14760ebc52186d7015a0a8c1318a651166237443188e711ee23c447a8d6d0cb21bb462d8821043a087c3dd887b0bce1a0c5ec830b069d1a0e261845f16f61a0c3e1898516bd098e1d78a430c5e25dc13146059486086c14f8d85107632c428e801d05c6030c095834884c722cc46e886311ce23dc47a8d6d10f6117c261821f0c0a1e0c3e187df105a2dec20e8a69160227cc1318b030ff51a0e29c84c30af62dec3e18a19136e1f844178ad1182e1bc42e18a6913e6326c07b81ed0f290ebe36b80ad0d060ebc59982e1053605740b2896b12ee1aec62b874113b6302406286790c360dfc007474182ca057444b82910cca32d40078c7900610ede1f38cff0a410ebe36b80ad14761a0c36b80ad0f6622cc46e845f12ee17fc26188f50a72218c47b88f119da21ec10f83af14d22b3c344868b0e661d0441087bb0e8a2d841db87b08f6717cc44b82910cca298430e8cf108561f2c56a837b194a2ffc018800f061e1eca678c21b19e2211c3584cb586fe33e46e24a6f8d9229ba63cc231005a32d412a8bff162e31e265ac0c50906015c4ea8c7298f3031424182311962112429182b307c2369c12c4ad58cf22b52628c5f3046205746f64c3f803a05944ae4c0997ce008c05e89da97b720c40de4ba78d9a08dc1364b6d8b562afe192871094771b246bc8db119f600c42d587a4944f0fa46c8494587d219523dfc7070e060bf4343892a8f2717e4604406780ce090a116c0c70b2e164c116829b0b2a1e4c3738a3b0b9a172c3df8213068e080c35747bf8d3a0ca44a241ef818e165c2c9822d0b2a0a6c2ba88b31186))) (q (q (ReplayFast.packedGroup 6 0x36cc6bb8de2834f16940268907063215d452186970426103c35486af0cae110c0d58277034e1b6a0d5c341068e329465b81dd01ca0bea0d3c8f511ba203440989b70fc61bbc2e282cf121105be3688e0480e3355c19d404d809a01c42ca8dba80e301c434781a7035605bc038868f08ea24743d88030835738440b7c07102de32520d3c55519322c4c0bbc2190d5105be0268dc30d1e11d4109831902de1abc2aa8bb5171e0efc24d416f962606ac0114071949a013423a807102de38440bb838706f20e0c1068cb71056146c2918c99043228dc2718e0d1a2e0d120bbc071146a38440b7842f009a293423a81770fce069c2928c9904320bc451b81bf0b5600c4343831b0e220d141a086bb023a041c14c8c970a46005c20283c308862d6c47c88e111d623fc2e38da90fbd06fe1788231062207c40d7c7a70689069e0388a35009a05bc0bb8dab08ea146c28e8adf034e38240d78cb7108106be22a84091bde1ac41e1821b002d069e0268e1106220b8406187db0e260d146cc80170d2a1a8c5d0416f80e210bc0268a4d08ea069c1c383790706384451a820d1056146c29185251932086451b80311c1a138c68c8dff001e0d1c38883450d0e09dc35d86bf0d9e06fc0ec814302de1f9c0d788f910ce23ac47f88c710fe36a40418783183d20ae6a68ab3089e28dc35382190d090836026838308ea32941888d590a36148c64c82191a6d069e038842f149a069c10685ab0d2a1ecc2928c99043200c418d87110d9e1f9c47981af91ea06bc36d87d78512218a0d7c80d102626dc3f186ed0de206bc32b82cf0d622c2c1a245ab809a37fc6478c99043228dc018456d889e1aaa271c0c100610c9e2028522841b01c418887110d7e1ecc2aa8c9904320b8c0f88cd6834f01c47084177809a1b3c27584e280e316a42d580310d2e1f5c2d485ab00e200c402681a70706335405d8023041a05dc15286970ada0efc35741ab841a1aa20d3c5a90b5600c434b87d70b5216ac03880310d2e002c23a81770426103c1f68dfa82ef002c0268bf707da11542048d3880e33254026817707060de403885ab0b52003c11981ab17ca069c64c81591a15069e2d485ab009a0e0c1bc800f03560a941c38a4d19aa20ac2b68949077e34e20bbcc9500e236ac2d5812b02ee3264106831905e20d120bbc0711b5616ac0958b8f04260c641a38251068901c664a804d00e20de41c3842f0d2e003c1938c99034e0c640bb8b5c864f1a5c03882a5009a0e0c1c38a4d04260c64357870f0d520efc35f86851b6615b20bec6d1064e05f411c827480e3325434b80710faf155464c820d06321aa42378b3f068901c60388b8f04260c645da477f805a0f9c62a476d91ea218c57e88908bfb0a2463d4405886a0d843ca423d82ba2f5a0f8c325018620c20dac7d7112106ae5f3823c80e301c45c7404d83e20134347840510ae11d42a4877f036a247460087b10e1a37f435d81ab1a7507c6026868f080a17f42f98665112e211c327861d0d5607c45dc45fd809a215c34784750bfa00b43d885550aa22c4c22d86a68bfb013434784750bfa155464c855116261db443786bb0d691db63b680308bfb013442b84050bf9242e18c869b0e2506ae33281aa916b0e2c65947b19802146c28e83e1016e2c4c5a945fd88ea300469d8c8e880b013442b868f196610141c586bb19f61c52223c5f3192d101634c83e712ae17f20b6c78f071a1944205816c83b7072c355416d83e21aaa026c04d08ea215c2a4851b0efe38440ed816d0d2a35347068e0f191e115c35180b70636008c1a282f10f6505b623a85490a3637f4389816d1565076e18880c31251013621788f310ae01343678446809b1ec40268551196e154c2028857085e242c64c852508ea384410c87810cae076c54688b50d2a00c418d834104ee1b6c40689b70dda23d245ac6af157637fc2168c5490d3085c0af8198909f110c53b47b1809a154c42b842f1216154464c85550a4a086451a88f50f02195c50186ed1042277c3d8440590ae013464c85510622086438987110d2a1afc22d8db30d610cee4788a5311cd013642b84750a3614741ab8869080a1b3c25f804d021e00c419d8cc11a0232e464786050f1d1ece23a88b4880b10142178475109e1eca202c47510ae147428d80bd080a1eca494ccc10e25101623a878f1a2610145018758916b14741cd8b8e90d311d442b851b06ae147434b88690d9e12fc570832706751db6106876c90d310bc23a88570a3600bc5598d9e90af16542d585a910ae00c2430c8e70c4a228a42bc69704262aea3d9c42f0f6508f611e8031036633ec162484f97ca140c24d47d790c60b5447a47b388ea367a060c0c10f291ec636d88570c4a34ba3b6c45b0d5519be47c88eb0cb223fa31ac4750ed9181611c894c8bfb11d42d4869907ce1f5c29185f91be115b623a8d45093512be3c786510f1e2fcc32a44499b56008a217c42f0d9236c46b7442f8b560c6c3d2423f8056003c11f83a288572a4c38143a397b60b321c7c8bb10a2232a1c5c1b10cd6193a116c861043e21e2063c38f0781014e029822d0b2a031c36489b286671a1c60c422d80a626b403ac0530dae01d4116856d06ce218a116c05300ea13ec3738459053636942c98c61066608b21b3c29b173d0b4e27d8d92845b13ec36f86bf0d76) (ReplayFast.packedGroup 6 0x8c1df8c88928329244a04b258d92308a048c02b0121167e0b7859e95b310542378ad8961b2bf43874837851220da2cfc6d1146a2e142cf803094ff020c13f87c114fe0272585c11908652c0e2fb816680d301a400745a18b3e168257ec43f086516862d0803095f71a44349803095d731f41a943718cce0dc447a499d84620b2a1b8c68f11ee1a3c33386650d261a440188aeb02161a8434382fd11ce0c3c1a4899d15f6284c14d837095f7224432b8d66933b267440d4aeb8d0e195c16782fd11ea1bbc40d897f0e0a23da572c6c115c3193c21c865295bb193c32a840907d516a62d4896f0fb9273e1cd82c693470a4c4e745af8b5e00c22b5c0530ad20a7c1738af5082a15ac07389a295b30b1c6d980e100452b3e27b8a8d093620f4035c06b001d2b1617382c49477087c51d49f793ee2fea558cde902552a6e0dc8de4953311e423b800f0d82278a549c379078122966b888c709a22292546cc8b197d272e30e861b02ca272a541c06f14ef157c24d46c59bee34fa273c6c51781137627388b709ba2292538c30f058907ee64181fb1b8d29be14188828ebf1d7c091466385322d0c65b866294db128424f84730a05293605b85209487329418783449263268459748858e2e232c1c78931110914062ef85dd08b2140251cc4e9096928de2698a9a931b263440f4a278b361c4a510c46118b125b65ce896d1745275e318850c939b32646fd49c58e0607b438349b38996170a4d5c6c9170a312c018859f1899261e4418bbb10e5260e0fb897092fb134c36d466d8be619b44b9c6f50c3610444a04413882612624acc4990936104c4824373803a03ac1b9494d8cba0b6c377493d8a8224de32d86ec92530c2c5f08274860b1ccc3828703060a15fc39e49218ce61bea296cba30b0614b248ec5270aee25ca454c4fb1151242e0fb89d692130e6c483c29b0dcd235e5788c050a1922e623485ed0f69225e24e8411156d21be11789cc90af0bf4572484b8d6e0a241224847887a0f1a420cc9f093520ae23b8381093e11bc31042e985320ba23f5c57b0aee220c02688748f6313dc373479589ee1d1a3bfcb4112051db645f88c90a5622f2240c8bf0a4a232429588bd090224f4007471796e20134202c717080a22aa38bc40515b111362c9844d0bb11ad637686f107ee033c64d45b98b723232331cd4f00450fce27684730d960fcc4b045b9805a045c5028cae808b11cc365849d199e011400589611ad212ea2d9c083099a2e6a2d5c165004503ee07d88d711c6149c45c45a989b2137444f45a58b3232ea2cac6810446198c2f787b48a9b045c21944e38d861b141b444338b6601342dc41918322008a202c46108be22f20ceccb7033a008a1afc433087e1782106c29b168507de27c8c92836b073c30d802f03ee06d435341cf8c362c8435881b5877e211a09fc48500a502b6203802280e3068c31e404d809a014c05680710b2a06d40178699027e10120dac0ad00e21654485868f1bfe00c20d3c1650c3904fe1f3869900e216544ab8cff027e148c6e98df0815b23cc038859509c6073c0388595034e2c340568030834f23c4461820d039e069c038854d194e1af435d85a900e200c4093831b10f606d413b8281068e086c42441b58dd200c4038889110f6089c262845f0b2a2e2c5c0880d101629944db87790b4a21240da8c3f1a4a146c28e8ab3016e098a0dac6e90eda218c0da865b181a0d7a2d2c87b0b4a218c0da823a8a9b01c42ca8a3489c711446d886950d4e1abc35e81d71a4a177c28d851d01b6382a1b2c65b0cba1cd21afc22114e2091402f89aa834f069c47a420d839e01c42ca820d006211446d886950d5e1a9c35e81d71a4a146c271851c841b01c42ca832501862db41af86bd0a9614720d3c20d034e073c6ce4273944200c2106c0710b2a069c388854d022233dc4a78364839f01c42ca8e10834f1af403885950a9a09ca0b7c69702dd01c6026805300e10316061879480e3031403886cf034e252a062c1a7018a08340e7457d91ea2a6443140c5834e083403886cf00621c44056c47b022a0444193897c80cf26143bc8067091101c60628071034e08340568699080b1014386444596ea064a202c3e70d761af470a86550efe00240dd42f1816604bc15841cf80620c6c6ae40c5841a2b1403881a71ab902b61888071039e1aec35e86bf015a1a64592891d08de24dc6df40ad815a069c038820d018a00c20e7c1a700e21a3c38a40ad834e073c038c04d00e215f40564071834e28d4461857d14860134483820d0b52117c47a807111e20bc436d88dd10f62244222828110c6169442442f1901a26dc46e85390de214e422f887b112206d420285a505e101c6532887b1122261c03845a9809a22ca2d2c21b0532260c1fe81848afb0c4410681a70e221c4c35e86950062030c1af879507ba148a202c2270db62e04406880b0bda17bc4db8675142e1bc4376853f010e0b5c32d808485f709f420240858e6a1cc438f82fb010a07a2271c0bd1c1510be0e681bc880b087c5c042fb8e7a1c5c042842485e30a04424420d834e3842038c07111e907c64ae81610045021e2be8086837f1a3c49041a7834e32520d5c539101a202c4098985142e1f8c536884b0fd5069e0268053063216a42d2804d034e02b434b82130d6a103c35486bf194a)) (q (ReplayFast.packedGroup 6 0x148421b803084b7030c49f40a784b60594053849d04b20e0411a425b84b6097c361882b046929ee2fb8aae932b0e04310424b932a092a535c52b1b4127be2d08abf0061158630f86230bee17d4501867b05ca02e42b049c7983630d441e49ab991a386c1c6849c917303a416447618a6a1cd23abc02319161764205849880ab0154535471b88ce250a13fc127006109ce53d84f111861d5c18b82730eae0bf4278827f0f0621ec44882270d9227bc5e1427f90f613c413988910eae0bf437f84f70e2e13ec26086c9044e228c45987b5135623c445c85ef138e020c02688d1044e16ec009827f12721e1c3a98773014a028c4ec80d100ba1c6c3b0812284e71d5c3648323064a09ca3abc75715252e9e4318ba191a20e5e1cb88b290a70a1413f885295271b2426084f7112201344688a9310aa218a549c8b300ce23d41cb8285138f266442447579af21d5a3d2c51f02fd1d5e2d087a48b0b20844178b010e65020623385850102129a2d7c39f152516b6369859d138d132e21e869c81eb10445fa403d8aee14ac406880b102626dc50b87e30de2072401e40d38b5a16ba01ec7af0996119c25380d313661ed428780f5007a1cc41538756973f086c5c84b9599162f3a5c8c4590d612c1e29a8b06970b16845bdc21316f52e062138c8a96f71a5c3544b7588a236b25b8c6c91a220f3c5e5803096df2b042d0870c8d47049c351845714852db6061891a9637132c58d4b618cc6347407585728e8b014c3a287a696bf1aa4590869c96a7239c32c88f0968308646454b3f881a116a599c58d181d2cc61178db8965f32dc1a183410252086401147138b421c4a575caeb021e0022575cd65021e002a1b9c12706e52b3e30e89cb02ca057451f4abb822a024a2dac5b5001d21be4378d2107fa2abe2fa800e93f3086c18b89f9155e26940848cc2955f0c5c14983409483086c22c89e90d62199c33b867f13f629044a9ce03025210fc4cf8953068916962a180630f7115065c5880d136e15042d283ff0dd903de2c080f70b8503fe07f81051a1128a62758a28954701b43634a9d894620fa0b6c69302d9273623a89cc8b5312142d446d78dae000251fc06d147d08fe05f823e907b24346a4447999fe344a03ac04d00e911de54e8be0819311dc41e406d88ee0322007c06d001d02e605c800e817f02fc007408d811a003a02ac055001d013e027800e8097012c00740c988f2003a023c047001d00ce019800e8017002c064409580160252004c0090191024e0048092952318ac4244a578b062a42072cbe11429036e07280db15350eae1d588b280a3014404a4a3f8abe2b3a51eccdb1165288e17e8342932f14e452b49898b7e23724b3cd3d1a5125463698dda9283349457540bb8176003a497c3fd00d20962346c45f098a04822d2c4c508be288c5c5456789de16920ebc41506860d0407381d7004506ae26581aa81a7034c06c89b287f31be42b383f8804f0094013868c8fd7262442847bd88ea326424c849b19aa0e0c482474580a613dc3738053053a1d123d3c29f1902086c27c8931005e2aea3a2ce1d0f2a15246fc469b84f621da241c8770fd621ca060c4750182148c6838cce8183120c005802d018115ae1a4834102161e9a2b0c2cb0b1606f20ffc1ff030513ce4cc800686db0bfc1b643cf8b5a1a5455143c58d321a6c01843bf8f7a2d321d5c8d111ba2abc431439187a20f3a063c7c30b65019e03389fb018e28fa1aec02d00561a7202bc057001d031e1df80670cce19fc497835d1596031c4fd80eb01c211bc4bb839112d61afc69a43918a4a0e444618a65080a218c45987650e5221421c8c21d18be0b1c19885650dc10d761df86cb12de07ee4cc8962818f031c4cc80c7077e019c333867f148207ec4cb835d072200c4219869712a10e464fd80e708de0dce18d834486bb2c8c4a541fb80ce0efc063896b12ee258c33383bf14ca1b7c33f8acb13f6039c4978a4108de19f42798405169223dc00b8561068a378452182fd0062113c3578687087a31a41e1821d17f20d7451e408b8116003a063c06713f603ac23786bf1a6a07ec357868700ce19fc565892f0d9610141df866714821b245a486cd0d7e27ec07380e108de19f41b9896312821584017843d059606f41a4800d0dba031a1b9c40516920efc532856b18be1d1447b882f0e1221ec17f889083f7019c33f8acb125e0efc3338a410d921b344fd80e708de19f40fd837308b6258c2b58d1b06890dce033867f159624bc3658405077e199c52086c91692299436686bf13f603ac070846f089e0e444a0837304b2003400b86dd07560f124a0c6cb080a1b245a486cd0d7e378c2b0456590c6087c2f3456194ca317c3b287730fba20fa1c8c56b0fba0e4462f87650ee620fa1c8c29d04b107ee36584051482299436686bf01ce0384237852506d60e4451e844f001a0dcc1a281fb0fba0b2c62f8c911165019e4a086f50dee00d43ec85610aae159420689670d4e1a1c36584050d922d241678525077e2bd419b821b0dce23dc26086cd18be1b2c43188b31186179c4738849112209e45b782ff00ce319a4b9c8c30b06234241ac835119d250637a86f7131e1b8419b87d8877f19dc1df89410d761b8419b86f6928319dc4b943bf8cee1ac44a086770d621aec36f86f50dee17443ec80ed0f02) (ReplayFast.packedGroup 6 0x1bc4616812f130a2d4c317803919d2183c3f980438ef20b5414481c5007500e64db8001185a2d4c317850500661ff40c382d50de21004097877904421214144824501ae03cc3da8039007726dc61682d50de2100409781c70f1a1de4110828900c21c8439c8003178e1d743b885bf02920abc40580b312fe2bfa019c9b7004a1ba40008c2d05aa1bc42008525025e071c32b814500be1e341108b4711c214143be8b09116e1ce43b8819b109a03cc10d87b5007621fc1498199032600640bc8b8711d619bc0a48a67041e0abc01980f0807704bc4db8c2d05aa1bc420081c70e421d74012878d04820a8c5698043016600ec07f84fc833709040c380068003009447985bb0ef226dc16a86f100020a2406b8221025e26dc16a86f1185a100407987b5038e16ec3bc8245090e02ac0014001825e26dc61681c705aa1bc4200878d0ef2088447d86d7050e283c12280d7178e0004243819a815704bc4db8c2d038e0b54378840101561d820cdc509000500064db8c2d004a1e3411087b5000218cc1564131811600c2097c77905aa2ab4012828911e503c6390875d116e117429280a90a12000c05988d50b7603c4107851d12b6077c2198031011a2a02055c9b705aa1bc429a8c2d08021e34110812f01e61ed202fc131009a1de44db82d5044230b437886570802066c32e82070476259412280d706ca006c3fa82090492088405588ad090e017c39d87b48493197420085950156121c4564209826226dc61686570336081c104823b848209dc143883704362dd4354869700620c6c5d44209936e30b4242865d05aa1bc420085bb0ef2259406b800306ca02ae200878d05aa0884055812f0f69081e01288f2815717bc32e80aa8387384434a827f175506ee3878c770e19066e02680250f1a1de44db82d5044206ec0cd8b5311a623a410386f312ca14cc29a814f0e6a04bc440419b82621e34347819b16f61c4a0cdc2fd06320ab42d0819b17be1c320ddc0250ef20b5412081c3028a2ab40dd8207851223e20e1c1310386078e18d83190062114434a86a68387070c30e86bb0e21070e5c28130837717cc347864f17d61f2a0d2c21b0c462c843588389070e116a0b6c21b05260662098c04d11a2013401289b705aa1bc45a38131100a0a2416a89b70de214d461684010cae1e343bc822112ca05140e38735025e1d2c3da40ab8f1a260431980aa825f1424236812f167504c6026813111a102ae05582b0826301342ff80250ef226dc16a8c2d0de225ec5a98b470d1e23ec422865717d503ce0e38cc70261009601280f3009a23da0a3c3890f0103ce46882d5004a03cc0a38273040e14ac46e4147936e261437488d90efe13dc27888bb0a5e0e3a079cc47004b009411d84f70f1a1de416a82210482032c64080a112ca09140a280590e8e21243f2814b119e051c4018ad305fe03cc156414b89ee1b7c35d86bd14ee25720a3c98111ce107c47840f38ef2032c27b8c810142091401b80cd028e01640a289b702961c7c299876f0de6195c32d81c303c6079c1328785105e1c2428587b50bca187427b8747135a20d2050c24110a609ec41c402584761de416a80250142236c0798aad050a21144d0869a81e705140a6829510890286012823b0f1a1de416a897713062a2443b889f117e2b4c17f808304f613441568b1f12ca08240e2812f0f0e05143a98773052a2e8c18088450e3e004c3ad80f30149009611d8025028a0a543fe4025804a26dc16a86f10a4a30b432b897b04761bfc3bc8221155a092413b8059152a028445e8b4916c625dc40084fc814309dc4858b8f07121e0410d87fc804b26dc16a86f1185a1004584878d04422d4c3178025178e028417f8b68804b26dc16a897b047600940b68145029a0a54421416d8ef20b54556827b050a21d2012c9b7185a2d4c16a86f10a4a195c11d877904420a8c23a820f004a092402c849f156e126c27c838d0f1e05b469d801f004217ac52c8353087e30440dd84ae804b26dc616865705aa1bc4292820f047611d4380862f08022c244bd878d044205140a681490c0e1ce439087710eba0abc054851d0aea18e45eb86cd079a00cc059802506060694156463985fe1c8c15680430c712f5e14a883889fb09ec27e881e8c73070c01280b28477014c3bc82d504422f5c456823b0c7221d643a89a110852f5e45989b705aa25d214acc81053e086c27c82949797281455241318c0e04c25e2cc1b093921a600c88689787205c0074bc19be20b2a23cccff08f20a94290493b818624ea496c6d312d1240e4db8c0c918317cc460861c8bd70d4c219851a845717ac115874287f3240c65083f8920724b437a477f8efe1bc44814a4d99fe03b40748a4d07d2015a5dcc5490186165c5274ac7801a17ec49f4abf83b203a401148c182ae058401180bb1b3501de41a887900ee230252bc52f14ad287650e8bfa8a8b114c261c38507910ec656384c306d617041d88544955f2f843634a93870203924d5c47309da1b2c65784bb022e26aa4a1c127148504460888008927f193c329843907d50c76162831f063a00c227dc4fb0dbe1b2c5f8447d917e21dc466847d10bd20ae007825881eb11cc2768ab701ea12722c3c587174511f6233827b043e250a12fc4f108fa1b2c63584bb0b3a386a11dc2d50475096e12d858b0a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c5d18a7f0b0e27743e18891023a01643da8a43093a299457d878a814311644548ad7087a13ea03ac6cb11861af427b849b0736126402c80bb00ea3204431801708ce179c36488f70d9a028404180f30f922e8c25684d1072622a445140f38bce087c36488f70d7e1cac3c4824504ce027416782fd058e224205dc02511a101d62ba8bcf0bba17640948457183900e645188c311a2020c268852c804b1b2c03a80251c3a121c01c8cd509ee24243ca4039804a1b2c03a84f71c3a121c35d80bb0cca03241c4841f00722b3c3e580f281771b2c03a84f701761ec4169829d0fa102ee36580751c3a121c35e8d61114e13dc35d801711521f443c78a8319d62bec59c40258d9601d401284f902ae1b2435f86bd0286056c0038891194a02ec07c86cb00ea009427c81570286019c364815b000e224465286bf127636fc186803107ce0bf447b86bb0a4a326470a8d2d0d0e195c50f88f482b71b2c03a850901f1055e35e855113c1050e3658075004a13e448340f98d9601d401284f9120e0094365807509f21ef400e80210d921afc10c8c81002e001c4488ca5127604ac1058031089e211c35740bb8a16126a012c025017619ec01286bb0c36050c05d80250d7618740ad816501f21b2c03a86cd0d7e1af41c08491092e055c02b89d50182025a0abc6cb00ea00941c080bb0d7618740b0815b02ca1b246f88d26828702ec01286bb0c3a056c0e980f90d9601d435e814319aa0e0402381cf093502ee07c80250d9601d436486cd0d7a1aec64c80bb028633541c48023120a02f405b849b0dba06d41948b048177009407c86cb00ea326435e80bb19aa0e244ac80230dba02f40ab8ab30bd5055e36486cd1a362c1205dc02501f202ec365807519321b2435e86bb171e126436e861f0f660e6c40c852112b600c42048119021a2afc1a140bb8d9601d464c86bd0176055c2908cd5081211220abc6cb00ea326435e86bb12b21b741fe81571b562e3c13180470bd62cd428d41578d7e0e2430c8be281771b2c03a86bb0c3a05740a18cd5070202ec4e541438d76186a07cc0250d9601d435f86bd0d7619945b981431932083c07c85eb07c2008c0ab806f02ba0ac405d854d1b35055e3658075004a1af433286bb0286326407c85eb07c2083c5b9815700461b240b38d27196602f45858204828700943328b730d921afc0b08165039a056c0ec89251782349a012c6bb053e076c3488025004219ac22d81430ca6072c3584143853e076c57d868700ce1b2447b86bf0d7a19240a180c3059a0b2c17e8119059e14742928c1911e9050e14f81db0c921e3c1f48691004a008422d866b0d261b2c03a86c90d7a22440ea849d0a261b2c03a86cd0d7e1aec00781590286060c14e886883ab1b2435f86dd0d62085c0e981d504ae001a012c29f03b62bec34380670d9601d436488f70d9a1afc64c8ceb07c21e3c32484fd004636ac671802510c5076e14f86cb00ea1af435d825b03b6326429a85eb0a3619344e684f1166d14d635d829f03b6337c36580750d92096c448878f1b56144e284800683b71aec33587cd0c9e00a40ed425b8d9601d435f86bd0d7622d41c5851319be02f4290825b01d213f228cc6cb11850a7e4b18745053e086c49880191459142e1cd825a8a131e9c640829f04361a4c27c893089fb1af45c7849b09f21e3a278c00d1779055e35f86bd118205840ab854d0a32008c035805681e71b2c35e86bb127e193c2438afb01e61d644a044db9406272a25dc3670b520a6c36488f70d7e1aec56a8c3f180632dc01187071a6a038c51144878a9201d2241c2e114e111b65f48407158d11361388abb04d910066a988f6879f195421b8adc871b0f3c1c643cd95d612ea1c7c4c516ee326a019c59900650e36708803086e708d449741df8b3e27e20b1c1630532086c0cc837303be00621b9c29902c6086c0cc8cb70cf2188c1c2801886cb17d4554430189d618b2169c0530a9213dc22c844d05a50bc618c86bd19a10ac667f80bb00ad0abe687889d09b622aa156c1b9036202fc05a83df00450a5603388f2804b224414a882f105a1e140128966852b24642418702802b1cbc00a428f901a202c4db897f0dde2954382428789d60e1c54c87fe850b1b04486827f826a187201ac67717922ad401a426588a22c8c2ec42498ab6222a11dc459157a16844f48b9f04361a54018812706e611bc2ef420996de2b0434a89ee840f2a644e941df82c6095c3618a2f0469071e5cf8b4f1481070e3858ad90385071617386bf17a22b6437b41a78172008a0d2ca0b096a0554486419b851e21ba0a8c2f513ce284a097c6d1045e310207fc379093103ce6a885970a3903c62f981a681af08bc5f640b3846a198a055c1270baa017e57d86ac80870a64508403b8046322c4f040398c3618741c4815702c228fc011400180be000447b40338b3a00c2000c00100661ff40c38039015626dc16a86e90de203ec24287fd030e30b4200812f038e1e343bc8221119a0a2403081c50b7e1c8439a803b10161d743b38a67016500e600080330ffa26dc16a8c2d0cae04bc0a289850a0a00e42ff862306d61fcc0d287fd030e26dc61682d50de2100409781c70f1a1de411088af00862c2414481c50b7e0d94390880b0ece1d74059c97f02a22bfc17840398a0a00cc4db82d50002) (q (ReplayFast.packedGroup 6 0x14e403b882f105a1eec4db87af0dda0cec378850d0a1e0fdc31780cf039202545e3407791ba23dc2bc84610a721c1c381881f05fa1a1c44880770f6e1eec3ce88210a1a143c376833b0de20f2c0548657059e2a5a03bc8dd0a7201da04aca79114501de4518a7911cd013e122848500a625bc2d888dd03b623dc46885790a7200e44b580070fba224403b87030e0e1a1c17e87250432084c04a86ed12ea195c16786a7009e1154227833d179a00c204ac48508c220843dd83aa809f1bb419d865715da1a9c22a844f004600c405a811b058e025402740778af2118429c882f105a0a6c3dd8a19136e122c03b86ed12ea375419b424592de237447b848500a623442bc84610dd215a429c803904ce25ac12282d909822244193882f105a0a6c3dd89b719a6122c376897507fe0cde0328c9a864f13042bc84610a721c0c383868705fa1c9410c8213067a0cdc5798ad500460c9c32b8af113ee206c02c879d151e03ba193ca7d0d4d0b6601c86e085a700e44b542d180a62342158c2d908350a7e03388f4853b02fc163429b905a1ebc41787bb0a62122c066850e84cf00e436f4263807226fa12dc13502fd09462fa8aa6846708cc6034245807213ca014c575143623dc01488910dfe00e411fc96b09e500a637f8b49007215d40298971005108e606f8aea842f2374461857b0aee083e47b820d809a2342014c02508ea32cc1dc8afb0cd606c46e984770ca22f040148cf484171b0424d41f78d5a114422b8943006105ae010821903622b1c0b541c5838a2f520edc039133107663e58c6483ab17d42fb86c11406184c03580b9093e11bc16341d389c62f820e8c23116fd073e017802b0865034605180a50e7a03443af41c5956e16e41f941b5887611fa0ccc2390899057621e83a882b72d5c0468b9682af133454e414d89d616ba0a5c4731b11050e007849a828300e44bc41198b5633ca086c6c1195201b207dc1171495036654c8c42818b055402140c189a6230a001c0d900050096012800d01f62ee4061802b08ea01341878b6d018a0e8c35f810d149e366c19385250aa615441718d8b03a2072c08c8109018212fc1a084c1023a09dc0a084f90f0105060a0833b104220944ef87e30db6238405d85c2828323fc67788c911c61b6c39389b282330c3c061810d149e15446c581191b350436062830f16da009400680c308ea043423c849f0286007460d410d821a0c3c0618c990aa2362c08cc1cb148503161878025018611d41f4835314b232640d88d8a804b030c0128d9b17c20c3c4184025804a2f8423a8119022e14540a68352804b2f84061802d08ea031408c82cd047e05040a580250d8d052e23a8be1005a031408c851506a60fb400f80c3059a08fc0a0813b162e1b1c02684750186335424f85a7022e04640ab82510295055e23a80c319aa30d424f414b84d61b5207dc0c3005a11d407d814b17c2045441882cd0d7632646cd8353022e05341f6823f081204dc30e414d81860b1c41883e1040a2934011414b82961994492820f036232620a5c3810bea030c64b8d9b028700340158475193206f41a98a3307ba329208ac68301ca08fa07dc0c30232366c23a814301f6030c08c8d9b022a11d468c83810cca2f843ac80568287030c08c8a4f1b3611d424b80fb805a325c22385f5018903ce67f8df10a41031e32e865b0e6102ee47088c7120215dc02688d480eb0c440e240398a32019c47a80390176119c36480250d9601d45a485e711ee1afc46e852b06da22442668b930f8100e601288d110c60a6c36485e711ee1b9c2608039018e020c296403980ea0094033803905361b9c27c80fb0982119c2f386c911ee1b3435f88e3010616cc4b687c3143234f43d7882f05c22e32063c075004a019c01c829b0dce13e407d86c90d962d242f388f7018e0b3c17086f11abe2242063c1430d0e00e414d86e709f2130435f86bb1a6a095c02c814b018e27dc32b8beb1856193a063c03905361b9c27c846700ea179c45780f3018d052e5a989f71165050e03a802500ce00e414d86e709f203ec26084670d921b2c5a485e711ee1afc35d8ad5187e32dc0118de906860bf44b688f509760b4201cc07511ba0a6c23386c9004a019c36580751692179c47b86cd11ea228c29584c90072050c3ef882d0b8627cc200811d10ad050e343806711ea14ac14d86c9004a1b2c03a8b490d7e1aec4db87af01e61434478863714a61ddc47388b3041a136a079c52b0d920094365807516921aec4db87af11ad028642d846710b901d603380a10d92009403a85e711ee1b2c46188d1116628f4396886281431b2c0128075080a179c36488f70d9a1afc05080f3028614642638a9d0f86261446888f51092244453f805911220b8469a41438d920094365897311ed03e63e78821105e143c286881f0d6903ce1b386cd00320a6c10d899b033204d471081851bae080420740a1916601d605080750f6209dc0fb86c9004a13dc2f388f70d961afc46188d112e6228c23385651902212404184d100262e8c2c38a7f0f92047444887550f12092465280a31272016417e8c390295028603a84f70d7a1aec54184da80eb01d427b890680eb01d42af855b19161b2401284f70bce23dc36586bd1186239c46889730aca218c233808304f6320410c8017109202840a688a309a2) (ReplayFast.packedGroup 6 0x192c40b8977005a04446a38493164a112c21d8496822301b4256805681e702b401c804b12562a8c325806d102e00940db81b10172011c05f80230062121c0888c8b0822103424e84f901e5044601c804b12562a8c0368817008e02b40d880b90046121c0db80bf0062192c012820b093e13dc27c840b01e70e9c220873f0b6100960db81b1004a32cc64c8031086e256c07982c30f2502b6025892b007202b407286c3128a2f82072c8171be20b32056c04b125600e405680e501eb205c02382cc81cb02b4025823117c2306c1cd88b8815b03940568415080e1942056c04b01ca2efc05640e5809624ac03680390936127c27c8a93095d02b6011838b0096008c495806d0d8617cc58880ad01b705042b740ad8416127c27c84ae809700e402582bf01b6205c6f8806d142a02e402382c1056a372469a869112e2266458984af02d61944056849e81b700e402582bf102e0b041dc85fb08ea044400f893f06e200e41dc8473062211d447b804b02220afc6e480e101b6234422e85fb102e0b040548957079e0f2c21683b7169214443d7882d0f7d012e01c804b077206e40728ae51b9103960258a9b05ca2c4a035c1b908de11b2025c06d00960eac46882fd12ee00e42108dc9061e0c4447a88f701ca2abc03585e5059e329419583db0dc62a5404b84f70b6211f4225852b066503966e48039102e17e41f282bd0d221952035c97706220eac1878dc900da00e45f080e5155e0b2c0d886430c96191c0358057012e25c407a44ad80da025c243c4ed112d01ae01c806b1a8e008c22584310876121c6458493092f20f42d844878072105c24a883d19fa16c2225c961007225c42258ce6809700e4118881705c234d454d804b0b690ede27b85da875700e423a83b908ea37241db83e70aa232642918ca503620eac16586c31c2911fe09d8239027911e660d849e84e308bc1388c21172d11de2fd8c28889b30546f5444994f6185c6b944478bea2652177c70f129e24ca159c68f0cce1bdc159870f19460bbc35d894f167110ce112871e8847107c2bf8914804f16040138702883f203440589b712fe1ccc381407585ce0c4403a87110e1e2bf44cf86a115e9103e4e2832282d30b84118825d04b20a640b444058cba0b5c40e438d8d9e0e3468180d2871b1b3c5c1838c87e70bd4595426d851a08bc136411395da0814089832581be002207fc06d01fe0c921f6c67b170d0ed611b831d047308e416643b38d3e1a8433e89fb131e158c4a943ab8406347a1c9c21b13f90ab622c86a6834f06dc0d882ad00620f6c4d881a686a30d445aa436784360a641a0426b80e63332084c28d045e332c19f8ab1021200ac12d826a86c734140a1849b026a1af40cc434d845e198c2ad824511161764093834d065e050c61381790da6024c135414380da270c0a1435382aa0954036849a869b08bc331821b0682095c66581551af601b420942df95be360206ac0d505bd0cf611c82c4866f1b6c40581210a82249a19ac07711e90cb62ba863516910c9e2fb89e2864b01b424c849b070601ac011414380da050a191c8130fc603dc20e8798807b20343d789b70a562bc44eb803c863713e413340898fc220844178ad10b821bb4378808919c10c6635985e5136e1ebc60542f18da22c3451a42b3864a0c8c01886950cce0bc44a5843705661942178c6670d76193c159c2b30ded064622884571bae32dc509810b025227b40c8428196262bec35341e3837607fc1a28b4f009a06ec0ff834508de0a0434b8a271c220bc413988f303c623d41a38277068a11bc5018bb505ca0bcc44886af15ae172c6b8849b174d0a062d08bab0e2507fe10986a10e25078e473827311e62d6c312823b114506ee18c831b037600c419a869508a21aba0ddc31111220c5c43d822706320c6c01884510d2a013446885a105fa09cc47985df0bc2078c0dd8c8b0abe13a42138a031626230c53282830e35078e18c831b00620cb42378dac83770c6418d80310d2a11442d085df03fe23d42f084c10622224413988f3009a06ec4248a1310c60a245d341bb809a0c6418d803108a216842ef869503fe17840dd831710f60c4413988f303c6105414041bb8d7e06ea140c281112223d42b8832701d6218c12c83310d5d0c9e2608ba081a30ecc06842d9843e07a2168c38709ea11640f783c902c2005a0f7c38709ea1164645820703dd0a6e47a88dd185e2bc207bc8130fc6202c4bf80f6848b0a3422b845119962cba0ffcb591591060e2758ce48303086c1b18bea827f1a2447840cf82c22e1a066c53d126d025650e8b9c80ef01dc01c89b512ee04fc468852f08c201dc13988f700721b7c26088c30b062a743e18a19136e1ebc4178975012a1bb2058c181030607fc100892a80ef0b4c0588b7100ed02c643184850fba25dc10b8077009a234423088dd169a1edc50b883e80ef25dc027c48505a2237429c88f7016220b44db86ed0af211843d7850d07ee1bc40e4850f019e20cc3f180770bfe013c1a6801b0f460ddc26a83b51875013e058882f0f762374230804f090a14e426c8488816323742308505090a00e4122896b075500de01b80cd0161091647b857908c214e43db87bb0f3a208437686f1012b072428780cf0a1a0fdc3838703138a03f4211892680ef013c09f88d110f6237447b857908c2))) (q (ReplayFast.packedGroup 6 0x10436d880d101626dc50b80670eda016a033c079009a23445cd88dc80b71bc416789f50d2a043c01840418012013446888f9118e2d1c05d88e108ce2d2c3e18a190f5e32f4287850d0cba18c43da8ad100820f4a029c0090fcd014608b80d30125013e16283250599012e5f0829c808b193c0d3864c8073137c244848b00c6262a004c2d30011004e2b586fc801300e436f801300a600e44cc804d0012224427b800680270114459806712ee014447b8013009e234402588f50a5616ec10b80091122119c0ab87c3136e15f2028c04b11a20024448805110f6019c47a836d10c5014637f804b0b7600246a58890809f00e42de8009009616ec54588f710f6234427688910072279403388f506da31c2025c04b135a2372025c04500722374027827311ee0a7c02288d10096002444880010f86230c23385831166032c2688a9c8097012c02880451135012e02d805112de09cc42a86ff0e2e25dc43d829f0fba00244488077042e22ac42c804b0f81016e00488910072098c11f40518636228a025c0010f8500de11a8ae3073e03ec4b44029849a2f0a012c5f9190d004e54588c2801300a446181db10920144014802500ce23d410b8077009625dc004887b054600e413c88f1116625c445184c90026020c01b804d11ee015c3a88a19014612ac2f8805b07321e1413c821f183e01fc16c8173122d015e417858514d100de04188d102e214ac2d987c30f921ebc3aa87890a1e14340518b1f05b203f401b83d116a1014646e8025807225e4012404f92f22162025c2d310c5011e09b842e808b019c19a4029951225dc4d6806716e223d402788b2804b0a7c03b88b28013019c47a807711660fe4004804b004a01b4102847515da02a4167811311a21174023804511ea00a450d88f700ae01445f440578cae0dfc3df405191ee00a434383cb01421442004c04b004a01b4102847515da037c004810700d6044c27b85dc804b011401c83b900a2009405f8afa804b01440258039102e17e416180570ca60d6c0128bbf072900960288039102e0b0c2fc80570ca60d6c1ef83b9004a08c404b847907f215ba050c7750e05025e0288039102e0b0c2fc80570ca60d6c11884f71789015e589804500a202d457d40518072011402580f3102e08c40288641059211bc02b837d1b15015e24f80e91835014601c804b008a03cc40b83b900a2015c050849d093e0fe427b809681430df40568022812f13e401c8025008e205c02284910ade0f7c0ae81d280af00e4025804501e6014406d4025804a2492028c04b008a014407482c90c92015c24a826680af00e4025804501e6205c02381d30ffe10f404b40518072012c02280f300a20d6c3248bbf093d014601c804b008a03cc40b85f9008e194c15b826709f201441e286990752138c248812501dd014601c804712ee012c02280f30bf2099c02884f70772194c0128817056e35542d8805701de049457d40578922039c0e9811b087a00c2023c045009625dc01c84730772011c02b80b901e5015e23984ed0ffe007c076404780ae00e423983b9008a012c0508023090e011c07280f397c22a1c55740e5807211cc0508023090e036e40b82311835011e02388170bf20f7c6ba40a180ae00e423983b909da012c0d880a109322adc07a80ad8d862f841ad8d2c814300e4025847309da015c05082ed036200844bb80ad10621b0c5f08d2d124a0d8412f856e815b00e4025847309da015c05082ed036200841dc82b901ca036a050c1b1058a0b243618be11a5a24941b083cc80af11cc27680450096190451282c9162600745df8958808b012c4bb892b00da02b40d880450d862f8402b84ed0142038c01187ff01db0de41c083591355038e20a84128143193448783df0ffe008a04bc4f90751015e056804505862f8411886c30072012c4958025036e25dc59281410b62099c27c805100ae306c071811b00620f9404b864c80af00e44bb80450d86012c495806d015a06c40128be10282014459285b1058606dc02b849f014219341ef83e50046223c01840a18072099c27c80978cca07ea02bc04b125602b40d88039004a01145f082b70282099c2608b250b62108447a802912ee23dc16188d1036e0df4248835b06b2243c01180ef024a00c422084430d4a015c2338a9d14321f8461d88dc80af120439288be808b00e4025892b015a00940db81b100da25dc40b8aa3142a192c07982c7008a015c24c849b01fe2fd42058d47038a0e9c592816b012e33642d840978882046c018405780ce13b401c804b125602b40128aa312ee205c07985e500da21ec04b80570b6a2c9405080831185028627b84ed11ea00a446889770982028443d409789ee13b447a80290072012c49580ad004a23445518977098203cc2f2887b00f2025c08b871512360286050852b0eda217c10f820a808b012c07982c7007224ac55185e500da205c0568025036214940768acb1916008c2088111008a015c243849d00f215342608715014323dc47a802912ee2344025887b12360ad442d80a10f8a03e215ac21f1186082e2338935094d011605681b7022200c401c804b125600940d880f3058e03b40118411191601b440b85b51a8e124c592816b023616c44b8804482d700e419c86e2822300e4025892b015a00940d880f3058e03b40118c8b1546) (q (ReplayFast.packedGroup 6 0xbc40618afa866b2184033417b82f60652199cbbb0e0615e445f42a5842e0a940fd432f8aee15e4465432b93522e7445f41438286008a0dac6bd08e601b40ccc179033104160ea800e82030414080402d805a06d2155c6b70556143a194c22111210c960ce82b5196e086433580ab06910c8631e863b0d120f5218ec2351956003a18dc6c30bf617e4415431982ba194a180c52f14410bc605e82ef139207e2177c16b0bf219320fac32f1a360ca437e8b3f03e90b2e1658ae103ad0b2e36185f903f20b2a0ebc1b11a5a37240eb8d8a858b05f41278be905890bb62ba820a85b319341c5815d00450b4e0a08283050a0ae2168c703109e170215eccbd105909ee15e85fd04f601da05bc0b703f50b3610d8beb1642264a162c2b502b605f4161c1bf04150b0617182e515190afe292820a857b17f404342bb817a085a15cc1f903f5096e12d8620856f156c2af855d0da6291c51c42b5833a069c01142b38032065a158c4510872380c6cb42018426080435641fd842607f435642a7833a069c011821916421ac46e48d8c8197030c0e2812703f6055c06542a188a206fc2ef429f9b0600c213ac21b024e27f4521417f86c214a20b7c21b17d600645af82010329022e36886c30bea17dc1c6811b02de05fc04541479402086c0a3861a8117022c13a429d8d622d7c354820303fa0b2416280bd0d8629240f842979b920762142c5f715850a0e2fa8a9e84ff29ec500426783b6099a13ec5f515d109e62bc80888337377c11940a7821a066c00b828d0bea29ec05386a7010a2e941e142738da60d94087426f88aa130a0a5c28d168604641c4849f093229ec500814b010907360a0839b093e126c1c38381010a07e42fb8aaa835b0c2c0f181dd194a36dc01182c5039a06b422381f884cf074c0114263933a162c023402b8056011c538425f860e1c120e5c1cb02e600c2128c20b1a86085a0f7c3a3039e07ea0d5c2d107da07ba01ec467101a00f432d8cbc834b13bc019803107420692024c57b035500de2758036803b0074024404588ee011203ac38d00e9093e00e8296847f14142db42398a0a15c2005c5050015085e29088d08417146c46841fb8a3a23420fccdf111a107ce1f188d083c7154446841dd8aaa23420edc55911a1075e28b88d0816f02dc46840bd817a2342061c0c311a107561ee88d083a7155c46841cb8b4e23420e2c59711a106fe2c988d08367164446841a78a9e23420cec54b11a1060e2a488d082fb0f9c46841738b4623420b8c3d911a105ae1f488d082bb0f84468415b99fe23420abc47b11a1050623a88d0827b0a442b0413b815a221209bcdd51b8104b616b82b082370c5c178411785320d32089c6c303a9044626f85a480930774024403b89ea00ea087c6d302b5041e4c4806681ff0c4c63740fd8946060a03acbd300e903ee118848281f311cc51440f5846e0c72079c28d166103c623781d681df0a640ce40ed88e60c02074c67101e1014e403805281cf148c46840e58bea17dc04640df8db626246fa40dd8db602ee141887a8013002405d40db801229b2069c00907e1032e00485008183002445240bf8012137205ac0091b3d02b60048ada8153002440440a18012238204bc00909fd024e00482a0810f002443f40858012140a03fc009116d01de004886680d7002436a4067801223ca029c00911d5014600486c4809b0024028804d11e5014634782b30cce2c7437b82f7131e0bbc2038c84809b01fc033805100a61a3c232838d062201dc6ae857510c60134468806b0ff223d4473887b118609f410f86db101a202c4ef89b70f6a1a0465e8675142e2b4453585e90cbe021c042407f80a6237203bc68f184a1aec1c58311125601444d78169008a0374589406780a62374448838d009a2344033806b88ce230a033c38d009a234447a80670aee230a033c053071a1fe43478051009a234429580670fbe2d6c2e0821b1991019e3d7850f136e0c644bd82a70f69016e00480c111e50156004887f118e203c44a405383761a3c3898d5d0b9e078c10986a880a317cc34786650c9a01340df8403085a09441f5404180820c8411b86d1009a0144015805304ea05f40fc82c5059a015406f800a80a70144026802f06420ed40fe846480a300244798237009a0c84029805100b601045ad405b86421b4411b804d08fe2702028c3a300a20cf2029c053001201045ae404f88a60f0a020c041046e0c843688275009e04f441381f9161e06f4010801d039608dc19086d104ea05fc0f886c10bea04540188695197210c4355404f846e0c84368804104ea013c09d81f905760e8a027c23706420b3406f86d1008209d40268a0300a6016c033817f01a6003409a804f0c4600b414284bf09720ef41d240678082014c06f8a030da2082411b832104de09d4017817d040207cc486806b0d56188c205806708b60eec6a0406b849e0762033c40b168a116a02dc6d1041208dc190827500b605fc10081cf1971016e3688237064209d42fb827e80a71b444d14041864208dc026804104720b12020c041064208dc368804d00a207f465c8b6f039e023425985f5155501461d181bd003a2baa020c321046e013402881b30081014666e804e80831b4410480511972010404784bc808323d40288cb900a608dc026832108fe30dc13b812d00f2) (ReplayFast.packedGroup 6 0x42c013803f01bd042e35986590c7a0d54190403f90261f8c405867511221c743cb87210d6e108c64e892711e20bf4184805504d200fc23884e5069627ac5f08099058e0b3c42540cb8af216fc27280b681430044242800310c601c446e80a10157203406f40a190c213ac5ad84a3136e1de40008dd516121c04448873501421ed430086030dda091c29280591081028610f833d10f60d2c149830b12a101c646e8ced0ff2230c36d880d1016204c4ef87e9136e1de44bf87e315a2375438089c50e6a1cc43d080710d661adc234846b0292090c312811f06ea1074375861080e3285c4bf8b331b29000e0018b5b04762182030c6ad03ee115c0db8ca51419000e0018b5b00e20184406407180220444065886080c3030c47b886300062d6c00880011122218405580a10221000e001801100c2060c0d98bcf10c1018647888f710c6004400184e916b6086c06180710f0620b44308ad7173e1a1c38187050aea162417e8bcf172a149407881c114a60a4c410882310f61dec3f8821f14e62554030839080e329944db87ef067621842928ad704ca1a1c34e895503c2141c038400396b6086c0618011090a218c47b88f111860444406880b000625fc2c189c50215044602d86da80072d4c2dd89b70fde1c0419d86ef10c2000c56b83f50d0e2552085ca6508ce01c44168bbb10c21a1c56b407196a626dc3f780010d021ed4380833b160e08942998070820313a40c181b306c22f3c36981d28197032c6568b9e815f2bec35386a908a202ba069c177004501c639883d30ed601c2055c0cb1916156c335821901a602ac5218afa81a711645c080ca816f204c3f1880b12fe20344db8af10a56195c168404b809600c203dca1712fe133c233807b02022e72046c1c5016d01fe094807680f725fc03d8307177501ee50b897f099e119c5ce8bbb166612940f687fa80230044033407986160b7c66640118fae22cc004801110c601e44768ce911b62d9c26b880d130a26dc48186f106761bb416d862f178e0ffc032848e80f30044431807909ae237203cc0090db620344c28779018601e446e8d5712260194522407980121b6c40689b7181a1c044c286b7044608944c58d570911004603388b310c2004411d8b5a80ab02f458982f08023239c430886300aa004413d80c316b623dc43d8065043e1c645be880d05b60b740508a6500f623c2008c6d309de030c5ad84df00ca1c644068813130a00043a989111122055c1b0807f0b5a2aac1cf83a100f20234018821502720844008817a819713bc22c8dbd0bc6173c0194055815a030c461828912fa117c4068985136e0dfc3cf870100a9030e00488f481432e7c10d89e90cae2c4c3438afb024a0a3a043c6db1016285c4bf8b33066d01fe0d98157097101ee10f89b70ef208a43da893d1766118c491407785ca093a03ac0c3019620c415a40558222088c112898a806b1fac542401581560d12009cdc90062049c1a14009852a002400982f515422d6a009c067002619dc00488711542263c17b84110c362c0c311401396b6002601a8087002601dc03d81510012232c45f887310b608344dd804d043e22ac5b283be80130024430801300f601fc0508863137601dc00487f904f6119c0c383ad00aa299400a405591b622c448e8878802b00544594009802601ec03f80a108ce01dc47b800901a601d44dd87dd00a9028603b89bb07e6013445d886b11ca149c197813a80ff004c107407b802601dc10d829311ee28d418b8af90235004e0438077118626ec033807f00f61bfc00988b314ca21ec17d88628027086c17a829914260d9c5db8b29021627ec00981f480f701fc03383f304f621ec03d8077118626ec45984c50c5e2374676898d171622441cc81528027086c4ff898f002501fe149821b164e263c33e87d90de901ee0e3886080ef086c1c6815100ee19dc3368bc900fe01ec33b8781081a21c203fc66d0cee0aec5f5407793760e3447b838d010e0cd4165807b0cfe086c4ff898f00ee099c37c407b843627fc4c78beb16be1bf41ae8203035d01de19a82cb043627fc4c783ad010e014403b88b314ca021c10d846100f61b4c14981bd069228c408e82fd00fe15e429389f1135101fe46d885f1bb2251c144860c80f71184532818704f6218c00a88db045a0efa00ac8dd002a21ea03bc33505962994043807700fe028403d83bf0da606f419442cb843627fc4c78b2a8577086c1d98b5f1792080c22b898f1b1a31d2043c1c7010d053e0938315068d021e430829480f701dc03f80d3010e028410f83be802b019410f87650d720d3c39487530e5614dc29d848d1476053c1b7801500f6028a127cdc9068906f614982e706161e6c11b8741184e2b1456f8e130379085614487d483af17cc0eb817d049d076e36985750af2055c25a41d382ae082c0fd83571a55054e0a982e7057624841a6815a82a70b9c0ed81d30ce6008c0d8821502a60b2a15dc2e70df6248415d816b02fa19145f08dc9158900de33186bf006d0e6e2308b148733149c2bc8461101603dc6314395859e162a1bfc779130a2a140328a5c86f31a1c15688a286e3030c0e281fa86db22cc5be886286cb02b436d436182ae06cc25a435b93a22e2a1acc1c500610d3605e8a9a837306e402542b982b60ae219ec22308650ce60ae821705e3)))) (q (q (ReplayFast.packedGroup 6 0x18aa025c5f30cca01541628dc90096081457d815b06e206740eb82b480ef0e4c03b8ca5034e280c15340fd80ce03f403880cd819a030a085c4590cca02bc5c88127038a086408540cd822603344314113901a0d92085c2b50bbd03f643180c300060014046807101ef033c05f86da811b06cc6de808d034e280a07ac001132102360d98dbd1722086415a407180ce030c00280710006023407a88630356036207ac071030605041b880f70062084c03f8dc9140603d4035868301260d1c1a082c1194a175c2e68389082e075415c40f581ee060c0a083710062084c03f830b046e280c07a8457071207f46d1849e81eb329401181a901e903de0c1814108a206fc701820b140605c415840db81821b6a06cc0c1019e1b6a046c00500e2060c001808d01b21b6c03b80cf10c501de10d8393194a0a745018129054201da06cc1ab0181033e40680cd80022242046c393030605042f980af011a07c2057c665015d031e054880c817b031c39885330dd9001e29588130fc6202c4bf89df0af21c0c4e280f7083a1fec20f8088800b019c46e80c3000e001445984d70db6000c4898d2710c620344db85390de20b3c0e484d7130a204c3f187790bfe2c2405e88f11092031c0328351132d0016033800511ed02f63178bc707f60ffc2e084890aea117423080bc800b001446e40a9930a14bc4284005800e22cc00287dd0db6030c02488c2800b02a400388b3000a2372025c055040a193c32682d905de06dc0be82e50095001626b86db0186204c3f1880b12fe20344db84d70436001460b853902ae195c37882d1059e15d405e807901b6218a05ec05501ce05ac0be8be11bc502a600388631122030c000880d00af014436d4007800e019a016c6650be61c0c06c87068023054403580bc800f23dc061802d152223744318003070e0a44016800700221fe436d8891101625fc40689b7019a0e1c13082370616015c09e815302720762008c86311ee00b400380c311ba000c44880cf01fa000c44880cf0152004406dc80d101626dc4bf80cd961223c443d894d019a042c39840a988e6000c130830b01521b6c02b80db02262aaa02bc80b12fe015a06dc30b046e1b4c2398aab0c0a06b42fa80e5057207344948aef0395004600180cf0022237400180db105e277c07ec11f0db5036e2bc86650be626a438180d98f7e0bf4343838b008a059c2238b3d17c20b9416340cf88e60e1c27580ed01f2324c3ff8683138e1b0c1d08297027902f633280db05062f8202bc9a90af214ac207402d90c6030c10d8003024a015c01680d900d6033c1c4838117c2036c47b813501fa280c0a080bc81b7199450a828500d9033e06c87f90db6202c092802d0006015c10d88f701fa20a40a082fd010a033c089849903c604d206cc02d00060494239811b01b623dc05486db0712015c10d81351406036405ec0bd022904d610d8780822b077415240db91ee00b400180a90db6049402b821b019e1b0c2fa85f7027a05140b0861501b207e406d81dd03c6008a06dc0a901b60b4c02c81cb072a092a067c0a90db620343bc89b70006186c30f8657028a1bb429280db00b2282443d402d91ee000c0928057005a1fe436d880b12fe20343bc806b070e0c9c10d80fd019e1b0c2fa813d03f2058430a832d0e0e1c0c17e8687058e1aac22a8ca481fb1fe436d80d9800a2372067ca99070e280430f86c71406051410e81dd048e016406c402d864e2a6427580f901fa0a1c0768c930bea280c3e9883d019e12e401680231b92078c08a823e80af086c02b88910002203440886da823f1384451405795720e1c148811f0ff21b6c40689df0002223444c886d1126015c444411f953213ac07e8287023e280c16a80cf111a226401184e50b7e00140f141258436000c149812502760c2c11b814902a204d43fc838715320c9c36d813d02c20cb40a388e511fa232c01e81530d7617d43a081f90745054e5008ad5140602f46db413582a205241858293043600640428197107605b409a804700da054c30b8389070232940f880b90591054e24e87ff14061f4c5fe861a82a317cc3328291050a0a0c1c481f1017236da0a4c23706160a4c369847312a21d046138a1505062c3c50182e51b022b7c1644147901625fc11b82610e0e271446e8323000a14940e681ee82772244092c22105aa000440686db09821fe423980a9023f18b410380590a4a0eba08dc5f30cca051a001c00300cd00be017869103ed0056645821905c60052088c5890e0d042e58083048013002411c40418012010206fc00916c1032e0048c52816f00246ab40ab80122522050c0090ae500fe0048684802311cc01f80551b9205cc0084071830613a408081b30bba17645e7812908a228141d28c1b0941000e00188e6807f00fc02a8ca51b160b1c0d88be1004605ac0ee8216800b15e405b40038012000c002820d10c623d40268b53053500fe0f186690671009e02a82c70b1637240e5801182fa039a002c0c3000623dc0558003000a20bc4ef80de800b0044242800310c601c446e80a110c213ac5ad800111221adc00289c5004e21ec539891f01bd009e149830b03b60e7c4a8400580221214001886300e2128c4db870111ba3754584872101421de45ad821b0196001400086270e621eac3b5871d0fee1da43f781750346) (q (ReplayFast.packedGroup 6 0x22cc5c585410092131422f880d101623744db897f0242198402e841b010e0d6c38387050d1615d44788245064a177c7018127050100d600088c3051a08bc5a1803516b6218433181b50042016c01d897d000f001c46e403580020a341178b43118605045ad88610436198c22a802107de016c01d897d11ba33b4406880b13be2c6c56889b712fe1a1c3308035138a1aac4938669027d01762a18790803b000414c81b31b7a2e7c00e82b4806f030c01b88e680730bfc113897f0cea02a440f403791ee02f42dd805d006e128c44888b301a61b6c406880b130a26dc06886610071034e26f88b281a3224443d82ff044e25fc33a8401015329cc21480a8818f01c44ba80d5122102f601b805111ce23dc01b80bc8153040c2c7405d815200dc019c001051a1b4c1178b5b10c203fc2778005019a069401984b68073137c230852f122208ac02e8038817f0004122828d029e017e32b805f16a502a60618b5b00021b4c117803701fe218410d8051000a23dc36d880d136e277c43086d3006e02f446d88b119d2014c489833b02ae072c32b84bf011e02a205ec6db10261f8c405897f101a26dc4c28815112223744598661122614e429f8aff083a375438e87310c12182c3008915026e122438286b716aa079c0f5813281532bec2b68030812705f42204037806e2d6a03fc00108e613a454185ad00fe332c18985990ba631b43ab855b02b233ca03fc001048a0a34369847309d22a0c1368b2f0042038c3ab8201006501f6000815f02aa322c0a1407b8002086c14c84e908e6375c1b389a508ae156c0718353024e174c3568c49032500de0008473006e13a4541886100761164010814d016500de0618b5b00f600dc47b88dd00fe139406e4037800201ec430803703c601f203dc07b16b5014e03888ef11b6014c040c52b04f101fe46e84e5000d01ee430800109d61b4c1178663000a01dc1c1892d154a023c11f8431078101de00084eb0da608bc07f800503962a92038c2410001019617e8a1e808b0c0c088404195e21bb429788ae806b16341818706800300040334005873e0e846658ddc8003218c1448000800714ac457400180ce030c0388041000a218c1068001000602b446188b310f62124297821f00ca020c01a8189031a1d32001c00100ee01c40028863041a000c11d807b055e0e5c4484001800201dc0228002800301dc00181ab0b7601c4020800510c60834060807b18be2244461887b1146000423380830e9e1e0c3e184a903d2109404080d080f70e4c188820904ea329435f82cd0386060203bc0c3000617fc002820d009a218c03880771186237401e810680ef1fe446f88c50a5615dc23386db101a277c4db87af197a2b44535850d07ee2f1a038c38d000901861cf8b188083019c06180050b3e0102022c1ab152101060028863071a0134020820d0ff21b6c4068001111a224c444803d8aee00f2016ca0301a5006e4c38bbb1232222200ac31f175d0016002806680232874381400591ee218c038801b000a031c03b80c30022036c40680610186000c06d880d136e2c1c405897f00f60c3c13a81270be619940168015008a297a008c01b018e01dc0618011055e1b6c4068061916602a446140118036031c03b80c300e2001400180110006030436d880d101626dc4bf8b0700c201ee46188a311e201ec4a680bc80c317cc3328afb005a01841c5864d0aea322c1ed82b080230e4c008821b0126157c0948de100fd024e1c98a03004605840b7407f84360e4c01880d908a22c8c7014077818e01c400d800500ee02fc03f80c2808b0c3c09384570d46329402283431b6e024a05fc59d024e13a412485dd1682290a03bc0c3018e01c400d807700ff02fc36d880d130a2e64459406195f600c46e4821300fe280c0304077800a000c2518c9f09d20b0403b85d3019221046e48be1139d031e06380c2819f033406740c7800a000c0d58071003603d406680c681eb06ac06780c79166031c46140cf819e005c02a84ef035611641e3854507420024018821300fd033e02a84ef03560e4c10d89e9001204a41af807e80e3019c0388862819b049c22c80ce80e301c400280031122033406180f5017e049c22c80cf0159033606680c281b3280c0f885f316bd03360d580f50982030416a81ab0442049c2ce85dd0a4a1b941d7814500b20332063c0c71715033e2ce84ef0bc101c60338071018501de64582190abe280c05782830d621aa45908b5f0baa172462483a50406006415b83471c320654049407190c601dc06c807700e2001429280031122088407a82d50dca0ebc260814500b202fc066c4730abe322c4ae849d1406086435d86b1164217245e5407781860014431807705aa088400181ab06d901de00181ab110e033c38c407180e201dc43180d9018501de43188f70186001403880f708e613a43d484990ba601645028031042622440008b6b105a195c354868704061c0c5da85750fa612da038c071000a000c0d580cc80e30014001805589de116443285d9025200cc5018a2a8097069c17282a1053d006e03388f710c603f40388005000617fc0258077018623c442488b300aa230c22f8541098a2e2c406880b130a26dc3f7897f142e1a34606894d16661cc400d8337060e1e8c38281e50c560eb43cf895f06ee17b431f4055811a) (ReplayFast.packedGroup 6 0x14ac461886108ce11540128a6516a60cec62c8cbd10362244416879d05560caa012c0010a56086c589804519961aac3438333085620cc16787e30fb604744d940218042000c012805500c22a42012cb5b0043237447b800102c62184000800302c6001c13b8037012e00e4461802502ba0082012c57b00d2208441287bb14321f8c459853907610086010821b0cd2011401286bb0632228422240258332009402d40398002000c0b1800704ee00dc04b821b0ff232dc0278069103620944bf87e3007a05fc52883c10886113c6658039067d00f60008037003e086c117803f007a017201fc52501960284070803f01ce15d4168406996a6305c459405d803e000410b820b175a15d44d3404f800232dc0b18037009e05f4665836680b7000411780ff033204c4079404f800232dc00f804f04a2035a027c001045e037a01ec001196e380406f8250807304742e285c70af6356a01bc001045e06d433181e3006a021405a83630f1e094201ac001045e198c0f181b504360e0c24f803704aa064c0bc8035001d00de00081b5045e198c0f18383093e0c7401ac1d504a1000e00180058176001a001c001000e09dc0018b5b0152147c48682728007000401b8891000e058c4308001045e1b4c07f804f02c6086c13b8005007200d400188dd007a29945a9833b103625fc3ce88f7135215e41558301116500f60228657057a00f2027c0010da61f1c0794045889e1a44355403d8002195c5898af105e620943f188f7135215e417e85c3023a0d0a01ac00109d600d201cc001000a058c11786d301fe09dc0ab8077039612fc04780310832113c01c803d0d0e10e4022881b057e0cea022ca6511ee1fb44bf870505fa027c4a887ad069623c44598a63055206845bc8742807b000401c821b0d561104055840903e603bc6ef8d4680731a4404940378db2001a01ac66308aa0e0c1e040038a5e000a016c19b0001007e000815b02aa139a00dc6db010e1fe2003c007018500660278060800f000400c8007041a058c4488a91003616ec2cf81ab071a0e6c0568849037621ec45988c3044e14bc041801f0e9e1e0c3e181e904d22764212873703161d8c05180a500c6048a00fc001041a06ac1c6839b130a1ed424485e506d62b5461f861b196e008c0ff8af68037001c026820d11e2237427286db007a0e3446140198002001c0268a6516a6083400c8b5b03be2244459887b044e0c0200cc007009a083447388f116b6218400c823b11ba296c609401980020a64260801b171208ec54180c1003201f403d859b0c520644691825680370e343fc40078186001c47b400980d200dc02a40078012224401a85ff0072001c016839b003e016c06d82af101a202c4c289b712fe011400d88b30a5e01745fd897509120b5c1ff8bc70d12035202dc035001200e4003802d003e02b436d880d101626dc4bf801b11661a1c5fd86570559007e000800702c62a4400bc001048a0a340b1801700b6007c1798373165e0dec665839d0785016e0008163002e09145018119055a2e441c2821307860a44265402d800200d40d580db101625fc02d806b00361a1c016801f05e601bc2af823300da127c1c082351a16185c363402d811a0e24016408d8002280c086808d14f6127c24e8c8b0ba2109a046c0011406043431081651916127c12686c680b70004117828d048a2d0c50181190712156c086823d093e105c53d800f07ae1884665825506860be41a040078ff2001c36d404f800208bc1468b4302320e245018a0108aa029a01cc001006a058c004889115220eb402d85bb0356042c22c8113136e013c05686db101625fc01c88b30a820174346808d06f2280c0d38e030aea1002027c057009d016e000803502c62a443fc86db101625fc04c806100b5026602a805a811b1c1448c841b080a21f202bc001051a007c09481a7165e0a84665404f8002058c00b8057048a280c08c8b91055a06741c28213009e105c21a869c80d30004122828d045e05045a18183140604641c4823d082e041424f4061812e005c1378001002e0a3465b811919e60dcc2fa837b07923114064861a80af000414683fd02b617cc074829115aa2aa4011837b196e01a4700405580020a3411781411686280c08c838903c6127c13f80b480130004030803502c62a44043801700ae13bc02a8459015e15141e480d300120dec30c80eb046a342a02bc0bd00ad01860008891006a17fc0b18a91011a018404380510db620344058813130a26dc4bf86750fc622cc02e809d11ba2bfc48985390de2107406a83ff089a026424740d585ae1cc45e3812d04bd027604e887a810f000407c8a7b01d90186000808d02c6021c03040d389de11645c882ad078e084c26540af819a02ba068c00102c608bc369828d0a3e09c44868546817b277c02880bc80c3000414686d302c6055c1fe8017186609c408780e506f60e7c0308ad50c360f0c0f98cb701931a9408440bd91ba02060388080815300040b18473045e0a345a1811914060e2411e8272810f000411786d3051a2d0c1fe8119021e2e5c0f180c903aa12c40cf4037800211cc117828d1686280c08c81e3029500d606188f7006a00dc448887b118625f448f8d6a807300e4439405b99da100201ac03511cd012643084f5022d00d6000828d006e224447b88c3006a))) (q (q (ReplayFast.packedGroup 5 0x25fc021802100ba00ac56f800b137a01ac47b82fd140d00de0108025068a360c10c8af3008e00d401b8b3c80eb000c01f805f051501ae0f181d50415017e001802104d6022202ac3ff00a9015e4058a1713be020419788cb146e220a004c141001201ac04d809300ee015c24f4013813a0084006801280530134001805f012e02640468043011e01ac0144039861e01d2008c0250b1600440fd402f804201fc18781b8802700e410d801302522c4c017409d861a06dc0454099800600340218021061633345d68bb1031e0d0204bc003004a01a433484730006017c0128021001a086c0468069011e026404b8aab14c20df41ef8369030a0e7c159405783c6077402b80170045026e01281410d8d0006131800081330c6c0004097863a0002014c0290001024e224800081230d9c000408f82d20002046c0c50001022e0e880008113035c000408584660002038c071071d020e1b980008087010c000407f81f6000203ec91b000101ee074800080ef29ec000406f935e0002007c00f000101a6331800080cb0ba4000406198a2000202fcdcd000101764ed800080b72fbc00040579a2a000202ac0711935013e175800080932d0c000403f95ce000201eca11000100e65098000806f01bc000403584ba0002013c25900010096118800080430b84000401d84a6000200bc1650001003614c8000800f000410d82e1135e0c4469b40058002055c1708231004d000e0018007000a0a2c2cf8007000a09dc001828b001a000409780910f4a00040978317045e2d0c08c8a030712022c12d400d96b60016002800103be000e061800d000e0a2c0068a91001a000c00b8b5a802306fc1ac400d800e02ec0068003002223dc0008163043602fc00e886115ae1a1c4598a571185007600081630091004600188f70002001c13b8163043602fc008886113d22e7c343801d0a4a0194078401d800227a43438b9f003e0074204802106ce0b0c6654021803e0b3c377881b12fe0bb4381401d80ae0082008c001000e09dc0b1803510c10036003800d05160034001807f01a22d6a006c0010006001c13b8163004a0074537800d165a2184297821b08b227a40668b9f00be1a1c0088a1f0aea0bf40788dbc801b000410d847309d22a0c03e807b0326346c71089ed001a049c12480b2803b000c01b801d0002058c430403782ae06cc2748183020236f42e98a05093100960008163000601fc0194021800232dc6b1802280070014001802116b60064548402191ee01c400180210ff2001c46e832f0a56009404488c30f7628645d1809b122222ca012c001045e198c00382771686000c0108163065e) (ReplayFast.packedGroup 4 0x1d415186db0f7220340318985136e1d2437880550dd900260018021004a00e40048a03005a09f4153815b03f20042004c12900950006002800700be0024001803f11662a4403a82a311ba014436d8539101a26144db86f10dda072432b827d00021d241ff80c68003000c01080250002021401a81f9002e0172000c00300420094039800b000200f2005c003004a016400e848f06d604f2004c005000600fc54880210be6027403d80b10cca2b540308ae90046020c01780b9006201f41988044800f0014001803f152206ac04388dd0ff20064004828b00ae006a002c86116b6000c002823b000d00165ad821b001a000c01080c3001622cc430800516a6003c461805f00262b5c048868705fa372421f843911ee025450f801f057d003e0028b5b001a000c0108861004a003c00980cd012237242b38c8d004d004e061800b116602dc028833b13720372007cb5b001a000c010800b004a013c18586d3002a00cc09589bc800b030c00588b316b6000c1518013016e014400288c300be03744068985136e29d437886ed07fe01c2002c0c30016000c5ad801300a222cc05b8021000a01e406e880d13be26144db874900821824029400b96b600a40018861004a00340248065011a01b401d800700d21154047800f029a1fe404c80dd1016)) (q (ReplayFast.packedGroup 1 0xd4042805b008e2b341098e1115ae073a004c00303562b7c01b4007800600fc00240018186001c0028003007e2a440008009019e02b4459852f08c2) (ReplayFast.packedGroup 0 0x338007000201345488003000a0094010806f06220e34045800900e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h32 h51 h52 h58 h59 h61 h64 h76 h115 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u12 := (R (R (R Z4026 u51 51) u76 76) u115 115)
  have u96 := (R (R (R Z4096 u32 32) u51 51) u115 115)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R u52 Z2542 52)⟩,⟨⟨(R u12 Z481 12),Z4075,(R u12 Z481 12),(R u12 Z481 12)⟩,Z1384,(R u121 Z2107 121),Z2796⟩,⟨⟨(R u7 Z703 7),Z4166,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,(R Z2273 u76 76),Z3231⟩,⟨(R (R Z948 u67 67) u115 115),Z1727,Z2392,Z3572⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),(R u7 Z1971 7),(R Z2592 u122 122)⟩,⟨⟨(R u12 Z550 12),Z4106,(R u12 Z550 12),(R u12 Z550 12)⟩,(R Z1425 u76 76),(R Z2169 u122 122),(R u120 Z2889 120)⟩,⟨(R u12 Z752 12),Z1573,(R Z2327 u125 125),Z3327⟩,⟨Z1022,Z1777,Z2418,Z3635⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4038,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1269,Z2005,Z2730⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,Z1468,Z2223,(R u121 Z2942 121)⟩,⟨(R u65 Z837 65),(R (R u96 Z1635 96) u128 128),Z2346,Z3385⟩,⟨Z1057,(R Z1846 u116 116),(R Z2456 u64 64),Z3716⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4056,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1322,(R u57 Z2070 57),Z2771⟩,⟨⟨(R u70 Z668 70),Z4144,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1508 96),Z2240,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨Z884,(R u65 Z1679 65),Z2369,Z3470⟩,⟨Z1110,Z1886,(R Z2486 u128 128),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1164,(R u70 Z1941 70),(R u52 Z2553 52)⟩,⟨⟨(R Z500 u3 3),Z4080,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u12 Z1391 12),(R Z2138 u58 58),Z2820⟩,⟨(R u71 Z717 71),(R Z1555 u32 32),Z2283,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u52 Z955 52),Z1736,Z2398,Z3579⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1232 57),(R u7 Z1978 7),(R u52 Z2663 52)⟩,⟨⟨Z580,Z4112,Z580,Z580⟩,Z1439,(R Z2194 u59 59),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R u96 Z781 96),Z1586,Z2331,Z3337⟩,⟨Z1032,(R (R Z1797 u67 67) u115 115),Z2422,Z3654⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4042 u51 51) u115 115),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1294 u58 58),(R (R Z2034 u8 8) u56 56),Z2742⟩,⟨⟨(R Z628 u69 69),Z4130,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2228,(R u121 Z3026 121)⟩,⟨Z854,(R (R u96 Z1639 96) u128 128),Z2356,Z3425⟩,⟨(R u6 Z1077 6),(R Z1851 u116 116),Z2463,Z3724⟩⟩,⟨⟨⟨Z453,Z4061,Z453,Z453⟩,(R Z1346 u59 59),(R u57 Z2078 57),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z676 70),Z4148,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,Z2250,Z3158⟩,⟨(R Z894 u66 66),Z1687,Z2376,Z3500⟩,⟨(R u7 Z1127 7),Z1895,(R u57 Z2496 57),Z3776⟩⟩⟩,⟨⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u120 Z1196 120),(R u70 Z1949 70),(R Z2566 u58 58)⟩,⟨⟨(R (R Z521 u67 67) u76 76),(R (R Z4084 u51 51) u115 115),(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1405,Z2154,(R u120 Z2835 120)⟩,⟨(R u71 Z726 71),(R u96 Z1564 96),(R Z2302 u61 61),(R (R Z3260 u125 125) u128 128)⟩,⟨Z998,(R Z1745 u66 66),Z2409,Z3596⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3884,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1249 121),(R u71 Z1993 71),Z2706⟩,⟨⟨(R Z601 u5 5),Z4116,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1453 u61 61),Z2205,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u1 Z802 1),(R u96 Z1618 96),Z2336,Z3372⟩,⟨Z1039,Z1803,Z2429,Z3690⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4047,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1307,(R u120 Z2045 120),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z644 6),(R (R Z4134 u51 51) u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R u12 Z2232 12),(R u121 Z3038 121)⟩,⟨(R Z868 u2 2),(R u1 Z1655 1),Z2360,Z3434⟩,⟨(R u70 Z1093 70),Z1866,Z2472,Z3739⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4066,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1372,Z2086,Z2786⟩,⟨⟨Z686,(R (R Z4153 u51 51) u115 115),Z686,Z686⟩,(R u96 Z1518 96),Z2255,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z899,Z1707,Z2380,Z3524⟩,⟨(R u71 Z1139 71),(R u6 Z1909 6),(R Z2511 u51 51),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3868,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u120 (R u96 Z1204 96) 120),Z1958,Z2586⟩,⟨⟨(R u12 Z528 12),Z4089,(R u12 Z528 12),(R u12 Z528 12)⟩,(R u96 Z1412 96),(R Z2164 u122 122),Z2846⟩,⟨(R u71 Z732 71),(R u96 Z1569 96),Z2317,Z3318⟩,⟨(R Z1003 u116 116),Z1751,Z2413,Z3610⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4033,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1257 121),(R u71 Z2000 71),(R Z2721 u61 61)⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,Z1460,Z2219,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u65 Z828 65),(R u96 Z1625 96),Z2341,Z3378⟩,⟨Z1048,Z1821,Z2433,Z3708⟩⟩,⟨⟨⟨Z421,Z4052,Z421,Z421⟩,(R Z1318 u122 122),(R u120 Z2054 120),Z2758⟩,⟨⟨(R u6 Z653 6),Z4139,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,(R u12 Z2236 12),(R u52 Z3072 52)⟩,⟨Z876,(R u65 Z1670 65),Z2365,Z3443⟩,⟨(R u70 Z1100 70),Z1880,(R Z2482 u128 128),Z3756⟩⟩,⟨⟨⟨Z474,Z4070,Z474,Z474⟩,Z1377,(R u121 Z2100 121),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z695 7),Z4159,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1523 96),Z2263,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z926,Z1721,Z2385,Z3564⟩,⟨(R u71 Z1148 71),(R u6 Z1918 6),(R u121 Z2531 121),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R u52 Z2545 52)⟩,⟨⟨(R u12 Z484 12),Z4076,(R u12 Z484 12),(R u12 Z484 12)⟩,(R u12 Z1385 12),(R u121 Z2109 121),Z2797⟩,⟨⟨(R u7 Z704 7),Z4167,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1550,(R Z2274 u76 76),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z949 u67 67) u115 115),Z1730,Z2394,Z3574⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3877,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1225 57),(R u7 Z1974 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u12 Z551 12),(R (R Z4107 u51 51) u115 115),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1428,Z2170,(R u120 Z2895 120)⟩,⟨(R (R Z763 u8 8) u32 32),Z1575,(R Z2328 u125 125),Z3328⟩,⟨(R Z1025 u5 5),Z1783,Z2419,Z3641⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4039,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1291 u58 58),Z2011,Z2733⟩,⟨⟨Z622,(R (R Z4126 u51 51) u115 115),Z622,Z622⟩,Z1471,Z2224,(R u121 Z2943 121)⟩,⟨Z840,(R (R u96 Z1636 96) u128 128),Z2348,Z3386⟩,⟨(R u6 Z1063 6),(R Z1848 u116 116),(R Z2458 u64 64),Z3718⟩⟩,⟨⟨⟨(R u12 Z434 12),(R (R Z4057 u51 51) u115 115),(R u12 Z434 12),(R u12 Z434 12)⟩,Z1328,(R u57 Z2072 57),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z670 70),Z4145,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1509 96),(R u12 Z2241 12),(R (R Z3101 u122 122) u128 128)⟩,⟨Z886,(R u65 Z1682 65),Z2371,Z3472⟩,⟨(R u7 Z1122 7),Z1889,(R Z2487 u128 128),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1191 96),(R u70 Z1944 70),(R u52 Z2554 52)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u12 Z1395 12),(R Z2140 u58 58),Z2821⟩,⟨(R u71 Z720 71),(R u96 Z1561 96),Z2289,Z3254⟩,⟨(R u52 Z961 52),(R Z1741 u66 66),Z2399,Z3589⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1234 57),Z1979,(R u52 Z2667 52)⟩,⟨⟨Z590,Z4113,Z590,Z590⟩,Z1440,(R Z2195 u59 59),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R (R Z787 u72 72) u76 76),(R u96 Z1614 96),Z2332,Z3339⟩,⟨Z1034,(R (R Z1798 u67 67) u115 115),Z2424,Z3661⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4043,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1295 u58 58),(R u120 Z2040 120),Z2745⟩,⟨⟨(R u6 Z635 6),Z4131,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1479 u125 125),Z2229,(R u121 Z3028 121)⟩,⟨Z856,Z1640,Z2357,Z3427⟩,⟨(R u70 Z1086 70),Z1852,Z2466,Z3733⟩⟩,⟨⟨⟨Z454,Z4062,Z454,Z454⟩,Z1369,(R u57 Z2080 57),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z677 70),Z4150,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,Z2251,Z3178⟩,⟨(R Z895 u66 66),Z1693,Z2377,Z3517⟩,⟨(R u7 Z1129 7),(R Z1900 u69 69),(R u57 Z2497 57),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3863,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 (R u96 Z1198 96) 120),(R u70 Z1950 70),Z2573⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z4085,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R u96 Z1406 96),Z2156,(R u120 Z2836 120)⟩,⟨(R u71 Z727 71),(R u96 Z1565 96),Z2304,(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z999 u116 116),Z1746,Z2410,Z3602⟩⟩,⟨⟨⟨Z368,Z3885,Z368,Z368⟩,(R u121 Z1251 121),(R u71 Z1994 71),Z2707⟩,⟨⟨(R Z602 u5 5),(R (R Z4117 u51 51) u115 115),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1456,Z2209,(R u57 Z2926 57)⟩,⟨Z814,(R u96 Z1619 96),Z2337,Z3373⟩,⟨Z1041,(R u52 Z1809 52),Z2430,Z3696⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4048,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1309,Z2048,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4135,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,(R u12 Z2233 12),(R u121 Z3041 121)⟩,⟨Z872,(R u1 Z1656 1),Z2361,Z3437⟩,⟨(R u70 Z1095 70),Z1869,Z2474,Z3742⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4067,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1373,(R u121 Z2093 121),Z2787⟩,⟨⟨(R u7 Z688 7),(R (R Z4155 u51 51) u115 115),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1519 96),Z2257,(R (R Z3183 u58 58) u61 61)⟩,⟨Z900,Z1710,Z2381,Z3539⟩,⟨(R u71 Z1142 71),(R u6 Z1912 6),(R u121 Z2519 121),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3873,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u120 (R u96 Z1207 96) 120),(R u7 Z1965 7),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u12 Z530 12),Z4102,(R u12 Z530 12),(R u12 Z530 12)⟩,(R u96 Z1414 96),(R Z2166 u122 122),Z2847⟩,⟨Z735,(R u96 Z1570 96),(R Z2323 u125 125),Z3319⟩,⟨Z1004,(R (R Z1769 u3 3) u51 51),Z2414,Z3613⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4034,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1258 121),(R u71 Z2002 71),(R Z2722 u61 61)⟩,⟨⟨Z613,Z4122,Z613,Z613⟩,Z1462,Z2220,(R u121 Z2936 121)⟩,⟨(R u65 Z830 65),(R u96 Z1627 96),Z2342,Z3380⟩,⟨(R Z1051 u69 69),Z1826,Z2435,Z3710⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4053,(R u12 Z424 12),(R u12 Z424 12)⟩,(R Z1319 u122 122),(R Z2059 u72 72),Z2761⟩,⟨⟨(R u70 Z661 70),Z4140,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2237,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z878,(R u65 Z1673 65),Z2366,Z3445⟩,⟨(R u70 Z1102 70),Z1881,Z2483,Z3757⟩⟩,⟨⟨⟨(R u12 Z477 12),(R (R Z4071 u51 51) u115 115),(R u12 Z477 12),(R u12 Z477 12)⟩,(R u12 Z1378 12),(R u121 Z2102 121),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z697 7),Z4160,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1532,Z2266,(R (R Z3209 u122 122) u125 125)⟩,⟨Z929,Z1722,Z2388,Z3566⟩,⟨(R u71 Z1150 71),(R u6 Z1921 6),(R u121 Z2532 121),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,(R u70 Z1938 70),Z2547⟩,⟨⟨Z490,Z4078,Z490,Z490⟩,(R u12 Z1389 12),Z2117,Z2804⟩,⟨(R u7 Z706 7),Z1552,Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z950 u67 67) u115 115),Z1731,Z2395,Z3575⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3878,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1226 57),(R u7 Z1976 7),(R u52 Z2661 52)⟩,⟨⟨(R u12 Z552 12),Z4110,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1431,(R Z2191 u59 59),(R u120 Z2901 120)⟩,⟨(R u96 Z768 96),Z1576,Z2329,Z3331⟩,⟨(R Z1027 u5 5),(R (R Z1795 u67 67) u115 115),Z2420,Z3642⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4040,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1292 u58 58),Z2016,Z2736⟩,⟨⟨Z625,Z4127,Z625,Z625⟩,(R Z1476 u125 125),Z2226,(R u121 Z2944 121)⟩,⟨Z845,(R (R u96 Z1637 96) u128 128),Z2351,Z3388⟩,⟨(R u6 Z1067 6),(R Z1849 u116 116),(R Z2460 u64 64),Z3719⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4058,(R u12 Z437 12),(R u12 Z437 12)⟩,(R Z1344 u59 59),(R u57 Z2074 57),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z673 70),Z4146,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1510 96),(R u12 Z2242 12),(R (R Z3102 u116 116) u122 122)⟩,⟨Z889,(R u65 Z1684 65),Z2372,Z3486⟩,⟨(R u7 Z1124 7),Z1890,Z2488,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1193 120),(R u70 Z1946 70),(R u52 Z2557 52)⟩,⟨⟨Z516,Z4082,Z516,Z516⟩,(R u96 Z1402 96),(R Z2141 u58 58),(R (R Z2829 u51 51) u56 56)⟩,⟨(R u71 Z721 71),(R u96 Z1562 96),(R Z2297 u61 61),(R (R Z3258 u125 125) u128 128)⟩,⟨(R u52 Z967 52),(R Z1742 u66 66),Z2401,Z3591⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R (R u52 (R Z2668 u51 51) 52) u56 56)⟩,⟨⟨Z596,Z4114,Z596,Z596⟩,(R Z1450 u61 61),(R Z2196 u59 59),(R (R u120 Z2909 120) u128 128)⟩,⟨Z792,(R u96 Z1615 96),Z2333,Z3341⟩,⟨Z1035,Z1799,Z2425,Z3663⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4045,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1303,Z2042,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4132,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1480 u125 125),(R u12 Z2230 12),(R u121 Z3029 121)⟩,⟨Z860,(R u1 Z1647 1),Z2358,Z3432⟩,⟨(R u70 Z1089 70),Z1858,Z2468,Z3735⟩⟩,⟨⟨⟨Z457,Z4063,Z457,Z457⟩,Z1370,(R u57 Z2081 57),Z2784⟩,⟨⟨(R u70 Z679 70),Z4151,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2252,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z896 u66 66),Z1698,Z2378,Z3519⟩,⟨(R u7 Z1130 7),(R Z1901 u69 69),(R u57 Z2505 57),Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3864,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u96 Z1200 96),(R u70 Z1951 70),Z2574⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z4087,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R u96 Z1408 96),Z2158,(R u120 Z2840 120)⟩,⟨(R u71 Z729 71),(R u96 Z1566 96),Z2306,(R Z3263 u125 125)⟩,⟨(R Z1000 u116 116),Z1747,Z2411,Z3606⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1252 121),(R u71 Z1997 71),Z2710⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1457,Z2217,(R u57 Z2927 57)⟩,⟨(R u65 Z821 65),(R u96 Z1621 96),Z2339,Z3375⟩,⟨Z1043,(R u52 Z1811 52),Z2431,Z3703⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4049,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1312,(R u120 Z2049 120),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4137,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2234,(R Z3050 u115 115)⟩,⟨Z873,(R u1 Z1658 1),Z2362,Z3439⟩,⟨(R u70 Z1097 70),(R Z1874 u5 5),Z2476,Z3746⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4068,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1374,(R u121 Z2096 121),Z2788⟩,⟨⟨(R u7 Z691 7),(R (R Z4156 u51 51) u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1520 96),Z2260,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z921 u3 3) u51 51),(R Z1715 u2 2),Z2382,Z3540⟩,⟨(R u71 Z1144 71),(R u6 Z1914 6),(R u121 Z2522 121),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1216,(R u7 Z1967 7),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u12 Z533 12),Z4103,(R u12 Z533 12),(R u12 Z533 12)⟩,Z1416,(R Z2167 u122 122),(R Z2858 u115 115)⟩,⟨Z739,Z1571,(R Z2325 u125 125),Z3320⟩,⟨Z1013,Z1773,Z2415,Z3620⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4036,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1260 121),(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,Z1465,Z2221,(R u121 Z2937 121)⟩,⟨(R u65 Z832 65),(R u96 Z1630 96),Z2343,Z3382⟩,⟨(R Z1053 u69 69),Z1827,Z2439,Z3713⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4054,(R u12 Z425 12),(R u12 Z425 12)⟩,(R Z1320 u122 122),Z2064,Z2762⟩,⟨⟨(R u70 Z664 70),(R (R Z4141 u51 51) u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,(R u12 Z2238 12),Z3088⟩,⟨Z880,(R u65 Z1675 65),Z2367,Z3446⟩,⟨(R u70 Z1103 70),Z1883,(R Z2484 u128 128),Z3758⟩⟩,⟨⟨⟨(R u12 Z478 12),Z4072,(R u12 Z478 12),(R u12 Z478 12)⟩,Z1379,(R u121 Z2104 121),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z700 7),Z4161,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,(R Z2271 u76 76),(R (R Z3210 u122 122) u128 128)⟩,⟨Z935,Z1724,Z2389,Z3569⟩,⟨(R u71 Z1152 71),(R u6 Z1923 6),(R Z2537 u115 115),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3841,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1163,(R u70 Z1940 70),Z2548⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,Z1390,Z2124,Z2806⟩,⟨(R u71 Z714 71),Z1553,Z2281,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z951,Z1733,Z2396,Z3578⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3879,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1229 57),(R u7 Z1977 7),(R u52 Z2662 52)⟩,⟨⟨(R u12 Z553 12),Z4111,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1434,(R Z2193 u59 59),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨(R u96 Z775 96),Z1578,Z2330,Z3333⟩,⟨Z1031,(R (R Z1796 u67 67) u115 115),Z2421,Z3651⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4041,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1293 u58 58),Z2022,Z2739⟩,⟨⟨(R Z627 u69 69),Z4129,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),(R u12 Z2227 12),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z847,(R (R u96 Z1638 96) u128 128),Z2353,Z3390⟩,⟨(R u6 Z1076 6),(R Z1850 u116 116),(R Z2461 u64 64),Z3722⟩⟩,⟨⟨⟨Z440,Z4060,Z440,Z440⟩,(R Z1345 u59 59),(R u57 Z2076 57),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z674 70),(R (R Z4147 u51 51) u115 115),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1511 96),(R u12 Z2243 12),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨(R Z892 u66 66),(R u65 Z1685 65),Z2374,Z3491⟩,⟨(R u7 Z1126 7),Z1892,(R u57 Z2493 57),Z3771⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3860,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u96 Z1194 96),(R u70 Z1947 70),Z2560⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,Z1403,(R Z2143 u58 58),(R u120 Z2834 120)⟩,⟨(R u71 Z723 71),(R u96 Z1563 96),(R Z2299 u61 61),(R (R Z3259 u125 125) u128 128)⟩,⟨Z978,(R Z1744 u66 66),Z2404,Z3593⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1246 121),(R u71 Z1991 71),Z2700⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,(R Z1451 u61 61),Z2203,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u1 Z798 1),(R u96 Z1616 96),Z2335,Z3353⟩,⟨Z1037,Z1800,Z2427,Z3684⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4046,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1306,(R u120 Z2043 120),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4133,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,Z2231,(R u121 Z3037 121)⟩,⟨Z863,(R u1 Z1653 1),Z2359,Z3433⟩,⟨(R u70 Z1091 70),Z1860,Z2470,Z3737⟩⟩,⟨⟨⟨Z466,Z4065,Z466,Z466⟩,Z1371,(R u57 Z2083 57),Z2785⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,Z1517,Z2254,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z898,Z1701,Z2379,Z3521⟩,⟨Z1132,Z1905,(R u57 Z2506 57),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3866,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u120 Z1202 120),Z1952,Z2577⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z4088,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1410,Z2161,(R u120 Z2841 120)⟩,⟨(R u71 Z730 71),(R u96 Z1567 96),Z2311,Z3317⟩,⟨(R Z1002 u116 116),Z1748,Z2412,Z3608⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4032,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1255 121),(R u71 Z1999 71),Z2712⟩,⟨⟨Z610,Z4120,Z610,Z610⟩,Z1459,Z2218,(R u57 Z2928 57)⟩,⟨(R u65 Z824 65),(R u96 Z1624 96),Z2340,Z3376⟩,⟨Z1045,Z1812,Z2432,Z3707⟩⟩,⟨⟨⟨Z417,Z4051,Z417,Z417⟩,(R Z1317 u122 122),(R u120 Z2051 120),Z2753⟩,⟨⟨(R u6 Z651 6),Z4138,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2235,Z3052⟩,⟨Z875,(R u1 Z1659 1),Z2363,Z3441⟩,⟨(R u70 Z1099 70),Z1879,Z2479,Z3749⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4069,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1375,(R u121 Z2098 121),(R u120 Z2790 120)⟩,⟨⟨(R u7 Z694 7),(R (R Z4157 u51 51) u115 115),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1522 96),Z2261,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z925,(R Z1716 u2 2),Z2383,Z3563⟩,⟨(R u71 Z1146 71),(R u6 Z1915 6),(R u121 Z2523 121),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1220 57),(R u7 Z1968 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u12 Z549 12),Z4105,(R u12 Z549 12),(R u12 Z549 12)⟩,(R u96 Z1419 96),(R Z2168 u122 122),(R u120 Z2888 120)⟩,⟨(R u12 Z746 12),Z1572,(R Z2326 u125 125),Z3321⟩,⟨Z1019,Z1774,Z2416,Z3632⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4037,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1261 121),(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1466,Z2222,(R u121 Z2938 121)⟩,⟨(R u65 Z834 65),(R u96 Z1634 96),Z2345,Z3384⟩,⟨(R Z1054 u69 69),Z1836,Z2450,Z3715⟩⟩,⟨⟨⟨Z431,Z4055,Z431,Z431⟩,(R Z1321 u122 122),(R u57 Z2067 57),Z2770⟩,⟨⟨(R u70 Z667 70),Z4142,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1502 u32 32),(R u12 Z2239 12),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨Z882,(R u65 Z1676 65),Z2368,Z3469⟩,⟨Z1105,Z1884,(R Z2485 u128 128),Z3759⟩⟩,⟨⟨⟨(R u12 Z480 12),Z4074,(R u12 Z480 12),(R u12 Z480 12)⟩,(R u12 Z1383 12),(R u121 Z2106 121),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z701 7),Z4165,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1547,(R Z2272 u76 76),Z3211⟩,⟨(R (R Z947 u67 67) u115 115),Z1725,Z2390,Z3570⟩,⟨(R u71 Z1153 71),(R u6 Z1924 6),Z2541,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
