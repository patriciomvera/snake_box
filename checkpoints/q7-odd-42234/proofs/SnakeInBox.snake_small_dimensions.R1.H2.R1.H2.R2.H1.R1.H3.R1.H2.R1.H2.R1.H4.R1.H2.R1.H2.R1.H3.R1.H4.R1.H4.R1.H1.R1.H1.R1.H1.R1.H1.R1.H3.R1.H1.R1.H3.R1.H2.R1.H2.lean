import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 15772475619)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 138554572243056) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 50031738724379) (lf 3539321) (lf 50031738724379) (lf 50031738724379)) (lf 12953526455) (lf 990909030104334484) (lf 1957999)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 68725718556701) (lf 16577650871))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 7315267629) (lf 126456320278586) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 125909316706469)) (node (node (lf 12013756563) (lf 3539287) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 13893198023) (lf 109412288176133265261609034)) (node (node (lf 981886983818403986) (lf 1089543) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 9076798002144061571222) (lf 132507192090799)) (node (node (lf 88253503491431971867082756) (lf 12215001142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 864796144299327662) (lf 16980353229) (lf 8389615675))) (node (node (node (lf 368657) (lf 3309867) (lf 368657) (lf 368657)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (lf 12101532535098593280008) (lf 13208364209366475784230)) (node (node (lf 117110136348821) (lf 3506533) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 5704933443) (lf 59930565189677)) (node (node (lf 14832607389) (lf 15301640197) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 1777877) (lf 132507192074449)) (node (node (lf 56628540153895) (lf 15704662122) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305118384) (lf 14967038159) (lf 139104060407996))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 7047274597)) (node (node (lf 118209782210711) (lf 3408241) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 8043744303020015894674) (lf 130307900350669)) (node (node (lf 14966841503) (lf 1105960) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 122610245066907) (lf 811091)) (node (node (lf 31338833158153) (lf 15704342568) (lf 31338833158153) (lf 31338833158153)) (lf 13624729795) (lf 122060287901856) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 15772442787)) (node (node (lf 1450129) (lf 3342673) (lf 1450129) (lf 1450129)) (lf 3959840803) (lf 15906480325) (lf 131957033582820)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 52232775720983) (lf 7584211023)) (node (node (lf 12013854883) (lf 15704580202) (lf 12013854883) (lf 12013854883)) (lf 34638576148511) (lf 14832853205) (lf 1693419987324829752))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 138550948364346) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 16040714439) (lf 130307900137643)) (node (node (lf 4093878293) (lf 1089576) (lf 4093878293) (lf 4093878293)) (lf 105015911276715) (lf 1777753) (lf 131407411994799)) (node (node (lf 125905692565667) (lf 12886089792) (lf 125905692565667) (lf 125905692565667)) (lf 860289795624386718) (lf 9298154428528259072156) (lf 8255266907))) (node (node (node (lf 9887797121271134814212) (lf 3375413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449468971) (lf 136353669906516) (lf 7449468971) (lf 7449468971)) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 47832446984211) (lf 3424615) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947558) (lf 5839151123) (lf 62129722662989)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 51133398278219) (lf 132507057856689)) (node (node (lf 100617059360931) (lf 16644186232) (lf 100617059360931) (lf 100617059360931)) (lf 869298094524989600) (lf 14967087321) (lf 1720442135247568958))) (node (node (node (lf 1302673) (lf 3506491) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 62129454243881)) (node (node (lf 12416458903) (lf 3359091) (lf 12416458903) (lf 12416458903)) (lf 31339772813353) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 12953329821) (lf 12214919222) (lf 12953329821) (lf 12953329821)) (lf 139101174472877) (lf 8191345281055680184474) (lf 2023651)) (node (node (lf 89464347826477860678582280) (lf 100067638165556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235375299) (lf 7181475939) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276964839556) (lf 59930162274341)) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (lf 12148170915) (lf 6376005711) (lf 1925227)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 12617996333166656897094) (lf 61030076833839)) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 121510733455565) (lf 136905708339416))) (node (node (node (lf 581639) (lf 3424553) (lf 581639) (lf 581639)) (node (lf 12685025453) (lf 125357211287616) (lf 12685025453) (lf 12685025453)) (lf 1035945575865442438) (lf 1062975421309026468)) (node (node (lf 12147925139) (lf 3277151) (lf 12147925139) (lf 12147925139)) (lf 11363446580124630417428) (lf 12396716465226540220432) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 8120901717) (lf 1080995317645164718)) (node (node (lf 1026915284114751620) (lf 14362484822) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691421881) (lf 6376087631) (lf 8389501021))) (node (node (node (lf 1286277) (lf 3506485) (lf 1286277) (lf 1286277)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416455883) (lf 9076870068535266394278)) (node (node (lf 10671546515) (lf 3359083) (lf 10671546515) (lf 10671546515)) (lf 11437260579116744491030) (lf 14698586323) (lf 110016382146554406048989228)) (node (node (lf 10805829783) (lf 16643981317) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 104576584825608357357895706) (lf 1085498367919587504)) (node (node (lf 819750800901554310) (lf 12214255656) (lf 819750800901554310) (lf 819750800901554310)) (lf 5570601027) (lf 14967054497) (lf 991345))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 128658296356966) (lf 132504104607919) (lf 132504104607919)) (lf 6241787981) (lf 66528037642341)) (node (node (lf 828750302433935496) (lf 3506547) (lf 828750302433935496) (lf 828750302433935496)) (lf 66524279136297) (lf 12544182333624451366932) (lf 139104396091565)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 999919527894007962) (lf 1859763)) (node (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (lf 6778560579) (lf 6913024067) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 3277077) (lf 73733) (lf 73733)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 5839118407) (lf 13134568224772871192612)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 14027448523) (lf 59930565173291)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550600218) (lf 12617996332616565440534) (lf 7449927727)) (node (node (lf 29140078370853) (lf 1187880) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 139103053766813) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 3162411) (lf 1630343) (lf 1630343)) (node (lf 15906349229) (lf 136352327729216) (lf 15906349229) (lf 15906349229)) (lf 12101532535098593296452) (lf 13208364209916567371846)) (node (node (lf 117110136283283) (lf 3375461) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 1080978823360118928) (lf 62129722712165)) (node (node (lf 12684894365) (lf 14228168788) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 16711885015) (lf 111225344864161882050265136)) (node (node (lf 30239321546787) (lf 15302008932) (lf 30239321546787) (lf 30239321546787)) (lf 106115691323553) (lf 12913148743045081579550) (lf 16980476124))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (node (lf 16040468655) (lf 138552827412566) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 9076870067985174806694)) (node (node (lf 14429708439) (lf 3539307) (lf 14429708439) (lf 14429708439)) (lf 7010591510958326464662) (lf 14430134467) (lf 139104396091627)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 122610379350171) (lf 1085497268139327664)) (node (node (lf 8486322024707295297670) (lf 14362001448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 122060556402896) (lf 8389599297))) (node (node (node (lf 1695919) (lf 3490115) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 131957099724906) (lf 1466419) (lf 1466419)) (lf 14027432139) (lf 66527500738601)) (node (node (lf 972878685320429704) (lf 3408249) (lf 972878685320429704) (lf 972878685320429704)) (lf 66524816023593) (lf 121510330671253) (lf 9298240007368016167084)) (node (node (lf 3422871587) (lf 14362402902) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 51133398294557) (lf 16712130775)) (node (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704884293) (lf 15504023779) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 15504007363)) (node (node (lf 663569) (lf 3539273) (lf 663569) (lf 663569)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184567) (lf 990910679573102740) (lf 62129856929895)) (node (node (lf 12013838499) (lf 15435874311) (lf 12013838499) (lf 12013838499)) (lf 35738356211743) (lf 12839352759550854397980) (lf 1117028512710705334))) (node (node (node (lf 1220741) (lf 3244315) (lf 1220741) (lf 1220741)) (node (lf 7315234853) (lf 128655343566906) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 130307766132933)) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638579237) (lf 14966972619) (lf 109412288176133265261609002)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 103916399648939) (lf 9076770979996205891734) (lf 132507192058063)) (node (node (lf 88255274378863047984037892) (lf 12482723857) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299327646) (lf 16980353181) (lf 1007723))) (node (node (node (lf 630801) (lf 3457327) (lf 630801) (lf 630801)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 128108608643271)) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163456660) (lf 5704933395) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 15301910628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 16711885013) (lf 132507192074417)) (node (node (lf 56628540137507) (lf 16107044881) (lf 56628540137507) (lf 56628540137507)) (lf 869299194305118368) (lf 14967038111) (lf 909407))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 7896026205551422750854) (lf 3441009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653868811560468630) (lf 1744981) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138605) (lf 122610245001371) (lf 811059)) (node (node (lf 89464347826477860678582308) (lf 16107044904) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161600707) (lf 120960776274080) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 125356540198966) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 1712273) (lf 3375445) (lf 1712273) (lf 1712273)) (lf 3959840787) (lf 15906611405) (lf 136355080093924)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 52232641470535) (lf 7584210991)) (node (node (lf 15235080355) (lf 16107044871) (lf 15235080355) (lf 15235080355)) (lf 4228341815) (lf 14832853197) (lf 136905775456473))) (node (node (node (lf 73735) (lf 3227943) (lf 73735) (lf 73735)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (lf 963883583311200390) (lf 1062977070778040516)) (node (node (lf 10182836931262867980292) (lf 3539291) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 31339638464533) (lf 16040845519) (lf 131407411765419)) (node (node (lf 6241361941) (lf 12080021509) (lf 6241361941) (lf 6241361941)) (lf 105015911276699) (lf 5973401685) (lf 1080995317913796814)) (node (node (lf 125906229436579) (lf 14227767313) (lf 125906229436579) (lf 125906229436579)) (lf 1581121) (lf 1826911) (lf 8255266875))) (node (node (node (lf 1286289) (lf 3391797) (lf 1286289) (lf 1286289)) (node (lf 4228243495) (lf 138552693194836) (lf 4228243495) (lf 4228243495)) (lf 12175256455500821782594) (lf 135805324288167)) (node (node (lf 47832447049751) (lf 3457383) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 6107586627) (lf 62129722662957)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 52232909905995) (lf 132507057660081)) (node (node (lf 127005338427555) (lf 16912449553) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 14967087313) (lf 1024121))) (node (node (node (lf 1433745) (lf 3522875) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 131956697071716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5167996997) (lf 8121032807)) (node (node (lf 12416458901) (lf 3391859) (lf 12416458901) (lf 12416458901)) (lf 66524279136309) (lf 48933972254741) (lf 132507057823949)) (node (node (lf 1319069) (lf 12482723847) (lf 1319069) (lf 1319069)) (lf 139101174472861) (lf 999920078253867162) (lf 2023635)) (node (node (lf 89464347826477860678565896) (lf 102266661453876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8338874188302428700867) (lf 6778806339) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 1053944579064422562) (lf 136351656640566) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 13134568226422340206660)) (node (node (lf 5570207763) (lf 3490133) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 6375989323) (lf 61030211084363)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399019) (lf 12617996333166656897046) (lf 7449960527)) (node (node (lf 29139809902627) (lf 16912449543) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 139103053766869) (lf 136905708339384))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 15906250925) (lf 126456722931776) (lf 15906250925) (lf 15906250925)) (lf 5973270597) (lf 1062977070777794724)) (node (node (lf 14295408787) (lf 3318163) (lf 14295408787) (lf 14295408787)) (lf 11363464594523139899412) (lf 14027448525) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 14564384981) (lf 1076488969238724782)) (node (node (lf 1026919682161262724) (lf 14630469649) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691421873) (lf 6376087583) (lf 8389500989))) (node (node (node (lf 1417349) (lf 3522869) (lf 1417349) (lf 1417349)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 8781695141208057757862)) (node (node (lf 12282159251) (lf 3391851) (lf 12282159251) (lf 12282159251)) (lf 101717107859607) (lf 14295916739) (lf 110016824881924623630434348)) (node (node (lf 12819112095) (lf 16644087928) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 104576584816600607743361050) (lf 8892402629997261095088)) (node (node (lf 1035923583015338118) (lf 12482723880) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644342851) (lf 14966988961) (lf 991297))) (node (node (node (lf 1695879) (lf 3473729) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 131956831289446) (lf 132504104607917) (lf 132504104607917)) (lf 6241755205) (lf 7584161893)) (node (node (lf 972865490509791368) (lf 3539315) (lf 972865490509791368) (lf 972865490509791368)) (lf 35737953542185) (lf 12544200348022960848916) (lf 139104127590605)) (node (node (lf 2617548835) (lf 14227767303) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 1810525) (lf 1728691)) (node (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 6913024035) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (node (lf 4094009387) (lf 117660227125306) (lf 4094009387) (lf 4094009387)) (lf 6912860231) (lf 13134568226422339960868)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 14027448519) (lf 59930564976683)) (node (node (lf 120409073868947) (lf 3178881) (lf 120409073868947) (lf 120409073868947)) (lf 94905178115550791936065562) (lf 122609976533143) (lf 110620845065368920025317422)) (node (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 14832804045) (lf 1024123))) (node (node (node (lf 9740061023700435124228) (lf 3195179) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709976289488486564) (lf 138551351017536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101532530699875680264) (lf 13208364209916567371814)) (node (node (lf 12147990677) (lf 3391845) (lf 12147990677) (lf 12147990677)) (lf 846777897163571364) (lf 1728595) (lf 68727060930667)) (node (node (lf 14832378013) (lf 14362386518) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 1777879) (lf 132507192107241)) (node (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171377) (lf 14967070935) (lf 16980476092))) (node (node (node (lf 1679533) (lf 3473719) (lf 1679533) (lf 1679533)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 1908841)) (node (node (lf 14429905047) (lf 3342701) (lf 14429905047) (lf 14429905047)) (lf 9076653869361651925158) (lf 14430134419) (lf 132507057873101)) (node (node (lf 14966579355) (lf 1105937) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 121510733439131) (lf 1007715)) (node (node (lf 31338833174565) (lf 14630469672) (lf 31338833174565) (lf 31338833174565)) (lf 13624713411) (lf 999920078052524192) (lf 8389533761))) (node (node (node (lf 927837191354318982) (lf 3375433) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3691421747) (lf 136355146301546) (lf 3691421747) (lf 3691421747)) (lf 13758980293) (lf 7047258153)) (node (node (lf 972878685320413320) (lf 3449251) (lf 972878685320413320) (lf 972878685320413320)) (lf 106115288719541) (lf 990910679573217476) (lf 8855504637150434525356)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 68725718605901) (lf 16712130743)) (node (node (lf 96218878664867) (lf 131953475846196) (lf 96218878664867) (lf 96218878664867)) (lf 6778626117) (lf 15772459235) (lf 3178761))))) (node (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 15504007331)) (node (node (lf 1187977) (lf 3244363) (lf 1187977) (lf 1187977)) (lf 3691405347) (lf 15906513101) (lf 136905372803303)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 16711622839) (lf 1761367) (lf 7584211051)) (node (node (lf 15235063971) (lf 15436144742) (lf 15235063971) (lf 15235063971)) (lf 4362592311) (lf 12839492372788972978204) (lf 2039929))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 7315365933) (lf 131953878499386) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 130307766132901)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (lf 31339638579221) (lf 16040714443) (lf 109412288176132714901618730)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 9076798002144061472918) (lf 132507192058031)) (node (node (lf 88255274414894044026257412) (lf 12483436602) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 864796144299262110) (lf 139103053717709) (lf 1007707))) (node (node (node (lf 630789) (lf 3211569) (lf 630789) (lf 630789)) (node (lf 3154468903) (lf 128657088397396) (lf 3154468903) (lf 3154468903)) (lf 58829979623499) (lf 135805726957799)) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 6107619411) (lf 68726792478765)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 2040025) (lf 132507191877809)) (node (node (lf 56628540203047) (lf 16107315312) (lf 56628540203047) (lf 56628540203047)) (lf 869299194305052832) (lf 122610245099679) (lf 909375))) (node (node (node (lf 385055) (lf 3440955) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 12416376981) (lf 3457393) (lf 12416376981) (lf 12416376981)) (lf 1515577) (lf 48933972369429) (lf 139104127639757)) (node (node (lf 1319071) (lf 12080701492) (lf 1319071) (lf 1319071)) (lf 106115557138589) (lf 120410684874907) (lf 679987)) (node (node (lf 89464347790445215167578120) (lf 16643981352) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15235342531) (lf 1859683) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 126456051843126) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276495052932) (lf 59930162520133)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 8707854109071898132676) (lf 136355549880550)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 16711688377) (lf 52232641470487) (lf 7449960551)) (node (node (lf 12013887651) (lf 16107233392) (lf 12013887651) (lf 12013887651)) (lf 4228341807) (lf 16980353243) (lf 136905775456441))) (node (node (node (lf 188423) (lf 3375401) (lf 188423) (lf 188423)) (node (lf 15906218155) (lf 117660629778496) (lf 15906218155) (lf 15906218155)) (lf 1035941177349128326) (lf 1062977070778040484)) (node (node (lf 10182981046450943836164) (lf 3277149) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 1071986469458690250)) (node (node (lf 6241624093) (lf 12080685108) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 66526426882133) (lf 1080995317913796782)) (node (node (lf 125906229502117) (lf 14228267092) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260913) (lf 6376087639) (lf 8255135803))) (node (node (node (lf 1417361) (lf 3424565) (lf 1417361) (lf 1417361)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (lf 12175328513094859710530) (lf 128108608413863)) (node (node (lf 10256632915856606773254) (lf 3506535) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11437233557518980268054) (lf 6107586579) (lf 68726792429645)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 104576584825608357357961290) (lf 132506789224625)) (node (node (lf 127005875298467) (lf 16912621692) (lf 127005875298467) (lf 127005875298467)) (lf 4765294659) (lf 14967087265) (lf 1024113))) (node (node (node (lf 1695889) (lf 3178813) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 136354743648356) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 66527500754985)) (node (node (lf 14563942549) (lf 3424627) (lf 14563942549) (lf 14563942549)) (lf 35737953558569) (lf 12544200349672429731908) (lf 132507057823917)) (node (node (lf 12953329821) (lf 12483354682) (lf 12953329821) (lf 12953329821)) (lf 139100905971885) (lf 999920078253801626) (lf 2023603)) (node (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 6778806307) (lf 3326211)))) (node (node (node (node (lf 873787397950718084) (lf 3178773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (lf 5839052867) (lf 13134568226422340206628)) (node (node (lf 1812127763) (lf 3539285) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 6375989319) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 94905178124558541550665770) (lf 12617969311018801217558) (lf 7449960495)) (node (node (lf 55528088969251) (lf 16912539772) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405487) (lf 121510733455517) (lf 136905708208312))) (node (node (node (lf 1237127) (lf 3506473) (lf 1237127) (lf 1237127)) (node (lf 12684992677) (lf 128655746220096) (lf 12684992677) (lf 12684992677)) (lf 4765294601) (lf 1892455)) (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608667668) (lf 16174948559) (lf 1071985919098699946)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 136903762043093) (lf 1974385)) (node (node (lf 1026919682631049348) (lf 14630920282) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691389105) (lf 6376054863) (lf 68726792364093))) (node (node (node (lf 1679493) (lf 3359031) (lf 1679493) (lf 1679493)) (node (lf 11879702695) (lf 131955757547606) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 9076843046387410583718)) (node (node (lf 14429642899) (lf 3441003) (lf 14429642899) (lf 14429642899)) (lf 135802102669463) (lf 14295916691) (lf 110016824881924623227781164)) (node (node (lf 14966595743) (lf 16912449541) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 104576584825607806998102042) (lf 1085498367919390896)) (node (node (lf 1035927981061849222) (lf 12885426216) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6644392003) (lf 14832836817) (lf 925761))) (node (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 136354877866086) (lf 864788446912544912) (lf 864788446912544912)) (lf 7315497029) (lf 62129454227497)) (node (node (lf 972878685320429716) (lf 3252619) (lf 972878685320429716) (lf 972878685320429716)) (lf 66524816023605) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 2885984291) (lf 14228185172) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 51133398294605) (lf 135255098540210)) (node (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 7181459523) (lf 3514795)))) (node (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (lf 6912925767) (lf 128108474425541)) (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 14966989007) (lf 61030076604459)) (node (node (lf 837756402579759250) (lf 3211649) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124557991190806554) (lf 9076798002144061571270) (lf 132507192090855)) (node (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 16980353237) (lf 8389615723))) (node (node (node (lf 79174032212100) (lf 3244331) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 117661971955796) (lf 3288719403) (lf 3288719403)) (lf 12101532535097922191368) (lf 13208337187768711561254)) (node (node (lf 14295474325) (lf 3424613) (lf 14295474325) (lf 14295474325)) (lf 846777897163571348) (lf 5839167571) (lf 68726792478821)) (node (node (lf 12684861589) (lf 14630469637) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 16711885015) (lf 132507192107217)) (node (node (lf 30239724216359) (lf 15436226662) (lf 30239724216359) (lf 30239724216359)) (lf 106115557105825) (lf 14967070927) (lf 16980345020))) (node (node (node (lf 918828892453732484) (lf 3506487) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 62129454243941)) (node (node (lf 100615985488019) (lf 3211631) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925142) (lf 14698569923) (lf 132507057873069)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 121510733373595) (lf 1007699)) (node (node (lf 22542605918217) (lf 15301640232) (lf 22542605918217) (lf 22542605918217)) (lf 14161584323) (lf 122060556402848) (lf 8121098305))) (node (node (node (lf 139273) (lf 3408201) (lf 139273) (lf 139273)) (node (lf 3959857203) (lf 138554169589866) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 7584161833)) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 990910679573217428) (lf 9298226494919463764140)) (node (node (lf 87650737709102135901454371) (lf 14630838362) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 68725718605853) (lf 16577781975)) (node (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (lf 6778691653) (lf 15369789635) (lf 3211529))))) (node (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 15772442819)) (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (lf 3691405331) (lf 14832738501) (lf 136905372803301)) (node (node (lf 10404224882845128286226) (lf 3375485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 48934106587159) (lf 7584211047)) (node (node (lf 11476983971) (lf 15704342535) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 12839492372788570325020) (lf 8121032761))) (node (node (node (lf 1613957) (lf 3391779) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 136351925076026) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 46732801122323) (lf 3440987) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 14966972615) (lf 131407546245323)) (node (node (lf 4093878299) (lf 327685) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 9076798001593970114710) (lf 131407411994831)) (node (node (lf 99517413499043) (lf 12885426193) (lf 99517413499043) (lf 99517413499043)) (lf 864796144030826654) (lf 139103053717661) (lf 1007675))) (node (node (node (lf 630829) (lf 3244337) (lf 630829) (lf 630829)) (node (lf 4228243499) (lf 131955623329876) (lf 4228243499) (lf 4228243499)) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 30238650327059) (lf 3408231) (lf 30238650327059) (lf 30238650327059)) (lf 30239992635415) (lf 5839151171) (lf 68727060930661)) (node (node (lf 2080595991) (lf 15436128358) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 1794139) (lf 132507057856721)) (node (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194036617376) (lf 1004422578034032798) (lf 778303))) (node (node (node (lf 9961593105864873607174) (lf 3473723) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398221003) (lf 7584161895)) (node (node (lf 14563860629) (lf 3482023) (lf 14563860629) (lf 14563860629)) (lf 35737953558581) (lf 51132995624981) (lf 139104127639725)) (node (node (lf 12953329823) (lf 12214255623) (lf 12953329823) (lf 12953329823)) (lf 139101174472885) (lf 999920078253867210) (lf 1666398938913718322)) (node (node (lf 89464347826474012186542088) (lf 16912449576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161633475) (lf 6913040483) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 128655075131446) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 1695823) (lf 136355549880548)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120780468) (lf 47834326425623) (lf 61030076833871)) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 14832853149) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 11879686309) (lf 119859653066816) (lf 11879686309) (lf 11879686309)) (lf 1035945575395639430) (lf 1044961022799544484)) (node (node (lf 10537312403) (lf 3342685) (lf 10537312403) (lf 10537312403)) (lf 11363464596172608782356) (lf 1712209) (lf 1071986469458690218)) (node (node (lf 10805813403) (lf 12214902838) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 8120901719) (lf 1080995317913600174)) (node (node (lf 810742502000967812) (lf 14362001425) (lf 810742502000967812) (lf 810742502000967812)) (lf 96716463925156082222497824) (lf 52232909938719) (lf 2072701))) (node (node (node (lf 1679505) (lf 3473717) (lf 1679505) (lf 1679505)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 113813212455107) (lf 9076870068535266394310)) (node (node (lf 10256777031044682629126) (lf 3539303) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11437260579666835849238) (lf 14430150867) (lf 68726792429613)) (node (node (lf 10805829787) (lf 16107217008) (lf 10805829787) (lf 10805829787)) (lf 95509714830349899919622172) (lf 104576584825608357357961242) (lf 1085498367919587536)) (node (node (lf 127005875364007) (lf 12080021544) (lf 127005875364007) (lf 127005875364007)) (lf 5033730115) (lf 14967054545) (lf 1024065))) (node (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 5436448837) (lf 7047274537)) (node (node (lf 14564139157) (lf 3473779) (lf 14564139157) (lf 14564139157)) (lf 66524816023607) (lf 12544200349672429731860) (lf 139104396091597)) (node (node (lf 1581217) (lf 12885426183) (lf 1581217) (lf 1581217)) (lf 139100905971869) (lf 990912328639266970) (lf 1859795)) (node (node (lf 58827026571307) (lf 116560312827956) (lf 58827026571307) (lf 58827026571307)) (lf 5704818755) (lf 7181492323) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 3288703019) (lf 105565599039546) (lf 3288703019) (lf 3288703019)) (lf 6912794691) (lf 13134550210374361710628)) (node (node (lf 3422773267) (lf 3359063) (lf 3422773267) (lf 3422773267)) (lf 12282388643) (lf 7449731143) (lf 59930565173323)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665754) (lf 12617996333166656798742) (lf 7449927759)) (node (node (lf 55528894275619) (lf 327697) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 139103053766861) (lf 1121531562716496056))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 15906218149) (lf 131954281152576) (lf 15906218149) (lf 15906218149)) (lf 5973254153) (lf 61029808365607)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447603) (lf 16174948557) (lf 1941613)) (node (node (lf 10805813397) (lf 14227767301) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 14564384981) (lf 7584194609)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 6376054815) (lf 14020088513050138345532))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (node (lf 12819243183) (lf 136353804124246) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 9076870068535266164902)) (node (node (lf 12282224791) (lf 3457387) (lf 12282224791) (lf 12282224791)) (lf 135802505322663) (lf 14698602707) (lf 132507057873125)) (node (node (lf 10671579287) (lf 16912523388) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 122610379350219) (lf 1085498367650955440)) (node (node (lf 1035927981531652230) (lf 14227767336) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 97322144410151951708749891) (lf 14832771233) (lf 8389599345))) (node (node (node (lf 1695903) (lf 3457347) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 138553901154406) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7315628109) (lf 8121032805)) (node (node (lf 972878684649324680) (lf 3375481) (lf 972878684649324680) (lf 972878684649324680)) (lf 66524279119913) (lf 119311307415701) (lf 9298240007368016167116)) (node (node (lf 2886000675) (lf 14362001415) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 68725718605909) (lf 16712130791)) (node (node (lf 10994520702001000833058) (lf 126455917625396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 7181459491) (lf 3547567)))) (node (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 4094042157) (lf 125356808634426) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 128108474425509)) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 16040730831) (lf 58830516477995)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 8191327264458147414166) (lf 132507192090831)) (node (node (lf 55528894341157) (lf 12214255633) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 14832803997) (lf 8389615707))) (node (node (node (lf 237585) (lf 3260715) (lf 237585) (lf 237585)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (lf 12101532535098593296392) (lf 13208364209916567142438)) (node (node (lf 14295670933) (lf 3457381) (lf 14295670933) (lf 14295670933)) (lf 828761849185206420) (lf 6107603027) (lf 59930565189709)) (node (node (lf 14832345237) (lf 14630821978) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 16711885013) (lf 132507192107185)) (node (node (lf 56628003282983) (lf 15704342545) (lf 56628003282983) (lf 56628003282983)) (lf 7121298999747529801888) (lf 14967070879) (lf 139104060407996))) (node (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 66527500755045)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 14698569875) (lf 139104127639781)) (node (node (lf 14966579351) (lf 327687) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 122610245066955) (lf 1007667)) (node (node (lf 31338833174537) (lf 15435874344) (lf 31338833174537) (lf 31338833174537)) (lf 15235326147) (lf 122060556337312) (lf 1729450434685173824))) (node (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (node (lf 3557187619) (lf 136355548954736) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 8121032745)) (node (node (lf 32437673631771) (lf 3506553) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 972894631594852500) (lf 9298240007367613317292)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 68725718556749) (lf 16577781943)) (node (node (lf 129204361732267) (lf 138550545711156) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 15369789603) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c0ee8593183210f2611c4c70fc1302e0778c1f0a0a26640ce899d0322302a610c37f0595304e35b87b89817021c042806912ba02fc15f80f105260a3407140ef983e26640ce899d11d622340c889c10a5226b407783fd182503be4e088eb133206744ce8c0d183e22ec4e489ad0bd212f46038191181603bc4e64c1d86ce2fea605c9ad0bd23072077c0ef05fa0b0460589a0983f14ec4d84c1d8d7a2fda60dc57318330fb42804c17838218f260ac4c109862a7a608c5e90d7e0ffc3094c0d933222ec4e085e9182219ec30986b70d7230344e24c138bd212f460384f1014a0afa608c3fd0a7e26b2607c38505953036045808900da01ac3ac87550d0a1cca605c35d134a30263d582830ecd301e13c828f0ece1eac4d24c0580d601a41ae83670749300e04580890d6e1d623f2c9050fc920064008066980309ec1654bff8d4a1a8c236844a97fb1f4c4e44bfb8fa626a23ffc7ff00912fe62d587c897ef19dc5fac3fd0c251f8e59486128fc31f8c3f04bf3883a14425f8c7cb13992fbe3e589c897db1ccc3aa4beb8f120b941e44be987fa184c59384ec97cf07c40fa854f0a9a04040828449088a2a7a5f2cb1f0c290dd61ed847b081d0dce1ba805706e50b4e0bf82d3057d2f8e268856a968b2f8459786ef16892f863de87bb0b4e2dca5efc5e70bd229d438e8a7a96ef12dc5bb4b2f86d62cba5eec485090218aa5edc725039619425ebcbd717b3168437987b897af2d245eac7b90f76168c5974bd395a2118a5d6c42917592f46245805d0b461bf25e7c48708112f363be84d9084e2f3432785270e4a1c8c070807a979b004c213864f0caa1c940e84bcb890e103a5ddcbbb0cfa19cc4ee4bc98e4a1d5a5ddcbbb14d52f065de86f30dea2f025e3c65b004a009c337867b128e250c5e2c5f90c5d2f0e5de86f10dde2f06555805d177f0dac3de4bbd8f721eec1b48aaa977719ec4f14bb98cc219ec4ef4bb782a205741e24aab8b322aaa468c7b7120e1fe446888e90d42152c3b34bb586ce0af259ec53716792ece2e085d8976302fc2a080f496b304ec2458b58975f239c43f4bad8e46193a5d5c1cd05bd2ea611a805c974f0c2c3ca4ba586161e4a5d1c7f912221f22462c7f9118a18f25d0c5450f292e7e48988b8913723ec44d4b9d955e14425cdc913112d2e661858b3e972f2bdc45c4b95896612325c9c6f117230db43dd4b8f883a18e25c6c5fb0ee922d614783510575204e45a87ef80ce1fbc4094b8b8ef61e525c4c347062d2e1e462891310f52e163b886ae96bf135c5af4b8385ca1de43ca4b8187b210b25bfc27b05612df61ae87be96f7046c19b4b798dd6017241bc3670f791fde3fb8836906323ec4184b778dd61d625bac3670dd21eea5b9c6ef16b12dc62f3863896df10745b6c5e70c792d4e1c98b5296d72d6c4174b6984c201ea5b3c5b10e261f225b2c86d069d2d8e18487949097242c4254b618cd61e225afc5bb0a412d7643e8b5b921622ea5acc6f100b92d5e54d882c95db1de45764b558e1a1902410c90310412d4e14a82dc969f007c00d8b4e96a3101c02e4b4f897a13c25a6c77b051a0bfc16e48338fe620ca5a5c7671092244c4744b498dea01725a3c7f711292d162d287b89687242c4844b4185fe1e5259fc5390f292cf6267852296772a6c4244b398fe2231a59bc28d05f60b72599c4d116652cd62308570966716242b548538fee214a598c6e90eb12cbe1b4805c965b1fd44494b2b8c2e2ca62788b27917e239c4484b2591262c8e45b88509643242c4464b1f9576213a58ec5390ef21e4258dc91312212c6657b88f6962f2b2c3c44b15883618e2589c77b161d2c4629f8790905723d44154b0f86061e4a430c7f910c12c36341879091031fd44404b0b8dbe1eea584c3090f252c1e29c8790960b170c2f04b038bde1d9a564c7891592212a580c4bf126d2bfe146877b05fe0b7a57ec6850f2120fe46f883e95f709f41a382ac95f309ec17481c1056218f44248af79226231257ac48700b92bce1fe861695e3179c30a44f7880e13dc160836506c60172577c7a9097e1d9a568c47d15a12bb626785350a4108f611e81f695d718bc31684890dda0172574c62f0c5a12242044adb89522b6a573c20d0d692b962f486b90d452b8e38e86b495c31ddc3ba4adf8bd21af43504add9226234256dc26500f52b6623f822d00b92b5e0db818e95ab11fc2b74ad3918a244c4164ad188fe1ee2567c773064a15aa566c5ff0ee92b2e45d8ac9921623e2563c0cb01922b02562c2c90c762b0e42d88cb91ce232a560c1c3038a2a5654a8000957f0cc40b0856a957b046c2b54abb8fe622fa55cc75d07fa14ac2764ab783820b2255ac51309de2abe557889695671fc442582ae956318043ba4aaf8ff2222a556c1af0c612a76000819f15392aae2cb805c95530d8454c4aa78d5e1ad411c847f00b92036130818e900320343f3c0490fce2002552c7030c752a8e3f180a70fc31f840004aa18c0e11843594a9f80022a7602487e112061ffa54dc91310a919c6338861495331b9c372805c952f0a3c1a8833088b7116c1f54a9580ce1f94482880c952720340334a9191d2244c47b4a8f87be0f6c3564a8d81b6148a545c0bf09fd2a265018a8785f22742542ca8514da29d432e8a7e950b2a14533866514d52a1632f867114e5) (ReplayFast.packedGroup 6 0x169c2d2805c98db16842d1805c98d7016402d837098d30e6c06b82dc95d32ba4633c0270c5d2fa62f38be898cb0bb4141837f0591318e4758766958b17bc5624b5d96ba10f2630c1c1187e18e25b4c03716d1317e011802709fd3176343863298b709f413d8a0095df0ff45778613157623ba62cc19d189e270262bc15d0a4d31562b5856d07ce1192629c5e70bd229c2628c1330add202e481880a989f2c7c1564c4d87b61192625c639172e184a624c023027a2dca55ac767156a1442623c023004e1402622c27d0559310e2768b270c2d31066178510987f2b0c164488f91f6223a61ec7770f2122f647d88bc9877067457c4c398bde1c34027406d8b1a01b242fc87510bd30de050811c986b0a343ba4c33883a30c62888639185f232c44e4c2d853e1dd257ec77715f901b6036804b183f022c04385e091cb239c4724c1d8cce2e3a586c7771619306e14987749647133c28e406d80da307a449c89316460aba605cc1d133930163748c0a911b22344858bf191f21e22036c06d137b15144e449a98d722662036c9b50b5a01b24ccc5e90c29203e4078066912f107428a406d936a131403687d10f9627144e6859d135a14a42b98c0511f223dc4858913111a225c276851107da0ff420e89b9137a17e437480ef8d0218aa036c089010e0b945f887d313520f241b3899d05ee2662034c011023603ba025cc1b009601b403485890b8d306e0258c1b139a1f2c3e789c9135214fc3bc8c2b861a1e52614c28f0661309e05f80fa984b0c1407c4c1b8b3a012a60cc703181f17bc31c4c0d84f60ab2604c295065d2e7e0528b9e980f02e41604c0381b62cf25cfc3ed09fd27060ce8af090ab2e7c42a47f98d061cc23fac6b70c25013e0e0863a80971fd44d685c90b7626d425f87a5009627243bc87950f2227045d3899d009e26644de89b90bce196c0ce8af311721fe4474876704f60c144d04b3984f62cc60e087670c762ce4475404f8d0e013a42cc8fb10b1232647d88c893831de43ca87910d0a013e02789c4922306741568b1f15e5013e18687d51351012e3fa85bb136a1e944d684bf0b92012c2d5857301160224027899d0fa626a460189a104f6301c47b87f9114623a4488854d0ece110c2f28c09137a303c4e085e913721f446068b311389303e0258c0f0db2302a607c6ad0fa21c744e24c0d8d02302e3e889c4981317942f385ef1372270436f87bb0d5a0d5c38089a507161f22603c9ad00961fd4027899d0b921f4c4d48c0313420bac2988c0489d71d9c47487f9109222e415884eb0c2d301604580890f12196c3e889c50eb21ba433b89b89807021c0428bef81b60c0407c404f8096022404387d313520d9c18383c880971fd4027804b0b7616a23fac06d00d2171c2e4858d0fea2fbc4e64b47913e22dc42e4ab59132242c4754aaf897a10741fe8511155e13b23fac085156a021c07c8ab5136226b42d58573010e0214172830b133a03cc182830d014a26844cc89a904f61fd43c88777137a07041c282c90a56217c5a389088feb26b44d88c031372067415888510fea224c2958908980712f434189bd0a5610745cecb9d12112ad606289ad136212f42d58573010e021460189c90a5a144c55a8897014a3012601c9ad0ae616ac601899d010e02140258925180e034c18280c301f5301e06289ad136212f4043808500d225744d080e304f6026407d82e5061a26a4607885d0fea227c29585129807021c0428c03180e272418580fa980f03144d884bd010e02142968513112e30163fc88f701f60b943c4867f1331300e06289b100d22574052809901c62d044e4852d15692d063bd8b40956b12f455a4bfd973623da5f6c67f0f112fae3fc88970a252a4619c82ac917f12f427647f389be047230cc7770f25039e02689c10bd214a40528541135a2a4429e89b1097a0ff427888910fe622fc30c80e715e52a464e0804d0a8226b405285e90a52272429d89b1097a19dc1fe8b2a921312f4277487f959618523f8c76715221e2237ec1cd0cb107762c687bc81df11942b840e78d72271432d8c0280d71c3431c404d9382064407787f110ae07744e4806b13521bf44cc819d133a013414782bb06ba1f3c4e6404d8bd206444cc819d133a26a4294804d0096269443f80a50a7226c42a180e7135a12f41fe84f111161fe44748c09180e268415d877b05ba30141bb487f8322021c04282bf04f20a344d082ed06fe0b2c06280f08dfb07744e486fd0616267237ec19d133101ae0ee89c900d60c244cc819d133901ae0c881dd139226640ce899d116a1bf4044808700d601a43c983c70ef60ea237ec1dd139226640ce899d0c160224043804f009a0f241b389cd0dfa21fc34287cd138922ee14182ca90ff022c044806d00d621fc5f689c490ff182c39a868883bb14a407787f111f207745fd450f883a18f20eecbf103ba266215cc70d0c7507760448087033a19e44ce836717d503be4e085e9117623ac4848999033a267460689c90cf203bc60581dd06720ae428789a905f60d9c1a889a1139a26943ce86bd1812184c3db84bb1835143e6068bfc83bb30344e48529183e266433c8c0b05ca1e2447e87f310fe23dc3fc885501de06744ce88eb032227042f480bf05fa0c1c16089a1135209e43b9828f180e2694262837f0fb226d416582c9139a)) (q (ReplayFast.packedGroup 6 0x148268cc5f51a2f132c4514d15837e06ec54a4d138a6e13ea688c62f0c5608dc0d74d0f868606641564bd38dbe2f4c63787b897a71bd42fd87bb046a08ac31886af0d6610142528bd29a1b21944538be70629342e3f5881e9a130744683c01302fe2ba2682c5ef1865340e343862c9a030e2c55b4cff861a1e6267ec38b059533ee254842a99f317e434187770c9d33de269840507d533d61c7838d100133ce4a989c917aa29ea676c77b19d933c63f4883d03f133be3bd854319db0c143ca4ceb84f2031416e4ce9820a2a7a673c54318552f5666f85a70b4a2a645ea49b5936a0034004800b1165339642f82c899c709f44514ce1860a1e4a66fc7b90f7a0dac54c4cdd852e074a66dcad107d6122424387b899b30ffc27648858fd2221266bccd705f20bd44e74cd793aa0bdc4f64cd599aa0bc417b89e899ab273c17589d092cb0cec4b24cd38f4e1e9450e4cd185060b22667c1ff0d61333665c83e50a45332e1068c76999303041b282bc998f283c35e8a0a998b1be402e84070c61330e12f8263031d33060e58658997f083464e86ae997b32743564cbb80f2128c35a822d041d32e601c80350a450ae62f782b8996f0e041c58a02996b056c08e40e781ce26e2639cc5318d31af43094c678bd2184a4cac99514f21af45354c63804a319a62cc02500460afa5edc60905221dd25e6c4d30c0e1dd2578c6030c9d2abe15e82c3052206c201ec0850079265635d86c714d1264627f813f09f5263614984d50ee9262606f82dc930b089c357496d801e0a4c4b6498180b204724bec02500460b0a4bcc039006e19624bac6ad045a1bfa4adc18112b525c60ce8afa92db02e44b4c2bf057a08d40d8496584fa0bcc4b0c19d0559257623083ea845b1ab411686b492b708a40d74957951e17ec20384630d5924fe0cd8af0923f198c62c49138c062f32485c52b155d00564a78014920b24ec48249039272240a47dc93511f523d649788f491e7255c47948f192a623c2477c94b11dd23b649688ec91d3251c47448e79286239a46fc92911bd22de49888b6916724fc45948a98efe2f6a452c925115121c649188a4806700840194029924200a203dc01710e100f6010803c803301f40158018801b003403d400b801601ea004c00900f500564c68014920b25e400a490392ea005247dc971002923d64b4801491e7265400a48f193220052477c989002923b64b2801491d3261400a48e79302005246fc961002922de4b68014916725f400a48a992ba0052452c95b002901c6038801480df01bc00a40398072005201bc037002900ce0198014805300a400a4871923e0052039c073002900d601a8014809321c4024400190e20002033c8b300cd1fb646f87ec8fd7237c3f547e991ea1fa240bc8f5102d20ee482883a9073240c41c481b9206206a413c8fb104d228e4858c6282fb242c0be489f92162292431c90b10c52046489881090eb244c451486b90ea21aa402c8b7100921e645b88a890ef22dc44f43d791ce0f5a128c8e704a11d9e4798766908723c43b3482791da1d9a408c8e90ecd2026477876687af21dc1eb480590f20f5a128c84304a105f6413817c80cf2044033404990120122401c80300911fb6402804880031fb400047eb8fd600023f4c7e900012b9e3048ae691a31e744684be78f562f9a577c5e915dd13de01384f6922319ec4884c4b8bce312a5f4c66117d12f360068bcc958f00b45634ac1805e2b025acc08716b101a626f806885a70a5c1694b558bde2d525edc29718e52f3e1808c689383198c4e04ae38c0a2f6a067c02d019d09ae040826a838f180457140ad803602b20d2c01d0349068600e81a0834700740d140cd805a033201dc02f038d006600c803a8963020c25840ab803602aa56fc79d15bd2f2e18488b4970300e45c044b9804e2f3a218c027179510ae01c842a885f00e4217442d807210c2206c039085909de013840c807b00cc01e4275811612e2061c023018502260448276847b022413a4217842e08f256dc03915b5075e01b81d683a300dc0e840e3806a038a204c027081106d601281b483ab00dc0ea41d9806e07620e9c03703a5103e013840e8817009c2054411804e10420d8c025036106ce01281b2835f00940d74c878046321a626c47b18990dd601383749967117c2b34cb188521962657c16f0bc52c0e0b785de91d7242c4758b02995b1b643dd4cab895612743ab4ca98ea2127c3ac48d791ce235a5d6c77d1759213647d884c994f1df43ba48d39216234a652c12f0785328e0fe82669943131451e4c9f896e177a5acc7bb16b21ef264ec6db0dba017264dc4290959202e40580669933114c3564c97845a0842607c41d181d093e127824d0591201e02488b3100d32562d684c50a21324e3a884850ead32463e68a46991f05b41e247e58fca00025c2cb85065d0906120823f059132361aa81690785322e05282ae99130d5c3dd4c87813604c40614c858312061c1974c8384520cba640c20d065d147e3b5851e98ff135c3ba4c7998f218e263ec7cd149531ee2628a3e98f31d8428a4c77866e0cbc0998aa696f31adc35746f98dda2de237bc6f700b61be263ac28307160c5a639c1cd05c531c602c80570df50e8e26885930f7a2f8c1d0c567047204cc568805c85c30e8c03a83a085b30b843b682d898df) (q (ReplayFast.packedGroup 6 0xce43b98c4712763a2c4a188df0f721adc48f89471cf224d42a28e9795fa3a563ea80149d231db47488e938a8a1e42748ce890f1e15cc49d859d1272000c00380050b1a22cc74589431d1a251c57e8015061a3a3e3ea89349d1b16b44854e8b927212f43b88027000e001402a8003004a372431786830d0e1b7c32d88e9002a252c295841d0bde1c0c2d68c309d131db45d04e87800e0014001865b0d061a144a180151352237a742c3fd033a310a741c41d18c13a06003800500061a144748d3911bd0dde0298051051e0c2c1bb897c9cff0ffc1fb8a9e9cfb17bc6184e7b894615ba73cc00500060d9c1ab829e9cef1dcc29a8c5e9bef14cc6fb4999833e266273ac6e30dc20172739c30b1ce302fc15e4e6f8a2a30be617863c970f2e1c21f4e6d86da0dbc02e4af58f761ee41b6836f15e92ea63dd87b90c5a05045d44e6986be0d847344e6b90be1d9a734cc6f00ba12243dc4e678746164c3de87b906be0d84244805c95670b2c55988569ccb1db4198833704560dea731c33104560cda730caf70c7507de122817703ed397e614833504ba325a72dc34905e6067472d4e5d96b623824d4c5e91c1226a272dc8bd109a185472cc7630559395e1fe84bf1cab38243094a9d832e2a7269bc6011a6d394e2f6827f1145394617f82da964b0abc59284ee9c9f0c1c45a424b8596092c1664e4d898e105428a4b5189fa13fc0a08b50954b17bc5524e4b8c4a189c2464e498016003401a4e4782de03ea722c13d06f1390e38e86509c83008c0138502976712d45d94e3f85622c7c6cf4e3d880e03ba71dc08300fa110271cc5ad149d38de25b85e29c6b2cbc0108023125e38ce0b7830101f538c613983c49c5f12fc2a74e2d84e61d52715cdf514b138a62968d4a82eb05d410c81f89c4f05dc0f14e2584620222693c16f1a4d388e08281010159349e1808d269c4313c470fcb2d108538760b785dc9c3708e41b84e1987b2102a70bc4d10b1213f270ac6751351204e40985b89c270ce46224e1187c212842154e0f8b461ef24d4c19d1351383659284f09be714fc3ca4cdf99be168c6f94e0b8b8617046a34e0995762022703c02b005e25fc0ce81e696931bcc5a44e059aca06744db4e039bce297c4a58bc09c0304dc2f14dff917a18526fec3f90871379e6f38c1f8bf61b7c01280270c61012e0258c1e9bf7008c01389390b3a140a025c0870116012c2f14df98b3a37de26784fc9beb05bc29d8bee9be7337c628836918d937c62ce87bc9bdf00c40168514847f07ac0f3823f04d537b62c685bb0bb937ae2aa854d020a04042ba8a9e9bd312bc2f14d7f84fa0d146bf4de796160dac5eb4de58aea13b26d2c841012a36926f1c96514b5378631c87610a21377e3bb86850f2d377614583169bb71a0c3164dd9838233426ebc5f3037618ea6eac3db1ba711ec2054dd1897e13b26e7c5f50fd1373620a8dc6811b02340674dcb88f615ba6e4c4090c61371e26385109b8b1ddc3bd8a0c9b8712f42884c2581b614f46124dc1914612ec5cf4dbf894211926d6cdad0acd36f636b862a9b7718c46dcc95b0d6536de26f82990ee9300e3c08c029b6b1a042fc86e90c5936ce53d85e914d936c60f683149b5f056c0514dad82b615ba6d5c1cf0cb136a636f87be9b4f104c21f4da583f20c721c6c38f071a2a4a67ec28319f926764ce8009001a002c4764da381b61e0416e4959889a221c0248959000136860a380950211367e2f386630c2d160e2c187ed1159367600588de9b37002c4784d8f8a6e363a6ccc0a50565365e04684c90a2536563438b129b2709cc1e34d918e1a29d26c7c78101b60b7459e82d9052e0a6427d83d9006d2e2e1818b8a9b1b1dec6734d1d8f0234726c5c0db01ed362652484d109f9361e6228d0f1b0b064c54f4d83899202542894d81880a13ea6bfc0a9056535f626180a709dd35ee46588089a73179c48843a18b261ee43de84d11a720e826bcc7770cb135de4fd870713ed35d63de87bb0dea2aaa6b9c5ed0bd61f92670c77b19c135c62fd862c9adf061c1074d6d9ab22a645de4d6b912624226b4c811117218526b3c1cd0852351a6b2c07d010207aa126c3fd0cf613b43b08af28487090c12681e29ac70f4c45143f389820fcc2764d1b8f02346a6b0c3fd0c35357e4a186df0dd2252c382894e9abb28d43828a369ab717a45294d598b322efa6abc93b1aab0c346a9c779167d354629e8cec9a9f13042fa88269a9b182410186ae9a9712f42894d4984fa0d1405482ae82ab05541e24d47801a002401b4d458d4611b43524d3f8bf21b5c69f4d438bf61b8c3184d418bf234fe340862c9a7b067430d4d3986d62cbc56884890ade34e428043a18f7a1ee41d0856a98a32a643dd43a38b261ef43dc823909a2311c1d18c510dbe1bcc02e8133027a15bc2808d3b89463132628c5930f7a1ee411c84d1188e0e8c628813d00ba2b442b78d39813632d2628c23909a2164c62385010912102c02e83db18a134de38e864e9a6b0bdc687c27d1a1d34ce15884e98ec213a430b4d318326066460a4d2f963e0ac2696c4c109861f82695c67b15e534a651886831465349e06d80f49a4b13343f446d38da6012446d417d83ea05f2546c7811519348e4dd8983100134860ce8b9f96b6212c30b8b9f0561347e05284fe9a3b133c29b8d1b81b6) (ReplayFast.packedGroup 6 0x12f413d82e700aa00944a388b309c21e942d68e8711d20704164885710b2228c48b85e50bce1f244a18d5f1b913a1e0298007000a000c3bb87911d0e2ac44774947967e0d3c49a892f070a001c00280030a8a237c13d82e71d6a0b240e08e97128d3ad62c687b91d6a001c002800310ae212c156819d12861ba474a438384f60b9c1c180cb059536160cc8d849d8316d420c85109d770ce43df4b3f869e001c0028003167d390647b8b9b11fa2ebc20e8bf3087216ac25785d898bf001c002800309c615046fd88f31c821624459879f098a317c7208573069e24d41a4892f04f60b9c0138007000a000c012876f0fb2254c75d82ad11be06744a1862f0d0e3afe3ed80149d7b05440714ebb804e001c0028003004a21244268811121a1edc3ed86b7129e18c457e8eb99286179c4744eb791e20d3c15b4eb5800e0014001833906921ef4479434f869e3ace75689529c1b067433d8e0c869f001c0028003069e24b47528e989277074432c434f927624bc003800500060d3c74c4ea78e26202a436c027004a196c3368ea6869f001c002800311be0d3c4a18357000e001400187bb07a71ba473c434f85d609ec18883ab000e00140018679033a1f2c479835707a621b43e8894f1d6a1e2447c8b5b10960ac41568129069e08944cc8cad11dd0f4e175827b0006001400388f30cf23ad43c488f91d660f4a75acdf10a6224e21e9c19d1242005c5ad884b1a7a185415883d30bda1f840538dfa9d67000c002800711e63a8635b87ba9d13023c0834bc789a21402437c34f0fda21ba49dc92f12623a247568007000a000c47888f31d4a23b41758dfb1276217c48088df178e3a8c3c4493b82de001400180071d4a23b417587a707160a0c49189210046008400b82cb0592031407985290a76237c49d8bc7037206f425e80cb01921e2447c88f711462c6c5cd87d1129e3a843e48511092e105454a4ea1924624840038005002e000c2d685b511662a4c2c68d731d421ee26fdc003000e001448185411bf53ac62f38ab49d5b15141868e469d1324c44978ead125a1f2c74489529d5b001c00280031d5a3abe3e588f09d5b15147568283061a0d1c0138023000e001400187991d5e3a7448184ff0ed61e52757c007000a000c7454e47804600847234ead8046008417282eb12a63aae2a28e469d530afc1d882c088970f3c2254ea7978a251a563c6390c7e17c456349a98cea26a2744c053004600947444ea580a6008c012836705813a8e29485311bf5316662c892c9d130c2415f492586a20cba029c007000a000c02988f1124a39e63e880148e071c0c2f78b309c6b05bc0784c89897e13ba484c52d1211318e2378471117d311e10586ae92fb0e1416449259d12001c002800300a623c474c8773124a311c49c897d000e0014001805311e209e441b87b911da1adc37486d91286252c46f867918c524964be8007000a000c02988f1124a09e43e588f30b3a163449c88b3097e38d44a58c890d6e1ba44a185e9102222e45fb4e35924a1b64644c7bb060239e24bec007000a000c3d1879b0f4e23bc47988b70db23222494cb21114618342764925800e0014001805311e23a64002800700062494481802700461dcc2ce8500924b3a244948007000a000c02988f112fa23b413c8771124a009c02a80250f9623cc46f82f71d4618c43dd8943067239e40ce82ad058a212c47c87890a5238d2751c007000a000c02988f104f21adc36c894b0f46318c750c6e91285318e17b819d0bd2185445c88c31576204442988fd056213943c44929800e0014001805311e21dc432d8c63128619e44944e9f82c2056c1994e9b8fa623c24bec007000a000c02988f112fa3a241b38e998f9623ca744c007000a000c0298b3f91e20ade3e9893480a70adc029876d167d3a0629c8b629cef193c32a872503a10ade15b830b125939862f585ed0fc1355e0ce8e3e856f1db415b8b0700a50ade003800500060adc4a18687002a3a6c74742b780a614146ab82b69c1b0ff457982b10ec2383215bc0531cee24e41fe865b0006001400382b711e609e449a8e811d1e253c74e868506720cec47488df0f7622dc2f3819d0db20a546cf894b125e22e438681c11cc13a06029876d05ca2cfa449c89309e90ade0298505000e001400182b70692355c47d42b780a639dc49c8e9912860ff415b8e890cb609e4003800500063a0400a86c711be0674627cc4f1a793a667448007000a000c34380151d323a6e6aa80529b17008c0108d8a9d171f3400a4e8980a61db458343778f9a23ca029c0050006001c1bb88ed1d1624e415b805311e61db413c85451d120c3449a83490f223a7474d80149d3b1a1c74089429d373a240028003000e014c479830d1d331f6c49a4e918eda1e521bbc053004600842a283770616391a745c7730a7e317a567c54516c50ade1728e8880a71db40298ba0853f107460c40539d221ef419c87b90d6e1dcc623893912761db413c8007000a000c17282b711da014c4598e8b128615143c888df0cb60674156884f15760ff469e4053959e3a443de8003000a0adc029829f064a39e449a8773000e1ee402a856f0b7a119436c8e94959f000c0028e910f7a0adc029829f000e3a6456788b280a70adc0298051052a0c0c1b84e9985ca001400180071d221ef415b88ed04f2)))) (q (q (ReplayFast.packedGroup 6 0x6745f289649d6f1ae43504dd3951e374a75ac2df18be0b72759c20d0d653ac614782bb1d5b0d641ad805c9d4b0a442ff82bf057618b4317813d091208e402e480d8c121a9c11b880d17ad3a8e14d829d11e93a763b68331066e0504115805c9bc32bdc5cd8de097eb1ae45fa4e99899e3a6274dc5ff0c613a6629a84fa9d2f137c26e88f49d1f122c0a0805c9a4b132c6924e879cf6168c5f08b451d030d7c3dd4e7b8f7a1ee41b08b449cf312fc29887f086df2a641b787bc9ceb22f44268e6d9cb2185a4d0c9a10016002400688f49cd31de474048d990d62362733c5891bed39263e587d314751b4602488db0da1382e2688e7b17c5376613d8eb09b8f09ec17382c895eb29446ec8a1a879b0f346e3400380062bd26fdc0031ccd363e0018e689b17000c7364d758006382a6b6c0031c912d260018b489acf000c73a4c51800631425eac00317a92ea60018ba896a3000c5a84d47800635d266fc0031b1d33360018d6c977b000c5de4ccb8006359a662c0031a8d0e8600183a0997f000c6624bd380062f4a65ec003197d32e60018cca80e3000c0384c9d800632f2037c00300dd00d6001803480e7000c0394037800600da63bc003197100e6001803892f3000c4bc4c6f800633325acc00316b131b60018c6e8df3000c37c4be1800631b25ebc00318ed2f060018bc097a3000c64e4bc380062f825b9c00317a12d160018b72965f000c5a24b1780062f5a575c003165d2b660018bc29557000c5554aad80062b62554c00315d52a9e0018aac80bb000c02e4a9d80062a9a54cc003153122960018aa88bb7050409a833287a715041e9859d12521dcc27d848908150f4e001859d12521dcc03988a50dd22d24379827507a613f454e81370bb50f4e1e9853f11e12a76001807312521b7c3798465114a2d242ce876d0ee601bc65c84fd026215bc2e343d387a624a24a7c47b08c5250e099811c925316743dc475b8452083a289c0030a261d6c1b380710f7608cc044451386ce1ef41b38513124305bc1e4451386ce0c2447885130f751d6e1b3875b0de21eea3adc3670eb61ef2415c13707891d6e00188a518d9144e00188a50b462dcc73c42b78c021dfc32c40518faa23ea012c77d0cb1008e0018cde80430ffc1fb8a9c802f145424a8512800f06fc121863a800b066c0ca8a9e8007000c6fd882a8007001c00280031d0e23c402880170fa60c0447d4017800e00140018e8711e20adc0028003000e20ac75288ed1d0e23c401289430cee253c011802102de03c406288df05ee2c5c0128943000e00140018e8711e219dc6c583fd097a20ac3d7894f1242005c0ce82f71a7a24d45798ce50f121d6c3b185ed014e02a447c88f70fd624a45cd88ad08ee24c42c24e8780a2391e2a28cec90570014001800711e620ac0018005000e23cc3e58eb29b17001c0028003120a001c0018005004201446c58df511f5362e02880230042001c002800301b614ec07b83051d35253e0288007000a000c2948e4711e2253c4828d8b06020ada4a7c007000a000c72388f10a5a240c6fd88f30fb2253c47d4e478a5233b4028494f80a20c044a74e0d8c021ca46234d5f8e7a177a672c67b07fa2ca44a54c1f8676305e13e891e92a709541e3494f8a82391a498c4c51261252e0ce8e0d0ec62bca49ac3f10bd6185a498c5ad0a2524be25a874e924712f4451486d897a1452270c56709561ab2029c30101b62d4a013c0db0a762d7a012c007000a000c27088f11d32001c002800309c223c40288053124624840138017004a307c4a587d1129e1ba446f86311a8221b449785e50ed223a43dd83391d461f4c47d8953182e0d5c49a88ed12621e2413e87ab11f223f447b884b10c6228c4658b1b055e024c31d8639036e105c20d82db1a2a0df418b81490f9124d6180805089c3001c002800309c200547568e8e86ef0ddc00a44e180a2009c0038005000600946ca8c5d126a1ba42704c5f84c2074a62cc26303a50efe180816f077d305e2fd870d1295254e02880530046009417d82be925f014c17282f718b105ce0bc81730559014600380050006014475b492d850e130c451405180a224b40298023004a0c2c15f482b8f9e24d21a7c79d11d5015625f857709dd01461a789350006001400384e10006001c0028055120a01442dd88b30f4a37ec25f834f126a24bc1c2853b04f60b9c3e987d512a6253c3bc8afd1056237c4748b3f8ece251e0e08ce480a30d3c49a8003000e001402a890500a21de474d4051869e24d449783850006001c0028055120a14ec13d82e700a20314165885b1196251c28e8413167e23a474d8053000e001400187910eea237c32d85e5182d2cfe02987d312a61e443218774928f24bc13d834f126a0b9c1c28051018a0b2c42b8003000e001402a89050a7612ec26b88b30f4a228c415c007000a000c3e987d512a6253c3c88afd0d0e3ae2028cdfb0006001c0028055120a14ec497827b069e24d4173805300a2008c01080f316be14940b2811f10560e9c3e987d512a6253c3c88e9d06720cec19888b69057000c0038005069e24d402a89050a76251c74d403b905600ea4a3c079000e00140018e9515fa103249cc265074d0156003800500060d3c49a805509c31f3c4794055869e24d44978385000e00140018b3f0a0a151446f8c5f1272) (ReplayFast.packedGroup 6 0x3e0620e8ab49eff0bb414281b912f93df638f872100113dee7bd89dd0cda299a7bdc65f0cf2277a747ca6f0cf2279a025c04b1d1d3a760258e9c9d63012c7584e8780963a1a73dc04b1cf53a960258ea48047012c01140038096000a6fdc04b1bf5363e0258d8e9b17012c6c54d75809635d25a4c04b1691380e0258e029acf012c6b34c51809631425eac04b17a9379e0258de69753012c5d44b5180962d426a3c04b1a8d0e8e02583a2999b012c6664bbd80962ef2665c04b19950e8602583a0997f012c65f4bd380962f4a65ec04b197932e60258cb8993b012c64e400b8096002a004c04b00110036025800c98db012c63646f980961be25f0c04b17c12f5e0258bd69783012c5e04bd180962f42624c04b1891244e02589129787012c5e14b7380962dca5a2c04b16892cbe0258b2e962f012c58b4aeb80962baa56cc04b15b12aae0258aaa89ef012c27b4aad80962ab2554c04b15512b6e0258ada80bb012c02e4a9d80962a7254cc04b1531229602588a49ef3012c6628009001a002c01c86529eef179c32f86129eeb012c2ca859100b93dce267853709fd3dc605f8139027639c43b984fc912f14bc44b4edd8bd23b727b7c2370581366e025800d1b353db61c28a369e0b17742f0848304e93ab60258eac9b3b08e411b82c2955f02ec1838aae96cb012c54c86ae892f012c0068d9c875b012c3bf82df0caa3c1432842cd826a3c4210fc2e90382198c2f3819d0c2e22e44618af715361fdc4298bfb0c7a0b24166800703c60ab415884970296087c1d6812910162d927b5c26303a13da6025859b0b3e01727b3c7d514753d963cd87a514c93d8e35986ad04be083a7b0c04b0016002400688b69ebf1ab435886091ebb0974107436f80960dbc3dc4f5b946a1f4c53d4e499c922a0a7acca170fa6289a7abc04b0f96008c4ff4f55838219bc31e4daf8ee21dbc0af8dae9ea712841f084629ea3004c22e82109e9f012c22c805d0b1e04342b54f1182ae3c427a6c6810ca13d2e08983349e931c344fc41a18382070c0d04f4782de178241cc8390ffd3a262a9854d02923a227a2c5e90fe13d0e13983c89e8317042e1899c9e7f012c3a8874f04e612dc5f08aeb0f813cf635b8f3b895e1d3a79cc38b05060b42068c0d100dd3cde0b385dc9e6b1f3c4ff4f338096174c0b68bd10ea9025e04b81069e6314e428e4f1787fa3c5a797c7cf13d93cb60e786509e570e2c794c8a31e4f24543e44f2588862b7a791c41d1e431c34625480d8096118422c81130236017440680709e370ff429584bd0bce2fcc78d889898d317a46344f1f8f9a27ea78ec3fd0a5612f42f3841d0cc23c6c44c88c717e61f0c31c4f1b96b62c8430987b109d93c661fe841d1e2f198462543b7876e17825f4c4bd0a562fa278ac9eb050627a2610c2e718413c4e17382f313a13c4604f811c9adb012c0048d6c9e1f09dc2464f0d81b2148260ccd7b18313c2e09e837a9e130cdc0c381d29e0f012c005800d001223ca782c15d15b53c0e1318cc49d8b03842904cc5809633126f5c7ad1bd51c0e334870298e7181c7624c6f8d2231ca4ccc6c1133126263b48c6e8e5b0a644c44657809604c402e46538cae194a395c72b00f21cb26f5c4bf1bd5252e33d894a800b00740024021803a0082698c01d1a6134560178d149db719ac76d4ec5889e3b12691c9451a453ade2f48eb6983f0bcc60f4e3d8dd638f266fc4cf19bd24fe331893e9a331ea468c4cbb895632ea035c5ef00d531be3b78c6e9e03199c14f4bf58bd22fd2660c605198126263c0898898eb1e9c63a4eb38c123aca013c781004d37e62998df899ef17f467b4d6f84b635ba55ec4a115791d6e0c0875a9dff012c0058009001a23a277ec04b0016002400688fa9df7012c004800d001625e25b4c04b16d133160058cc49df3004c0d74ef786ae1ef277ac8f910963112779c38b19a10bfe17f8792981b0b9c6064ef185361dd2777c95b065d3bb60bf8eb49dd70a343c080db05fa0b7a5ccc77917313ba63438b089dcf0e146e34ee5831207423cbc6830eee1e5a771c2e9033a34f458f8c449dc306040d84e51814a0b0a66ec20d0d5d31e600780c291770dfc45d4c0b84f60b32602c50309fa134c2054b57859a2d5c0f34bfb8bce18ea5f5c28d1ca12af61f0840c939b1b643dc49c9869209ec15749c5898a16b45f949bd883a31e2026c7310d5d012e02689cd0f9626f402549b98afe0fe427649b185ba337416c49ad814a269606280f28c371a0c3c940e7874e061c19b408b89ba1dd2043c4df157902160d582c080db11842b3404d80da022c04380850096177c29485ab1dc21adc77189c9134a0b9429d8541136226b425e87d1138a1ba436c89b9009a039c1fe867701e2186c0628beb117126964d28ee31392301477049a580da1ef477189c918163b8c4e4806d0f7a0ce4770804b134a0d5c5fd49a58a5226e433b878911f2212c4d28c450fa2013436c89c49dc715140254ee180da1ee21f2c3e508193b7e08d83349dbb1af430a4edb8a5e30ca76cc4bd18653b5e1ef840e97eb19cc5fa4ed5823615ba769c5ab17362fca768c3df08153b3e5658bf69d9b32140e84ecb81f603e404c80e28caf1da432b4ec98efe1dd2763c0bf09f93b1637084030d5a12a41f54ec387263ae40988a969d730bec15e4be58cf6)) (q (ReplayFast.packedGroup 6 0x312a846c2fb12d1422e3c08521164635b406f84230071422682582e119de3922843c7cf146142163868a32a107173c3aa5081a09641fe2688079189a159a83ec3d9085541ee53e870d14ed41e625e8c3092771ddc49d50778012005283ac4df06ed412e8258375207e09dc26e9017001941ce2de800920e33c1c3e58d9aa0df1374757ceaf11e52a960e08aa4a097412c1ba81d704ca0e5412b90570ade0c843e0901d0eaa3d9a836c28d1769417e26e84df00e5412e82f81592095260600680091302103a815cd6d0e6640ac16f505fa0be0dd42b6816104ee41ae2de800ca0d309f420e8ea6a0cf16f4006800920cb3abc783506382663c42830c7a70f46288a82fc07506ea075c82b905da09615ba82dc4bd13510b5e04d82d6a0b312f4381505789ba137c0385013a02641563e590538f9a29fa826c5311489412e13b84110022260280ec4810821405612b82651f560986240875483af075c80a90510016412c130901d209909862ff862704c1413682581d7202a41440058fef06421efc1ca825704ca004c7b387550902102a825c1d7202a4144005825d04ca412c2ff86af0a824132828c16102b22f8a825d01d2095413e0b6805ca09b134400784fd05ae3fba825c075202a004c007840b00b204747f75045932a4114537504984ae09943aa501d8c12410280ac1d70026407480a85ff0c4e0984005811902c215b462684590811098614d8261208f081c0c74f67a0323d9c54050198f9a4062822ca7d0d722a0280ec1d72039410e3cd87a714514106132825d0d5d40760098277081217fc313805908f6407481fc16102b215b280ec00f00162da408e825d0ade1dcc0c7464b8f9a289216bc1310239075e0eb864b05ae16f4268807700f20ea42ff901d074a40fc6c6868ca07f01e403b83a5096a177c2b383b9094a1d5280ec2971d910b5e03b81d70c961344009800f0816016423d811d05ad2e2613e8b889e0327dc4f88f0113f1192e009901d0c9540f626b87810a3940ee07b80f9026e030a31dc5ef0c7540e652384bd14a940de7d5903585f60aea819ca1b097a28622b4c013001e135c2b4811d00b21022325c07703ae004c007840900b204742de856c85af16f42b441d780f20a6c32581d71c16134419690330bfe189c34082d6a067075c2688013081611ec80b502f98a640ba818ca69149e299c20e806aa05f185c63789f9033a2782816c79b0f4629f2815c3b50ea940861838e70a03738b47244d919b2229ea808ca690e1a299a0ebc64b0026075c343827683af16f432590150026102423d86810c4e17fc14d8079202215b4196818f03ae0e4c724cfeb1c91193611e87548c970a6c03c864b0c9a382c268832d204e406c2ff862720421dd280dc5bd0c9a1344009901b0acd40a65378993139629dc4f38a1513fe087e13d821ea04f1814570502594aa29cc53c90231cfb1c3473e5023883a29ca810c77b203f075c0c74c5398a629a42f78a6685af063c0eb82d70ee940663e78a368c970a6c80c85ff0c4e193470584d1065a1dd40c7864b0d1919362de9019203e189c2ff829b00261024326847b1d6615b4395832d0c92063a80fc01309ae159c80ec451081140660099019203711442055019a02a134480bc5bd0acd40560098276a0272a043e88a82a02340442288f8ca02315b419087be8c9b189c2ff829b0026102423d84810ada12b4196842f0c9a063a807c4810811403617282eb05be2682805c77d0a454026089813d0669401e14786af0db62f447a5cead1e9540160ae8157066d400e0ab809f01c540062f48e549fff29dc2bb8a5c9ffb107425e84391102210a7fdc05900b60de27fcc03d01f5383e0ce82f303cd0e2614e833680db13740364387870e0e245494b179c1e2c5a7fbc76f0bf2148c29084a707c91c460df87110c753fd624084870bc530662f78c189fe70e641e34ff18d0a18627f7c4d11c1631342b74fed8b2613446a387b90dbe2d24099813d1c1615bc6268500993b1da464e8bd11ba53fae3e58fe98f9e28e2292c05d1f5614927f3c63916321e227f2c28b10213f8e3ba8291052600e27f0c771057d3f7e7c185371d8d3f7605f8f7299d304046744fdb84c207427ecc03705c53f5e18082d89fab109c01c4fd39e0619527e8c4270cb13f3e2f185c104e93f361c983309f9709d42f14fc995d61f027e3c4430a993f16255816104ca002a7e1c39b16d20a3417d83991ada0b7a7e0c7290e4e35b27dfc4270852002401c4fbd801a002400589049f7704fc11b848b00b93ee602e840709f53ede302860300693ed624d842a9f6715047b484fc9f6306ac15f4faf807a03e27a7c5bf1e9d3eb617587889d4f12f455a4dfd8e2a3a9a631cc631bf93b6e38685ef1db5149605d82bc8a3f147c2924fab86ca0d8c02e4fa79f4e15aa7d4c4d117c63e9e2b3811308b201727d2c76f0d6a08b46b74fa389ba137c4744fa18d122e927cfc7ab0f5228727cbcbc31f2e1eec3dc85a51b153e7606b81629f370d9c3b682bb0f7620dc11b848b0df53e663de87b91f2f1bbc6c54b4b92ca179c5a54cfb8ca233ec32a42098412002a7cac86506293e4e21586589f232d243df4f8f86aa0d4c02e4f8d8f7e3e2e1b0835f00b93e263de87b906c22d227c3c44510013e161c982da9f07133c3e587d10fa6296452a8b2f1459) (q (ReplayFast.packedGroup 6 0x425e3be851ca1270814359508d847641243a184ad00192e8e0b08ba2a1171df43ba829d053631da6adcd5b149d422614d81b2999f0a3c6675071a082081435786b308be1cc2837c15d1ad94166555837386be351a18fc7f90c4e0284243831f02c23d7482c803d0b7616f42c785cd0b1a1724006805d04ba095c11d906f06e60e641d88ecaa0df2d047d582e0a0b33d7418f80a10b1a404c0b090538b7a172c824800ca0a31f4c3e88a36a097163c02e5037949612f452c431f81423d7400884dd07b60c7a815ca4914ae14ac5248a2714f6295c53a89fd097a22fc2f7827d1c3d3ea67688e489ebf04fc0a082c0996701dc6594f5d814216247ae4f019e0227ea7aec4b901413b4614690369c03223445f4dd385fa422a6e5c4ab001936a6146908c86830d1c1a089ec83af121c2088dd5081613442ca85710022075a65dcfab05791fe605085890ff132ce03c83a8863f0c7c2b84ba380ee056462685708ff30284207c48708210ca66c58c2c863f04d40ebc159023902860eb80a1081e32ec30e862720820c7c3fc840509a241442038ba3205601cc83386870d0609d439886af040a0ca402e8b8d0f16380427e4ba389a241040438fa917c601cc102832106561abc11d8b8d0e861914398431f9b520d7c1b0831f00ba11ec35947f99746058420780a11976187482081d7215e32cc25587f920cd2e8e050840f215e2e8a667cead058132ee207904b09a232ec3df835f06c20c846e5805c9977412c2079093197602840eb865b20a240ac2d584d106fa3754659856f0e0212ac196800d1e0e1e6c35990670bca1da43008eff0f92245c4648b8f21323ef265dc40f014209946ea8cb38d5a1ac43b7832d0add2e8e2b3856d0ede0cb4359440f8142103c30e9041196641442038ccf081e32cc20281d720a2028430e904117460e941d48d8d20cd2e8e268904117c6159c5d1811d08be015c0998f5d0f7e1abc47987cb11e21fe634387f899670284207861d2082075c6598161197600344c04ccf9f920e92659c0a1081e18740eb806d13012e8e26f8cb3001126068578ccf0811103e5d181d70142103c82890911ba6004400484ab1301374e0eb80a1081e41442688dd50ade047402c80571da23d8a4c0cdd31302102a5d1c0a104ca374c5d14ed7a0a62a0a207c375207e2e8c207905f0ace32ec2558ed71303016c7af440f86ea2604006856f081e1dbc667c05b1ec52e8e1328ccf1ebd02863dc81d71746189c050905920e241bc20284d11fde41fc08d90670d0e0dda837c1d71746189c050905920e241bc34390af1daa0ddc26e800d0b7a41fa837c1d71746189c050905920e2419c043906f20ff021c854505980f2097412b9057189a3b542b780710642044c20190a2a05700242518ed589be3b52050c7b920e20284268908920262e8c05084d1080a41c40eb902b0752099412b807120b2420c05984fc980f3eac1498c06a0b341c483f83a8a057427c83881d70732419c0eb909f1746028420384d10ace3fbc62684a50932425c08890159c5a0172050d09f20e22e8c313861d03ae196c81583a900f2415c62690150d0e1a0c01e80a10f1a1e2c3bc856f05ae3aa680180f6814340b41be80a11d5216ec82c4ea9a0e20ea403c8c4d20ae0c248598fab080601c414980b11d5142b653e8a1514ee30e44f340a1a0e20ea482b80a0a0b342b43e68a2914fa28545258a5914ee279c82c89fea15b29e45128a55142229cc4f189fb204609f42f7870d21570ba4630505984fa416280ad07120560ea403c8c4d03ae415c12b8265213e2e8c31383ed202a1db42b3856f05ae3aa48565015a05641c41d4825704ca2e8c0eb83ed21564054856d0130b5640b432d86810b761d5425790b51492295c29590aca02b2e8c858868d20e240ac1d48079189a075c82b909f1746189c80a8307216542d63e58a7d1496296453b84bd1db542ce16182d70add42ae83883a920ae42aa856ca49144e29ec53a8a5713fa09f42f78ffca057427c83881d7073240ac3b5877b20ce42bc2b3502ba13e40ac2a28b8aa05740ac809506b8e5e3bea815cba3213e42b40eb85bb0b560e6434081d3205612ec26e84df1f4624144788edb11dd40ae857839920e240ac14c856f023a01648358408a0570e642de800d201e40aa856c1d7215a137426f8eaea1631a0480950af88f60f6c20450ad9746075c855c61d014142a684b856695eb281c57a89d8a14f3eac160509f8f72427a852ca2713fa09f418b50a38476017284fcba31c9241ce3438f66a0e301dc626903e9ce709f419d831681431dd42b585670142425a5d1c1d706fa0fb432d904b09a241448398fef02360c843df90970ace16ac7398395205a41c42de800d1e0e339c47788e70eee31bc77f88b90e1a2e8a838c5bd20e139ce82584d120e6075c7f7811b212e159c19087bf0656044c1969051213e0e9c12b80710802017411d8e491ce606ca850c70d0f91427e1ce85bd213b3c1c84dc7cf1df9426629a8c76a12f31341ed8072a0e71ee4825905109a241cc80990898a7e422284ac2d71fdd422e14682bea10314cc84548bd917a232430990309e933d244fb5073a096414483983a904ca420412b908321293c8e35e8f22a12b1344844cfef05ae13f2839d089209641441cc8d8d20e6424e825909189a237542b3508f883a) (ReplayFast.packedGroup 6 0x403420e82e30f123a5c47c88fd11ee09ec5d788cb17360d3c21c8bf3112e23bc24886ad0e022b1a346c31f0c4e134480790af0f722f2c3b9876f0d1a43cc5818e48a1f328cc1c28a0c999f333c720c7b92161333e31384df09ae13443b9876b09762df418f83ed0cb642bc3dc8bcb199e23c448188ed006e00d403880731f462414295900d1c821e22667c31f09a242bc5e584090902016c02c87730ede2df4050868d199e0dec8798b02999f1dcc19885610bb1320e106833696fb0c7c050828f16fa43e424384f91eea3ab46418cce80a3014400a5021851e0d4481050f996fa134487350f794621af451a50f580e2419a5bec4b916f943ce2de8cc296fb2df413b4cc38016411c66182550ea943c600581c9208d2f2e08c85bf0ad92df618f862721e21a1c5e58b7d1ecd415e82b8210a08f411c00550f1863e2df43138e4f1c9143be75980730e631ab48688730a1af25ac4d18a1f13a6288410f8a00a173134485c84fca0e71db43c69073046a0af261bc6851ecd0cb60e782da863f0cb461b853f1c2e03b418f84d11baa42e204cc0991d6930de13b80ed81da3fb407684b90f7103b60768589186d434e383863ea0e71db43c682be986f03b420384d1065a1a1c30e8c3720e614fc71a84fca0e714fc26884e104ea32ba832c9cf009e27a271ac4d121723fbc626807705ad30de839832c81db0cb434186870c4e18740508dc90972434c240805b00b242bc25c803d0c3a30dc83980ed1c6a1dd485c856f0f161e3478880f69c6b1a1c341872b007a135c26f842f0186427c87190d701c60c3471a40eda15e30dc34386270c3a0c2415f90b90ed62e9c07683c70112094c12a818f20ad3f9e53389df146625944fb4fa994660dfc5064de986160aea61bc7730ade36b461b4d4d964222fa196c32d18cb162425c4c07980e429c14888f098c3104c035456983823192218c0d71ad90cb63dc843107da196c1968d4d20261a042b48fa909a241947f38a2714f6279453a8a1314ae107438685ef07160a0c7248c611bd20ba42948ec713f93f9e8738fe69f5342bc7d490ed89ae16ec2b350eb8f9642b27d4c65b065a40b421890130d0215a47d490bb944e29ec4f28a751492284c52b8283187217bc25e8d7a9f5310242408e49216a364e2d58b028ad310c480986811a9a0cb40508d9320ca16ec2048059215e1e0426b85690ada3c4461b852705c6103403c81d29b2710c4809832d014242ec20384d10d02189c30e83ed0cb63ea47248fe71bd214a427e80bd060205bc6c98cbe9bd329ec53a8a57083a01ac4668881087215040b78de89fcf1f2c53b8a5913ce27fc53e870d0bde14bc17b841d1fcd43a63a683c6a1cf150476350bb8862404c2048481215e1a046a6832d205a189c30e80a12176392458185ab216a289c53d8a751492295c4fe827d21cb17bc86ac4bd1f0314ac7c050bb9ba60b5c2b685bd1c920a3417d909504e21d547818cc301320b6284accc51ada0b62841c4a70819419684a8e66813f027c01a4d4d865a01dc6268d4d09a236b26a6c077189a102424090e293030e1450b432d886218744c084072026189c0508d4d09a213847248f7d0d5e43041968be320ca38b411582730ba60f12832c20f217609c484184fc9efb1c847be9064865b435465f81ff065935362188981080e404c2df8be31a9a053c3a085de930310c4809861d215e10244c086ad0d66120438f820921c716fc2b6814f0bbd438605e8fb289c3117c27050df84da08ea869d0af0812260435686b321a2016400790d300ee1cc286ec133186d405e22f9016a1af1dcc3b583012165091e3b9876b05c6331486b803683f30c6c18b824703f143163d090c4994b04cc652430f861e03c286dc41d1ea9436650d8a07145a0dfc57a50d78ee61dac0e482e2905704f441550d580ae0444038820ea0830a0c5094efb9df633044bc4099813200d2218c4312081434e08e8209095615b2868c6ad04be1aca745c0091e0e002c74550cf942227ec17582ae822f045c03750cd8f9a2842865c4bd1ca941068209012a193129462650c7942e0e1450050c5868e0c6a832c00b20c9430e291809918ed430630490bf84121aba85ec60904061aca6a6c10d022e353402e50bb80ba083c05b8070a173159c851856e9a9b35340374f1594b22fcc53b4c5b98b63c52820d041216f134413b50b385ba0b6c01a81c91ad942ae1c58a04a147056c16b5041a08210c621887b8a0832e8c20584810b7a16fc3458e491d7a3d7600590669d7b1c9413887549b9728a41c58a1498d3372c1c58c6892db03ec4b68ebd01ed31a66348a1e9b97372c5054c6998d2288a6e5ca0f198e319a5d1cdd50816121c2b347f9833a27fa218c59308610cb6004811c863f162421840a18142121c18f90411eba13741ed83d907be372c5d187f90c4e1a1c341908d0e5600f482590a3001a0e9c1a985bd0ae212b4196832b0baa175c11d8775076a1de476550a9a1521c1c3828a70a15329cc3868a78a1470e54829835f1ecd427e2de84aca13309ec855508d852a1dec3ba5089851e422282cc6870815410618f80a10ff241648209012a0a7097412b823aa0831fe4313831f1eba13746e58ba307b20f6c05084870b1e017482984dd0ae20cb4190823b0e9a42326e5c3df07b613743599041151e0cb42b881611b95))))) (q (q (q (ReplayFast.packedGroup 6 0x121c857812f081213742b8813500ba02848288e48a0bb275c0e08a04a0b71f3c51a505184e63e3c791c16f0789241625a909e8e63179c5c74557807200d428f412f809a121c09784010aae172634184108aaf01342438401082204bc026848708023194050861d0c4e372400985570b1a17242c785bd0b9a328c7b3805d0e621cac4824c658d0e1042616c22b0d65250e7c78332920b09b45c583c503aa08ac133412f809a1634809804d090e1004097841087bf1e0c616412f825e0f7c2dd85ab1e4510062c4804c87bf04bc1ef804d0aae4344651412f98ca013602684dd07b61ee4097856684c314fc2ee412f8802098402689050142250c65183db09ba04bc03a905c917b314c45e412f994601e41ed84dd0022100c13a8f67025e15ba65ac309057504be65a9051025e1e3c2f14beb8ef62faa651c5bd0b7e0032200c04d07b613742b781131b5a09841ef831f120a02842de85bb001a3d9c80084011ece40b46515001851e0d4418490669947328c82283df07da196c34487770eea09e480087cd14fa292c4f38a5914de416c4ff500194f240e48008a6aa0f341e463389f8a0f3319c69e89e0a0cf0cbc12983c09947189c20184e19f1e138402e44018802328c0fe805ca0b309c41e25051994a32d280fc325211208ea130c7b9009a0f6c2df89050d0e1374130905d128714fc4a14c178f9e28c451a8a17146627544f686bd0682305a4a1c3db2171098602683db07be16fc2de800d21a216ec05089050d0a1a1c2d584dd0cb615bc089894304c205bc80ecc531d53320453e8a4b14ee3aa452c4c818f9e28c45158a2d1e3628ca130c26106220f7c00983ed0802423402e8ca304de439c0d9902904761f3c19c8a31146a280c51989d513da1af4174827b123d250e1ed84dd0ade044c18885bf0b7a00342dd86850d0e0f7c1f68943203a178c3c5908d0eea0a3c1929029190237563e78a31145628b478e8a3299473e3c673876d065d250e34283df002614fc200908d0bc601740ea874d0e82328a482c04d07b613742b3804d07b6137400889051baa15bc6d689430f813c8e32d84050d023abe85a8a7b14ea292452b85ef1d531c345be4dd5a026241402683db09ba0044050856f1b5a32d44a1812f190239226d5ca49097a295a661c1911da1320e3bf8daa990316f41e282710019241648287c106ae3a1c626d05114fe1f5451c4b7d883a14ac83c4a8993de06744eb4905809a0f6c26e856f022636b400980a1202639248338271120a3af424085d31f1e0f12482c68b0026189c201805d1c92419c7c784e091f70d2448848ed86a613860fe90de8923284c1c28a3888f712f45f94375833a2792193ca8905de0bc44ea426184a607f412f826100b90c7e26e8dad09c24344006404d863e12441ba87b9009a021c2b39101064e41fc6268dd50536409c10080790c4e3aba193c31f08f641640508f67064e0d4c191404d863e12441ba87b9009a34ec2b781131b5a3b545be80a107da23b414d902711f63d9c2de85bb0016081c1978f8f0d12187480f8407211a00f43c5878d01863aa247dc31f09220dd41f68b7d0f72013469d8ed511da0a6c2b781131b5a0284343905904ee016c24081b511f60cbc1bd85bd198523ee10385bd001523b632d88ef11e61f3400a86870d0a16ec47388e91e462412026c0a1063e32041ba88fb009a23b464148fb8d0e41646ea827709023b5447987cf11f614fc6574eaf8c3a3aba80fc61d0ee93abe846901e9987330c3b48ce69c8314fc27e432788f641641bb404d81420c7c6408c831baa028418f8c8106ea12445be861d0d06138419390af009a11ec2b18337171a3e3c102878b1cca04f45a848ed8ac60cc414e837686eb23b4248831f01423abc1ba8fa71c820d4c724437581420c7c24888ed1d5e320486490fd08f60dd46c78f8f1c914326050831f092223b4757861d0f720c9c724847b1f1d3abe19187c12192021c75750c98646432476a8dad21e94326191856306620ccc14e820b00de419a641ced506ed3206759856317450c8e14d8c80809b0a74191807100990c9e2b783270d652e8e14d8c8291db2e8c3458ba30c3a189c87f88ed063e124414d87750142432469d856f1b5a43cc100832f046243b43c190f1220712742558754a1e7044c14d805d090243ca864c29b0ace440462690c90402126419782310ea944062b3856b08f6044c02e50ff89220c7c83f8d3b21fb3b546d680710f72419a87dc035006e0b9417582d911e9411e08c83369c83124418f8fa706be1efa5d1c4911c820c7c5d18dd51b5a2df413b8ed521f6102c02d81b5053616f482350fb80e2419c6c787c0a1df129c2558658a16f0a6c823c605208e072c005500d8402063a476c7b920251246268827709a2124466784df0ede0c7c34390af21de1ee43b7849109a2189c6e4848109ae333c21790af0d0e1dcc18f8b7d0142196c476872b1ece438c84f800b040e0cdc2b08b0298331f3453948ed89be135c3b9876b097623b401b803511e63e8c482801511de0b8c20e879d1d2e09ec60c4ccf8d0609da248c491216d1fe63fc89e6958f01c4039806f20d5124672084908d1b3db45084491863e134466790af09ae2f2c29484df0ee61dac25d876f16fa02841f6865b0f721a3447888ed006e00d4038807b10e223cc0398fa3120a) (ReplayFast.packedGroup 6 0x17ec80d837d0f8e1f144588a571542019c172816f078e0f0c138827306f2366c09985bf1f392a86294852b149213448284067883a3784424806691631b5c3f7c78109ae17ec318877512b6060c14c8aa111e111be3f7888908dd16e651389fd04fa2a0c1a389e514ea263c4a890432036151c50981c107160ba4668885710b6216442588631196245c57d82af214a0c540c9808f03da2a8435787011efa18fc3e48145083a106c20b85b90fd622c244bc84d00cf2bec0c88630804f0c3c821804d0dae17ec348865b1c923d5c3e589551326272c53b8a2913ce09f417b85c90f1223e447e88f71096218c4658a9b1736343c44b802714b2107403387010f8a1f0c38b86af1e2a145c6e681ed0ec2132418e863d028e3452033c41d173637846eb8b8f137a18fc3e385b70b6a17c40df80671b4a345244bca151b962ada2e4c52f0a62296452585bb0b12172204cc34704fa0c52026c30f009a0264724446f887a10fc23784b0813340b401e865b17622a0c5148c3f058a0bec04c8a7714fa1c3452c8c0f119a21dc4638b21150614bc2f7899312aa05bc30f8a4b1d5e12f42db88971fc2228a61fc9e7145229dc8758a151b96233c17881c110be33425d8c03d0cb61f2c5d882fb01321f2c85d8a7514f61c3452b8c0f1196246401e8bb105f60b14513902d187e42c4864c5b70f9142ee52b852b0c3e2922858ca7514f61c3452b8c0f119a21dc4638b21083a263c4a8803d02de187c52484bd069e14547f0c289018a03c414580a5019a13c440e83ef0fc930fe3e3861f1d5d2ec651389e514f629d48168a13050630e40e0838b119e217c16482d105ca03140b78bb101f214ec85d461f89a216248734099851a135c3c08c350bfa17fc30f80991fc1251e31180a0809b0c3c32d90c9128e188c02649478cb60c3c8648947187e2a0c53e89e713fe0bdc86f87890a5e42c286fca770e1a23f44658c0f216130fe61f84d1186143264a38589205a30fc53b8a83145229f44f389ff149609f42f782f70a622fb447c88a3097a42c60138a58987f1f2c53a8a7b13fa289c524870d04fa42c44638c0f187d42c61a784bd187f009c52b494798b630fc66a90eb0f96233c53b89e7142a372c4a34c3f98b629d453d89e513fa284c51382e9187207041c58c3e861f0c3c8094e0b9f1e3f32187c30f0dae1bb437586f90e921d1c7248e0b21613f3614a8fcc9c173e3c0898c8f02c20e5486484d11eea15bc705800d08c943262d5865b0b763aba858d04b1605426620e8a58861f0c3c806c58d0f7140261cf839d00153d760e08c3904f62b0c4be4edf853a3b7a187c30f20253a7626e856b0ace044c22a805c971b046c0438e63209510061a98c8520190c3e1878b8d080114961838524971b17ec80d8c470b7e3d72187c4010bf6311c80d811d1d3a366c08c830f051e18c40d681ab171a135c7a78570861f17ec80d8c471b3618c408c85fb12b62a84359909908b206bc02e829b17464024802839f072e054c1875099846a06a419a829d11e1366e0048d9a9d3b10042fd811d213218c40d681ab0f96412c043806d11e52e365c684dd09be01ba5c6c119171a3e9c2b8878308b20e7c74e5099880217ec623901b1c921f2c7ab8a7713ce3c1c17b8119072e059c5998163149603142988bed11ee03645cd8a59097a225a844c52f1f793a8e14a8ea2988f1c84623504b8b16412a82cc53b1e8d406e22f871f0d593f5e1c98fd69d070e5482c4401a03610042d5811d0cb63abc2688e82a0a3162427d4c338a5630ca80dc5bb08031004268811d1d071624618c54109f52a3e3868c308aaf30a419a825d0421100632d84011c922a3c58184b7096a3154089855700b92a3e72484010b9314ec70e437b846a0dea200c65b0b16163c02e8e490802155e2e48e4920a20df41c98eaf0f86155c4fe878b8f9627fa2abc5570f96335453b8a7d13ce285452c85ef04f63a0a2abca7513ca29ec52b8a130bde107484c4423896a38b2200c11d0846135c2c58f8f0b1e01743b4876d0c6206a40d6895b0a76414419a8395023615742008556876f12d41db45c9835a393a211c4d70b16163c02e853b0a3a2d7c55e857102360dcc3ba832b20a1100620083ea881f135c2b8811b040207f401c8401884604ba1b9c5fd0bfe00d2109c30912d10476050811d009a121c2c485c8825f137400681190ae10476026858d08020474207804c823b42c405040ed9d022aaa050c401009a121c208804d0b1a0134243812f08020dcc07684dd07b6084c6328011014215c409a811d00ba01dc0a78f671e0a1e3c1e18231078d156e3c58f04842701342c68212861f00f418743df93b229445298a07038218ea109d01306e603b41ed84dd025e15c4008804d026a04740a7848700ba0f6400986270c3a02841098a8f15421d0c11583c51c91084e2b88135023a053c03a8077090e017410987330ab6392413983c704763eac18083de8ab7121c09a805d1e22147c2ea901a89c31dcc2ad8e6286e70dcc313861d080204bc02684872112372485784dd07b242342b881350232017484990b90b1a04d400880c30e5600f485a90031ece138400684ad0baa175c07950b99d5a0a3c6f450b58ef23cc2844c04d0b1a0dcc809507f8bae0f121b9c687080204bc0268487215e102426e8571026a01741b98401009a)) (q (ReplayFast.packedGroup 6 0xb6c13c88a28a1b314c81682d11e4a372c5c788c711962d6c63481d7097a0ff4286880883af42ac50c40a3804e2f1c81686870cb6151c1be81d71246123c6598cc30ef61c0465d8a1b13b2294452c8a53147a293c35e83fd18de22f445c8865122e2bdc3e48bb1014605245c48acf13e132ee013865b0d0e2f1c0eb892319660c0c8958c53205a32ec32d80270d0e2f1c0eb892319861c048958cb30a8e3bb453e89551396292c5378c0f097a14ac1fe88c7211e2c8435f86c109da40f689284f09ddb009c343865b1dda314c898492398a6248c5288a5914a628f452790310d7a0ff430988b915ee0f7c1cc839b1f792f1e3bc853909ae2d7c28e8abd0599248e1be8c530a0a248c1689122924740b43bd839907363f0c7b08f0700160024006899d1206239c477827d097a0ff435e8e5483af1a1c2c481d7178d0b46629902d1e4a2e3c16888c71452292c4918a1485a32e3c46388cf1196217c48c87c905a212f478e88a30a1b282c1418a1e85a32864502905d05060b4428688089e4b44b43f7870d097a10744f0911b141d330e01386870cb632cc25a8d8d198640f452c8a53147a293c35e83fd117a23545288a530d7a40c478b84131e4a12b281ec77b0a72135c5af903d09420b32818c70d14a5330e89580270d0e32cc6c6830318a640b432d8cc3197728845338a71148629dc35e84bd0a560ff472a87e304f209f40528cbb13ed330e89580270d0e32cc6c68c530cb640c45148a7d149629bc83d8c0f097a231c6718b5b13fe330c5795031a256009c6598d8d0d0e314c32d912f22623bb628283030ef6314c5208a69143e40c420e84bd0a56231c466834f19c621dc13c89f50a2a3b440628eed15fd44c66c68b8f1e3a231c5228b5b1dba06447688a88a25f009c6598d8d0d0e44b478e9010a25b1c34522512b80ee01642c584510fe5424651489e71476424450a512398a640b45108a71224629da894c22f046a0f12893c52d148d2236296888d12111bce37985970f7144960958584a247299c5218a51141a1af41fe82832195448625b858b1605447e25b8faaa23b0ba44fe511b850635ec7aa42cd8ace0b342b848859afa2212559c0c9014e2aca88cc865062d445e37a81a90c6144560d68630a22729cc51b8a110ad2278a14fca21144a288c14f8a1aa22304cc02e510f8bce28ca886c9f50bce27da885ca37067627ea884c4a9094a0fac0395107a0963d3c2b3422d88be08b2882c15302ba03e2491c283124543fe81c90ff1421440602c848b0fe5424620e82d78ad22b0c7aa414f829e0b5a5f1c47d0ae102663d08098978f2f8c5e3815905ad075e0eb90909eaf1eac7ab50ff8506228a87eca4b0a5a296287aceaf137543ce005800d11cd24fe360893e834f2f1c4b482bf034e3dd2163c63d058e2042878ca67148211ec52750ed94861cc451e50eb82da177a18fc60708c20c7a86fc6af0ee20cda4aec4dd12b942ee06a803487433bdc1d050b19532166445287bc95af07b456b4cf1840a3b7a0ecc25b030e0762671c7a719c509161228cf0915f02f470b4585809222bc2c25051826e04e415e4c7d98fa291a80dca550f9a2962806c09301593f966968fe50fc1345636d8d149fc30a6c19a4d998e8e36645a24fa38c2e2c7c606415582c205527cec27b0f46179c0ce82e9187234cc4634f7d84ba0cc27abc27d10213cce13887211e651fce2b387f30ad92cfe1418b3e9e97164c5e189cd0f722d1462481331fde2f1a70ec5411c392b265648c449dc33e3c1ca83c4804f009c3454d3396b6212c69988a29bc3134427d47fd8ffa3782757c08300fa26bc20e843e85530aa42784ac1896e2b0260ac4f509da02a460a4e518322394274bc3fd1455378600c84409b4b181c230822c9b3304e42ef4d1588b23aca687c28f1e96017265cc609053632e261fceb3064611647c74b8d853a2e32210c717084218e2610c1d305b1306e3c08052892f002424b4bfb8e4209c41ca8f3307892b0636d811d15812576303895c976306fc38c8bfa95831b6c22c858b09191fd6018802f0c79028632d83ed0fea0282550c2291dc12a2e1ff86cd0c25124e2c68f988897124c22549bd86ae1f024a3c27b114523a60ce8edc91633f0c16e4897896e01723f7ca210e1a288a013c02717820c3c62645c9850639cc6108147012a2b022dcc0770b7e3152187c6e92019009e013901285ab034c01a40a3935e25dc40940678be218e2026c4d11515009e02686d70bf60c3c4a380270c6206b40d58f6308b2118402e806711e2137c1498111016a1dd405185b905aa0af41b28e488b7303543c14067928e009c02686d70bf618c40d6830f03563d8c22c805d08c2019c1468e490f960bec7d588f3016a0af2033cf6308c2019c2dc87830fde225c2e488df09be306a2e4c38b0cb60bc40e08cd11c921f2c42f89010b921e2244bcfa3183623a23f7ce97183623d22dccf6308c2116402e84d70f96412c2dd88f3022215aa033c7cb1451009e1879043009a1b5c2fd803d128e196c0138a75150627944fe8a27068e09f472485b900ce1fbc52b8aa11162213444d88c9112e05bc4de87010d5e256c31849bd85ca10744de863f018a076c6cc80f0916327f4513827d2036219448b90a5062a03f40f686af0e021c843e48d9b0b560e6c0b38f9c80cf27f45138a830dae) (q (ReplayFast.packedGroup 6 0x40ba634cc691e793d761798f5ca0cf0e548334557851e155a200c29b080138062968e009d17133c840480d801a3a2a354c6a910192abe02b8aae9cbf0a3c72f5001872a400271ac4f91c692fb62988bec8e2317bc38850c58a8222ba23dc52b08f50cb63bf832ca11f1bc4716506d84fa43125c4c7a117113fde3b48ff68dfb181437e4fdf8cbe1e22761c5051fbd349e29d8d269bc30a347614ccb839e332a65ec6091979164e2ff911688d7164c6f0444b88d6112a7d8c2fb20d93d461488fb09c7b01e47a84d598bf238f2192c32521b9253e1ed894e809708e40254c5d8dbe35c262ac6e90f710bfe17f8c5518ba33342c6908f03ba1ee46358d5915312f1e5e3862ca1571dbc26e8ae89a8f11fc37d4c5d85fe163484781dd0f7208e43f98c6b21560dc262ac2ff18aa16344e64c5585fe2b64249858d03ba1ee46358b45027204cc2ef84b518a92aae6a386e922821ee42fe8aab046a08c462e900f0eb1450637986e9175144fe534891113c10bfe6cc8b1d05fd44f6561863ea27719bc33389e2a25711fc3154c238992308a752c1ab1d494246243862a85ff44ac17f43df8f9a295217fcd9922723d9c6cc8ce107be296453b82ff1b3244dc53e85ef21210f7e1ef8d9922731514185879887bf3d9c17f8d99226e0f7c286879b0f9e285c51589ed146a275425e866f04fa17bc3868f74a26f17ec36b8db98c5618b48578db8a26b1dac3b4856b0ae2412c85786ed0c5544ce55486f9045e1d62898c5fb0dae18ac31690af035a06ac7b1512d83562ba25e3d0af11f743443ad86b285ff2f1c47d8a6f149629dc5148d990a8e296417f90430cc23cc46bd82831626285217fc8fb149628a46cc90431ece29645378a771af60a0c13e8a1505fe27fa47dc8fb2257366479ec54519fd0bfe3bd82fe91f73d9c895830d11f535ee2958d7a91f7366458e912b060a44ac89682e51e7a288450f8a170bce0c2c4f58c5b11f6274a79ec50d210e44ac1ef85e70f4244b46cc84bd0616316c45188c70a563cf2897c7590eae1b74399512d861a0b32895cd99224935ee2f38d7aa24b15143cc4d7b897a35ec79e511b850639ac2b44ffd846a017279ec4bd0bce202455d83fd0cc21cc47fe86130e023cf2880c6631db943ce2f383fd1c3d3e763318f9ca1d3122c2418758a1c719bc4ee4be997d229ca81ec2370f75366681e8d990b1a077437987b90dbe2d24855c133027231542b684990bbd3e866a386f31b15366681e8fa10b1a07743dc8d9904721fcc63583710df6356609981390ada177c22f82748fe707742c68d5915d62b4424290e30fe5387e70f84eca11f16340ee87b91b1611fc24290e322013e8681e84930d113e6e24983091f363e8281ed03d178e009a81ec027007a028c81e8f6720ef15140b7830d1e0a01dc76550518bde3dd281ece47004d3dd66bd8b8e8b930dfc2e44f1784c2406c3e68c7d20463c5a5f4ca55148e2fa45354f3192aa272c5408a6f14b22b7c792c70715013c8624586fe9ddb13442c48ec78a7e13ea728c00b20ed32ce7d5905107852e1e5c386389897359c1858545017605ac7fc4adf897a0ff42958731211e231c36586c915bd09863e68a6a829f002487940a3804e053c0518a77004e09845e380271ca21432130c027014629dc5e38cbb18d21432051c027029e009c343826114de179c51480a32086196c5258ac1178e296425e852b189632ec6599090989727fc3fc827d18950986013814f04c125b605f830b0a8625b25cfcb9f118d305e2688ce7017e150c76390731ee909860138687178e1f3c1308a3114563c745164261804e2f1c6348261182d394660b8c6899d721244b24cc393b228b44f882f304fa244265dc545168132ce1848fab176131a601e830d02de151407c85e11d9605748744c4b902222e45794c17860600f40b7854501f203ec2ee80d30b1e030a5d8c3fd159e09e440888b911162bcc72884f0959f0ff415e82bb014a064459542618ef62b3a051c027014613442c4853f0bb213ec3a3811c8147028c1308b4d94ee14363e78a3284c3009c34380a318a6196c2a382610ef6143429c8b410f2a0b941698c17145229bc4f38a3b13fe09f4599c33b1221143662982d30a1a296453e8955139629bc25e852b083a41ec1fe8c4b0c721afc36088c715bf2c8481e88be8a1b421c1698f1d07bf1f3c51642d394960b363e78a2a84c3009c3438c530cb6084c3bc84d71e62104c13082cd1452279c51d82d714290b368438c5305a60ff416642d39446278450782d714690b3635e8f2084c328ac50c8a0505ae275a109c50d14b2294c51e8a4f20620ff41ef8b9718dd028e01386870cb62f1c051814f0426294452c8a53147a293c81886bd07fa31bc45e88b911aa2bdc56f83df0572110c3bd8303036e0b6416d87730599084e629902d169a28845338a71148629dc89183fd0d7a12f4295877b060639543f1827904fa029416e82db13ee0b4c109414f89a21624599853f04c2053c27e4b4d98a640b4286877b06062ec45148a7d149641ec60784bd0a561074463892319c603145a689fe97630c0c3bd8c53083a2ec45c788c7119a2d6c43b8c69097a14ac4518ceb0a2931a63bd8a4514823b745678a88976310743bd8c53225a404425e852b07fa248c0628b4d05ba40bc13c8e08924739bc28a81b71132) (ReplayFast.packedGroup 6 0x68a815ca2b180227ba811d13b14e619f44ef42e785ce0bb44e74c0185ce300280dcf5d14f1401e11a81b49f43135c28e8abd0acd1bfe11c86fe9f3712242084f33a16203b2790cb6905bd3c7e01a803705bd3c26550832e9b6f29bc1fe9028811717ec3bd8393052a0c0c0458db716a60b6c01a8c85187e0d546b34f01850e1fa268ac28f0c12083456a90070e3e002c08c83351a2a3ab25cec4bd17392b56390820b200d1bfe37f8f2115a93ac602b81ad155135de1858cb3851e3ab475882bd035a02ec02e4c1d8c6204743164bd99cc608425e0c77b052a0b6a033c41f00cd2d3e3438dbc92a7275c1798a0520ba09ec4be46f38de63e2a491c031005a00bc73740ed81da1ee245ec461025d20ae3bd82951e120b8a045c6070115084e17f85bf0b7a0b4418486870f3244c42e885cf042609c41e382650ead084e39983a91965075e17f85bf0b7a0b447cd85ab03ae084c130cc1914ed084e7cd901b04260e2c1418c7d0f4e12f441582610a56408a415ca6f1e4a179c7944213a19a28520ebcf9b05fe16fc2de82d10612075c77f86372246196c89241d785fe16fc2de82d11f36084c0eb42d186121dec5c5828d1f860b6c2e889532129084e17f85bd1f360c242df82d1149e3ef433082130c6f09c43908f3307923eac5608c9285a30bfc7cd87a70b5612f423d852b1132228444d8b2110be245c5a782d105060e2c45187c90bce17c42f986370e2e1c644db897f1e7219ce06580c915290b4650a8bd91415075e1848d9904e2075c3bd8b8b1f8617441e341d79482198451e81d705a200f479984938a8a3b2a187c2d30f4e0c3c5e089ff1e3e0b4c4f789f113ee0bfc2d58d95183a316c87289f8861f0bfc4f789f113ee266c49582d30b56151c4fa830f13f635dc3e68672861f27d44f789f113ee2b645ec89fe85a70b4c4f5830f142d0dc6176897c861f0dc4249882a85a70c3c1698fa11ece1a1c89c42d3861e0b4c51987cf14ee124c3ea8a7285a70c3c17f85ab05a622f4249858d06de314c83090a91c8e3b5c25e8cb70f92245487f8cb70f92245c41382830faa280a45ecf1b0f4e248c45e4bbd8f9e29ba45ec2d305fe16ac65d84bd117a28ec50a82831146215c2b489e6917b1f3c5ec8a3085a728ac169849311790c3e4f682ff07021e9c4f885ab206643542c6830f177a40ac3e4891711923c0286acf3513d940ce4f789f713ea3cbc4ff858d0f721adc8158f18a0631f544fd502b9e9227346bb4dbd8bf636f2659c68706122c243a7876d0dd632cc37c4f9b978233347cd4fed918e3d52555c81501551fce13886d70e421d42069c7f31556034a753c7cf142d2ef62c68fec955716fc555803d02de0c345de42618bce09845374bbd8a8a33b47654aab977a16343dc8aab1d4e29cc7c0c7d514653a9e2f78f810bce3a9a555caab139a314a7c0c6df14f21f5451a4ea794621f545354bbd969a0a842f385ef1ece04e43439137177930763439136977b416c53e49238bce04e68438a6e81a71fcc2de85bf0272290c5288a21097a09f43d388111172212449180d314ee2f046668ad914ce29c45fa8a7281a70a840698c1892470a8451987d50f9e29cc53b8aab1fcd04e63f985bd0b7e16ac09c8a1b143230744918bc1199a2ef450f87ef0d6e3c62491ca191ec240cc50d82a1208610742958ea704f2316c3bd830307320b7406289230cde274a60eca1907be16343dc847b113a232c7c08a250e0e30727c0c6b714322aac36c8a1f0fde3c62415c7d514490f7e50b83718f9e28a209cc7f30b7a16ac1ef858d0f721ef409c8aeb090a151465741398b1a1ee43de8239054231ac1b881391056307c13a85e30a523b5c3d390689daf28b43ea8a54983f28ac45ec7d5148d20ae2c687b90d6e09f455586d920c220ac86a8a2d149e40c41c083fd0cc21f2445e8916905728ac5208c1f13ad0f7e13e87f30b7a16fc2d58ed720560f7c52c84bd0f4e3e021efc5bf0b7a16ac76b902b04fa1e8441590d507bd408e25e8ab50f9a408a415c2a11dae034e0b7830d0a8a00f476580fb01f2034c6b680c304e20e64415502b949636643e68a4704e240aa840c6871e7940ae0b7830d0a8a0f1c01e83991d953b5e1698ed71e3728b43e78a589daf12f4671889908f53666004800d1b31380e4b28b3b0ad13666005890299870cec6614aab8d0e2aaa3f9c5471b320bfc53a8f1b0fe6179c2f78a6d1c06404c2f385ef14f629b415091368fe73c6c17f87f314da2f0417f8a8320260bfc3f98a6d1b320a8489b8f1b05fe2924513827d14ae12f43d088a311321d9c43587f314da29d44c789c712a229ec76b816f0bba177c8908529096a107423d8ec10a2a1f1c2db8b89013203f404a81f503e615b4407846507961fa276bcf1b05fe366415085730b1e412c37c827319521d440b78733205609941f683c5046a18ca3f9cf1b05fe289c6cc8ed70fe62ef276bc27d14ea2a0c3d08ed7149235ec52b4fed8dbe1ee278dcf1b05fe28e452b8a491b323fb4536830f21013fb65138a751fda42063ea8a7e9fdb09f43d38d7a9e370bfc7244de1815213ba5ecc6611e352abe1b28aae8e6319843984aa58cd22a9237ec77f0df92f4e1ad8de097273fb45e94b1797262f847cc4adf962e2f6457546738ce62b7a686c7a91a190ca67c5832898c714ac631502f8c16)))) (q (q (ReplayFast.packedGroup 6 0xdc01c86549833159c2b581190c6e0f8401c445b884a116a5e5c28f15c12ee61958c851f1e123424f849b0c9d2e5e006800b222d2dee4fa827b14152b565c691251c1a003400580390fdd2ab632a864f04c61cba4aeccb90e52002a3f7cfd31df51d1e397893a8e771ddc6bc8efb030e411a31bc6551e06193a207c4a50942193a195c651095219520ebc57102360cac0eb8774871310746ec435b8f9e421482d43218a56310a17fc05b0b163e9a169c08b1aaa022c2dd82ff01da3d9c3bc85bb09ae14e429090b50f221e547d08abd0d0e412c2b8840f01d2178425a87470e9a0f9480f877485a317bc351426d9efa3b7c14d80708427280c3ea8a1083af17f42ff807282a716fc89240d3853a2dea045c7850116054c06982ff05a609b42d585bd0b7e0c2410981d71436288450c8f61143e14ac33085e70c6e1fbc76c425d97721cea0eaca4f14ce282c86d89dc82a7022c0a9803d1c8e31a42df849282a7022c74382d102a631f414781d50e42097c132825918a60cbc75684b70b16448c2d5825d0cb63aa212ec7590d6e0e2455641d581160b4463e8e4702a63a1c0ea825704ba0d6c32d895d064212dc3a38ead1a1e414c0c88ad518a6421c1668af311722bdc64087cf0f8628cc5c78a2c95ab314c5258a77142a279c0e08b968643022c743815318fa0b440ea825d04ae0d6c4ae865b20921adc55683210b563202190c28f064237a411b8ac1a096448a190cead0642012c23f856c955b41ec6cc495d95aa345456086071d5a3b7c038435b99261d445568d0e83ab01e4216895d1d5a12dc0ea85ab2272196c1ad901c92bb0a3c5e5832e8e77438c53343898f9e3204519866f13a90d6e1058ac10712319486f811b06b50e2636d8bd10822044c1c4835a83ab448c82581fd04de1d54133804b190a0cbc14a81d486b732e44ae807082a70b440458e871baa36dc63e828f1c8e0d6c3a08153074e448c2c58ead1e1242e20a9c73b023a1d0403b8c19085a1ccc0a98d15158225742ef8ead00de33c4825435b81160b4463e8e471d0e37541ad84b7096a4274756828f02320cd45e5caa11bd10d6e147835b074e307c89187550b16412c556c23721710d6e73e8119051e307c6148e63066e1d541ad904b155a2f2a73ec1530a8a1782732d0870d7a416a5f4c99d092e3bf40068eff17d226826eac5bd0b7e42726dbd13918f9366652c8a4b14ee3c645374c7d81163a1c16883111c8e37546db4c3f9e3a28aa60fc23d044e08c41974c1980ee44943994be99eba23ba1bdd04b1d390c3e2dc8a1485a30c3c2df85bd0b56391c04586870a8a44e43c891370ed21dac168837b1272095c3ab8b770ea2172c37c81130ade42bc23288bd802634421bdc76d0ed23a1c45e811315520dec77748bd8eda1dac3b48e65066e163c103856f215e3442168cfbd1b3214ac16845b98f9e280a187c08b061e391c01e86871d0e151489c87910ed21dac3b691350226400c64386f9155203cc315837b12b642bc197856712720e9c12b85d70ead0c3e343807700ea046489a8791061e16e4399858f0baa1be43a7430f969e22f489290af097240fa168cd99001a00240058fbd1dfe125c47784bd083a19bc73e408b8f0a022c06982ff05a616f42df826d05a20c3a395c7cd14510c3e3c280d305a60bfc2df872a84db0c3c4f5424784da3b82045c247011616f42df880d8ba21cae186816f0a8a00f47654493861a05bc24946f382da050a2e8cb8b07260c0c2e883c71782095484a4247848e16347b343738bf608146b386b2848f022c2d58373048e408c60f90a918a63b5c29584bd204a3b647c0442f8a8a1a243c843739e663d9a123c2471ecd0c8e4248c0c848f1bcc3de408b8a8e03b4045824718fa411479883230ae62fa2191c4b302de15142ee42478966091c3bd882a81eb0c340b7854501e9091e259803d0646091c82584b3007a2e34270837320ed091e259803d048e0c8e1c99076848f12cc045872b1056021c14a830306e6091c5e08b5309ba01bc0c39004811712cc076808b101a151c63e8f310ae6162c8258f8f19e20c8c60c876f0c1210ba60cd0710d6e2fa63e68be88647412c678832309c210ba406c0ed011612cc043806d06ee30641cb8395101a117c573849f16053066043806d06ee0834304829b0a8e31f47988c3f17ae1adc3808f171831022e259808b105700f483b44b381da3d9a24cd04b1f4d10be1bb860708c201b42c5841112ea2574884842c848f13742178773010e12640898565048e20ac84f84b300ba102410081a9065e08e474d482b8ee60c14859424789ba417c12344998ee615b4731833720ae081c0c3800b10562f0424c80e90bbd0dce7788295211a17f41b98fd8848f00d4123462f8c5e08dc3154f3194ee29bc3308f3114ed449645e8119171a2e8c03748bd80ea01dc45e45b982322f2c2b585b9215e1dbc89540ed8b1a07740768f8b090a448e2a285d89293067469948019292261c4df8800a24325044bf89b71001445e01c80350a4d3c863bc80db060a3c846d143a5874a425286eca7714de179c86e4ef18bfe3bc27becf7d0669444e24190ff8eb21d3c12c823c9b6f36dc52550e58d7a27e286ec66115e52e5e5378a7d0cc22bcc5cb82b8a19b1be431550b1a2262892819ca31141615a44ee4981859633f44c041a39052) (q (ReplayFast.packedGroup 6 0xbac13d8cb98cee39e2653c7bb0f720d7c5f04c938bee228a232c40f08c932063e68a60949b12fc25e8a4c953f0044071449f893e12ac2f04091812204a454f4c7f81820c2c2a18f7101f531c63dd87b918cb16846c54c4381aa3edc7ea80249853148406c8ae092f31ddc2fc8683065625e20c4c1890eda1dcc3b8832b0ca21ca43538dad0015307e2fd8d670c6206b40d58f6308fa017260cc13d16912f662fc8ca6874316341d04bcb945a14b45154ac1958229224c2c6dd130a1d425dcc00d1ca123be0068009001623ba5cfc69906292e5e2fc8fe2972b196c3294b8d87c210aa5b8c6ed0ea52dbe2fc86810c9d2bc68158a0495c300245cb4ad5830e0742125c1c103d1005e40187ff0fd2005c064824a959b1f843f487ff104607c41a1810906352b1e3028968845308a410844e1851a035c270486d806200b44368976802f202c3f080c9002d2b061fe8a6c950f17e47a642ef85de2a1a19ec33d0fcd2ab63d585e9156925e62fc8f9292eb1a0c2fc863692bb285c7ab89ec9277330c4f848ed8bd23d5a415c339181911463de84510f71203613987508e8f0f1407583c08e77266c70289968e5f40cc50f46ff96d2386432c46f780963dba317ca6f16e229da311c1ab1d35174653e85e914dd173e301860500e1158e52c8b6f14dd15860d68d4289c30bf416e44b3807a03c224cca3313ee39cc510445b8bfe06a4316445198e2386a208cd8f0f791006301860500dd0476311811c876b29ec53686bd15050ec61f08af086ef10ac3274325852e2b32136c5e704f63d540ce8b9e84b302cc27f422d9fce2882113cdfb08d5021e215863680d32ba468881af00b61022028c7290d6900de1698069006e180c302860100a204640b0808680a30b4c02881d78d0a1ddc749405180a201a42dd85bd1019014603485bd05a600dc3b88051023600247be8f670b1a3e2c5688ed480a318143018050806f00dc2df8068810f01d4037829d045900de169877700d2021c34281d7006d07f6571800a83af09dc0fe800b03ad07f639282711792324c2e98ee081db089c108408780d216fc01b8069010e158426b84df09ba1dcc16985bd0ba209b4069c0330925021e0348037010e0b4c66687770b7616f4069868304b200f46628d6d1fae124a069c5bd18fa18dc4ae85bd03fa075a043c06905a61ddc043877309ba137c26b8561158e16f41364087806e01a42dd803d010e0a54249408795c20b4a01bc06905a61ddc043868504ee00dc57185bf001500de1698069010e16fc3bb868504ee31f407680370012039c06940ed8eee1a1413b800d0e4a04bc076875684ef129c255864e810f01a41698777010e30a413b80130536409c63f856104da01d40b08ba30e5e10ac39d427785a61ddc7b38c2918863d9c03485bf04ed0bfe52a90390a2109de79982d30eee30a43ba8ac70b1a07747c5832508aa15ba136c7770016081c19b82650856330212cce0d0e52082c35a856308c21bfc136422d97b20cda0fec72904161ad406984610071075e2df8ca3001200da097c25904aa1942076c5cf0f21039e12d825f0ca1021e03482d30eee01e487780870eea4234772408780f201dc3b9905f0ac20734073406985a61ddc0fe80ed05a6021c30086050c061dbc259812f00d20dda097c2d305fe01cc5c683931055021e1698087025e1a1439184b50eae1d3c1198ac0825f0b4c043822d00ee03b40eb8013025e135c25982770d06333c37b803d07620e4c24943b1876211447c784108763138482542778536004c169877706561e4c0bf8187215609dc37b840107620ed411d83352096044c228805c88030cac0bf840f0802412c5dc445188a22e52208c29b065e0cc410081130aca2e5402e412f825e075a17fc4292169075e1698087045a01e4076877720be12cc0eb86830dee047422d8ac702362e342b88393094a24ea0ebd05f00f20b4c3bb832b081e159c2b8858b02363e3c039842507d610440eb908d1d9908b6687845f0e4e08b482f904b0acd021e1698777010e07f63428e9282a717543c840f5840a1b74357408785a6021c07a801302a6135c25982ff0d0610ac24c800b216e400480381fc89330a6c009800f00ea0e5c397873a85ff1ddc2158aac83fb0a6c0bf81811af23194197415381ea04be14d902705a503d604382d30eee32e4076808705a603d434186f70eee2f2c03481b3158e12cc1bd805b11da0d4c83581191c161ddc0348ac70d062f2c0d980ed0dee15c42b583e120961d1c0fe9053066503d604380ed05a61ddc6408aad179601a401c8c1907b20f84825812f0c5e1bdc25981b311d9021e1698777010e003c0098c1f09ae10ac07a800b0e523bea07ac2d3010e03b407a912512b903d61cb8f66810f03b404384dd20e9021e1698ad50d0603b43bb82ff09322f2c13a805702a6021c061897512f23f0407a4087810e33c4004804b1c1925e64ba87291e0e3bf40068ebe92eb25e4230897482a739f40a94ad581da0b4c3bb8c8105fe126456a8153072e12ca56acc7d171a2b5401b86e308c20034394897480d3046c03480869a1f117c3938ae68943129425086fc97c7080419a493b894224ea034cbe300d132e626e84df158d320626e84df006d31f631b8b6915b61942632c2650e5d310e26e8f33158d30a626f829d0ee9307e14d9026806f) (ReplayFast.packedGroup 6 0xa400a87a5009a3bf47348b8b133a268413d84970f9a23cc56f802311ce26a4477404d801a00240058e9500530034005800911be0d242a180090016003429a8fbd007220ac0a789751dfe107434383a51342034c77e83850fb6070401482d71eaa22dc46688cf10ee217c4e28dc71166267402684071aed00a60e0866f05da10743ed800d00160024438807b005217943b087630be617bc2f8897d11de216c42e86d71066232c43b862d0c7e14547608191048619ca29ac7790a6920ae004800b001a0d242a18f071f7a182c0698efd074a26840198afd1dfe19842f3841d10561dac24b896d05da09b44ce482b8012002c00683490a863c1c7de8afd1dfe10741d289a101a63bf41c28ba7092e26740e08f551586371a1a4c00b001a002448183490d0a0b4c4da84bf1056239c77f85e7074a268424b80d31dfa1e9484d88f312ae15cc73d911b116d255e3d284bf0fb60034005800921e60a0c76f4349801a002c004882b11ce240c0698efd074a268401c849705da0d2445982d3006e31ec3bb8e77116e267462d85e516650d26005800d0012125c1a488f31d0e22dc4ab83a513420a0c0698efd05da003400580091056239c481833b1a72151457e8efe8693002c0068009120612fc41588e7092e19ec0698efd074a268417683fd0fb615dc2768891112a2aec4299139133a06741a48e6c90571a1c4158957a2722672415c00b001a002401c897505a626d4481882b0ae615dc62a88f29057002c0068009120600e44ba82d3136a12fc1d289a11dfe1a1c0698efd0fb6255c47986e9131220ac3d487b911de12e45a7482b84f61d9c70f885307da18cc0c8882b0f752626374800d0bca17bc31588ef097227324abd09b01a700340058009092e0e944d080d3133a0c247f889570d0e239c4c48b991f79262677f865b03821f6c006800b001210745b688cd10ee27144598c1705a5255e069899d06123fc477f849716121e643b487791f7a255c29f82d292af107433783a5134207043ed89b5138a22744658b6d187218fc0a788ef0e021b5c5a786ad12ae42ba069c9890016003400483a501a52626005800d0012262415080331ada0c3429e903a9313125c673876b0eee1de477f8fbd074a2684174866f083a0c342a1879904da1a1c0a743a59ada00340058cc500122bfc3bd899d074a0c0c6ca8b531e3e239c45b82791626196c34284970f4e3bfc0ce85e71b1a240c57982d3117226d425f88108a6b14d478148f18d0e2c1a1d2c30507491f6e4c48b8319de1f6c004800b001a14a44c48b831e0e034a3edc9891bbe0c2c77e8009001600342948b830fb62ee44788afd17d13c262ce89cc9bbf3bf43ed8bb913122e0c4788529001a002c00480331ada377c07b80bf17d31f3c479859d139a2fa2783c7791e050e96006800b00121dec78f829507491f6e3ed89890a520034005800900661e543bd877909261f5477e47db8e6a26245c18529001a002c00480330fb61dac3bd877909263c1c7b347db93122e0c294800d001600240198d6d1e063ef47238eef061626844ce849704f61f6c47982270b3a26d426287b916922a6447388ef0f5226a2783c59d167a13ec0758ff51f951f6e5c1898919ce1f6c77e4f03899e31da5c1c00b001a00244818b830a563ef25c1c009001614a400689890ef231dc3ca879117061dcc1868f2106163bf484d89a1133a125c3ea88f304f62ee47438afd0d0e22dc77f88e7067634e25c1c52917062622777c0bd02d603ca59ec59d09f926266cd800b001a002401c8d6d211214c44818ed9167923c64788eff001a002c004866f11bd23c632d8529001600340048989187a23c24c4c009198a002c6b6800d007214a432d908913121df432a4ee580ae08145b24ed9801200340058039198a1f443e987cb17723bf44798ed91d0e2c5c0118ad915be240c45b8cd3133a23bc4da88e7097e09f42f488a311f23b94380870d1dfe1df43bf86531f7a268432d852d1f593b963e88bb90016003400487cb11e62c5c3e98efd1db22b644da8903097e267474388b704fa334c01188ef15be239c2f488a311f2209c48b8cc111ea1e043bf8fbd1dfe14b42d68fdf0f920df487d4edf9d0e22da76cc00d001600243e887cb17722cbc4794ed7898e17d44514ed58902121c2ef4ecd8a823602765c0d901aa07f401a4ebf8efa146c0af863699f31ddc2fc8cf91d533dac32a455b8ef21dec79e816f18d2124c03b855a9d3b3e0c27e43db8096050430383da985b012c0a086070c620f6e24383db185a017274dc4d3080a140402586309c2f13ec3dc87bd09122baa08ec11d1dd9173e0af80f8880314fc70b43b183e60c5219ec33f06790dde1d88401081e0dda200c6050802173c0398f789cfb180c1ec8e769ca316b46e14939866a0cbc0ac89389bf70df41978cb698f71a1489c4a4d98f6293451e4cb7996e431a663ccc7142937a652d8a650d7a297a6ecc05509e237561fe8a6e8fc70ff43f14c7b949a31ea6dbc7cf145d36b651d857714552f2665b8cd0825f04bc5e449758eee2dbc39189749b331ddc5834d8f8b8614e42904d799cc63c2c1984d438b3a104268ac68d146e27ec6008a109a1f1e8c3d28a5e97c70a6c5f142598a86135412c4cf18f7a1b9c5f04ccf81b640ea666c1ad00b9330e0bf8cfa8837105c20d8a949983))) (q (ReplayFast.packedGroup 6 0x2782721c7c10766440a3cfc2e519ae1f444f1816f0f961e7c4f34e3f82de0e6c3cfc79f0b421bbc3dc4e1b84e23fca6f1c8111172222c155caf3055613c26efc16f060e0d9c1e48aaf04e62d145f086e482f317cc45181790c7937263008ec89b773aa43274daf863a363c2a946e586ce1f021d2c3a50dc92e5e2138b969b372adc4ed4c1f802617fc89640ef8bf203ba312c291052601ba1b7c7bb0f7a2d243128f5e80731c1c58b8a46800700e436f836f1616000c0a08c1e99f31eec3de86f517c102d605a806e80d317e46888cf900d2109483e4d03836e19521b8c9d7140a41741b842578bf61b5c681408987860f2412b80888dcb17ec36f8b0b0f72050402e8235185a37221d2c6e50f722b4424383a49b1f21e4434429d853a01ba67dc4a702be002245ec5fb0c5618b447d895b129e129435746558656195467d907d11791c8638f87210011125e03b849690ab0ba442a43f58fca0fd43f3485584f6270442a8ab69aef2b0c0274cd1850639ac6684d5f8096357a6bac76f1adb1abc25286b299631c9c658447f8ede136426b86af0d6a11fc2314d3989b613640374d179f16169473d4d0b8a860c2c05f80f699ff150c67f4c6586de31941944cf19a16033a662c335065e05641d34c778a7e2d2c27e8d81016f02dc0374c5d86ae0cba62bcc871af12cd626e8b34988308347f04c338be2345a60bcfe915052fa600481cb04121ca41334bb98c06109c5c1d0970b82402c75f909696973da47dc4b338c5a18ac0d6840700b92c260608af58b3e13f237dc4850df52686300847f1ea62682578c397065d2ad61cb8008804b3f540128ab516d12b863e88a6a9573137c26e806e956b058462b4a8f8fa229524dac7d114c101c63828a7e80df01bc03840738eee2c22038c07300e200224d0c6a70c9d2676244850093133da42f149758db612dc3a749579f1e0e5c1e2494986ce0ca249dca490aee298a392c7250e460022481cd750a4d23d62d68a6491e70e348648a928f3f2bac1e143d58c02390a0bdc79f10ca229c4868317062a15343db817b07aa11b410e8ce891df0bf46d148eb82fe0742473cc3915861efa46fc02d005e302c4b3483b90761f9408281f8916f13147ba48b3833a167459e84fb014a0fb471f4871897e16b4619486f994e2d242d183610f791f6e27182d3141228342f384bf140e14ac20e87da8fdf16b454747db9d0e28043d68b1718b616b455a478f8ed644e487380bf20e63da2397c5fb0dbe19763dc862b07cf121c5d443e59422282c32e8a0c86531ef42d18c5085c328bc6f189da82a71ee405e8e1a824340c44f6404d829e273458b86d90b42168c5f0858d0f7608d4118822b07d21c0438e87210e3e0024090804d13ee27ac3d382e10e82054c62e877b0ef227d43308c5b1eea27c2170cb17029e27ac01189ed139a16344f9859d13de1b642d085a30f762f84118822b07d21c744fb871f0e4215cc897878f0d0e27d41708e8d12750b860048f410aad04862c6859d097629343bc85390b86363c0a981510bc1013658b814f009a0c1462d404d8db227342d085a30b1a1eec5f0823104560fa438f872100121c7411a859d162e0b940a78023009a1da43bd87790f1a1acc65b82e10eb2317466984630b96175c451801110ae04840b180c513022bc45058a0d1af6281a026c6d9139a16842d1858d0f762f84118822b07d21c7c390871d05ca054c897878f009a1acc231801100260f9c1828328809b1b644e685a10b4616343dd8be1046208ac1f4871f0e3a1c840a9912f0cb6002438083390b3a15cc0a780230ede18242fd860707ca013405290c3055e391c427884910a232dc4658a9b10222cb457a81d5157243b2026c6070c1201346d7855782ca17820a9c74102a50fa63588a9d0eaa0fa425a84628a27216441385e70e5d125e03c83a6809b01cc038806f005100e6147835d0f761ef45858b490dea04d47af81ab0aad002e67d83e30ca9002624b80291b361f6c005800d00123b643e887cb0fa62ee44798efd0a26267417b803911de1fbc4738679033a17a43c488f916b62bcc5978902807300a46cd87d117723b640268eff0016003400480390c021c7477d47ef809a3bfc2fc800b001a002401c87ef0d0241aa415c67911d10f4e15882ad02520894437404d8052366c02687d31df901361e9800b001a0024026802311e50f4e006800900160f4c45b80291b36125c33687db009a23cc289899d05ee1e2447e88cb1ada33144778c3911ea3b6433943d38052366c24b866d0fb60024006800b009a23cc289899d05ee1e2447b8a9b163623f446588f91ada33143d387bf04fa23d441588ef0bde01ac671887106fa3b643e882e317720f4c56c8903097e26d2438c4bb0e1a00a46cd87c90a1616ac7de8ed915c120ae5ea8de71206239c2f389488f7f0bc40e08ef28ce70e4c75182e28a6b1ea447543a58dbe17ec6dd414f829e329a1a4ca990f7d013601487cb1b3500a63ed800d001600240148015009a3ef40198eff0faa1f343838efd11e6008c47785ef0cce2e3c4668877138a22cc1d082d2829f22946784033801600340048777005200543ea87cd1dfa23cc011906b0ee200cc47a83031e3d00ce006800b0012013401982c50925034e13e8b4a80f7310431f404d8a7200343bc8009001631dc26b89b50976) (q (ReplayFast.packedGroup 6 0x14e43d283851eba144c50f8a6910ca0cec66889cd062a17942d181ed16ca1d042ab8720809b063434280391cee1ebc1fe804d13a227a43d28e8701a6435a026c5e700720b9c02689cf0f4a0e140e08cd10f5901360c682e70bce0ff43bc86850072196c73b87af04f60dc449389970f4a16c41c287671086217c4358e870a720b2486b879506761724026913f082e1124402437184f60b9c0e0837084db296c4ed8a0914ba28bc4f9827b0382280201ccceb031a1a1432d8e770eca09b4526850b12c226ec4e98039097e28240e08d55173228bc2ed8a0185da0dc61c4897c8073274c0c6868519d609b44dd8e7712c2196c01c8a01145500e6502850b0eca1d841b8885b0712232c2ed8039009d28061368ceb1aaa29324e9cceb04da3544526417d837605f24ddca5d097e290a4b0ca5b097e2902285c9db097e275a136ccef16e612ec675818d007a1a1432d8e77165e150c459849912da13141248a5b13b627cc5048a5d0a160ba413648b38a8639dc3bc8b990f2a09242d58aed1646039427e84ff0b4a386224cca2d149e281c4ec8a51143615a41c48f9713e1120e390875487d3314c75488a2849333ac0c686850cb639dc12489f513ba282c5188a5b14ce07047ae87a5070a371c5348859139a1b6448b87bb0f9205043808be10b4208ac11883e8849339dc0c6865b0d0a09246758483128a27dc4c18a5d141a28cc4ef87a5033a0e147438a21045a213c4248abb10c224d424c8103020a2a6c3edc3850a0a3dfc6788c0089071ebc24187db116625bc4d389d5140607041748bc9142e087c5b98e969167092424187db0bce33ac789896113a228243d28e8718b6280419d80d30a72244425d88b314092586789824904f61de4675818d0cb60e146008ab7018a276c3d285391d0e1e544e9804d13c21c3471c8f29122e12ec4648c610a451f6e4e789e913da15a43d6ce8713d5120e2f3818d0d0a09243bc865b10b6232c24190650f5a3d22241c85716b6179c0c6865b04920b843ed848313a2316c0ce8b7315e62812170c85b119620cc42b8b5b0bce275450181c11eaa067417482e103cd120e42b884b16b639dc1248f130fb6274424189c106723a823edc859122e179c3bc8ceb031a196c1c489db070a1e943e4870d13c21eb629c804d0f290e2642d88cb1066215c5ad85e703823d540ce8e0f05c310d46cf424984922dcc0c686851cee0b844ee8a1f149e282c5188a67083a0b5c7848c5285c309245b9818d0d0a0b8450d89f1145a281c4ec8e0314a10b861248b7318b606343428ceb1cee0b844fb8a2114ba28cc1168fa9098a1eb419d884910c221d440883150bca314c0f689cd0db21acc2b98fc685c309245b98ceb05c2280c4f489d11402282426287ad01a50b8673b818d0d0a33ac124854316e60b8420e85e718b6138c7aa8927132e276c4e989d5139e13143d6837f05ce0cec28988110ece2194424885f1ce62584156859d0202388c052819f1032301423487ec85c3231c4258389098a27cc1708a1c8713232c2f38c5b0b3a2734754880884933a1c6758a4d031a1a1473b8cd31a2e35ec2958b47167e39dc0c6868519d6293465b8cd30a26245c3e488651af6345c62d87af07fa15143ed879505ca0e2412490d6871306343428e771e92443402642498a56334c1c489451376260c52e8a3313be08b424c833b1092040c082831512222e6c6b982491d822a4a59fccb719d629340c686851cee334c68b8d7b0a562cfc5a3c9dd143e282c51890f114ce2d1c2b44b3f9cee06343428ceb149a334c6bd8d170a26245c3e4870110ca196c3d787db16f2273c4f589ed221a27dc1768b3e96f30ff42958c5b21ae0e2451989df05ce0cec6d883fd0ed224447718b7918a535ee5278a1b13e228b44ec80d314a1345e5208a1913ae290c4f780d3145533ae0c686851e960b4a5b9cd171785176e4f984bf13dd0eee7ab8cea86d701dc03a8732831b063474941d593a609f44e7418d87762d142ed87bd18920dac7cc8e7b0db21adc73b876b1c821dec62d877718a641843bc808b031a29343b388a31012214c4638abb045a09740ea86151af62a222edce7707761b643788b72831b27c451e89d9149e29445038f9d14a5037609a85db06620634108403581ba00d2754cf9f14461eb452f4d9b9b36297271cc38b21410eee3dc85a107761de43bd87770f721eec0a08e7700ba362c5758f8b046232dc62d87590ea21c042ce858d0baa29343cc82e519a6144c48b87c91c723a8c2f387671146217c463873121b13a8e52885ad14b938e671c8a5a8a27316c42685130459258662d822d09062adc15789ce890727a4505896113a10eee3dc87bb02821e441dd805d046217543ac43bb8f26016c8748483077643fa73bc6870dd239dc75187690f261ee43dd814104620eec889805c9d471ba4343865c87cf0f9c3dc4e95835e43fc009900e9cef1ba434387591cee1ba434387590ed21e442ea87b89cef2f745d44e6d84c609543a84bf597ea27ba6ffcdff11c5390e4f187d51aaa27525bacb75155e2d1271fc9e10d7a27721b4c36917c11e7e0b78fae8f0f273c66b816f19aa0b943c387cb0fa2279c4f18e1b1c7e002425a879f0726274c13e836917c2390c2ef436986d23d0a721cb2f13ae2b7c4ee84b50b7a12ac4ed908f17c2390c35b86d915de) (ReplayFast.packedGroup 6 0x150c12cc03d04071de41868418802b150c2498a81002a0c343ca876b0b3a13ea00ac29313f633bc034820310ae212c00a4203946e28444f18a7303820e9200ac49315020a4c4fd8cef1422278c174827b0a86005427f80a5055e0ac4885819d144a172453540158a86124c540846b052627ec6778a1113c60ba40348a732276096413d84d309b600541018503014a02f415783390691080e26985a518da1b9c85e82031aea118a249c03d19de150c3e78a37061a3554673841982de124c2e7855a874b3db46e3429399de054605f830b0a8600f463f8c271a1605441d28b9901c625b414984071ce23ff415f43a59a160c2c2a18c2702a209647ee80e2870702fc6e9435f84f6179c17486631a410bfe4fd827b0f4a25f442b88a30a6a179c53c83a514d505c60b8835f114a31b43dc41718f7a169c62840699c8e05c452a89c3131625345088953146e3db40348a6b0f5a0b9418589e313f609ec0ce87cf150200f45dd8545136228943d3910b12ca0bfc42788490a562aec58d8a9b10c2291c49a8d151efe2f241c18315018a032428485070fd206f40f68eef0f920c8c40787010e2617945b28a7885ff25344c589c3142228dc4fd819d0f9e2a0452a8965109e212455d8a9b173624d468a8f7f17920e0c06487e9037a203c20c85b51d820bfc262822714c126c63648ca7029e298435b874914f213142f4864292a705c452a8777061a339c28d8a47207229ac295854516c627ec4f1803d05d23aac0528ce4924f0c343d6c77717411cb65938d3c864709ec0ce88110645190e13d819d1ad1186e3418ce100d31ddc58686830bf2150c5d280691a0e195228dc7770c3505c629e8777174e14f43bb8c2b02e2146a06ac7ad0c860354805417182e214f43bb872d0f5a035429186430f211cb629e8b0d1776009451b89e30a7a1f3c54081710eee1cb45308ded01d22d7a396c94d131627ec508827b146e3db45868a6b033a1f3c54085050f4a1cb4512910b12ca213c4248abb1536218449a8f7f1a2a0c5c081810519e11cb65868a6b194e422c0a786b7084e336c53c8f8b15de37c452341718a360c2c31a81708a3714f43bb8794804b1ddc18280db004a1dcc5d58d38804b0c1429e8d1b151a10a428d8161004a1dc4790451b8e5a146a012c53d151a10a468d81611e422b6c14b82990049146e7ea851b115123960b08c7c91671c9432947db8b1a00e42ed82d30eee00dc2a28b0d0f2a2e9c18684508f5b180c302806e8e93343c81686c920c11bd63d18a348d9300dc2edc543044d17267c48c6d0dea3a0226dc039146e27ec80d89e288ff355426d85c902e218d429e84cf0ef211fc01c89fb146e44ec4f1868d203511fe0b884db0b92176c29e8779160e1a1c3ca847f0c9b279c254c7cf13a911fe26b8f65099e12ec23f8a2b13da28c413d83fd0bce067440888b91b3d11fe79a84d71eca0b9425d827b0c9a11fc390874102ca2c1223fc4bb05ca18d426b8f6504f6193426c84a9081a11fc06c85c30a3d12a62e084a88c9b070431a8c531146215c4be44a98c6a133c26b84d90d92147c206849b00f212a42f085d902d616a402d848b0c991b260e082e50cb6031460583891779136e2e484db0d920c3a26dc03d09b51b2601c8e471421172639a85c9007a136c10945c98b920b14267873502e218d429e84d709761de4217868d10de3aa462d87d513aa1c0c51a468d8f220e9434445c98e6a3d9a0b8c53d099e135c69c87730ede1de401e8d5509b61d2401c8b070cb61e5417281710d1a27ec4f18a61148e29cc50887a504f61a0c53585c907fa1b245128ca7029e1adc5778a788d9327ec0ce827b146e442c4b28e751092219454d831515ae371a0b8c039007a136c10980391c861e7c13d853d0ef21e541728b070cb634e40b884cf09ae12ec3ea893312de269c5158a2f1a521e941fe819d135228d40a78329142e0ce47718e7512221b2c36488650bd633a463a479f8faa27b23a4cd551ece075c5a645db946e1f3c54044db8a7a133c26d8305199d17260da9007207911fe69c820908fd12664fd8bf513e90fa67e785dc85af000c1d2426d91ca2022124c4471f0d00e67238038831b09f4421404d883a30bc5f94039807201340c68e77007a176c4b682490d0a2dcc675865b093216b4136404d80721724026818d0cb639dc52089d7140a28ac2f382d7147a2e644f7838912a50b5e20e82d71d0e286201cc5c9009a00e4675818d0d0a39dc6aa8b2f1482275c5028a3d0bce10747aa88c71d0e008c58b8c5b07d11726026818d0d0a290c597804d031a1a1452185c90bb7133c45945c9809a06343428a4319d600f473b896d1d4609221b8c38b19a101361b8804d007a355418684930a8a31a40af879e86e30134181818d06e21eec2abc7b90b422baa1b8c6ef0e922bac5ac83c885cf002406b839b13610b861bf8cd0809b2c5c723803919d60634342865b1cee0924136804d1d0e334c2d68d7a809b39dc0c6865b0d0a33ac136824900721ebc026894513ee299c4c18a0d1466277c87c827b07fa3a1c0ce87a50b66435c289822d067621944248fa3062e2a6c2f581050fb501360c6865b1cee1ebc0268a3112de269c4ea8a0313da0ff40e082e905c22f2410f404d9cee063432d868519d609b412485ab007201344fa8b7b13ba282c17481c11d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cb46aa8a4b14b240dc29584f1054a20220abc9e705ca41140ab8cc705e20ed40a88ff104ba292c5cc8a590a5607821c1c3990736002216dc28d1161069e3c08fc309a9055e477904505ca32ec01e81a71bea2964146877f179e1c941da85d10d6e0e0c1968b3705b6002406281cd05aa10940ab8a4b017e25a20abc4bd205a0ed429785d111de0b9482284b51136113c48284ad1bd216ac498889902ae228a1c1ca590a5e0a343bf8bcf0e4a3a3c1728a6f1f8612d43aa83b31ce2292c81b8ace834f00f44778df514ee41141728a6f19761a2c1da8e8f051a279c2e88a7d0d6e2964297841d03c2292c1c180bf0322240c6cf83ed034e37a426285a69207296420e88b911822bdc4408563171e077c3808f3b087d078653b8a59083a29bc6ea81e10ac6076c0ef8b5d21b9078646388cd16b622046cf81e1087923be47789e714760be417682f3076a331c65d89fe91df38fc48188ef1461240e71f86bd146a23be17c82ed05e60ed46638cbb116b43944fa489b9f560f0c1e0816d07af09cc02e41578a8e3a3c4f390450eca09e43af8a6f14fa1b0435f85d112aa272c4c986b71132227444d8877113e245c47f878905ca0bc417b8cc713fe05bc70d88b514ee1dfc0ab8bcf1452002439282890516123c25a875507ae0b7416d81cd05aa0f2c67487e50aaa0e3434987c887af0a243b282790ebe29bc36089551396264c1be83b30f9239c43498a4b1baa37ac20a83d6916b1d9476d47fd85060bc4149415786a20a3c5e982fb07262d4c16d809f0666096c0c382291169027e04f8157001d027e04f8157023d11c63b58ec6876314cc214851c875b0eb416d4047808e11dc23883b11a7a1ff2395c53b15191c5e38b8b148ccf14fc57e41cb8c5a2ccc0d681ab0395120624086728c9717a456743df8a8a2e9a14fc29f07be1a14512892711dd0f7e2a28c3d053f1b841ef829f2102289214fca211aaa286c20e864b143214ac1698a1d1ca228846aa86670e6a0f7c44e88cb053e379c395464b8c9636341ef864b0ef614fc4738a2511df1f5450b48e78d0e1e42325c64b144a1f5412c8a168c9700e451483df0d0e33fc75343f58bfa01ba1efc3f50c9600e447383df04b314fc12c8ce691cf0fd46c6864b00720f7a325c64b14520fd43708ce7114b167429f876b1c2d0fd61698a1914421b8450e8a1f061a0fd46a98a1a87eb16b42f3866112162df42bb870707ea28a2450c1970dc6394a3f7c16f06020f1a3d6c52b11822cb445f475da086418401186e08dcf04f454c46e38eba1d843b28d328dc3285c1d583df1eb21f541fac03914490ec66b986150c26065c1fa438785061fa43f2880f070e0ec236fc15f1f811a362a084fd053202ca339c2750936170459145cf8a76346a2e4c7ab159916be01c868c8123006c04845a78bde1fba1c4c67b071116963d18e388acb34e4481455f802639f22adc27b1565072e06181ca8a1319b44734507858a19ca26fc5bf220d063e148818e89b313645dc44d5851a23ba14cc4d31b01030e269829881730a5c061406f817201ba087c10f00dd045608a806e81bf037c03740af815e01ba059c0b300dd02c6058806e8237046c037409d813a01ba14cc4d500dd026e04d806e81870a6403740118022030a08fc011023d003e007811e81c7003c07144db9b5a28ba1f4c59f1bee04dc1f442618dbe1b5c0289012822316bc0658e2880a3391c08886df00a23d9462586d72046098424989ff142a279c792827b05d2070455b885b10b2232c48b863f0f92104c20e85ab14b211fc85a44938f9a0052088c03d06fa04446b38169061a0f0c09e8eaa86ef28bc25f8a2a8397167c63b418f8356063a0c4c98d179a01ba088c6df0dae3d9a05acfff1485021e088806e80db3a9405a82bc80a31b7c36b901300671b8c8258d670bf600cc007801109be04442b5901718ee16ec2df82d30eee1a0c04340338dc6412c2fd803300de13740368461194631dc16987770d06039c028403383961b8c82584931ace1b842fd8657021a100416987770d0606243ba856500661c9c7d2832a83971b8c82585fb03961dac26884d705a61a0c26d856d0d4e0dda26dc5bf0b7a157c019c033041201420e5c6e32096359c2b7856b202e3d3c35385bb0012072c86282d28397004c0e589788927359c24990c5006d124e36f86d720250a765d18fc515cd0a6e14d829c8833124c20c89fa892709f413d8a2514220bfe1c983571dee0bfc3dd4419a026124c50882791f620d9c20c449384f20a0c13d8a2513f60d5c5da8419906e1eec7dd82ba879b2ff43c442ff89160f0c1e0813b04660172149c6791e89062e15884f1079a36120a9c7690ee20b7c0c58eb480d302ec7d840158a8a00546768a10802b054c00a8a4700d20b4c53084bf14e60a4c3cc82e506160c344f18a3703820bfa149c069002a0b4c5308153148e12fc539865b05261de452a852b138a16b481288a110be008c162814f21610a4e0a9801500d229cc3ca8ba7061a1a3426d41539ece0c34034801505a629845238a810aee29cc6aa8a55083a16b42958b9d014a00f4755401585260e9400a84190a863d9c3c8859d1a861dac27e81531be111ae20e84c50bde14d47f64419874a28dc14989fb19de28440348f670cb629cc4f186891eba2e4c53c43a58a860c343ca834999de) (ReplayFast.packedGroup 6 0x38b48258f6903f12ace05a884b04fa0d1c15980a51fd61e846228945148629b4693898f00360b945a18b21096a2a241398a950ae6412c7b487b703f3298c5248a4d03f12a560b785e30bbe14a42a085bd14922b04526893b09d92a260b78921096a32a43ab8cab1abd290e15082f70f0d26ee39086ae928b02d482a48e5816a1ebc39a9012907317ec60e46bd9b9e228a274c7a10bee1b14274450b94c6142c52b460f931e254454a450b94ea13141a744e990c6346434c8ce9063509de13b88e4874b2adc0e0913c816b124c05a853f0f9e212c1a3827d074a142c51886870f320b9457d82af03220294274450b816a1f3c1d2853f109627544b882e919da280a1d2c3a5016913a629f868711ce1da43b58af5155102d627480b50a160b4a274c0b505a6075e0eb9018816b1f3c5a187a1068e1ebc05a860f06ee136c5178a2b0f6e406435e84e90bf228c235ec7cf126625bc0fc460f816a142e79e8685092502d63e780b50a16296c5178f3d0d0e3202285c0b50f9e142c5158a4121023242285c7cf097e1f3467185e5002a13a61a384bf0aee09f42748a3110962c842858a0b007a15146aa8e33149e029429580548a170c3401e89dd1d560ba464544e996860d1c3d087b70d6e212c59086870c5618b41f6819109da311429482e50f3102d65a187a1068e1ebc27489451486260c52e80b513761edc0fcc6bd0d9a1b3c538886310961e841a3827d19c6394c2f5860f19d207e46bf883889d31f3c3d0834704fa179c4518377151228fc285884b16b6067433184e905652a26526884b068e09f415084bf1512275c62282b305d202946938a0494e329c4553c7cf134d29c653889ab0f960e944e34aa38f9a270a546c41d0e1a2e1a538ca7115031f2c4e34a7194e226cc25f87a100c6018402f8043007e010413e87cf0f9a269c4e18a671a46228c2f39081136d29c627182d314cf1f3c3e689a713861a1479e4a5387a2358a528c05b00ae16a2510c28d1dd6317c6d14a1b851a3ae2506d1290c6528063408026886317b41edc28910210f3e27e84ff07b6102a196c7ed100620943f483cf1d110b763bf832d08620b724efc0b309fd0efe1c183be93a7004c304839e936308d409e805c932b3d9401b9042816f02dc27e41a983520172122c0bf04891e7e1af88c68e6f1adc3db44a597260b5a238c16712ad0e7e35786b3094a118a113c22705a50e76197839f073a0022228c05b091643fa208c59d114a11c42088450891316742388df118e212246c546cb80f241f2339cdc31a9a22622d7c88b173624c2242d0a90eee121424dc30d1741121600a87d51ab9120629f8b6288ff3c9453b442f87060cb400442c385863df42b5856f09460022161c119157d0afe3d187051d6d091612281ad16a213fc15e84050c49091615f824505850fd601b877709a21dd2122c7711d361892075c5ff07e903a6202863081cb2b0c55b40d58bc63fd433940118a721de45d38d55002a14e43bc847f00222c740728e470f2a10bc17280d501d203ac62d879f053e1e9c65b865b0faa28c4499896f13aa280c515824506720ca40ee8a3506ee26a2122c3fd033a1e9c7718911188a39d436586b90e6e17b42f5884f109221944198a9b062e0c540f18981012a0912075c539194e1b247cd814f2116109c84b8cdb07d6170423340e98a721de46fc859d01d6178c2408e9881cb35547b340118a721de43c886830ef214e401e847f1aaa039429085231fee17045c0840d002603a4008816b0b9a12143188aa7046a1f047b3448596923d9a008c0f30bc604fc008859d1ecd03a613a848500b62a9a072c7790a721e5423f80e901ca16ac78285e1093642d2072c7790a721e5407280c51c8e355434185af131b21bc7b345af8ef214e43ca82e5053e32dc7b38df90f4e16bc85487c9122e216467e82128ad328ec50a8a7713ce179c6bb856892f30994837496d82ce00224b4cd090ca9258629f87988b7309642dc48098f02170c76241379cca1ebc09b880892a73da470e492f898a14bc3f841e18cc609ec0ce82ad109e21244658a9b009e1f1455b4137874a1ec449787af03c20b4c6f481370d7a29c433083fd061a12fc2a2803d1d5602942798891157640bc1ef8b41040524be4ca87af0f960ed434287cf1e7a43da1d8c77d07611e760b38745096e255a2d3c5c10b860022182c75119521cca09bc7850f3a40443d78305125e0b4c6f481e10a8a299c6298e9104ba04dc43885a68f3b1ebc1da879d061a421a09bc779125e151406d803d1d6a309407b8137173231e23ceca670f5e331c1da892f05a625846f48c531c7e0784534879d20220974438804f149e231c5cc8b7b114524be6f9877b04b2421a493c2731ed12416425879d068e09f476b8aa3055d23be392892f11dd240e2e085c311df1c9400488b584e21d42458c28519250c8621384290efa3b2a0abc157064220263e583b48b4f294c35e8a4e86430c84477803d1c8e1514256c20307bd0c860ab8e3f05ca411445a82f7076a3fc40ab88ef1c7e22d417b83b505ca0ba4663877b1be607846aa8c5304ba0b4c6f48a4d0aee0c845348a4f14ce14ac227c41d0b4d0c8635e819d07fa0c8452941e1948a1af4520415791de0b942e88a6f13ce055c4ff87f905d20bdc66383b50e921dec6f9867b1496375457988c11576)) (q (ReplayFast.packedGroup 6 0x1cc4d390190fb231ec4e3407380e62a02014c0290a46270a014c02900fe34fc4db407f838e01fc4cd8253139606d412989cb058218041ea80e7030e0744553825313960b041ea81b70cea20bc53889a3052a18041c98fcd0f96271c1fa830316a6329404f41c780fe08ac12989cb058206d41ea8d6f0582094c4e5871d0f9e269c4ba8f8e80ff1c744cd825313960b04300806300c2017c021803f0082191c89081c70b0601fc33a81b7065501fe19c808100fe20bc4198a7110e6268c5eb8a9d06fa0d544d382f3075d071e020804300be0184031803f0582191c890825313961db469b83d5038e0f840db829b0cea268c032882e8b070104021805f00c2018c01f82c10c8e448438e899b04a6272c3008583036e19d4417889f14e2268c19a81c701fa110c3578bd10d7a044c3be89b31eca26bc26285ad0aa91af65e88113134119d60ce808100fa19ec0f245838582094c4e5832b87aa06d63bb8a808053266c300806300c2017c021803f0082256c35e9121036606d4803818302fe08dc0148583138500a612989cb0582180404080830d8e19d43eb89c70eee194419587010e521ce401488e311c2396c05a89a715e2268a323c6d70c8d1af64ad82c10d7a148c6de89c28a47094c29146bd84a6272c3148aa30c8f18042c1c71d0d5d094e12987dd1385142e17882f7133e266c034836718a111e623e86b284a70b0412942df8efe267a129c6010e3a1b6435786ad0ea21d3c4c2825308f208f45758cac8583142c40382c1138e008c63289a71c8e3c4c4cd42c1900e142c17282c10d7a180417c82f105ee269c4cf899b06ce3ec4557828d05762a645e78aa10b060b7c3238b64900f272c54086851545142e28589c70d0a270c3e689cb0fbb008c3d0c7d5134d1b7e1158be08a471f344e5450b8a4623f4419850a8a47196c3c487d1138614c44d58f090e6d142e35e82c10cb6020403e873b03d206dc285878911fa2ebc368865b0c0201f4041871d1b4e1962285c50b0a521dcc31285230a5e26ba291c601084e196428e86df0a45142e2858ab08e6f1f2c4e546458fba270a160c6bd0cb618043b5876d0eee1dfc322877d138e267c16089ae8da31f444e142c185e20104021805f00c2018c01f912100fa020c297878911fa20cc5d7873b1aca11040c883ed07fa26ac05f82c10a02012c7af86ad0d5e11f4115805c8d7b1a043418633938618be3e889c685bf180432c8fc105bd160e3008649039a073c058800908ba1ab2285c5310a5e3e0c4d544e9a0f618ba236c1170b7e15aa1d1c1670bae120a1bac307124107e6102833482e305c41d141998df21bb48704065816a3fac05a87cb00ca2792084c5410a7636aa032c0b511ca1f2c4c781f9003a29c4431884b16421e841a3827d0332064c23682e506020abc50980a518ea0e2c092808f01320dd429485410a76292452b84bd13721fb440387ff1b0a2094420890514a605d427480650aee04221bac347168629c405a88e503f2064400e87cb033a0664425827d08da0b9415780a510c60c045098c75024a0e2c04c803d03da023c53f8a6d032605bc59087a101e6160c53d86d70bf618cc271837514c624ec3db86bd0da10dd60ce8a6d0bf629fc36b83750d5e142c39046bd897e26e42958a5701b226ea319c6d7131e02b441c881514c625143f04583814a064c0cc8a7f131e2d0c31987b70ae61af46c485830af6298a319ca7f131e1b0c34c85831a62228a285c03d01e606745368191168603640af8a570bba15cc3db86b70c660fb444284e98326066453f898f003a2c842c1852b182911b605a81f90f9605bc538886310962c841a3827d08da284c63a82e9055e0294092808f0966031467e885d10ee12cc062898f003a00f407d85290a8214ec5248a57097a39344dc8d8488db02d40fc88e50f9629fc3d7819d14da064c0cc898f003a29c444f886316861e841a3827d05420c445468a5709d20dd43408a63007a29d428584c50b5a2a54619883b091e0e3439b8b890f6e15342368ce889d30d1c05a88e50f9629fc3d781f902de2a3400e8a7104fa0a84188803d152a12d454484e904e615044c44a9582de386c1c180090fde0f0c06b82731c8a03c2546c03d1be9280633785ef1519221635b86c31109160e524819d14da06644c7801d03222d0c6c2894514c6160c73387b714ae3b5c36849459866346453a8d3f14f522166b88a7a86eb28041ba8a6c8e6f02d44c781f9003a29c443187a1068e09f42be857b0e6e0c5c836821919e91cde2bd857d016a07e453887a104fa04144f2898f003a06746c28a6d0d0230cc53a41f983f202d413e87a1068e212c62282b3014a2514521898f1fd6006c1728a71113e2d0c590816f13ca12cc1748a131a4e386c06b8a570012123c54a8a49097a228c2748a010d02298c49d8a750a1616b42a687b70a5617c42f9846d110a1132274c7a114ae292425e88a3096a263c5a18b21151209cc29589b90e6e2c0c2b9904b0f6e298c35b84e90e9e1c7c53d4737896a16f4255893b0e6e1d3a54ac541007a38ca35ec01b0afe139c35e880283f302d41a3884b188a290c0fc8a1305d227920fcc27d0f4202d41a3884b188a0acc0528945148629b44c78feb00360b945a18b2116b605bc6938e1b0966035c00484b515662a5432d85731dba1edc53d86b70e42) (q (ReplayFast.packedGroup 6 0x27e03989c700fe0bc44cf82f713360b7c17280291dd628840bf81870e6d01fe03989c7013e01fc39b40a3852a3e1204fc0730c6501fe03f8b17133502061468367206901fe03989c70542017c030804100c600fc02180291a4619b43e989a715b2008c74389b31002268c13e8509133e01fc56f873a80ff017c030804100c600fc02180291a4601cc4e3866d105e20b429a8af70976131403589af08261caa039c07f139600e44e187a100fe272c02f80610082018c01f80430052348c01c807d0106020429480a3133601cc4cf877b161e1a246f38539013d028e040852900be01840208063007e010c0148d2300fe272c03e8083004639a404fc801140226ba040c07f139600e40148b8b133e01cc4cd8b6306120d9c3b6879906de1a22039c02900e60b4c4d987a500be01840208063007e010c69189ab097e01fc4e58039138619a413d80810e0620bc4df88a305ae179c890407380be01840208063007e010c0148d2300fe272c01c89c30cd214fc38380731716008c4528481133e20044cd81c101022b4c31d407380fe272c01c807280ff2a8c3e789a700be01840208063007e010c0148d23013e19bc03f8d5521e901fe02f80610082018c01f80430052348c3e789a700fe266c337887d110601943fb89a30102267c1818d9507262f0489081b70ce9020602f80610082018c01f80430052348c040807d05d2092a04fc5291716027c6aa89ae813f14ac12c89aa80ff1f3c4d3809f007a01fc29484ac80ff017c030804100c600fc02180291a461f3c4d3809f133e070403f805f00c20104031803f008600a4691866f010201f40418ee90ef226bc7578a01110626fc3fb82570322079203fc05f00c20104031803f008600a469191210bce198c04f899f03821f3c4d38e6900fd027e3e789a70f5e017c030804100c600fc02180291a462c4c6ca8b8b0cb6448429485e7013e0e4c73489af1d5e01fc20e887b036e2e6c57f8c95018a26cc28b85ab0145027e02f80610082018c01f80430052348c6ca91210bce2c4c5c585290cb62fac0db84d500ff26bc757841d118a21ea014c029138e148c03f8073934e1f544e1402980fe269c3228073133601fc4d3802905e6027a014c07f134e00a404fc7d9139500a6039809f030600a434087711a2218a41f3402980e6266c04f804100c6010c030803f00be00a40e8880080ff01cc4cd809f0082018c0218061007e017c014880100fe271c0e389c304a6074689081d113960b040c181b284a7071c4e1807f138e094c374873684a7071c4e1868100e601fc4e3809f0ee235040c181af00b61f2c5d489ca838f18bc03fc029061a3fc44e184850cfa01cc4cd81c7013e1db43b8804100c6010c030803f00be00a4400808100fa094c3cb868300fe14f468181e880e7027c13c87710082018c0218061007e017c01488010102020c147828d20c201cc4e3830b02a23fc44d589c3090a19f45cc851b065626bc8908739097a17a4136407380e61f2c4e583670f762dd4368432b8d6e1ae435d89b713961a0c32e41c7813e071c4cd828d133e0bb44d382df138e0b947f889c300521d2413c804100c6010c030803f00be20040a889ab0cfa146c6aa9121135e17a435c83fd2195071e04f82df138e0b943b6804100c6010c030803f00be00a440087930a363fc489089c3090a1ae40e342df85ee0bc44cd828d133d027e02080630086018401f805f005220040408083013e064416f91210bd218644e386790d7a270c35c867116b6238419546bd8d7a272c020804300be0184031803f05be448430c89c70cf2027c363899b200e0bdc702883311fa2fb45e189aa8d8f1af44e582df0c32271c3e98ddf134d1af6540861980520104021805f00c2018c01f82df2242027c0c886190cf60104031804300c200fc02f88010102020c6b2882f10622d6c4718edd139600e44e184850d721ce230cc04100c6010c030803f00be00a440082df224217a404f81910102020c30c865b0d0a270c24286b91bfe1ce230cc2e50c310b7e04f819100520b7c4e386bd1386121433e807f1aca0b9428d407f8d0617e40408083106a20c444088e30e721adc586862b0a5201fa35ec2df138e148e01c8a6713950b7e3e889c30d7a0bc416f85228d7b1f444e1867f013e06446b2883311fa2fb44d58d590fa2270c3e987cb134e272c2c1c59d0dd23f22291c681013e17e417b82f105f2266c4cf89a7035a2f3c292872517ba0fd6375874e875f44a40d741d185ee067433c882b16d6359204fc1d1138e027c39b432b8e0a1ce204fc1d1138e027c4cd82f38fa2270c160c2f70082018c0218061007e017c0148db52242067433c8d65105e20b441988fd036a14a4743804100c6010c030803f00be20042f48b5b0c2e0fb442589a320c209f47ab8d33056212ec68f89aa84a7018c030805f008600fc02091211c0a2dac70a41d18082018c0218061007e017c014880114ce272c01c89c303a21adc35c89b70bf2376a0e8c02914ce272c01c848513861ddc04f899b1d26071e02080630086018401f805f0052200404080830cb61a0c39c91211cba385204fc09f138e31ec4e187cd13961e841b38cb4836b19e43c4418785ca0be415d8367134d027e39b87d3134e0d9c18382ba80e71f4c4d340298582094c039802880ff0fb471d40739396) (ReplayFast.packedGroup 6 0x1c043b4807706d605940f381d105ca1e340f485e10bba1cf40c28f650306095c315895b129e1aca0c2c5890115060e01c85dd02721de478d85e10e7a1d1425b8701030a060c0d98b4d04ba1dac20e873111962464187804d1ed2081411d83cf014a08b43e7838500e61f22116c5e713da30ec4ea418398b60a7c45e825d03061f3c5178a33146228b42f388b683d31e0c2a2803d040605943b685ab0b7e05840af815b1eca03cc6bc8cb7053e1f2448b884d10b2232486c81e900a222f20f4c22d0e6240ca0c2c0130e021e0c01c8f650bc2177425b873d08c6274c0c28eb3217a07b412b8c5b196e0a7c7b4825d0306293428983411f2907460b2854501f207443cc41e782ca1514185913901f207463a0815f0bc1069e33b867f13b906160c28181034d071e76e8a6f149617446ea8616834f11e44e941838ad229ba026cf1b04ba29340c187cf14ee279c5378073149607042f3852b0099060e5198a31187e28ea044d041144d01b61ca833280d3061405885fd036100ae1b3808900562e42029d12714a900c652c888d149500be0098f62805b1f2c525402b879208cc044402782c2171a012c62500d9000e0018993004a0742001c02b004e00944c7859d00061f043748252800700ac0138003130600b44b78025131e2bac6ac82528057257c4bf8025131e19e4016896f004e167477b896b17aa261c2f483a112f61ea42a0802f12c60bdc13e819d00563704417402f804e16742a0802d12de05bc2f18bd50dca02fc6ef83071b3a1bea015c97f004a263c33c8e06804f257c01380250cfe263a013c973004a263c01389770a5a12f40c187d10f961f4c17282f105ee262c4c9896f12ce258c034836702de377c1b48f90804f00944c7800313061df401382f105ee0be44b3896312de036c0d38eeb00f210a40e68564804f25cc012898f17da00944c7802f005623e447e883303ce064401389670062258c70382d70006260c3be8025131e014c4b580650fa2264c6da898a8063009c4b3802b005e23f441981e7032200944c7802d12de02040e3402d804a1f4c4c74027805600bc47e883303ce23dc54d802d1e72302c1678963070a06444b58e4f12dd009601380250006260c3bb8ce70495009e01280031306199c4c54025804a25dc015803112e614ac0f4897f07fa009c44e8baf087a19ec4af41e9804a000c30d8982804b000c4c181e912fe00bc015802d004a2e644b3896304f6257c174867b033a2d5a0f4c00313061a0c6cc4003800619bc4af4003800625dc0f48779005e00c416085e712fe09b431f870711e2262a160c7f504db000c4bb81e904da2e644b1426d919e217c136896711be0ba44af426d83d2000c6a8897683d3263c129826d12ce0bcc33582c1005e00ac018883311962d545b6863f130e25fc38086d70eaa09a44af82f103d10bce001897704da259c017802b006212bc33582f310662ebc465843f08762d545b6863d0a620fb44c3897f0bca25cc36b8fdd0c62258c0c882eb03ce257a179c967058300bc016885b1e7225ac3e58e87132509b600189770582257c01e826d05f237d44b742df8b82173a16bc7d312dd0b06294800312ee18d429889731f06347460185c1170213ec2ce81c684db19b4017802b00621e2447e8833175e232c0f4826d16aa2db431f82691316261c4bf87010dae1d54257843e84db00bc018866521a5089e20280b88007089c001866b131d02860938958800700c401780a112f6131401685ad0a3222744658b55130e000c16b86410bce0b04136897e85af00c401780a112f6131401685ad0a3222744658b55130e089c00186350e021c1c4c582d70cc225fa16bc5fb00a22d3c3a784b5129e1ab2160c0030f9e3cf44b74227814225ec26280030c6a00bc015802d0062089c4c785ad0a3222745d788cb16da18f431f897f0bca17bc380898700a218ac1f6870713161d3c257843a844f02844bd84c50006089c4b9852d124617bc2f3898712fe1f2c136c72f1325089e050897b098a00bc01680310b5a1f2c3e885191326262c44e859d139a232c5aa8986814302844c7822713261f443e9898b15b225ba129c7d11315089e05081d18f96263a050c0030c6a07444c580a105a614fc113424b8faa25ba0e8c2d3080202942c4853f09a200e44b0899305ca1e443bd896721ce3cf44b1896f11be2cec4e440a18f9a264a001c635005e00c432d8003131e092c4bf85e716da231c4668b5b10ee009c4b981d112f6028477641d1806200bc32d824b12fe2db44668877005a0742125c003131e1a1c4c5865b005e00b401887070c7e233443b802712e604744bd81d1898a16b428c40278a0a14ac43640038a5e000c4b186350f0a009c4bd84c50cb6060c17b895e800714bc31a8785004e25ec262865b005e00b40188e6f0bde179c4c3897f0006071e3e58992830f17fc2fe89de83071e245fe8dee821f0a14780410b8a5e14c451e409f841a081408a810b08ae0172041c07500ee0e74662407f9afa03242d7407d94c200e4531407391ea2962031c57f19b101862cd8e3680171dbc005405f821e0172021c76b0a823ecc05e8b4a8083129c1c1403f8cee1e22014c99700e6271c04f89af0a5e027c4d7805f00c20104031803f008600a4691807d010601fc500880080ff01cc4e3807f05f2269c3e5850b1395)))) (q (q (ReplayFast.packedGroup 6 0x29bc0138a7705a6013425f89e7043e0dc65d389fe843f07042f382e906e2087a1c4c39d05e5092e1f28232809f179c3cf804e82a333bc0138ce70496054451d89e7142a29dc0e0807314de27fc1c48ee68497009c6738c370a86092a039c02700e604762a288e680e73d9c013807319ce292a039c4891e7a1a1c23f8a7713ce19bc28d9099023a01cc52c847b113a232c31f81c11c8e285208ec523004e0474588452389120b4a28dc02711e2004212dc25b15a90a4671283c2810b0a4404245178dd64242289c3fd16523582286c0a7015200ca0c3c76f030d142e0138c2a89bf179c0f0c2e903c111c63aa84b5096e11c4004449b8d0a1c743a844858e923d940a78cd282a717fc2fc8152809b1214517878509360134532449b890a36da24bc2f9024112163c2848489130c3428d448594c61046013849a88030a3c49240d182ca0344079435f8bf2330c316435b9ade1ac43248c5886931bbc3e0424983e607c412440e581ca2a920a9c5fd05aa054a122c06f09f902fe05f82451ea2030a163c1f5087509663bf80c3099e07340054257804e14fc473424b804e1e42117c05716e208bc554422d902e09b2101c77f0ca107a66668ed083a30304075911500b906ce0628cfc830b2eb43928f2d0011060e05e814282e31824359413f8a662962038c48500e104ee84c84e882733ab47be407180e229ea098cab9023615ba090c6c50d8608ca087ccd513ca447450940e38356393a045c8f7173623f446582c70a2901f618182d680f70d044124027804e1dec01e8545040501363ea807c80670be411940278a8a022c01981e90ef21ddc013830b00f600e43cc8687009902d6167823280f700548118f810e0e1f545268a2d145e275451585ad03821074295807a804f00cc0f487790ef61ddc01380152046048405a8f8104f61c1c07187d5145a275420e82e90749038e4c68cb6816b026c7c085e70e0e09ec3ea8a2d145e1e9445b409b8faa28c2013c7790066022c0f487770072013401c803d0a8a022c3bc877b0eee1da4343879905ca026c5748aa904ae18b40138cb701c5009e0b580390a8a022c01987790ef61db405a80f3027e315c2ee8497004d02d600987790ef61db454f8075192e401204dc5450d0e1e64172803901161de43bd87770eda256c04d80510dd602d44d88c871bf60cd4071cc5b021e08b40e8409b8d0e022c3b4862b013608bc74a40b592b61514343879905ca00e401e87790ef61ddc3b680510df21bb40b581af01e603140719005053e316c65b80b5021f41ec0d9409b8d0e2ddc4ad85450f320b9401c808b0ef21dec3bb876d0ed218ac3a884090e02060c00981af046a092c6fd8c5b03a206ca045c0330ef61ddc3b587690a7e022c04d86870f1e0d240cc80430c5618b422d8405045e02cc3a8813b09f9026e3c7808b007214fc3bc877b0eee096409c8f1b169a435420e81e90c9a179c3b5835f1fd9022e1a48f67011614fc3b58b3d091216743dc87bd0dce1042045c53f0ed6022c59e859d19f230643dc408b86923d9a019c09b00661de43bb808b02e23d9c79e811d0d11026e3bc8777030a1f6c3bc8777011607a43bd809b02623c6c2008eed014a38d41f683110c3e043a116c35b20f5043e12e90290f9e421c519841d0459000e001810e805300a4307432d800600a41964047800600a40234387800600a41c342498052000c124418b800600a40c5433d80520cf226ac029000623ca20dc0030052106a0bdc003005205ea048c00300520242256c003005239fa1e9c02907a512a601480030b91005e0018029002d12060018c2288f300a4369446f80063f92236c0290b0911460148003102510fe014800308dd10f60148003182910ee001802919d110a60018e6087cb000c0148dfc843f00a4001821e879f000c6924005800600a40024021800600a401043a1800600a46f5439f800634b21cec0031ae50e3601480031b0d0e16001802907190dbe014800319e9000600180008683000c3f5432b80061f92184c02900063432181c0030fd10be600187e085e7000c0148a9285af000c014880e859f00a4001880a858300a43f6404980520122136c0291005094e01487e6846700a43ff41cb800600a45f341318ef21ddc1a4808a81371f6c3bc877701161004776853f023a3fbc79e809b02621be47b3409b82621dac14c8b4b08b6026a019c7790eee022c29f8eed030a1da41298033023a0a6420382570396256c11942538ef21ddc045853f1dda22bc0c18c9c84270c3407b41e98ef21dec3bb81e9142a084c2ed808a842737143bd81e9142a00e450887070ef2281c3bb8a09042622940118adf0b5a0f946298b7d1409092e3bd87770eda08d41178939065e0e5418242338ef21ddc3b58769073e1abc0c2872108da116c26f41e98ef616e40f441838ef61ddc0c1872083d31dec50287af0ef2281c6e28493061e3c748408a0a83cf19bc5c741d198b632dc254830f0a1a19bc1d2841d1e3504ee34381830ef204ec24f85c703a104ee3b485d702761144899805c83a31a1c0c1879900721da424f85e100121cf412f862b0c5a07445288ef909710746172803d0ef21c043b68f6909f208d407989391bf6031462d829f016a06ce4f38a1514ee426433783a4816b0b9479780b510ae0b2c18741838a8a00f410187790072) (ReplayFast.packedGroup 6 0x404c1bd872101e904c60089043001a044c2ac831f17a2404a006d043026205c459a8461001905c609884dd08c2412c2b74131a0860a6c09883351882081455c904b058504c6008904302e239247c7845915ce162c09841718022410c14d817108be1aac19b847f1c9105c6821829d0ae215b455c820d02e2012c620429da0860a6c199829d209604c2199c2051cc60cd413282390d661dbc1a08570801b36942558607040a424c11c83331d3e0994006430b82321c8480942918022404a12bc7a50aa909260088951144e29ec0828101006508a61418e6b1175087e14883c680231044008404f8d46092435040278ee2087a00ac1030631004601380110f5e005412b8f671456199c29f804f0f2a0c2c4f64181830208a212dc25b1fb60cca1dec48b08fa1ac21dcc82104650ece64c805c86ef09f408188272231007600d801d05690a7e14f8a2680671124222803285ef182466e40e98bfa03a204fc2810605013604f8a2f009a1f4c531409f813e0ee2153c301052a0b7204fc09f05ee0a9c39e873f0dde2d1457585a302da0f142ef826506830584255800885ef0ddc4f9804d14c60bdc52d8677068229941ef8a5d0bce0ecc4ed819d077a167451f8af315962fb21dec37713e60bdc52d89db033a0f7c026868b068229941d98a630cee1f047e4833906ae12dc50e8759188a0ef44258e3711f214a43c443b386ee27cc02683b314c50f7e1bb89f3009a298c1d9809f0e3a297c39281671a1e0bdc1a08a65009a298c52d867706ee27cc1ef87c11f920ce41ab8e37143a14a44ed8789033a3bd21efc04d14c619dc49e85730b3a2f8451f82150a620ff43c488f916b62c844508c1108790e2664f8fc885ef0d0456f8a64813f027c153c34114c9027e04f8adf14b5027e153838914c2027c17b840f07be174c3a583c4881f0bdc1c48a61054e0134531837713e601443e086b70db22d1452f816d0bd20f0c2f182e50a52276c1f4c1b50cf2067443f42f7871229840268a6306ee27cc19c835715d628742d084b70dde1d3c3aa865b077a276c2f182f7033a14a4564409f813e2bac2d084b70dde177c1de8754813f027c1ef8b450e96323a1efc4b71e7e3f243a6907e813f01443e090eb1689017e1058205013e00242298e3d00bd0a9e0268a6306ee27cc15383b385ee276a153c04d14c60f7c1d982a7071229843aa86e90dde2d1452d8aeb02da0fa44ed42a786fa0134531840f070628241538aeb096e26d2153c38914c22cbc51f837713e609ec0268a63054e14c479f87c10cb615cc3c488f911ee2d6c5908a9b1b36013453185310d02296c4ed819d049911fe1ca8ab4881f013453184b513690ece1d9804d14c60ee43a6874b1e7e0f7a1d9c3b307730e2453043b387720ecc0268a6313b60fa452d83df00a21ba43e043e9809a298c1bb89f3033a19e43e58a6500a21f042f186b70db214a452f81b50bd221fa1efc7cb14c90dde0268a630f960dda045c08b0f110f56366825286ef0ddc1c4c04d0fa2298a1bbca65162e29821b8c16f0a8200f46134341809a1f2c5314297851a0a5c688430f8e4a2a1a122c0590a660fa2061c0c304890c3605980d085d319ac60741898c4a0622169ca49097e14d2166cb01079d0a9e29886b70db21ba452f8a5b0cee17a4767878884bb05bc17e835107260f0a12bc7cf0021075e1398956823b11142ba854c80e70bec25b84b50706226a028d08f17c1013e0278cef00a1013e3e78a3300a214fc3cd8a0313aa406412b8a3104ba179c26f87b310aa190c3e284bb009d014616680158f5e138c4ca87cf002a014409b8411146228d42f483fd13aa01cc0a7867b13da230455d8b2d121e0ba4169804d06ee136c72b84f3054e1eda028c027023a124a00ac02707be075c3e680510d0e0052028c1d705d2014427185fb1b710ba60eb85451619075e01383df0f9e1f343d784e3132a00540eb82d304ba013425f854505d2104451889d514663c742f3819d145a2bcc45c881104f6354418742e9804e30ac4f641d783ae3fc213ac40f1719075e18681d6843f181430180b1158d084e0b280d701f1077600484b50b8241620b5c2b1109221444088b2d0c1a13ca0a7c3fd0cf6319a072c49913f1026e1a08818807321d47174037811e04940834011806e00e4013854507be004472380150f2a0b9418680e5013605ac0268485042624cc50189d513da28b413d819d098a16b44d48a350652053c19c829f196e31144248b1b153620443e489810e161c2406580c9071105ae01385450f2a0c341ef80390b1a1f6c36481dd0f7231ac54c816b0bba178c2de8274842700e43ea801481cb009c2a28795061a0b947238039002a21bc58684a5053e32dc3ea80e48137009c2a28795061a00e404d8014838f0c0c41e40e5946a28dc5018a3313aa0a0c0724115822a0cc20a8c3ff0aea22fa039c02707bd00de723854513ce087c50a807302a2292c6ea899514de19ec01e837104f6067401b850b1476071c7b380270d0a0f540db8212838f29bc53e85d11c12071a109c07314de0674174827b02a226544be885710b62d6c45188331a7a17440f186b704d2126a01bc07314de0674174827b02a2292c3b084bf0dc6185c5328857118600dc429829f0562259467e80a5147603141094371804e0dc210fca1500e605445258dd5132a)) (q (ReplayFast.packedGroup 6 0x9a406885c486ff17dc2564323897e353c41385f70d321a5c21d8dae84cb353c13288268637219448b831a84d314e426d86b704d2162c3dc41a38446169418d85b10d7e0b3c0d14269804a0dec25f829f091209a41a0833b08220dfc0449061090a124c191846b066636d40c88c0d109221845cf8f5688d717bc88d432389260dec25f829f09120cec8308411063e14b4191431b862e0c5408181010d2a07cc11987c90b620b3a134c539162e136a132c5f705f1009635b80251252148a0f1c7cf091105561f680ee804b16fc01280d1875a2b7c1ef40258a821adc2df802501de121419985ef0822061c1b886310c560d04249810f0322196c13d80b7074e10742358af908e6347a05bc27b032205bc2cc8f731ed2029489482b106fa212454d8ab6804b15042df86b70636101c2c180d1066600342028411090a14f401284930cde30e446788cb10be246405b861d02aa078c27c850b0682043c13d8ab704bf0df479141e382de0f142ee837d17f10556139874d1ed232fc0b685e2816f101c202862d0ede17fc0aa82731ed202dc02e41558ea20c14132825f078a08ec82740258c4e06441998407080a104424284930cde070461c88cf0fee00943a8830504ca3c8a012c26904e6078c02e82e5004a043a068c4050d02350447781551ed213e422d803d01a10556477816700ea17742f1815512061d147da88eb0ca50c6e24285bf080e160c1ef86c30d8a0034208848b0d6e0ce47c7829f011218cc26587610bea17dc34c869708760c6c43488790f62154a319c4070b060f7c7d583411f1e0a7c0328915090a11cc26b84fd1362350419985a50b563872265c4070b060f7c7d583411f1e0a7c03288c710ae022419c84110916132c2d585ad074e133c31980c50a42147c3be841306663d5424946338822043c67e44cb87161b0c36282c70f62132a2dfc6b712520ed22afcc032106347223ec5f90d02157c31544658efa36ec31b80e105b50f062a1856b08fa1192073c29b001207f407383c0865b0cb448985bf030918be26885668bfb17f4202862a8b33133c68945978b32165a1e0c11b066d0cbe02488db0da903b632d86810c5d00e601c888a81470e4c19780a320ce0f0464280ec8b2f165c02e462f98720cca314cf9d0821187e0f981f50051186e0ce88ed117234aa30cc7bb0f72165c57544cb8f461c4c34a85511b1e0c6c18a810106dd0b1e3d187c91e5224542658863062e0b1c18a460581123caa301c567214601322e4c60521150cf618a831d067a17222a8c7a30e261c5434985510206040405a45c982060bca00ac7a30d2a00541f245c78f52227c2e384490a99171e44f88a31c5e0a2421d45c5890a103c35c831e804f0bf401343ad890a1aec20742ef8bde1c3c58a4097913e1ea44588535050e00cc04b42ed85de10441768492861f2da418740278bf2009a0c5c77f0c0a07341d64171897a062a023c76102e10116022804682f71d8c0bd40978eca025a2e0c4bf1bb1037602b80dc80bf0bdc02f411d8f5204722d7c77d0b910ec62e083b08b531df42d7437380ae0dca2a3c5470b8d15be2a385a8801f151c007411f8a8e047a233c54708cd118e2a38462809b15bc02645678ace01322b5c56b0099045e08b804c8237046c0264087810e01322c8c591009916562ca804c8b331664026455d8aba0132086c10d0099044e089804c82330464026445588aa01322cbc597009916fe2e2804c8b7b16fc02645bb8b7a01322c7c5bb009916362c7804c8b17163402645898b16013226bc5890099117e22f804c88c31184026445988b20132268cab9009912a626b804c88e71344026432d8c061df400984271b7505c63b181708037006c196404788e6011a1c6c27d09510e1e3d58386803b00741c6404f8f52013a307c5f90ca9025e3af809686bf004c1af460d8cf63a122f0d0cf081d113e262844e806300c41ef45db8f561ff2173c30105cd03760a080dc89ab1e9c26a450d8efa2e5a08ec4bf023912b600d850c830b1dfc0c2408395e2020a00fc01f0959174e2d38e8a854f0e0c1534371860e0dc22e4c6031fa1002e3b5800a8763133c1d842db85f60b6a2dcc77f1e5916be3008cb08b0b150477744d389a63b32123c05b048d063e2ff818e8ae32f2c244456da1fa0f7a2b4d04d0909159674783de8ab30f6480745558f0e124a2a2c56d0099150e2b8804c85eb27fc1ef82f5147514fe3b887810c0a073c30180df05c500460088fea8a7b00446c842d380220b4a087c011021d022600880888053004401441098022042229cc011189914b60088db28833004420c45238022305a28dc01115810ed600883b489230044248450b8022301a26ec0112149136e0088e48894b00447ad449b802233ca24cc01117bd124e00889e4891700444a84489802228e2242c01114f510460088a12881f004453f43df80222a0a1d3c01114ad0dee0088a48868300444fe433580221e0a199c01114e90c7e0088a6c8617004434742c380221a2a14ec0111509025e2a685530292025a13ac2750c9d05c62f585ed002d04c60808232811714bc20e808a801b003481641158536045202fc6af00be1ab2006cf652086003408c81310536046c106860902e21ad45eb82f70d52117c23f9009074d05c6008904306160032098d043001a046409880110c0e) (q (ReplayFast.packedGroup 6 0x56a092c4850bde16ac01286b70b4e0e9c0688b7d06f6049400484b50b7612ac716844f1ed214a465741258b7a113c2948301042503b601284850d6e03b4199870d004a1adc0a4838301da0494004815b84e21fba0a4c4b509561d3a092c485066617bc2d5807700ea170c18283a704e6124c3378b7d06f6010c17340ed8bf223bc3bf827702ce057c59b88a9075e18b204bc65b0d023414199408f8d0223ba012c08f012e03b40928adf07be0eb4012814906a205bc183812108fe0f0a0a4c3510b12163402e808d84e60dd2012c0ed011e025c0928adf07be0eb40688411090a1adc1a0827b021e00942c4858d1f1e0174139808d0cb61a0419984930382097c562408d99521d6423f907e804b10441a0827b012e03b4047812515be0f7c0688485075a1adc012837d0f4605bc0908149001216f404685df096e3e3a0a4c16f04e23b8425b8e3716ee3af4084853b0cb60ccc82883a6824312d42dd85de811b04642de83310ee615aa012c08f01da049404b8adf07be0eb4087841106820344242802506f61ecc13d8adf07be1b0c36287a309161adc0a482af015205bc090881b02aa023425e8109074e05362c785dc811b09ec15788110ece3ca4445885f0b560b2416585dd02e605343d88529095a02341f788be82ab17d41bf41498f460c44245884f1092235c58d8a9b0f920b2416585ab018a052440885ef06661a04477811902ce0e5c0b1414989761d8426184c10ace110c35281f702ee071a092c0ed012e023c35b83b50b1626f2076c08f01da0ed474385c481db023c0f1886f07bd025e047809707be03b443785c481db023c04b8e8707bd03767418008812f00941bd84bf011e0c44208848509161adc09b83ad0d8a15dc2498011024a048441080ed01ba059c477809681bb12142088025011e0c441bd84bf026e0eb43628577092604942458121104203b400887a90d6e0524477814502aa227c06e83a70b5a153c2a681070d2e24b206ec8ef0f5e03720aac1250022121424586c5075a1044012808f06220dec25f81370aee124c090882101da1adc068814911de05143d787a9113224540aa83a701bb240c1cb807520b214ec25b85dd01ba15ba0aac4bf0b5a14ac3e48ec107220b3a0a4c48508220c4425f85770926122c04bc3330382025c463866f057103b6245868101da0ccc04b88c6824b004406883ad092600941bd84850f5e12fc3d4808f08221adc0918125066617bc0a4805d096e05bc0aa865b166209ec4388341074e0d4474185a720b1055625b8485066617bc24987590e9e09c41b58009095619bc4389059074d0526091805b04e615bc0b78ee112ae0c1423880090e82440c2ef412582460eb40088137011e1adc34088ef02ce04940eb805c824b00441d681370d6e023c34088ef072e059c03a8d4101de06042018ed50536056c19b40d1875a04dc242848b0d6e1c0429e868111de1d443a7814504e612dc1f2805d02460482047c485043a0f7c36186c501120a7c830802506f61044245838b011e15dc19187b30635023e10e83df076a03441348089053e41840128411090a1adc13281490d0223bc04785f50bee1a642fc86b70d0223bc2de81670d861b141bd812510ca1ec44478155014a12b41a08eb10c563b547d5805d0b1a04340a1415586f60554279408f87161d9c43581250d2a023c794412587161ecc18a408f904e245c3b3886b1022222c2de86c30d8a0dec245869503ea07cc3d987b118ea0c5c254877d069e387c27783ef024a023c24b434f8a523c320a4c265053e10441c58485043a0f7c36186c50112418401283330a7a17bc1a78f2910221d9c3d987b1118e2454445886b18ea0c540a481f3062e141422884950c820704249431786f6122c1d385b509aa094c092852b09dd0996012837b097a0e9c2c7876109760a7c208838b043a0f7c1da80d104d20224830848509161adc13283170ed21df4199853d08d6159c2b5844301fa142c265812302420e7c0fa831d11b21a92265cf110995142e25b905889970f8429d851e88d70e2c2c4858d00ba09cc249846b156e0b94490446b90ae216c03288cb068203b47584317897a0e9c2c784bb062e150c2b5858907c2132a18bc4bd074e163c25d846b02da163429d85dc84cb0dec25e83a70b1e12ec14f838b20c2121419c851d01fa04cc788831710ca2324132837b097a0e9c2c784bb0ed2142c2c48567215e124c076862a8a17017411a850a8a3b163c14f83df090a150c2b5858902823eac1f08379068208d403288c709961da4285caa901da124a265c53b0a390f861f08dbe88d73c44132c53b0a41087613480d101120a7c830802506f6104424286b7043a0c7c2968619071612fc3b3886b0d821afc3d787350756122c132831d062a049c129891d0fbd09963d7873507561a54235421d8f5e09a406887350756022414f9061004a0dec208848509161adc3058619097e0e2c285816f043a0cbc234847708ea3f241b483070682099434c846b9e5216cc2d8846a84cb0e2c25f8553063a041424584cb0fbe2354132891a8aa72194433888f11ae13cc05384ca843b1adc10a8225043a2f8418a838910c616ac793450b8e0214f43408f3e8997122c6a287df0bea17dc17c891a88d707cc167891b0fbd0cbe25f832f0af204041918865114e0c7434d855281a3) (ReplayFast.packedGroup 6 0x12d418f8ddf077e18a41a0433f965e0dec0b7858b06d212fc180830708222ce41a0432f8bbe0cbc2f14337965e0dec0b786ef0b4238dc1c486e5137a14a429d85ab06820a7c83483a6865f16ac29d8b7d074d010668e8cdf0082300a160c2c111590c8e3dc87bd0472159c2b58ad122210c6600a8485063e0dec28d87ad029d092614f8485002a1a8c0f986a10916013c2238249067e37740144211802601e46398210862f16240a48fab04e61b741d183c8860b116435942e780be2a5a08dc11305be32f408d42df88c2181c35642cb893e11c2163c205212611fc2ae89428573117c23f42978a760bdc7068d3904bd09de29d825e83ef117c1b98eb303ed09be706860105ee1ab422f846108b211fc0048f8f022908be3008727045d09a62d5856684c7098c35642658d5a03d4131c45900b9097e2d38c2884ab15dc090423d819603240144231991a1be2117c45f0d5908762fc8bac83ef052426881c988be16ec2b341c786a60d545a5418f8a761362080c06f1612063c0fd8b4a807315e4080803909d906be2c5862e830b162c56f8124830315cc644858a802b00541d683df0b8a2b7c29c4177823615aa092c7b909b5005600a812482c300243928c8281a3124c012c3bb0911005635b87b900a2009435b8573002a12d4092859d0b160dec25f81610e46034418f852d092606041d3852b0c1a05da0c0c0790b4e326c2508d3905bd0586092858b0b3a0dec25f8be1090a1e8c00a84b5091e15cc02884890d6e0ccc29e85ef02c216cc743829f0702060419c836d04620d043ac827d19c6196c41388c710ca18e47398315082e041430f41818d6e1eec09241618bde0854245813102b73a1c14f4131897e1e8c1c087c9122a227c08e85c681a301e439185f90d021d4c117823c815716b423d401580a2034400a85cb0b5615cc0288489004a121435b837b0156163c3c085a70b8612fc824812517c209bc3aa872504c60ccc2f7815b04f2036c17140ab890a00940288489002a16ac09881810efe0dec1d384bd0ae6151c0b0812517c202ac296815b1d0e0a7c13e84e10681060600a85cb00a212240c081318b1604c20c0c485066617bc1bd83a70d6e151c29e836b0e9e196c438414187b611ba076c05b00ae15ba00ac0ed02820054055812482631f3c1ef40ab8c160dec1d384bd0ae601442448735004a121424587af0b162f8443787a9042a0a7c2d68381162e0d0419d827d065e056c08e8699115621ac18a401581da0dec0a083a7097a15cc0288489004a121424583b5063e14b42c58be10d7e1b043d485ad02b63a1c14f83810b8e09f41458289122a1f2434a8551114e22ac447886b01560c6400a8130815712f419f826d003e205c05584f282b71ea441388a70a9e153407e86931e520df41c0829f052a398a0a0c0ed06f615cc0288489090a122c35b8141076a0c7c2c586bf0d821ea47438b170f760a7c1a08339070209f4191831a828303b401286b7024a05040ad868101de244c25c415b801203845f0873302b61d542ea88090a3e0f8c206415b846233e20a0c0250a762f8435b85cf01b61dcc69c81410a3e164c2ac904882831e0417181c904c6095469c85210baa1d52092c05109b5025e2fc809681db0144068c59d09b5025e340818480a3009404b837b01da3da413987ef012e0dec076859d076a00942cf859b03d20d0424283df0d863da4139821509ae1ea424586b706fa0e4c1c1829f00a232a40688065068e09f4199865b118e0c6c2f782c7092618e46eb8711104e16cc266841a81db025c1bd80ed1c39025e0768025012e04940b785df096a0e0c0a04125812e04945ac815a82ef2c5c1a0415b824a2f841398025012e0c041e44125812e009435b83b5024a014434088ef0706059c0a0c301078504961ef83b5012e009435b8a8d090a0ccc2f783a70a5604940a0865b0926056c380874303ce231c3f78393053e113c03285890b1a07a41a0415b9c5a113c0a4c5890b1a0172092c4b7096a175c1c183c5092609cc337812500b9050619983a70a5612142f787590e9e09c438084930cde1ccc0a48125889e163204bc097151a009204bc0ed012e12d458186b7012e01dc09283a702820144199853d02b6052665482730926052402e415b897a196c24981e710e2231c2c48f8f1f560a7c671834080a312d435b872300a21d3c34083b4824b121429685ef011e0cca04bc0ed004a121435b8383012e179429685ef066604940a086811a82145c7fe41258efe1a0458188ef0fde2f3c3a280b9052e0f645b74097874e049425e8096824b0dec1b8837b02b60a7c35b83a7068205dc2ce8f69076a049411a8d4082ef0d041bd815b053e1adc01283a702ee3f241da81250d021dfc6a0835f046a06ba0bbc9291ff5056e076835312a5049629e833307be019446381e70925025e1d380ed004a1adc092834106ce01cc7d583b507be034458180970a523d1a04bc4850b12121c2d680ef012e2ddc3a782710e6504961d380ed004a049414f8f8f06ae0f7c0688493096e0a9c0b783330bbe052633788710b1104961508025070603b4188812502de0c043f78e1b04e600241bc80d7194a058a092caeb096e168458140ed804a1adc07683b50aae1f045f085cd0b96014413984ab07060f12076cadf004a0f7c076865b0d020ccc01e81250732))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c1a0808306f60e9c25e80d0804b17a40124047808e14c429c804f008e02d458b81851d0e0e243e98a311466285c4f68cd70cbe179c7ef827d11f234cc0ce89d4830b14e40d1804e816b1b6405a41238d6e2d143098123003d05d60ce87a9097e17a43c4829311f209fc1408b5b1642266430b8131003d013e04187d3145614c43e98539009e3a1c3748185010628ac25f83d9146628d42f78b1712ba23dc66b8b6082e71e2470088f90ae6212c70987c082a326641194131897e15e46f040218d6e2d1430a86130246008207bc5bb0e65013e29c804f1d0e020c10087d3145628d45188cd7097e17a44ae88f7007d013e2c583231d0e2c5c830808319ae1f4c4ea8a2b146a28c44f68a17145a15c413e84bd0525011e04187d3145500ee29c8047092200ec36c804f016b1ee405a858a809f104458b834104f6043c348808306f6122418f81a30666179c743829f07120cec1b084bf031a209c3b382e104520ddc43b886510a6071426e83150156311408280cf02ea20fc40f403b808e14e424280db18aa011c242808306f614e401d8333075e022402783a7077612fc07b404f8112036c25e83368077011c18f852d090a1244041837b091214e431a83af011200ec1d3822b0a5a12143d1837b097e204445c831f002a0b4201dc089053e1e8c20884bd114620443b3884310ae21244358879009e2c5c1a0810f067630047738d4912ca39cc18a81731b4207cc01d8822809f12f4044829f0f46122c2d68131023a1c4c38a833d03e21a740e582570af2040c12540478a72011c02783bb05da02d658b86d91d0e17ec58587b9016a31ac0a88be085db14e402382ed07761e9458b80830fa628ac5188a03146627b42f38cc085db14e402781a38db21c7430086af016b273436f8328809f0f6c29c80b505da011c1a483bb075e418465b80830fa624cc5158a35142e28cc25f8b1719f20a0c284870d0bde14d44ae89ed06721d9c4138cd1122a21246a48377055a05cc43588d5038a068c02740b5816a0f6e3e98a02816b0d24629804707760ebc8308cb7010608040878c5b0fa624cc5158a351462285c4f68a33097e3d5c386865f19a222e44248f29133230440e28d490b6216cc05a43bb8b160c8e254858f06450d261d78047069214e201fc531007d0d261ec822b20c2020c58b810f18b60d245058a05141e17a465c4349a0c212943e98a2b146227b411ac5e9198108ae58b858b0952163c1c0822b07c214ec84b422b98d60d22092c5e9128d011e29c81250db22c5c0238e870bf62c2c3dc8c6b17c2162c1158151846a35b43598c2d08c5011e29c8125162e0ebc62d8cb7021e020c3e986e1071224cc5158a31145a15c450189ed008e443c1dd40478a721b6438e86010d5e07b41b0803f097a23e447b8b211096218c4518a9b173605446a4831502220d0c02343618b162732092c3db0a720d847439061196e1ba404187d3094a1b845158a2d140628cc2f78283097a04943868f290b5a162a1edc53906c20f6637486810bf20f9c07743bf8aea12b21ddc0830fa61b845158a31145a15c45018a33050612f458b865f1146043c5f843af9d0e14e21ccc1190b7a15aa1b0c0830402042c08787d3094a28ac37a8a31145a280c4f684bd0cee17a413d87f0823f17ac256400f86ba0a3c5f0858b0dee003c08f80b085532d6c59088a305522bca0d7c4ad08da35aa0bbc6010b1605dc1cc85bd0b763b940d7800906c2044c1058f7d0d6a118414d43998e521c9c1cc83ad8b7a00220bbc58b0c020e64772817687331ca439380090232151422c86a71f190e263d3875c84c712fc1ff8de4835f2a6413141778b1606bc22c84611f1601740bb8113188106be57381ae8703163c2c584a90acd0cfe1f78449082a20120bbc4d102ed020e0418f090a71020e29c859d18aa080429c8e87010612241a0831f002a0a7c2968be50925020e49482010a722d143e98cd7146228d433b85e9040227b47438a1704fa41842ce8df1067e020c6fc892f1459027e13f809e86ff28944768a7886db04a4156436b8efa425c29084270b9242ea1afc459009a046e08d81190e410d3e4fc89f113ee13142d68eda83ab27640ea892e867f16743de8c49125104ce0648386810711cc09e813301061402100cb170a71020e0268d3b0ad5003e1008be30106003a08fc0131cbe047c03a8c9701050c9e22a806e85db0bb41938488865f14f4398833285fb05bc2a0806084930e4c0b787ef0a8238cc03082730cae382a014c0290cde375a098c4110c0a0a7a07bc33701b71a4400a85730b1616741bd84bf04920a7c1978131063e14b4249803d0a360c640a783a711822cb427984ed014a14a46fa80db091203dc5f282fd068104c6098833317c21bc42d0833e865f04c41998be10de21684197833f8bf21a045d4432f849202242c5859d06f612fc3d18691002a0c7c296881111720b460a7849284932f843788ca683eb196c3218492826318d419784890e1a17bc2c5859d06f612fc5f082150ae61e8c348801509160cfc413886511aa1a8416884491d0e0a7c1c0813103ea16cc124433f97c21bc46538be1053e09f45c88340865f0cbc1994337863e19843d1870d0d2200542f78f751caa0e9c1f685990a350cbe2f787a3066e2bac2498b2f06f605bc386866f067e1f0419786e90e96) (ReplayFast.packedGroup 6 0x14c42ed40218f4a00940b7803913ba27844e88555139e275c2f4830106d200f40d38df5007e39e40ea88f9050226f45ad8020807300943d28039128227d45348a0b1482290c18084bf007a37d42988bed149e23e447b85ad00762e6c8788a1f0efe0a5405140399d0e19e401287a5007229144fc8a0f1446290c0ce827d007a15a46fa83fd007e39e46ad817311f21adc5ad9078807319e4012816f0f4a05d4172810f1486386c1b4892b13de27ac0bb84bf007a37d41fe89f1069e16b43bf80390246304c577412387fa12fc01285e902de09e4144828b179e002425a85df0946048c45c88c1165a0cfc27881411555048e2f480250106304430b8123000a3f241e58f0e82eb00940b781750a5214c450283011c360da42ee85a7021505de29889ee82eb17a433c802502de06d447c8b5b1096068c0ce81750c2e18545028a19060209f41b48176834706d447c8b2116b623fc2f48679004a27a44f789eb097e3044149828b007a37d41fe8d2b13e213b419f85790009066e23e84b901dd064625f8b21109622c468c84f109da34d41df418d897e067433c85e909d605d20c0c66f089d05a618f837b0a36432a051c02506ae028a0a8c16707360f1a06ac0250c321bc45a28597177d034e23f83c4818f0c1c0b480bb01f5021e202808680f717dc1c640538bf60b1c22f8372809f0e0c16e4045804a0e4c62e4041873a184a007c0d3008a00940078a8d009d003e022800f0a5200942ce803302de0c040208e1d0bc612741c1854700ea087a022c18d0089013e029800e808b003c02787d1008900ae012830702de00aa027c04f001e14a42ce84cf1bf213ec05283ed00f61f440878bbb14d6284453c89e313f617a40ce8617163e2dfa029c7d100a5013e3e8800f0a5e2952022c531148d003e0128adf001d00ee13e85ad1642212c431889f19c63b5c0988d35023a17dc1d082530876111c34f83850639005e17585ad071609ec47c88f71642218c44f88b11dae2c6c54d8b9b026204743e48111024a005c3898343070d003e012802315c21f44007803b018e29e42f487a3148e013c4fd8a43008a12ec25f80818b1e173a027c02503463ec404082fb097e02940c8841910222eec45c888b0c2a060435b86e4801f1f44063894d148e29ac5088a790f46003c08789fb04f603542608bbb0f120ff447c8b5b1642212c4508c1113320e7c21e84ad009e04b42f040d5833629aa007c0c7148e068c25f800f01aa2892007c025001e3bda01dc025004600ec06381510fa242a4629829d004a29ac81c8a5514e629e43d1804505ca10647ba415180760a740a881a3804a162c41b4045948e27ec0cd8a78807706345708045034600ec06387d1004a0b9417f8a47207227ec53c837f0bd222e44458bbb07fa0aaa0d1cae10076031c3e88a47207227ec0cd818d14f1066e3d185e917761e241fe82a911f10636011802482ef1adc3088a910f81036e25f8ca0808b036c01d80c70fa20112092c0c9126103967088566808b043c5dd878911ee2e6c54d8b1b11fa2ebc47c884b16422d6c4a68a4714d6284481c8a5513f609ec1fe8ec1117e13c409580a7008a03943d285ad022233041ce82f30722093c3e440e5929a1ebc0bb846d144a067c1a182ac81b7031c01d810f17761e2447c8b5b01ca1f445358a79142240e43d18124807700944a48367018e00ec17d828d0fa22eec5238a6b14f240e4325403b804a25241b380c701b6003c3e890611776291c5358a79207217a41838bb0801f168c0128949001e00ea06dc0251292031c77b87d114d629e45088a25207203562ed89e2818f009456f80c7004a167406d87810a66133c06a84fa81b71f4406d803314aa27ec26280250b3a3bdc512827d17aa418453c8a6b0bd2204447b8bbb030b290c3c440db818e00cc0128bd50b3a1b940408237034e036c0a8c7d114f229542278a7281b70a3401282fb01020c2c0c581b0818f167401280c7099e14cc27d80db080e09145a48fc881b7031c06d87d1004a167477b8c5b021e133c29984fb07da37e40528a6b02a20a74539878911f22d6c4258f770bc21adc75d41518b3a133c29984fb004a1df406ac16f01a9036e2ce8ec3018f034c0638033004a2f542ce8ef720c20a74629807b021e316c3c488f91146131454740c7818e034e56f8024818f00cc012859d1dee2f5403d87d118b6043c8308a6b14f228445128a5513f617a41c585ad098a2ab47ab8cd11e52104c47b81b70e022e543c4407b804a167441b4033804a167477b8bd508e6186456f8df10472351c57586031339006e25f8b2109de13b46be889f0f5200cc1f9801a80671ea425f8b21113e35f427783030066208c7444037964200dc6be807a816b1c7405a4037897e2c8401b40b58efa2a1a041c5e90d82020a01bc89f09de00dc717408383361852027cc1102a1011e06382ce80770d743dd4025810614e401d804709120dec01286d9016a2c5c18f834103460ccc1d7829f0712013c06d84bf01a6124a06dc7810b160e042c784a90f822af42b590630a4d013e58b8341053e0ccc2f383a7097a338c44c80ab06c100960238539090a036c041837b009e12fc743829f162e0d0424980250309013e29c8e87009d061662a831e81a32d6c0a7404f808e0a7c29c848501b60c8c0238539090a036c62a831f0a5a)) (q (ReplayFast.packedGroup 6 0x97c50a82711dc209ec5148dcb0146048c42b8ef319fa06e4062804501e60f3c052826d05620d14426831a8107003c4aa83ab0e6a138c47c88f71096020c04f814d142a034c096414d84f60db45bf414b84f6306c50a412d89ae012208bc115001104260b78e8304ed02865fd85a68107003c4aa80a10105034e006800f11f2227c42580d3056a0ac409387650a9e16b471540d3814a1504719409f801a212c5ad84e308f209b42f48935013e0f4c0918810814304ac09682b481070b042c3402b82da00aa024c30102de150470d81210426002201dc2710011007e08b81628023003c008829080331c741374011801e00641bd8011003e043c29580a1074d007e007801100320c7c01d851b09b60dec29583a706660d04019801f092500ce13e827b053e306c208401f801a179c0ce8d9f1aae22e427288108023006418f803b0666179c1bd83410a361984008801f021e00cc25d84bd097e02041d34033801a378a00fc00f066619842f383df09161cd401984c30982012404181970606034c0cf801f0afe09b2069c34d0b02224a041cd2f15e50126007800d0e6a122c1ef8033097e12f41d3858f0982130c25d86610bce139c0848d1b0822012430984db157641640b7890f096a17743db814906720d1c13980d3053d012600680a90d9e1b3412984ad103a22840e1885718160b240a580ce8067003433085e7010643cc08f88111caa00cc43e88c70afe22e436780a70e2e2bcc0cb8048802319842f3837b00221d9415182a5165500461bd8765002233942494011801e09ec208837b07be02940088f1d1a4e0e9a00fc4c3073e007c11984f5164e2a2a08fc34d0b0202a45924049809208cc44482f909620fc420b843880330064016c00f0059006600780190045046e0898bd102350066010803b023e1f2c0078f7b1baa14c426d8185001e29dc2f3853112aa23e447e8b5b01062ebc86e84bf098613040ce81970b1e0be43fd801920b212bc220411f9ef6042c3e5800f206e375453b8a590bce020c44c88c717e61f0c3984083801a0aa2031c1510e4100ee041837b068200ec28d8141021e104413d8063063e0504208827b092606740a6811f0ec213946978d2a823f0c7c249819d04f6056c08f852c829b003c291411f801e09ec249819d02b619ec01e853b07be05bc08f85730aee053208fc00f0bd617b41ef827b023e06740b58d3d117223044618a9b165a214c2798e5912e2029419c829f01e63a0c06280d9181600240db85a882d7003436684ad02d5018e249800f0a760d0418f83df00c612ec3b084bf1222163c1a3836b053d018e33d811f033a33940ad85ed0bd6018a0adc00d1c1234aa0a0c00f014300f46fa84da8077020c1bd83a70a5600ea038c34712e20e2c426817a8077020c1bd83a706820c7c01d851b00e2043c208827b0926003c28d837b097a0c7c1ef867b19ca02842f685eb023e018e25686cd0e5a018a08fc19d0d9e0d2c62740a1801e003418f867b06f612f41ef860d12221ed40b44071801e003438e8691074e12f41ef848b0926067433d8025023e029427885131116224444a86b70d9e1b345cd88751576214c0388ec115e624d42bb85ad0ec617b42a7854d0566360c050411f807a1c7425e816f0602386c07880c501ae002406a84ed111622445cd8abb1262358435b807081ab15cc12a403b801a020c1bd83a7097a0d0418f80150a5a0354249867b007605a206ac083074e0d04249800f001a14b4242801506f612f418f83df063219ec06a85730aee190c14f8411002205bc09082a681ab3d5c42489708107003c01685310042290c0d3878911f21f2c007800d10962c845ad8a6f1baa228400789e70ff2252c69e8af3049a24d472c8477044a12b2038c22f05be10ac05c86fd09a23722022c58f09521482019c00d1c4100ae1aa80d2804b003c26d40238f9629ba010c00f0f150036006800f804a2b7c010802b001d008658b800f804a00842ce8bd51dee4184007849306820c7c24d829f033a09f4011840f006638544d488b91186131458d8add10a60e9c6fb8071057e0294572854b05660c4c3e44023965e0092007c02500422cbc0074021804a008c010800f063e0dec1a08bbb0a5a003c2078493090a385445c8add002a1e8c03882bf15ca110c0f68045097a12fc1c083a6808b124c70a88b91352190c7ab82790822011414f4021804a008c010403987460f12010c021063e14b406a837b00720d0201dc2a50fc500e624284bf0926186c0ad402181aa1e94010803913ba27844e7823513ad00e601082c5021e00e44fa8a6916f6290401d8e87143d011e23f800902ce0f0a01dc941034e14c43d28e790bee17d41c5878911f223dc590884b03222c6c54d81311a6a0fe45b38ef319fa09b411981bd008e0c0a01cce8700420b140878c5b007229144fc8a230ad2067425f86790f4a06d447c8b211096228467182631a6a047c1584039858a316c012816f0cf2043c3d28735075617a401c819d031a24dc50c803b0a5200f40518123105e215c7798cfd0372031416680f3108e02945bf884f1576020c30b8437047d048e0ce85e916b6212c0418617188a0ac41fd8345045a4032051c8a31022215c4248cfd135a0ac201dc19d0f4a06d414988f911ee036c4258a9b0a760ac467e803d135900e64f789eb097e) (q (ReplayFast.packedGroup 6 0xec43be871d013e0a5a04ac47f0efa202439280090a7e09c464181cf04ce109c283820701bd020e00883b10a66133c282801906820c7c0c2848b00ca0d1c42b8493033a25c442788491576218476e8935090a020c2088cfd1de631d404a81b902060cac40e80ce810718043be8809070605840048427199609c405c82e317d2037a011c01906820c7c0c280110666008c242849311d222e457b806b1872104c2088c03065e0e9a011c019063e0ccc1108007030a0d04008849300460e9c2628083082206142f38493074e131401c829f013300f412440838bce137c3d98254807309f44b888530389008e2998023053e027c161803b02ce170c1cb80390bb9008e29984cf09260c7c19985e7030a09f41a381e1123e104435b88090105001e00c8341063e0614008847309ae001c242816909260674474803d1186214c57d829f073204b4208827b056202942a0816f05fa03cc0918502800f004426b847300320d0418f8185012602cc14f80070666008c2498971109e2aec69e83ed1861008e38e860103920c7c0c286b70d5e1ab424981ed1c2225c44248861013241b41c580fd082215ac2de8160800f00640c28341053e0d1c13e831f000e247c249400780320c7c2f3818506820a7c03288c7074e1084417827d0f9a0eac2458493033a25c4003884910c206d426384c9004603fc19581bb0a1d03fe0c28341053e0d1c1c282f301fe087a011c971109221840ce86cd0d9e0194417802306de08cc4228099090209ac713425b87263022059c4d7016500e67b4827306a600e20b4c09300210456300877d1f9a096c32c85a90b5e3efc23f8114801b00340b440ed801a2d9a00bc00d002d00de0068036801f003c07641f5801a07d2140c00f0add09fe00782f4811700340454279801a22c213bc00d166104fe007813e84df0034218426d801e4262018c00f0061055e007815684bf00344974255801a190a129c00d186505e60068178849b003c2e0424b801e3752122c00f206d090e0068ed6847f003c2e84239801e158a11bc00f21b908d600783b4845f003470f422d801a3dd2115c00f0ad908a60068bfe844b003c83d4221801e0a4210fc00d09b908260078f14840b003c8564201801e372a0f8c00d1cf107ae006892c83ab00346a741cb801a209a0e2c00d0ecd06d600688108363003445141a7801e25520d1c00d0a9d067e006854c832f003c53e4191801a1f220c6c00f1429061600783de82fb003c4ff4177801e292a0bac00f14ed05ce0078a5882d7003c1bc415b801a0c520a6c00f14dd052e00686a2827700343504129801a1eda089c00f13cd034e0078a2880471b3c1ea4019801e006401140b388e6046c05982b9009902ce059811b1f1e250c1988205053601742308595009902ce2c886db06bd02b63aa8471096e082c7c78b84814714bc4e2409f8a662f442cf816d06aa02842ee409389ae163c70e4083858600ee390874f0ea212d401d40198f96003c00c801113fe29dc4f387f90bce0a4426d87d30fa2020c0518093013e231c47c8fdf151a285481484331ea9027e0078533099e28a44f38a7712aa2d6c42589c11b3e1adc23a83d304f62854404872105ee174c16188b48127003c53b8a59012623e404f4093801e296453b87d101461f4c4f3895516b6212c4e08d9f08ea0f4c3b2852f1fbe23f447b88cb1736024c3e18f148147003c34889e70146215c47c87bf1fbe28542978a8d14b1028e007895516b6212c4e08d9f1a6a311423a834508f1020e00787d309b61fe400c89ff1ef600440418a29014602b44638c1b215902b60078083014628a453e89e714ee25545ad884b13821afc0a583d28147003c83d89e714ee296404988cb11fa027e2978fde8127179c0f34083801e29f453b89e712aa3dec2848a15013e020c46384e90826300a041c27d0bce2d6c4258ce31382367c49f8c4505620f4435f83450126020a04fc00f14fa29dc4aa8a59013e231c09d409f801a09f42f38b5b10963b5c67189c1127e311426486bf068a020e136817d0605006600780230f96003c04f801113fe1fe4007856513ce0a4426d803d00321df426783b1010628a417e80a28107003c29983b1099e1df438e860104fa05bc17e8bef04ee285403a82710106215c4258c4505620ce405283c50dfe13fa041c3b10efa133c13b80750a661c747798cfd036e03142d7804501e6161423180b317a208243584019801e1c74300869109c6296429781b511f223dc4258b9b01a628a407a8f6901061d8c72c82b106720294056801917a2044c37940ad801e04a429789550b5a365c21488150159020e29781b511ee2e6c47e883311f22d6c1f4861701061adc110801903d610d464a40d3801e296429781b511f2212c39a89550c6a09f415880a501a6135c2a0816f05fa3874719850301e616f4091ca9f0815020e0da88f916b60fa430b84750105034e006852f036a23dc5cd8b1b11fa20cc2d684c5125e365c760839d070a23743e482430e35027e3e5809e81473e3c084409f801e174453e800f13fe136c148801113ce1fe42b2809f0c2a0fa445c88c30a522a6c429803d0a5e29647c1877d076237d40b782fd04be28541388ee116fe28a405289a519f9027e007800d13ce255427186bf0d8200f404187890a5214bc52c8f8302de0bf43be83b11bea) (ReplayFast.packedGroup 6 0x5429e85ef0e220bbc03588d10252105c0c8890d071e072c2668028813f167c37c8f690bf61c8471684b5001207fc35740458a66133c0c2834704fa0ccc6fb84fb05322ecc052840708c60abc022884f1092213424280150a7a235c48685ef1eae04ec2a481288093007c02485730f9605f40ba80d304fa19ac03d8173013e05dc25f80cf0a6207c447c85f10be62c8442584ed09de0fe42568d350225027e003801f00921f2c0be80251ed209cc2cf86f902ea006401e8113013e0ce40b78df5078a06341d490530c4e02da04fc11309c6034c04dc27d034e37d40c687bf10ae212c4318253188a0abc63a8193020a026c71140198a663da4139859f0df23da400c845b0bfa1d6465490bb0b962e0428f40978b3e2aa2024c01f0092024e3e5808382ea05cc03dc66b0a5e0f344e24049804a007c00387cb02ea034c02480b902ed0126267853309f60a645d9840708c601140cb8533053205d42af818d0a12044a022c0090bf61b5c868402d8f96034a00fc007005a007c0c280450126078a022c01f06820614003802d0d020a7c13e8347013e0514024857309ae16341bd86f9008a0e9c2958d6b097a029c0548025030a0a7c1a3827d091600c4028848502522434483888f03aa072c43089b900f501160a4818500ca215c3be80450baa1f3c3ac8273091101162548809008a06cc2084049803e00b404f8025000e17e43408039012e059402485bd030a0d0414f806510ae020c5818411096e3bcc0db80dd0e7a15ac2b3810d02b242bc506805c81bb1a040728652813f007c14f8007005a1a0404f858d0df223bc012409f803e00b439281850682019444c8857000e1a042fc803900920e9c04b837b097a14ac04f80090b72104477981b71166104c70882690a21027e25a85bb1606009200fc007005a007c0498024812f1a043b584d108e62b8c2fc876b09a2002c0e689688127024c34085f902de025c04f858903ae052204fc1190b7a0e6458185450ed61e7413a40978d021c9404b86f90e9e1d4425b83d6812f16341aa812101b9024e34085f90efa163c2548bad065a024c08c83990782163438e86d704c9024e34085f9061e039a00fc021005a007c01240499ab211cc26b8541033213f46a0868d017a06a201cc4a90efa14ec01c401f8f96001c00f81730062034c02481770456091413e8197034e1a042fc811317da23e447b8b211096090c6718a9b1736352469a85f71d82024c2b9846d07f2020c278818d014e33f4779832b019606f4179408382de04841808e1b075a020a049c909117e0fe40aa408386021dfc0b781210106177c1c182dd0e8a1dcc13a85668093001c26b84730d0205bc70e819909a61a3409085bd1a8210ac0bf88b2803f1f2c0698007003e0634049817700922fb408940498efa23dc54d8cfd018a14ec022401f8d0217e45d6858f012e0e0c196816701c222a400f403997060c8402240318d02191c36b87f30eb63502016c025009200b41bd8333068200c40038039090a14f42f7849301be0e9c25e803d083a14ac0f3866f119a08b443b827b0a2a10440628052805b009401687cb02e900b6003803100720124079802d0f96027c58c80ce80a70e4c0b783011fae386c07883c303a604f463c40398bf61b5c08d81f708fe00e45d1872109a20e642c48053029103ce01880df8b1e05bc82c853b0bba12dc25a81491f1e11fc71840cf8cd614c43c44031809200c414f802501be0dec1d384bd030a0d0403288990a560ccc20e8515018a11ec4638857068e09f43e387c306f6033c0b7841d0a5606141808493096619bc052863f1ad606dc06a838305b1037e254858f06820a7c0c2806510ae09f406f83330a76346c067c0cf0821037e254858f0716173c20840cf956e124a018c049019e042c3e581a702fa05d40bb8173048a034c136866b0f1223e447e88f71642212c4318ce3175e2e6c6318d490be217cc23d87c701be0d0c23684ad0061037e6a4827d034e31140d7821902b5033e01280490f9605d40bb80d3017319ac298878911ee2a6c01e81130f7e37d40c640b38dae17ec5e38dbc80930124012409f82ea05cc11282e9032d012626b800708e6024c0598049053e06141a08333074e019420e88c7092619bc03584850dae072470e868d0b7a027a024c0070166024c26b87cb02ea05cc069866b0a5e1e2447b8a9b022600f43df8049031902ce01e809309ae11cc09683351de21a3204fc7212181020e0908383078d01c6323895b1a7d00e608d8ba30d5e1ab413282df0416117c1aa81168033133c29b818713224332003c00700320c7c33d8492800f001c012402381ea0eca003c01906820c7c0088221000e008c04183a7098a00e414f8071082200f40b782fd012a3e3c02b8273048e0f144ab847f0e4a12d423887570d6e2f4429681f4812b3da40b782fd1f1e01742c29003030501c600c8221000e008c01c829f0132004201cc01901060e9c26285ad06820c7c0c2848b0022019442b8095082233f406280c905fa124c01c803d00e210a42c2857b0afa017410a8232812b00640c28341063e00442498039007a14b424c854102de0bf47198301017a084c70d8bd100ba108c004408380320d0418f81850022133c29983b10efa020c14f8493033a0254208827b013e121447488c310a60ab419c8108813f)))) (q (q (ReplayFast.packedGroup 6 0x6b437c827301d208ec31281d9214e04040e885a709f22ecc4b685dc8047189403790a68017009400380230f9605d40a681730bce00ac0c68371048a002a015c0070f9605340ba865f0bce008c0b980d3034e0bec0148177048a08ac3c488f911fa23dc590889f11a606c44658b1b173609bc1458421044201cc015800106060cac4438385005a16b413181910e321c3416b844d0206095a016c00702ea05cc2f38421034e0cac00088870456091401683171b260822016c225032e13540f982288057107c03387c31b8500a61b88006804700740a087cb02ea034c0bb80cf00360634141814d02ea179c0bb81a711f223dc5ad81b115363bcc0e1839f105208dc5fb822303410086003858f02de0c1c29d83170bb9007e35b8483026d007600383710049006e150800680330454105806c800f001c110401789520202008c46119ed003e1cc81c90011001e003800f04fe005c0f1400f800e043c00782e5005205bc0088e1b0a820bf401e80fb042602f4392800900ba12d41398e2d0bc6012c490400f804a003c00b83a706660d040c28007021e0b9439a816f0aaa386c00c8153007a006c1bd801f1686019414f839300a608c41e180d7003a0ce4004801501aa04a200fc4bd0a5619bc20e887d1132231c6e18ec10b6e1f0c31f81bf03be10fa00ec00705ca043c0b78e1b0726014c1e180d706aa00243908022803705bc70d854105fa084c07d8009017a12d424f86f9202900660b7800f002e0e9c1a08185000e043c1728011063e150404c829f00ca231c01e82c3065e084c07d803b017a2f4200bc0211486001a007c025000e2a34087400b8cd6022a003c025002e0c44015801f0032002c06d800f000e01c400e818509160d041bd83a708220144242827b0aee16b4295811f00fe006c42b8899122a24c47608dcd019600b42fb823d049e0e440c8402d8aee072c11788a7121a0fe40d18129020e0d2c1dc401b8aee2d0c13c801b069604a200ec0db0f96069c0be8173045605dc0c68113032e09ec2d6867f17da07c447c88fd11ee17d42fb8b211096227c54d8b9b0262047408881251d8205c40aa832b05e6093c0de8391048207bc1284017804a001c00780310056007c00c800b18b6036c00b818509160d04249829f06f60e9c2088485068e0e2c2bb852b0b5a0c242ad811f111e21340ea89b90039005e06d810b0f96069c0be80d302e605dc089818d032e005c5f6402b804a001c007802982de0c0470d802900ee0e6c06b8151078612cc139813d054e05aa014c77f0d0217e4392800904062dbc25a81cd084a1d3c16a86f9015e12ca005c025001e001c00c802b02ce00b42a080750d0200f401488eb0016183c0cc80430bfa116c18640298a821a042fc8aa90052057c2c2402d8d0200b2015c007001e0064015801e805b17e43bf8259064a1dd41138d1080571c94340802b0ed6010c0cc880c80571c9434085f90c9e00ac2538546805715040b78f4712a600a425a830f2251006600c802480531a042fc80970bb90066003800f003e0064014802b0dd6170c03a8681043a1df42fc818f0a763d1c01784090e7a0e0c5e288eb0ca100ae2e181670d0208743be853b005e17741c1819a80530064340821d0efa17e4004863703fa04bc2ac8d1080331a0410e877d0bf2133c00c8725001219440cc8e6c803314cc267877d0d0217e40b385c30bba14847b4809702ba44a2007c02500520ccc1a0848b030a003c188801f000e00641d385ad098a00ac1bd8577083a14ac23d8673113222741f7889f1196067c22184930cde113c0bc8485006e17ec36b81450e421ab2015c019001e001c022803d0091006601483330682003c00f800700320dec25f803300560b4c0d884850bca1b5c62381dd072e00ba015c8c710ae00cc60d841109262adc3378c3906fa121401785fb0dae311c0ee4019800e003c26785330056071c0168533099e071c0158df717660062014c025003e00a4049404982ce026417e81d7012901162a0809902de0bf401e8f8f012a3a0c376827305960022014c00f003e00a41cb802b005f170c0b3853b01b241642ee8163096e04d4140402b8b86059c29980610bba249c4ab4029801e001c3e581750cd600a40bb80cf11fa232c60d81dd040a01e401540298a0a3e0c09f81c7005200b67b48273005900ae390800908fe09c401586f9015900b60b789211d060f1400485a7076d00a62828f830a66071c5d98e9d0033002423f82710e8d003e012800f053e06141a080651132215c13e83330032007c0b3802d074e16b4262841d138a146429480c5005100b60c2806510ae09f40228332801f0094010801902ce01dc00f8007005a09f402487cb02ea05dc335807b03e205cc2f285ef0b86065c36b853b01b2177428f800f157a00bc206404982ce01dc27187cb02ea01ec0b9813f1f06170c40485dd031a167c7b486f904e6044c02485090672065c5db85fb0a3e2af420688fb01d1012603d8173007a026c089401980920a7c012801f06820614032889910ae09f4199801906f602ac1d38045892600f46808df50821006600f8341030a019444c885704fa0ccc00c83a70b5a131420e89c50a3214a4062816f0053124c01e80f9060234042084019800e007c1a0818500ca2454463834704fa0ccc02285730032196c249809f090a) (q (ReplayFast.packedGroup 6 0x14f401b84110926198c61c88c711962d6c46981eb12324404637813b029606541fb81ed00020194443837d0896064203cc00b00520dec199831f0bce00dc20880890926198c0e08079074e12f40d888c70a1d01e60058333063e198c1bd8021090a005461c80d1118d00de028803680bf002c245403f80160612007c00f007e010c08d81f9001d0066300803100be0bdc00c4077872a082c0324007818e001a03ac525000d01ce311800680e30c5c003406f85ce001a036c189000d01ae039800680d3097400340678ac2001a032c401000d018e1ba800680c302c4003405b983e001a02ccfab000d014e5ed800680a30bec003404f86ca001a026c0bb000d012614680068037006c0d24043851e001a01fc359000d00c61a8800680470c1c003400f8292003a005c00b0049003e003828f0236008c268804d001e116409c4023800e046c1068c410c123ab436d83048017088400387cb001600c41838cb3051e0d4415e80e30162100c37580ef007e05bc12e83c31d06008c1cb81dd010500fe003803100160d44147830719660af407180b108061bac077805b057601a42688775007e037c19a403f800e038c2688307051e0d4415e8cb300b60aec03480b1080611541f58c1b04b6084421640318442001c00580310f9609740114031800e002c810830706a21f2c0a68177007a00c401f816f06ea3a0c1e1839703ba05cc02180088063001c005902106a2042c0b7803b1d0603640ee400b80160882017c007051a00c40f44027800e05bc44d805d12f202ec25940138d02004c25b83f48027001c3408ea5006a226c2928fdb0eda2a1a005c01300161f2c0114013804a001c14680130efe002c17280270bf21a040174027800e00a4009800b05ca2a34039828d0efe009c027816f006e042c01e87230f9605340bb81730b5a014c44c8dc31262104c062864f0dfa196402484b3112202ec0588abb00a22f4422e8e2d06b5014e00381770496002c1728a8d02e600dc06d828d009e1c8c03c803d021601cc590804909e222fc0528573160633ec37e8da880a3055c11f8bf6808723e447b8b2117360142009c013004900e63908bd10ea9004e3e5800b0026008e0c682f10225004e00387cb02ea002c172866b051a0dc40b78a8d006e014c0bb8e1b02e60914051844f113222740cb8b5b1642232c089802304c200cc0f4805b007236f43118013041e0ef43a180628073001c1f6840309e202942598f5105a9004e00386230025008e0ba823703b608e2004c00704e209cc01181490012447c5814037800e01cc0b78e1b0046177c2c481491f560232011c5bb0759002e00387cb01a6069c0058221004a00e40b9852f006e010c0cb81130cfe01640c682010506008c2d6837102ee1e2412f88f70bee17d458d8a9b173603b40c881250222093c03e40238506044c33f803d0d0200d40b9852f034e008c0a482450f1223e447b8863048609e454d8b9b001233f47608339019604ca02cc007001608843e580d3004a00e401b86810bf21dfc14682fb005f062c01986f9186a03bc01783dd013a286a01bc007003605cc29781a7029a19dc3c488f911ee2c8454d8037031a0a0c67e80c906e205dc122824b036222fc278842902562aaa01bc00702e614bc0a686770f1223dc5cd88f916420bec01e803700a324c40628049800e0dc40b7817701e202941264037800e05cc297814d0cee1e2447c8b2106e205cc0bb8037049615cc45f4039800e1f2c012822101a6002c546818d00b21a04021821d0072014460f804880731a042fc803880b3014c0a686770f1223dc54d8cfd00af031401e803a80a7001c298837102ed01460038d590d02133c10e8bd90a1a119c67b86248097001c1838541017d012600386810bf234e42868464808b001c17d802f07360f0a017c0070efe1a042fc862b1f562f74201874f0e4600bc3924023800e35647d58681006a017406080850045010e34080350e3a191c69f8dbd1ade1d6c05a86cb0ca50026003830706ea05bc138827302420f0c004815d0b7a03c458180bb112d00de003828d05f601cc58185bd0b7610ba01ac0070bf23ac2017c03505b5002e00580248057001c36b85fb05be1ab4312877509a242bc311400b8f96034c0ba8113005205dc01b87cb00162a34041400b84421f2c06981750016044c0158177005e00de0c687bf10be2404067402f800e002c3e580d3005605dc0ba8073005e005c0f4810b02e6091401b402b800e05d40898473005a06342848197004600ac19a8bda8077001c0b783070a7603e201bc0cf0b1223dc7698b028067001c02c803180ae1492009c00700e60bec581848d08ae128c1c1854700ea00d46104011800e135c00880330df2008c0098623035617fc3128407197e13dc7d58273047607ec01884b5001216f479b40319c5a03dc2ec4023800e11cc26b803300621be4011850101d600da011c007080e10143138022806f001c26b84730c6214040e8806f096e11547254033800e135c239816d06ca03040a18501010a021a018c0070df22ccc2fe87710bfe03ac06185010c4213da008c00709ae11cc2fd8bdb039206242168010805f001c17d805902da163444d8121070500b6003807305f60a342398cc909ae1be40f484070c46123419385008057001c267853316122d2c02d81e906c6) (ReplayFast.packedGroup 5 0x15dc25f80010d6e08d4300871d0a36001c1d3852b0b5a37444458875033e110c35640078016002411a80010e3a1adc00c8089053e00f430084110006007401d800701b206dc2d490bf18850026012803f0016017c00e800906f6000c2bb800d114e146c16284bf063e2a341d385ad0a56124c0d18dd10cf6222c4488b9b157624c46c1814700822074066400d911e00fc005801d06f6000c2bb84bf007a146c6e884f30a5202947194009807e002c02880010efe00741bd80030aee12fc35b82350e3a146c546806b074e1d3c71685ad0a5622fc339888b08262e6c43a86fd056e24c40cf80c508862d4c1ad4003804a00fc0058003074e00dc18f801d092600f433d800900c600c40278059011212dc2c48b030b7a007c01c852d0019000e2c7802302de14ec82c85dd096e052402c827312410006012800b00be00fc0078021002a14f419984850bde0004249801106f615dc25f80170622182c33780690822070413b8c39050a0a1c46388cf16422d0c46987f70252052c09d821b088a1124048800305f20154279883d105210dc10b801b03c9008600b8031000201dc010871f0046011a010c6d70bf6010c35680f500de11fc2298074802f0094005801106f6003c1998493002e0e9c01084850a560602010c03f0016003c00b83a70b5a0004008837b0aee12fc19985fb0dae14ac055841d113219cc44f83ed033e019c03984431ec5005e0058493001e004414f8333151a1044044803d0382001e005803f06f615dc25f816f0a76001c00b85ab0bba416425b8280802f00fc02f838b004605bc01d80c501b23ce40ee885710b209c40d883c9067205ea008c02500960002007c025001e00c401e800900c5003e012800b001e0e9c1998493002e121429e85ef00220dec25e803708220224337827680230004007802d066a004200bc00b0002124c14f800f074e0ccc00b80210e021c8401b85bd01661044044866f083a1d041c583a516060b940384021802e000436b85fb001e00ac356833508b200ba00bc0010dae17ec007802d08e60cd4029806d080a11840338f62801f009406f800b0666124c337803d053e005c20881c10042121461c88cf10be3ce4062803a800300940058333000200a4007800b007e0e9c2d6837b0aee242c18f400f801600a41bd8333063e003c249866300ae121400a814f11722a3457b8c390821015e01880a100ee008c82c84b5008d003e005803f00020ccc18f802906f615dc007800b09260004014837b097e0a7c199831f0bce2a342088089038206c442b80571e71003e74683a68003002c01f805f06660c7c2f3802906f601e40078485002a))) (q (ReplayFast.packedGroup 3 0x12402d80330df2023c0b380448007009401f800b001e002400683a7000e104400e837b000615dc25f831f0b5a146c6e886731116223c20a8b9b10ea24346a58125034604a40628339024e008c0b789210966124c13980a5009a19ec289805d08d20012007c00b001a0e9c00e852b06f5003601f800b063e003400e837b000615dc28d8dd111222aec003888f121a04a419c8493029e1214004803d004624840b7803b00ae09c41e180d907510036005803f000e00741bd80030aee12fc294802302de146c00680a509e6223c4868129067224841e18271007a44140ee400d82de008c7fc4007807e002c00e837b0006) (q (ReplayFast.packedGroup 1 0x9400e800100061a0402d80050002000c34080350bf2008c0b780130e461c9401386eb0a2e12dc07785df0806057c03084b2800b00040018681003a) (ReplayFast.packedGroup 0 0x442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h36 h58 h59 h63 h64 h76 h84 h100 h112 h122 h125 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,Z4063,Z1035,Z1035⟩,Z1724,(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1226 57),Z4163,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨Z590,Z3864,Z590,Z590⟩,(R u76 Z1407 76),(R Z2168 u122 122),Z2806⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1538 63),Z2348,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1073 6),Z4084,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2577⟩,⟨⟨(R u65 Z411 65),Z3724,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R u71 Z1997 71),Z2721⟩,⟨⟨(R Z631 u69 69),Z3897,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,Z2219,Z2836⟩,⟨⟨Z866,Z3986,Z866,Z866⟩,(R Z1582 u127 127),(R u112 Z2369 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3524,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1118 7),Z4116,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1825 36),(R Z2620 u59 59)⟩,⟨⟨Z466,Z3782,Z466,Z466⟩,(R Z1320 u122 122),(R u57 Z2072 57),Z2760⟩,⟨⟨(R u70 Z679 70),Z3925,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,(R u112 (R u76 Z2262 76) 112),Z2891⟩,⟨⟨Z907,Z4006,Z907,Z907⟩,(R Z1635 u128 128),(R u112 Z2413 112),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R u36 Z2650 36)⟩,⟨⟨Z519,Z3827,Z519,Z519⟩,Z1373,Z2112,Z2785⟩,⟨⟨(R u71 Z732 71),(R Z3946 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2315,(R u57 Z2926 57)⟩,⟨⟨Z965,(R Z4043 u84 84),Z965,Z965⟩,(R u65 Z1679 65),(R (R u112 Z2486 112) u128 128),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,(R Z1741 u100 100),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3696,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1234 57),(R u70 Z1950 70),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R Z602 u5 5),Z3874,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,Z2177,(R u63 Z2814 63)⟩,⟨⟨(R u65 Z832 65),Z3970,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1546,(R u112 Z2356 112),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨(R u70 Z1089 70),Z4088,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,Z2586⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,Z1277,(R u71 Z2003 71),Z2736⟩,⟨⟨(R u6 Z650 6),(R Z3906 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1465,Z2223,Z2845⟩,⟨⟨Z878,Z3990,Z878,Z878⟩,(R Z1586 u127 127),Z2380,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3563,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1126 7),Z4120,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1869,Z2627⟩,⟨⟨Z490,Z3787,Z490,Z490⟩,(R Z1344 u59 59),(R u57 Z2080 57),Z2765⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,Z2281,Z2898⟩,⟨⟨Z935,Z4010,Z935,Z935⟩,(R Z1639 u128 128),(R u112 Z2462 112),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3595,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,Z1905,Z2654⟩,⟨⟨(R u76 Z559 76),Z3833,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1377,Z2126,Z2790⟩,⟨⟨(R u76 Z777 76),Z3950,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1522,Z2324,(R u121 Z2936 121)⟩,⟨⟨Z976,Z4048,Z976,Z976⟩,(R u65 Z1685 65),(R u57 Z2493 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1745 u100 100),Z2560⟩,⟨⟨(R u1 Z376 1),Z3712,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2700⟩,⟨⟨Z613,Z3880,Z613,Z613⟩,Z1428,(R Z2191 u59 59),Z2819⟩,⟨⟨Z845,Z3974,Z845,Z845⟩,(R u63 Z1552 63),Z2360,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3510,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1097 70),Z4095,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1797 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u76 Z450 76),Z3754,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1293 u58 58),(R Z2035 u48 48),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),(R u36 Z2237 36),(R Z2857 u127 127)⟩,⟨⟨(R Z894 u84 84),Z3996,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1614,(R u63 Z2396 63),(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3569,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1132,Z4126,Z1132,Z1132⟩,Z1880,Z2642⟩,⟨⟨(R u76 Z501 76),Z3801,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1348 u59 59),(R u121 Z2096 121),Z2776⟩,⟨⟨(R u71 Z717 71),Z3933,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,Z2300,(R Z2907 u128 128)⟩,⟨⟨(R Z945 u84 84),(R Z4033 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1649 1),(R u112 Z2468 112),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3613,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1198,Z4153,Z1198,Z1198⟩,(R u6 Z1920 6),Z2658⟩,⟨⟨(R u76 Z574 76),Z3840,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1384,(R Z2141 u58 58),Z2794⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1528,(R Z2328 u125 125),(R u121 Z2943 121)⟩,⟨⟨Z1013,Z4053,Z1013,Z1013⟩,(R u36 Z1696 36),(R u57 Z2502 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3417,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u36 Z1751 36),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3718,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1258 121),(R u71 Z1988 71),Z2707⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,Z1452,(R Z2196 u59 59),(R u63 Z2824 63)⟩,⟨⟨Z856,(R Z3982 u84 84),Z856,Z856⟩,Z1565,Z2365,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3517,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1103 70),Z4099,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1820 36),(R Z2615 u59 59)⟩,⟨⟨Z457,Z3775,Z457,Z457⟩,Z1307,(R Z2060 u100 100),Z2754⟩,⟨⟨(R u70 Z673 70),Z3918,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R u112 Z2255 112),Z2882⟩,⟨⟨Z900,Z4002,Z900,Z900⟩,Z1621,(R Z2404 u48 48),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1146 71),Z4130,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2646⟩,⟨⟨(R u76 Z507 76),Z3809,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1369,(R u121 Z2104 121),Z2781⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2306,(R Z2911 u128 128)⟩,⟨⟨Z950,(R Z4038 u84 84),Z950,Z950⟩,(R u65 Z1670 65),(R (R u112 Z2482 112) u128 128),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3629,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1216,Z4158,Z1216,Z1216⟩,(R u70 Z1935 70),Z2662⟩,⟨⟨(R u76 Z578 76),Z3859,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1393,Z2161,Z2801⟩,⟨⟨(R u1 Z806 1),Z3960,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,Z2336,(R u121 Z3028 121)⟩,⟨⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u36 Z1704 36),(R u121 Z2516 121),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,Z1725,(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3660,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1229 57),Z4165,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,Z1408,(R Z2169 u122 122),Z2807⟩,⟨⟨(R u65 Z826 65),Z3967,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1540,(R Z2351 u48 48),(R Z3050 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3445,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1076 6),Z4085,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,Z2579⟩,⟨⟨Z417,Z3733,Z417,Z417⟩,Z1271,(R u71 Z1999 71),Z2722⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,Z1459,Z2220,Z2838⟩,⟨⟨Z868,Z3987,Z868,Z868⟩,(R Z1583 u127 127),(R u112 Z2371 112),(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3540,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1120 7),Z4117,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,Z2623⟩,⟨⟨Z472,Z3783,Z472,Z472⟩,(R Z1321 u122 122),(R u57 Z2074 57),Z2761⟩,⟨⟨Z682,Z3926,Z682,Z682⟩,Z1486,(R u76 Z2265 76),Z2892⟩,⟨⟨Z913,Z4007,Z913,Z913⟩,(R Z1636 u128 128),(R u112 Z2415 112),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨Z526,Z3828,Z526,Z526⟩,Z1374,Z2117,Z2786⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,Z1518,Z2317,(R u57 Z2927 57)⟩,⟨⟨Z973,(R Z4044 u84 84),Z973,Z973⟩,(R u65 Z1681 65),(R (R u112 Z2487 112) u128 128),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1045,Z4070,Z1045,Z1045⟩,(R Z1742 u100 100),Z2541⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3707,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1235 57),(R u70 Z1951 70),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R u76 Z1417 76),Z2181,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z834 65),Z3971,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1547 63),(R u112 Z2357 112),Z3086⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3501,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1091 70),Z4091,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1794 u100 100),(R Z2588 u122 122)⟩,⟨⟨(R Z442 u12 12),Z3741,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1283,(R u71 Z2004 71),Z2742⟩,⟨⟨(R u6 Z651 6),Z3907,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1466,(R u36 Z2225 36),(R Z2853 u127 127)⟩,⟨⟨Z880,Z3993,Z880,Z880⟩,Z1587,Z2382,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3564,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1127 7),Z4121,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1874 u5 5),Z2629⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,(R Z1345 u59 59),(R u57 Z2081 57),Z2766⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2287,Z2901⟩,⟨⟨Z937,Z4011,Z937,Z937⟩,Z1640,(R u112 Z2463 112),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3596,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1187,Z4149,Z1187,Z1187⟩,(R u6 Z1912 6),(R u36 Z2655 36)⟩,⟨⟨(R u76 Z565 76),Z3835,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1379,Z2132,Z2791⟩,⟨⟨(R u112 (R u76 Z778 76) 112),Z3951,(R u112 (R u76 Z778 76) 112),(R u112 (R u76 Z778 76) 112)⟩,Z1523,(R Z2325 u125 125),(R u121 Z2937 121)⟩,⟨⟨Z977,Z4049,Z977,Z977⟩,Z1687,(R u57 Z2496 57),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1056 u69 69),Z4074,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3713,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1252 121),(R u7 Z1973 7),Z2703⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,Z1430,(R Z2193 u59 59),(R u63 Z2820 63)⟩,⟨⟨Z847,Z3975,Z847,Z847⟩,Z1561,Z2361,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1099 70),Z4096,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1801 36),(R Z2593 u122 122)⟩,⟨⟨(R u76 Z451 76),Z3756,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1294 u58 58),(R u112 Z2039 112),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R u112 Z2250 112),(R Z2858 u127 127)⟩,⟨⟨(R Z895 u84 84),Z3997,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1615,(R u63 Z2398 63),(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3570,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,Z2643⟩,⟨⟨(R u76 Z503 76),Z3803,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1356,(R u121 Z2098 121),Z2777⟩,⟨⟨(R u71 Z720 71),Z3934,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2301,Z2908⟩,⟨⟨(R Z947 u84 84),(R Z4034 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1650 1),(R u112 Z2470 112),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3617,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1204,Z4154,Z1204,Z1204⟩,(R u6 Z1923 6),(R u36 Z2659 36)⟩,⟨⟨(R u76 Z575 76),Z3841,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1386,(R Z2142 u58 58),Z2796⟩,⟨⟨(R u1 Z795 1),Z3957,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,Z2329,(R u121 Z2944 121)⟩,⟨⟨Z1019,Z4054,Z1019,Z1019⟩,Z1698,(R u57 Z2503 57),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1065 6),Z4080,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u36 Z1752 36),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z399 65),Z3719,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),(R u71 Z1991 71),Z2710⟩,⟨⟨Z625,Z3887,Z625,Z625⟩,Z1453,Z2214,Z2829⟩,⟨⟨Z858,Z3983,Z858,Z858⟩,Z1566,(R u112 Z2366 112),(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3519,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,Z4100,Z1105,Z1105⟩,(R u36 Z1822 36),(R Z2616 u59 59)⟩,⟨⟨(R u76 Z459 76),Z3776,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1317 u122 122),Z2064,Z2755⟩,⟨⟨(R u70 Z674 70),Z3920,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,(R u112 (R u76 Z2256 76) 112),Z2886⟩,⟨⟨Z902,Z4003,Z902,Z902⟩,Z1624,(R u112 Z2409 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3577,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2647⟩,⟨⟨(R u76 Z510 76),Z3817,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1370,(R u121 Z2106 121),Z2782⟩,⟨⟨(R u71 Z727 71),Z3941,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2309,(R u57 Z2923 57)⟩,⟨⟨Z953,(R Z4039 u84 84),Z953,Z953⟩,(R u65 Z1673 65),(R u112 Z2483 112),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3652,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 Z1220 57),Z4159,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1938 70),(R u36 Z2663 36)⟩,⟨⟨(R u76 Z579 76),Z3861,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1402,(R Z2164 u122 122),Z2802⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2337,(R u121 Z3029 121)⟩,⟨⟨Z1031,Z4059,Z1031,Z1031⟩,(R u36 Z1705 36),(R u121 Z2519 121),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z4066,Z1039,Z1039⟩,Z1727,(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3665,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1231 57),(R u70 Z1947 70),Z2678⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,(R u76 Z1411 76),Z2170,(R u63 Z2808 63)⟩,⟨⟨(R u65 Z828 65),Z3968,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u63 Z1541 63),(R Z2353 u48 48),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1077 6),Z4086,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2580⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,Z1272,(R u71 Z2000 71),Z2726⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,Z2221,Z2839⟩,⟨⟨Z870,Z3988,Z870,Z870⟩,(R Z1584 u127 127),Z2372,(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3546,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u7 Z1122 7),Z4118,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1860,Z2625⟩,⟨⟨Z474,Z3784,Z474,Z474⟩,Z1322,(R u57 Z2076 57),Z2762⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,Z1487,(R u112 (R u76 Z2268 76) 112),Z2895⟩,⟨⟨Z916,Z4008,Z916,Z916⟩,(R Z1637 u128 128),Z2421,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3593,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨(R u76 Z556 76),Z3829,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1375,Z2121,Z2787⟩,⟨⟨(R u112 (R u76 Z772 76) 112),Z3948,(R u112 (R u76 Z772 76) 112),(R u112 (R u76 Z772 76) 112)⟩,Z1519,Z2320,(R u57 Z2928 57)⟩,⟨⟨Z974,(R Z4045 u84 84),Z974,Z974⟩,(R u65 Z1682 65),Z2488,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,Z4071,Z1048,Z1048⟩,(R Z1743 u100 100),Z2547⟩,⟨⟨(R u1 Z370 1),Z3708,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),Z1952,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,(R u76 Z1420 76),Z2183,(R u63 Z2817 63)⟩,⟨⟨(R u65 Z835 65),Z3972,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 Z1549 63),(R u112 Z2358 112),Z3087⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3508,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1093 70),Z4092,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1795 u100 100),(R Z2589 u122 122)⟩,⟨⟨(R Z443 u12 12),Z3746,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1291 u58 58),Z2005,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3908,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2226,(R Z2854 u127 127)⟩,⟨⟨Z889,Z3994,Z889,Z889⟩,Z1589,(R u63 Z2394 63),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3566,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1129 7),Z4123,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1875 u5 5),Z2630⟩,⟨⟨(R Z495 u12 12),Z3791,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1346 u59 59),(R u57 Z2083 57),Z2770⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2297,Z2904⟩,⟨⟨Z939,Z4012,Z939,Z939⟩,(R u1 Z1644 1),(R u112 Z2465 112),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3598,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1191,Z4150,Z1191,Z1191⟩,(R u6 Z1915 6),Z2656⟩,⟨⟨(R u76 Z566 76),Z3837,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1380,(R Z2138 u58 58),Z2792⟩,⟨⟨(R u112 Z781 112),Z3952,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1525,(R Z2326 u125 125),(R u121 Z2938 121)⟩,⟨⟨Z1004,Z4050,Z1004,Z1004⟩,Z1693,(R u57 Z2497 57),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1057,Z4075,Z1057,Z1057⟩,(R u36 Z1748 36),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3715,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1255 121),(R u7 Z1976 7),Z2704⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,Z1450,(R Z2194 u59 59),(R u63 Z2821 63)⟩,⟨⟨Z849,Z3976,Z849,Z849⟩,Z1562,Z2362,(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3514,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1100 70),Z4097,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1803 36),Z2594⟩,⟨⟨Z453,Z3757,Z453,Z453⟩,(R Z1295 u58 58),(R u112 Z2045 112),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),Z2252,Z2859⟩,⟨⟨(R Z897 u84 84),Z3998,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1618,(R u63 Z2399 63),Z3178⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3572,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1142 71),Z4128,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,Z2644⟩,⟨⟨(R u76 Z504 76),Z3805,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1358,(R u121 Z2100 121),Z2779⟩,⟨⟨(R u71 Z721 71),Z3935,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2302,(R Z2909 u128 128)⟩,⟨⟨(R Z948 u84 84),(R Z4035 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1659 1),(R u112 Z2472 112),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1210 u84 84),Z4155,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1924 6),Z2660⟩,⟨⟨(R u76 Z576 76),Z3854,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1388,(R Z2143 u58 58),Z2797⟩,⟨⟨(R u1 Z798 1),Z3958,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,Z2334,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z1022,Z4056,Z1022,Z1022⟩,Z1699,(R u57 Z2505 57),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1067 6),Z4081,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u36 Z1754 36),Z2570⟩,⟨⟨(R u65 Z403 65),Z3721,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2716⟩,⟨⟨(R Z627 u69 69),Z3888,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1454,Z2217,Z2833⟩,⟨⟨Z860,Z3984,Z860,Z860⟩,Z1571,(R u112 Z2367 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3521,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1113 7),Z4113,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u36 Z1823 36),(R Z2618 u59 59)⟩,⟨⟨(R u76 Z460 76),Z3778,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1318 u122 122),(R u57 Z2067 57),Z2758⟩,⟨⟨(R u70 Z676 70),Z3921,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,(R u76 Z2259 76),Z2888⟩,⟨⟨Z903,Z4004,Z903,Z903⟩,Z1627,(R u112 Z2410 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3578,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2648⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,Z1371,(R u121 Z2107 121),Z2783⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2311,(R u57 Z2924 57)⟩,⟨⟨Z954,(R Z4041 u84 84),Z954,Z954⟩,(R u65 Z1675 65),(R (R u112 Z2484 112) u128 128),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3653,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 Z1223 57),Z4160,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R u36 Z2666 36)⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,(R u76 Z1404 76),(R Z2166 u122 122),Z2804⟩,⟨⟨Z814,Z3962,Z814,Z814⟩,Z1534,Z2339,(R u121 Z3039 121)⟩,⟨⟨Z1032,Z4060,Z1032,Z1032⟩,(R u36 Z1707 36),(R u121 Z2522 121),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z4067,Z1041,Z1041⟩,Z1736,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1232 57),(R u70 Z1949 70),Z2684⟩,⟨⟨(R Z601 u5 5),Z3873,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u76 Z1413 76),Z2174,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z830 65),Z3969,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,(R Z2355 u48 48),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3479,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1086 70),Z4087,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2583⟩,⟨⟨Z431,Z3737,Z431,Z431⟩,Z1275,(R u71 Z2002 71),Z2729⟩,⟨⟨(R u6 Z641 6),(R Z3905 u84 84),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2222,Z2844⟩,⟨⟨Z876,Z3989,Z876,Z876⟩,(R Z1585 u127 127),Z2374,(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3547,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1124 7),Z4119,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1866,Z2626⟩,⟨⟨Z486,Z3786,Z486,Z486⟩,Z1336,(R u57 Z2078 57),Z2764⟩,⟨⟨(R u7 Z697 7),Z3928,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,Z2276,Z2897⟩,⟨⟨Z921,Z4009,Z921,Z921⟩,(R Z1638 u128 128),(R Z2434 u127 127),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3594,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R Z1902 u69 69),(R u36 Z2653 36)⟩,⟨⟨(R u76 Z557 76),Z3830,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1376,Z2124,Z2788⟩,⟨⟨(R u112 Z775 112),Z3949,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1520,(R Z2323 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z975,(R Z4046 u84 84),Z975,Z975⟩,(R u65 Z1684 65),(R u57 Z2490 57),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4072,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2548⟩,⟨⟨(R u1 Z373 1),Z3710,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1249 121),Z1958,(R (R Z2699 u84 84) u100 100)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,(R Z1423 u84 84),Z2185,Z2818⟩,⟨⟨Z840,Z3973,Z840,Z840⟩,(R u63 Z1550 63),(R u112 Z2359 112),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1095 70),Z4093,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1796 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u76 Z448 76),Z3749,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1292 u58 58),Z2011,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3910,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R u36 Z2231 36),(R Z2856 u127 127)⟩,⟨⟨(R Z892 u84 84),Z3995,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1608,Z2395,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3568,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1879,Z2641⟩,⟨⟨(R Z496 u12 12),Z3792,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1347 u59 59),(R u121 Z2093 121),Z2771⟩,⟨⟨(R u71 Z714 71),Z3932,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1505,Z2299,(R Z2906 u128 128)⟩,⟨⟨Z942,(R Z4032 u84 84),Z942,Z942⟩,(R u1 Z1647 1),(R u112 Z2466 112),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,(R u6 Z1918 6),(R u36 Z2657 36)⟩,⟨⟨(R u76 Z569 76),Z3839,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1382,(R Z2140 u58 58),Z2793⟩,⟨⟨(R u112 (R u76 Z784 76) 112),Z3953,(R u112 (R u76 Z784 76) 112),(R u112 (R u76 Z784 76) 112)⟩,Z1526,(R Z2327 u125 125),(R u121 Z2942 121)⟩,⟨⟨Z1008,Z4052,Z1008,Z1008⟩,(R u36 Z1695 36),(R u57 Z2499 57),Z3328⟩⟩⟩,⟨⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨(R u6 Z1060 6),Z4077,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1749 36),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3716,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1257 121),(R u7 Z1977 7),Z2706⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,Z1451,(R Z2195 u59 59),(R u63 Z2823 63)⟩,⟨⟨Z854,(R Z3981 u84 84),Z854,Z854⟩,Z1563,Z2363,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1102 70),Z4098,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1814 36),Z2607⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,Z1296,(R u112 Z2051 112),Z2753⟩,⟨⟨(R u70 Z670 70),Z3917,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),(R u76 Z2253 76),(R u64 Z2874 64)⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,Z1619,(R u63 Z2401 63),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1144 71),Z4129,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2645⟩,⟨⟨(R u76 Z506 76),Z3806,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1366,(R u121 Z2102 121),Z2780⟩,⟨⟨(R u71 Z723 71),Z3936,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,Z2304,(R Z2910 u128 128)⟩,⟨⟨(R Z949 u84 84),(R Z4037 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1661,(R u112 Z2476 112),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3627,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1212 u84 84),Z4156,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u6 Z1925 6),(R u36 Z2661 36)⟩,⟨⟨(R u76 Z577 76),Z3858,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1390,Z2158,Z2800⟩,⟨⟨(R u1 Z804 1),Z3959,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,Z2335,(R u121 Z3027 121)⟩,⟨⟨(R Z1025 u5 5),Z4057,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R u57 Z2506 57),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1071 6),Z4083,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2571⟩,⟨⟨(R u65 Z405 65),Z3722,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1263,(R u71 Z1994 71),Z2719⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,Z2218,Z2835⟩,⟨⟨Z863,Z3985,Z863,Z863⟩,Z1572,(R u112 Z2368 112),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3522,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1116 7),Z4114,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1824 36),(R Z2619 u59 59)⟩,⟨⟨(R u76 Z463 76),Z3780,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1319 u122 122),(R u57 Z2070 57),Z2759⟩,⟨⟨(R u70 Z677 70),Z3922,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,(R u112 Z2261 112),Z2889⟩,⟨⟨Z905,Z4005,Z905,Z905⟩,Z1634,(R u112 Z2412 112),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3579,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2649⟩,⟨⟨Z516,Z3823,Z516,Z516⟩,Z1372,(R u121 Z2109 121),Z2784⟩,⟨⟨(R u71 Z730 71),(R Z3945 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2313,(R u57 Z2925 57)⟩,⟨⟨Z959,(R Z4042 u84 84),Z959,Z959⟩,(R u65 Z1676 65),(R (R u112 Z2485 112) u128 128),(R u64 (R Z3290 u48 48) 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1225 57),Z4162,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R u36 Z2667 36)⟩,⟨⟨Z583,Z3863,Z583,Z583⟩,Z1405,(R Z2167 u122 122),Z2805⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,Z2346,(R u121 Z3040 121)⟩,⟨⟨Z1034,Z4061,Z1034,Z1034⟩,Z1710,(R u121 Z2523 121),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
