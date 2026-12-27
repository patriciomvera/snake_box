import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 14228267092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111747322053) (lf 1843297)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 128655075131446) (lf 12684992677) (lf 12684992677)) (lf 128656686547147) (lf 131407143526567)) (node (node (lf 118207768879251) (lf 3408225) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091751) (lf 119311307530389) (lf 15906726093)) (node (node (lf 1302559) (lf 14227767301) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 999920078253801626) (lf 206716307046456))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 17046839422) (lf 26940786663433) (lf 26940786663433)) (lf 56630151012419) (lf 123709890961617)) (node (node (lf 12013707411) (lf 3244351) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 10330428900450345598996) (lf 3391851) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825655833) (lf 188022327394326) (lf 61030076833871)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 121510733455565) (lf 1040443))) (node (node (node (lf 7379454313395251101828) (lf 3375385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 100066832859176) (lf 128105521225897) (lf 128105521225897)) (lf 44535120453641) (lf 57731139018789)) (node (node (lf 46732801187861) (lf 3260743) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 126458199326806) (lf 12148170899) (lf 12148170899)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 136904298930391) (lf 131407411994831)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 69825498701915) (lf 8523735103))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102266259734699) (lf 117659824472116) (lf 102266259734699) (lf 102266259734699)) (lf 128107132035269) (lf 1044961022799544484)) (node (node (lf 7822230220957683957892) (lf 3473749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 128658162139236) (lf 103916265447573) (lf 103916265447573)) (lf 15101206729) (lf 130307900334251)) (node (node (lf 6241394717) (lf 139269) (lf 6241394717) (lf 6241394717)) (lf 105016045559987) (lf 8265118743802991411352) (lf 17248919761)) (node (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969377509408) (lf 123710025162959) (lf 17249067257)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 954875284611965060) (lf 53332555735073)) (node (node (lf 270353) (lf 3424565) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 6241787981) (lf 8781695141208057757862)) (node (node (lf 100615985488019) (lf 3375461) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 119311307415701) (lf 130307900350637)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 4094074909) (lf 53332555817045) (lf 141303956185305))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 102264782405656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 98531217785703672605851654) (lf 141302345441441)) (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 1695823) (lf 136904835916005)) (node (node (lf 88520954929301) (lf 3342701) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 122610110881943) (lf 13503516619794991923246)) (node (node (lf 53328528793625) (lf 1187975) (lf 53328528793625) (lf 53328528793625)) (lf 4228309023) (lf 14832853149) (lf 1702429935492874298))) (node (node (node (lf 368669) (lf 3490073) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 117659019165736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12101424440460528091144) (lf 1603338648727093284)) (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (node (lf 837769598330101906) (lf 123159932829786) (lf 837769598330101906) (lf 837769598330101906)) (lf 14966972615) (lf 16712016041)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 136903762043033) (lf 140203773452495)) (node (node (lf 29139809902627) (lf 14362402902) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196298414) (lf 53332690001951) (lf 141304358887647))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 47830433718291) (lf 3408215) (lf 47830433718291) (lf 47830433718291)) (node (lf 846777897163571348) (lf 136354877866086) (lf 846777897163571348) (lf 846777897163571348)) (lf 14295916691) (lf 129207851638955)) (node (node (lf 85837127663781805736280084) (lf 10200743941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399648923) (lf 1794139) (lf 1153052362330144976)) (node (node (lf 1026919682362613892) (lf 10201735192) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1450199766641705027) (lf 140202833862815) (lf 17249018081)))) (node (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 819750800968704134) (lf 15302008932) (lf 819750800968704134) (lf 819750800968704134)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 1319057) (lf 3359031) (lf 1319057) (lf 1319057)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (lf 7315628109) (lf 1908841)) (node (node (lf 7895918115861830975622) (lf 3506533) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552431766) (lf 990910679573217428) (lf 15906676941)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 12685107381) (lf 51133398294557) (lf 140754200363224))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 119856968712216) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 3288719401) (lf 125358553464916) (lf 3288719401) (lf 3288719401)) (lf 7449747535) (lf 15638257865)) (node (node (lf 119309428007063) (lf 3342703) (lf 119309428007063) (lf 119309428007063)) (lf 31339638497305) (lf 972895731106496662) (lf 16040943823)) (node (node (lf 6509830173) (lf 11275395112) (lf 6509830173) (lf 6509830173)) (lf 69823216705591) (lf 15101305037) (lf 15906611389))) (node (node (node (lf 1417361) (lf 3490077) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 114912455614661) (lf 128108474425541)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387141674337476628) (lf 136354072559706) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 53331750412361) (lf 1925227)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 136903762026697) (lf 17248936173)) (node (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 4228358193) (lf 69825364451415) (lf 140754603065566))) (node (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 102266795671606) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443753096) (lf 1612345848116068390)) (node (node (lf 30238650327059) (lf 3539287) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (lf 981902380739747986) (lf 1062978719843958954)) (node (node (lf 14832345243) (lf 12080021509) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 122610379350171) (lf 1153052362061512880)) (node (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 46734412128323) (lf 140202699612367) (lf 3187075)))) (node (node (node (node (lf 1122437) (lf 3195149) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 1543675923) (lf 3506487) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 15906480331) (lf 66527500755017)) (node (node (lf 18143619768341) (lf 3424615) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813353) (lf 1761367) (lf 15906676941)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 12685058205) (lf 12839352759550854397980) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3162391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222823) (lf 128653061865496) (lf 101716705222823) (lf 101716705222823)) (lf 1035945575865442438) (lf 15772459235)) (node (node (lf 46732801122323) (lf 3260741) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686313) (lf 139652204838996) (lf 11879686313) (lf 11879686313)) (lf 7449862223) (lf 128108608430249)) (node (node (lf 7969714099905612644488) (lf 3408249) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639529) (lf 119311441764553) (lf 16040911023)) (node (node (lf 725166411895472272) (lf 12214919222) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911309487) (lf 8265136760400524181660) (lf 15839494332))) (node (node (node (lf 1679493) (lf 3277089) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740197) (lf 128657893703776) (lf 101716973740197) (lf 101716973740197)) (lf 14027448521) (lf 131407546245347)) (node (node (lf 837756402579759250) (lf 57349) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628641944) (lf 123709622395033) (lf 16040927441)) (node (node (lf 88253503491431971867082756) (lf 15436144742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806195463340117327904) (lf 105785658223678075989245982) (lf 140203706269886))) (node (node (node (lf 1433735) (lf 3195179) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 119858981978166) (lf 15906218155) (lf 15906218155)) (lf 129206509478091) (lf 128108608643239)) (node (node (lf 84022336846697872777953286) (lf 3342685) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396146674501730326) (lf 186923151433748) (lf 59930565189677)) (node (node (lf 12684861589) (lf 12482723845) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 122610245066955) (lf 1728691)) (node (node (lf 30239724199971) (lf 12483436602) (lf 30239724199971) (lf 30239724199971)) (lf 55530505183301) (lf 8265145767599913156766) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 14362001425) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125907840344261) (lf 53332690051153)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 136351656640566) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 3440993) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091735) (lf 117112149942421) (lf 15906726061)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 990912328639266970) (lf 25233924152))) (node (node (node (lf 73735) (lf 3162383) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 92369177608216) (lf 57727649128487) (lf 57727649128487)) (lf 56630687883331) (lf 141302345474265)) (node (node (lf 14161191059) (lf 3309887) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (lf 15906480325) (lf 57731139051561)) (node (node (lf 10330428896601853558792) (lf 3178861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639543) (lf 1540282755446259734) (lf 61030076833839)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 14832853205) (lf 876635))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 128105521160329) (lf 102265856147496) (lf 128105521160329) (lf 128105521160329)) (lf 44535120437257) (lf 59930162274341)) (node (node (lf 83417800140907063963435012) (lf 3342663) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 128657222615126) (lf 12550856883) (lf 12550856883)) (lf 13893198023) (lf 136904835899561)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 123709622509721) (lf 131407411994799)) (node (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (lf 140200551833775) (lf 53332690034719) (lf 8523604031))) (node (node (node (lf 253969) (lf 3162407) (lf 253969) (lf 253969)) (node (lf 128654538801323) (lf 119858847760436) (lf 128654538801323) (lf 128654538801323)) (lf 128107668906181) (lf 1062975421309026468)) (node (node (lf 7822230220957885309060) (lf 3490133) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 8265082710607389065360) (lf 131407411962059)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 9150593986187843240088) (lf 17248919729)) (node (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 1441184869865881632) (lf 140202833862871) (lf 141304358969569)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 15033171985) (lf 127005338443943) (lf 127005338443943)) (lf 1026932878649892996) (lf 1585320401457348688)) (node (node (lf 401425) (lf 3473717) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 117660227125306) (lf 3288719399) (lf 3288719399)) (lf 7315529805) (lf 1044962122311188646)) (node (node (lf 118209782145171) (lf 3391845) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530086) (lf 121510330671253) (lf 15906726093)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 11658617006051033448476) (lf 53332555817037) (lf 141303956185273))) (node (node (node (lf 1122439) (lf 3293455) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 109961363914776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 98531217821735768159698950) (lf 9445746397716005191888)) (node (node (lf 12013756563) (lf 3440961) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 5436465227) (lf 128108608659657)) (node (node (lf 101715094462613) (lf 3211631) (lf 101715094462613) (lf 101715094462613)) (lf 3825639465) (lf 122609976533143) (lf 13503584176538449985582)) (node (node (lf 6509830175) (lf 10200743943) (lf 6509830175) (lf 6509830175)) (lf 8523341879) (lf 123709890928845) (lf 17248919773))) (node (node (node (lf 630813) (lf 3522841) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12101532526851584983048) (lf 1603340847750348836)) (node (node (lf 99516071190675) (lf 3457353) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 16040714439) (lf 15638012073)) (node (node (lf 102814874558611) (lf 3309947) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 123709622493385) (lf 140203773452463)) (node (node (lf 55528088969251) (lf 14630469639) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196298398) (lf 69825498701903) (lf 141304358887615))) (node (node (node (lf 647199) (lf 3375401) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 128654940913716) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 1612349146718330950)) (node (node (lf 30238650343447) (lf 3424599) (lf 30238650343447) (lf 30238650343447)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (lf 14698602707) (lf 1071986469458690250)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 12765570287955624935450) (lf 1153052362330144944)) (node (node (lf 1026919682631049348) (lf 11274616849) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1613893) (lf 122610245099727) (lf 2105569)))) (node (node (node (node (lf 172037) (lf 3260681) (lf 172037) (lf 172037)) (node (lf 1035923583082487942) (lf 15435874321) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 1450129) (lf 3408183) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (lf 14027432139) (lf 66527500755045)) (node (node (lf 7896026205551489900678) (lf 3539301) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855784546461073558) (lf 972894631594852500) (lf 15906676909)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 12685107373) (lf 53332555767885) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (lf 127008023109831) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 3391811) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703017) (lf 126458065109076) (lf 3288703017) (lf 3288703017)) (lf 5302214727) (lf 15638257833)) (node (node (lf 119309428007061) (lf 3482023) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119913) (lf 999917878962077846) (lf 16040943791)) (node (node (lf 6509830169) (lf 12080021511) (lf 6509830169) (lf 6509830169)) (lf 69823216672815) (lf 15101304989) (lf 17181802716))) (node (node (node (lf 1679505) (lf 3178785) (lf 1679505) (lf 1679505)) (node (lf 25841543503907) (lf 128654135607336) (lf 25841543503907) (lf 25841543503907)) (lf 119310502125765) (lf 128108474425509)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112755220) (lf 139652607492186) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 53331750395977) (lf 7449976939)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 833265998702641304) (lf 119311307448473) (lf 16040960209)) (node (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 4228358177) (lf 52232909938719) (lf 140754603065534))) (node (node (node (lf 1433745) (lf 3506473) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 109963377180726) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 47830836371475) (lf 3391835) (lf 47830836371475) (lf 47830836371475)) (lf 34638307581975) (lf 1744981) (lf 1071985919098699946)) (node (node (lf 10805813397) (lf 12080685108) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 121510733439179) (lf 1153051262549885104)) (node (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 55530505150531) (lf 140202699612319) (lf 3195139)))) (node (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 1234000593027235859) (lf 3522871) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (lf 14027432133) (lf 66527500754985)) (node (node (lf 13745439023113) (lf 3457383) (lf 13745439023113) (lf 13745439023113)) (lf 31339772813337) (lf 52232641372183) (lf 15906676909)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 851282596235411612) (lf 123709890978005) (lf 1153058409375531192))) (node (node (node (lf 110512261243017) (lf 3211543) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 136349643374616) (lf 97318121824393) (lf 97318121824393)) (lf 1646665) (lf 15772475619)) (node (node (lf 29139004497941) (lf 3162439) (lf 29139004497941) (lf 29139004497941)) (node (lf 797232803100295312) (lf 119861129461846) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027448523) (lf 16712016101)) (node (node (lf 7969822190145161576596) (lf 3424633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639513) (lf 136903762043093) (lf 17114718415)) (node (node (lf 1008894837821505680) (lf 12482723847) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309471) (lf 1826911) (lf 140753327849660))) (node (node (node (lf 1417373) (lf 3359011) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 136354475212896) (lf 103915996995733) (lf 103915996995733)) (lf 15101206735) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 1105925) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424494424216) (lf 136904298930329) (lf 17248936113)) (node (node (lf 88255274378863047984037892) (lf 15704342535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969646010416) (lf 123710025195735) (lf 17249067257))) (node (node (node (lf 1695879) (lf 3178801) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 123157516910646) (lf 11879686309) (lf 11879686309)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 84023517438318590189256710) (lf 3277151) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579666835849238) (lf 186922681532436) (lf 1639370194860736556)) (node (node (lf 14832345237) (lf 12483338298) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 122610245001371) (lf 15168323762)) (node (node (lf 56628003266595) (lf 13422362641) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 9371954918371161129118) (lf 3285391))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 14362484822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 125908377215173) (lf 53332690051105)) (node (node (lf 1187857) (lf 3375413) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (lf 7315497035) (lf 1071984270166999238)) (node (node (lf 118208171548823) (lf 3490145) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841255) (lf 121510599237829) (lf 15906726117)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 999919527894007962) (lf 206716307046456))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 98966247473176) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 123709890961569)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 15906611405) (lf 66527500509225)) (node (node (lf 10330428900450345598984) (lf 3195245) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772715033) (lf 122610110882003) (lf 69826438291535)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 8523341883) (lf 121510733455517) (lf 876603))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 109962437656616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 57729796874249) (lf 1603340847951945796)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 136353804124246) (lf 12282388627) (lf 12282388627)) (lf 14966972619) (lf 128108474212521)) (node (node (lf 10404224882845128286226) (lf 3162491) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 136903762043081) (lf 140203773485263)) (node (node (lf 1306066984232058915) (lf 14228185172) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551833759) (lf 53332690001999) (lf 69826438225983))) (node (node (node (lf 385041) (lf 3211559) (lf 385041) (lf 385041)) (node (lf 128655344107691) (lf 123157382692916) (lf 128655344107691) (lf 128655344107691)) (lf 119311039013001) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3539285) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 139653278580836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14430150867) (lf 131407411962027)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 9150593986187843141784) (lf 17248886993)) (node (node (lf 810742502202318980) (lf 17046757502) (lf 810742502202318980) (lf 810742502202318980)) (lf 4765294659) (lf 123710025162911) (lf 17249067233)))) (node (node (node (node (lf 9798992004) (lf 3178761) (lf 9798992004) (lf 9798992004)) (node (lf 127005875314855) (lf 15033573472) (lf 127005875314855) (lf 127005875314855)) (lf 1026937276696404100) (lf 12986944728738600452128)) (node (node (lf 663569) (lf 3506485) (lf 663569) (lf 663569)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3424613) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530070) (lf 990910679573217476) (lf 15906726061)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 53332555816989) (lf 141303956054201))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 116558433779736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 8302034753247350751392)) (node (node (lf 14161240211) (lf 3506497) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465223) (lf 128108608659625)) (node (node (lf 101715631349911) (lf 3285391) (lf 101715631349911) (lf 101715631349911)) (lf 3825639449) (lf 999917878962176198) (lf 16040943847)) (node (node (lf 2214830105) (lf 10201653272) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 15101305045) (lf 17248919741))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 123156577386536) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12101532530700077023240) (lf 13134568226422339960868)) (node (node (lf 117108257235091) (lf 3490121) (lf 117108257235091) (lf 117108257235091)) (node (lf 33538661720085) (lf 126458467762266) (lf 33538661720085) (lf 33538661720085)) (lf 16040845519) (lf 136904835670185)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 136904298930389) (lf 9372022478413690945710)) (node (node (lf 29140078338083) (lf 14630838362) (lf 29140078338083) (lf 29140078338083)) (lf 1144019321196232862) (lf 69825498701855) (lf 141304358756543))) (node (node (node (lf 647215) (lf 3408169) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 136351522422836) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 1612349146718330918)) (node (node (lf 47830836387863) (lf 3473751) (lf 47830836387863) (lf 47830836387863)) (node (lf 846776247694688404) (lf 136355146301546) (lf 846776247694688404) (lf 846776247694688404)) (lf 14430134419) (lf 1071986469458690218)) (node (node (lf 10537361557) (lf 11274616837) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 122610379350227) (lf 1071986469257216176)) (node (node (lf 1368103) (lf 11275477032) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 140202699612375) (lf 17249018081)))) (node (node (node (node (lf 303109) (lf 3326217) (lf 303109) (lf 303109)) (node (lf 1035927981128999046) (lf 15436226662) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 47833655337027) (lf 1585320401323032608)) (node (node (lf 1712273) (lf 3424567) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (lf 13758980293) (lf 57731273498697)) (node (node (lf 7896026205551422750854) (lf 3359079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1515577) (lf 990909030104334484) (lf 1941709)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 12685107357) (lf 53332555767837) (lf 140754200232120))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 125354526933016) (lf 92919941079177) (lf 92919941079177)) (lf 963883583378350214) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 3490115) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215841098488869093392) (lf 128657088397396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 119309428072601) (lf 3252619) (lf 119309428072601) (lf 119309428072601)) (lf 66524279119897) (lf 999917328870719638) (lf 17114718439)) (node (node (lf 87046200935750735069642768) (lf 12080701492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672799) (lf 14832804045) (lf 17181802684))) (node (node (node (lf 1286277) (lf 3211553) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128106595147973) (lf 130307497681093)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12396576851988690042896) (lf 61030211084363)) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628740264) (lf 136903762026649) (lf 16040960177)) (node (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (lf 4228259873) (lf 69825364418639) (lf 140754602934462))) (node (node (node (lf 1695889) (lf 3522857) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 1612349146650951718)) (node (node (lf 47832446984211) (lf 3195229) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973103861798) (lf 51132995510293) (lf 1941613)) (node (node (lf 12684894365) (lf 12214255621) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 121510733439131) (lf 1859795)) (node (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 140202699579599) (lf 3219847)))) (node (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 56630687899719) (lf 141302345490649)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 117661166649416) (lf 12819243183) (lf 12819243183)) (lf 14832771277) (lf 57731273269289)) (node (node (lf 18143619768329) (lf 3506535) (lf 18143619768329) (lf 18143619768329)) (lf 66524279136309) (lf 188022797295686) (lf 1957999)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 123709890977997) (lf 1040491))) (node (node (node (lf 6198790635083801870468) (lf 3227927) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 44535120453701) (lf 128658297356515)) (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (lf 14027448519) (lf 15638241481)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 119311441764505) (lf 17114718383)) (node (node (lf 1008894837821472912) (lf 12483354682) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866551) (lf 53332690034775) (lf 2089087))) (node (node (node (lf 1679517) (lf 3391779) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 109963242962996) (lf 129205167038635) (lf 129205167038635)) (lf 128107668906183) (lf 1062977070778040516)) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 139653010145376) (lf 99517816152213) (lf 99517816152213)) (lf 14027432137) (lf 131407546245291)) (node (node (lf 981886983952629915) (lf 1089543) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 136903761928345) (lf 17248919785)) (node (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969646010400) (lf 140202833862875) (lf 2105599))) (node (node (node (lf 1433759) (lf 3211569) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 125356540198966) (lf 12685025453) (lf 12685025453)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 84023517546408279781031942) (lf 3318163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091763) (lf 1531274456545656852) (lf 15906726117)) (node (node (lf 14832607389) (lf 13422362629) (lf 14832607389) (lf 14832607389)) (lf 4094124085) (lf 999920078253867210) (lf 2039929)) (node (node (lf 56628540137507) (lf 13422960712) (lf 56628540137507) (lf 56628540137507)) (lf 55531042086981) (lf 9371954918370892693662) (lf 3326211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 139273) (lf 3391797) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448837) (lf 1071984270166999206)) (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 121510599237781) (lf 130307900350669)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 4094074925) (lf 1810525) (lf 206716307046456))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 100065759117336) (lf 57727649128457) (lf 57727649128457)) (lf 98530627489893313900199942) (lf 141302345474209)) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 8707854109071898132676) (lf 15638257893)) (node (node (lf 10330428900450345582600) (lf 3309933) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136297) (lf 122610110881991) (lf 69826438291503)) (node (node (lf 2214846489) (lf 1105937) (lf 2214846489) (lf 2214846489)) (lf 4228309039) (lf 14832853197) (lf 745531))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101532530700077023300) (lf 1603340847951945764)) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (lf 16040714443) (lf 16712016073)) (node (node (lf 10404369013426501156891) (lf 3187075) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297257) (lf 119311441666201) (lf 140203773485231)) (node (node (lf 1351717) (lf 14362001415) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 69825498701911) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3227943) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 30238247673875) (lf 3359063) (lf 30238247673875) (lf 30238247673875)) (node (lf 846777897163571364) (lf 128658296356966) (lf 846777897163571364) (lf 846777897163571364)) (lf 14698586323) (lf 131407411765419)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 103916399648939) (lf 9150593986187708924056) (lf 17248886961)) (node (node (lf 1026915284316102788) (lf 10200743953) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5033746499) (lf 140202833862863) (lf 2105593)))) (node (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 15301640209) (lf 127005875364007) (lf 127005875364007)) (lf 1026937276964839556) (lf 1585320401457348640)) (node (node (lf 1187977) (lf 3522869) (lf 1187977) (lf 1187977)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (lf 7315497029) (lf 1071983720075411622)) (node (node (lf 6715326495144419672198) (lf 3457381) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828762948696850582) (lf 8117540287063797563540) (lf 1941733)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 51133398294605) (lf 136904835801273))) (node (node (node (lf 1368199) (lf 3522835) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 117657945423896) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 9445746397716005191840)) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 16712016103)) (node (node (lf 119307817394327) (lf 3309935) (lf 119307817394327) (lf 119307817394327)) (lf 8120639541) (lf 999917878962176150) (lf 17114718443)) (node (node (lf 53328528777241) (lf 11274616839) (lf 53328528777241) (lf 53328528777241)) (lf 8523341855) (lf 123709890928797) (lf 17248788669))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077006856) (lf 130307766132963)) (node (node (lf 99516339626131) (lf 3539273) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387141674337476644) (lf 128657491050586) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 123709622493337) (lf 16040960233)) (node (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 1144019320927797406) (lf 52232909938767) (lf 140203773386943))) (node (node (node (lf 9961593105864873607174) (lf 3424553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 139650057355316) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 13208364209916567142438)) (node (node (lf 47832447000599) (lf 3490135) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 139653681234026) (lf 846777897163456660) (lf 846777897163456660)) (lf 14698569875) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 11275378728) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 122610379350219) (lf 1153052362329948336)) (node (node (lf 30239321546787) (lf 12080021521) (lf 30239321546787) (lf 30239321546787)) (lf 55530236715075) (lf 122610245099679) (lf 3162371)))) (node (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 1035927981531652230) (lf 15704342545) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56629748359235) (lf 123710025212121)) (node (node (lf 1204243) (lf 3473719) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 14832738507) (lf 57731273498665)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 3825655861) (lf 990910679573102740) (lf 1941677)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 12685058221) (lf 12839366271999406604316) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 126454038577176) (lf 128104447402149) (lf 128104447402149)) (lf 1035941177416278150) (lf 15504023779)) (node (node (lf 46731190509587) (lf 3178821) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702697) (lf 136353669906516) (lf 11879702697) (lf 11879702697)) (lf 7449731143) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 123709622509781) (lf 16040911055)) (node (node (lf 123705863954585) (lf 12214255623) (lf 123705863954585) (lf 123705863954585)) (lf 96114251522628260181950494) (lf 14832803997) (lf 17181671612))) (node (node (node (lf 1417349) (lf 3244321) (lf 1417349) (lf 1417349)) (node (lf 10994736881380318609451) (lf 139649252048936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447603) (lf 126458870415456) (lf 103916265447603) (lf 103916265447603)) (lf 12396644407632502292496) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628740248) (lf 136904298930377) (lf 17248936169)) (node (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 4094042145) (lf 69825364418591) (lf 1153061708313116862))) (node (node (node (lf 1302663) (lf 3162411) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 117659958689846) (lf 12684992683) (lf 12684992683)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973103861782) (lf 186923151433796) (lf 59930565189709)) (node (node (lf 14832378013) (lf 12214902838) (lf 14832378013) (lf 14832378013)) (lf 846779546229620890) (lf 121510733373595) (lf 1859763)) (node (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 140202699579551) (lf 3227907)))) (node (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 57727112241189) (lf 17046683665) (lf 57727112241189) (lf 57727112241189)) (lf 47834057990211) (lf 123710025179297)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 119860189937736) (lf 16040468655) (lf 16040468655)) (lf 15906513101) (lf 66527500738633)) (node (node (lf 10330320810210796666888) (lf 3539303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3825655849) (lf 188022797295638) (lf 69826438324327)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 4228341815) (lf 15101305051) (lf 1040475))) (node (node (node (lf 7379382255801213173892) (lf 3277079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 98967321215016) (lf 101716705222821) (lf 101716705222821)) (lf 40136939708425) (lf 1876069)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (lf 14966989007) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 123709622509769) (lf 140203773485287)) (node (node (lf 1008894837687255184) (lf 13422362631) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 140200551866543) (lf 53332690034767) (lf 8523735135))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 116560312827956) (lf 129205167055019) (lf 129205167055019)) (lf 119311039013061) (lf 1062977070778040484)) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447589) (lf 126459138850916) (lf 103916265447589) (lf 103916265447589)) (lf 15101206733) (lf 130307900334283)) (node (node (lf 2214830101) (lf 1106053) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 9150593986187843240136) (lf 15906709713)) (node (node (lf 125905692598437) (lf 16643981319) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969645944864) (lf 123710025195679) (lf 17249067233))) (node (node (node (lf 1695903) (lf 3244337) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 126456051843126) (lf 15906250925) (lf 15906250925)) (lf 119860593524939) (lf 131407143526599)) (node (node (lf 100615582834835) (lf 3375457) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 119311307530437) (lf 1941739)) (node (node (lf 8117414157133615939732) (lf 13422862408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124077) (lf 999920078253867162) (lf 25233924200)) (node (node (lf 56628540203047) (lf 14227767313) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 9371950412022486253726) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22aa60cc1a1079d305e27585ed0afd213e4a4884e982b07dc357899498270e441b94c11845625b2607c017002a004c0088b8506861e543c9854d0aae1a444c0897d09f62374400886d118e08ac606c44b12da107410689949817179c5af4c098d761e42603c4fb1301301615e83430619300e402887098031cd43e94bff8a761e5222cc5410fc6178c3198533097a1e4422c843697fb005c00984fa97f71abc3c84bf98a762fde272853097eb15143c84bf3962a22125f8c4e50a6e178c2974bef802a00445f6cb8d04552ebe5d7887097731a4c5dc4beb87221ed25f4c2f512c325844484be797b60b3a5f2c97117c70b4c5edcbdb110d2f86404888e97bf1cd43e84bdd8bee1cf40414bdb900224e43c14bd992722f5e4a6888705a52f5615e833f061d2f4e40388e297a313ec5e7c90f126623825e6c2d31797238c5e4c90711192f1e4a688dc978b2d244454b838a822e0a5e0cbc1178706cc4c64bc189ca14dc29785e30bb626843cf8988971f2e3c2254bbf92a2253a5dec66b17772de449b4bb9802e00543248bb796b61e125dac5ed0a692ece20d866a9763232c5d7c933127d2eb64a789619016256649b8782840f0b14006400192c200044ac806f040e209c433c93510cd2eae35d879297531c3c3da4ba792c6256c1dd83b901052e9600a801305a52e8e2188b90971b2e344384ba1880a11c25cfc44b173b201c4664b9b8e0a1ed25ccc7e70f212e5e212851d097219aa5cac4310d152e4e41388bf926a22fa2e7c5cf084a14725c8c4e50a7214c25c7c8cb171b201449f87849717202c49b878497131cd43b84b878f0a2d665ac88869703005c0088b80970b0af41a1830e97071fb43c84b81889612b42274b7f88621ad42a2868b0eea14c25bec31903ee0b4c3388b7b910a2de64a8891496ef12840304b7587f619225b9c7e30ab61e525b4c49716d12dc6272853b0a5d2dbe330865f09461c4c0304b6d8cc2197c251840896c3132c5b04b6b8e96132c0414b6791ba242c27d86490162071c1764b618556020a23bc7e10fa1052e0a58ad90f3a2b745b08b0d16d62d9c5b0814b15b21e7456e87a3159228344e8898f072a0e4c0308b6d0b0211dc5b287d896db052c56c8b6b16ce1e7456e83650fba1f5a5b5c14b15b21e7456e8a0d0f462b245b389d116860efc5a64b6782962b643ce8add16ce274450687a315921cf45a14b6796c2052c56c879d15ba1e8c5648a0d13a22d9c3e58b65098e16041b287b696d312643d943698ef20da42bf4b6782962b643ce8b6315b92d961e083bf01052d865b082c716512d8e3ee87d496c3052c56c87a31592169c506898f0b5201841c9879d15ba2d841b8827916592d860a58ad90f462b24506879d15ba27441e083bf01062d0c3ce8add16bf1f745aec73b0fa12d6e4858b59929a24e25abc0f701ea2c0a5aac2f50cda2d3e44b8b259266246a581c1fd03fe1b86581800688f302c427c414b82962d3c56e414b8dc2052c12f825d141a27444c7879f164a2b2423e847b08f20034041806102ae0b1c2d48b4a96a702c41694b4f82961b84373825f141a27445a783c1010613145a8c7dd0fa12d3e0a586e10dce2d363ee87d296970dcc0d0857e9643055c2bf46e18dc21dd45908b46969320144874b4581de0bda59ec3fb09ed2cde0fb82f49663147c27c8b2f966e239a590c98f13a21b8423c8b208dc327444c786e116622b743cf8b2f15912cc6370814b06de2cf2370c6ff16621b842c28ac90f3e2cb456e4b2195921e7c3978adc8dc32cc40a5825d16422b243cf8add0dc22d145a3c6ff0dd52d1636e87c90f691b863bb86e10f6a1f341b94b21941a27444c78583164216a40304b438be617c40414b3196622b740a5836316792d06400888705a12cfe31d877a967b1f7439787d2967713dc59bc80b11b52c6e00381d716352cc60a5836b04ba28344e8898f0f3e2b241ca80611643169c2c1847989de00320a5ca0d131e052c59887750eee0ddc23c8b2115ba1e7c56483950726160c59ac5a700c12c8623c814b16621ddc1bb8379141a27444c783c116422ce4377447982962cc43bb837706f228344e8898f164a2b741e083bf010611e459b4b31829627444c78b3513a228345988add16762c84376898f16712cee5988add029627444c783c116660de259cc39516152cde1ca839300c12cc60a58a0d13a2263c3cf8ac916622c9459ac37716670b1c0064b25872a2c92598c6f116160e542d483770ef2160a0a5c9d1131e052c597c15700192c8e37686f3050a1264030414b829605bc506898f16162c8a0a5ca0d131e2ca40ab814b15921e7c56e8b0b165b1f743da4b2b8dfe1ee2594c98f13a20032591cb23141a263c0b7839300c2125c564879f15ba2c9e3ee87b2964b28344c7879f15920e4c23d8060964728344e8898f0dde00340ab815115921e7c56e8b218e8e1d140414825904a1fd602687f510312c7e3f78006963b001c58dc04d0fde251c40b4b1985ea2c5e49b8b1592a22242587cb0f10452c4e38b806096231c540304b0f928e2352586c7dd0f6d2c2e386870b00c12c2623e85f10af92c1e3bb8afa960b10c42964b0380de1fcc4a48824960320940374aff89da003257ec43115f708343454af98672290257bc323065e296257ac15900120182579c01b013e05b40ac807100c1) (q (ReplayFast.packedGroup 6 0x33e60398071073a0f1c67c89f107220afc3db850705d933e64fa89a512c60214165835705ee14f45ab8a0499ef1f4c1de8cf58f4a27e2679c66b0826107421e843f140a139429b853d141a27a40d98613024a16ec072853499e306cc092466f812a024c047853b0aaa1b2450289e90ee20924127841d0e3a07b418a83470cde27d448d80ef100a225c17c4cef8cce0254049808f00e626a43658771049211ac127871d03da104c18a866f122a202c49b8785143a0d1c10b4ced865e0df41674ceb8d9611aa674c71d16992e2604a80930fba2e22673c6b3049133963a6876e99c7205c0264ce1862a1e1266fc09501261a443b94cdd8b7618c266dc09501261bd43b987350d2219ac50a4ccb8b7617046654cd9866a1e0a66bc24d041a27d266ac55d13d2334e05f84f899a31ae419e89ec999f1a7c1fd8644999b31dc3224ccb8afa2822664c39d06e1331e5e88644963f1fc458f4cc5883a1472661ccbf1281330637a8772997f2f4c27c4cbd900624ec3c14cbb817e0b4265cc46b13f932de1fd8cb58c8a32ce5e784f699632f1432348d1928e2342657c495081d32b6273857e99571edc3da8ca98b6e2c4a653c0a7021d3296106824c99472da423f4c6f886631ba650c4a5193f16cc0304c9d8942102264dcc9b1542150454e4c9b8a8a155c55e4c998942103a64bc7390ee1325601680310a6a2722649caa90d462b92648c70f1421323e348801d003e25fc34e86a3191b265c4c98c8b8c6e1982644c3310066049a643cac70a762ae2642cc83154a1a8c5284c838d2a1a5c5224c8189d616142be8535014a16a40ac4c7f8a5e115c29a4b358b522cd263ec42f0d092fde29e8bf698f71ac43434c79865e1e0a63bcb5b0efd31d6270846e98e70c8c3c14c719266232a637c7370d0931b6359868698d716f43074c698e6a1a1a633c28f07c131065e38938980f238c3c08807128126361408060807b00044b4899d131a0c546208793007a1e524c6c99d000225a462080150026301c01e8c6312e20b4c44388010f2a21b41a4835112ea26344b64c63869e1e52603c017002a004c630897105a62234403879111c6301a630c34f0f25301e2aa8c0698bb18ec3424c418fce267260acbc709f9303e0f6830e807b155401e8980981b202c473851c980b1cbc23b498d802a0044348898c97df254448448eb927a23aa5f2cb2f0a392f8e4a888e6807b2ff44708805121e00f24c6cc15045523365bc8908807b1a4435d88cc800300044ce833b0079233662a8990807b2334077897500022674072801500262f943c18be31342045c4b1895b0026004449c89411002201c46e884917fa049c4c081b3131a00f41e283bd0786020c4bc87df0bce1e943e8874513312f8e00a80130f421e7c3ce8979131226645f28017002a0e443c18939100223744858bfd1302168c3dc86f50e0a192c4c84bc383da19ca5e0c1e10d7e197a5d3c717072e1ed2588c399072e2c425cfc41d0cd500f615e896312b6003c1868313067e07b44b6803d17de1a94350869112fa26442a584e11741261631c877a919b00044ce833b130a00044ce80e511992e062d187b8919b1e0c00b8013002224e44a08801100e237442484fb024e2f044c04873802a004c5f1487183c21afc416c6390dfa197a3ffc06f0ffe20b2000c0e5174e03bc076897510e225c4196897510e225c43f38015002600441698001110e223440088071086238c0938bfd130215345e148718fce2e7c5c281ed00260044607898d10e220144238c6490e321c44658c0c800325d400081b3131a069461d8971002e005400980110f2a1e4461183470d2225f44b68b81045e21b44398801100e2374466844f099e18d42c385ad09fa26025c0c691002a004c1eb82d511161aec4028991121e3152000c0110026049c4238805119621c44ba8017002a1e543c88c23068e1a444be896d1702112c115822f056210740004ba781ca261462e8c4118ba0c844ba895b001e0cb44b887e1180a26843d0879f0f3a2bfc4bc898913322e9c00685eb08fa055c2c24c5d98c631844c6854118ba26843cf8989186713ac6194c658366049a631cc610fd22632630c95b002e00540098011001e06cc0938843108a2004401888711ba240c16984fb12e22604272853b16e216ec30785870a22034c0064c41862a310261fcc3f09f9317e46e894d120131764b1895b0bc614cc3c887d50fa22d8433d819308b1316e388806098b3250c1158875901221d262bc6fd0ed921be49e886e98ab005c00a864898a7101432e4b138e2a2c4a5cfc315002e0044196833712e225b45c2820d0f26265434886cd12fa314c20e8b9f1239314e34881ed041a1b344ca897d083a19c2608c20d0d0d303600b801500222e141a181ed0f261a44608822b181a25f2628c2c3077a0dca627c4cb0ee131362fa87490fa1312e21886849893049c623c849100e25043c14c45986e210a5eec7d317ba1f52621c2a70105310619b8c3112d930fe46f8615187b200c4814c3b86861e5261ccc371151304600a80110d221b346084c37929a221a61ac6990f0930ce2ed852e98631b243c94c2f929a242a616cb1510d530ae0938c299282309e4838848984b306c3c04c238d8e1e42610c71f0ce9307e200850c914f22444a888a6983b200c49d484d928e213260dc93b127a) (ReplayFast.packedGroup 6 0x1c3f787f1102e013437b8d3187f21912401c3ef082a112a3fdc64113da075468d867d1a3228743fc86a1062a1e144a08807109202c4691893b1006240c45581d30066089408e89fd0a96283469883e1073a28644b180851a76183c30981670912013440e87fb113e1e941c54d3b8b76171c5b18a209a470c540918121006627f42a581b31419346e3fc8d19143a19f428c864113da1a840ea89f1038e346c4f4833d0f0a24dc4a0880b100e22444248d2305ce0bbc15e80b113ea03bc17c821d024534d615e89f51a4f03bc692c39f05ed347e3f587b29a370244047807113520364175813705820af408a4b678f9e1dba3fccd19143a19f432089ed0d4207544f8890b11ba071c50c804f12ce280469b8d131a3628343fc8d2705d60b9c1fd80b106f627f427c855913d2037c19e80970f0a24ec4a08803100e22ac4248d1e8ff3286446e864113da074c0e581d513e234644858a1d0d42280469b8d13038e26944b1808500ea014c02789670ff227a469285871a460bb45b380df07ea025c051809f000e12043f787f1102e01342c885831411349669b84f709f20fd46904d23943219044f68d1583aa34544f84d1f8396074c4d28963010a0fd427a80070fde1fc440b804d035a349268dc519038e18042b18d131a361fe60998d228cfb19044f68d19143a07544f8890b11ba2864502867d0a7a34ec50086f50c8613dc2c38d150f7119f60e3890b0c8227b40ea81d3039634645028d1f0ff2280450e86a113e2237450c804f12ce19f405882e101be025c69a8a0d0a7e27f466783fb0dea13dc2c387eb0f7534d669b89a512c6021469a83f5000e1fbc3f88817009a35062ca84f89a6b191427b86f519c3161c3dc467d9216346432089ed038e07545028d1f0ff228044f888dd0cfa3384506467d943a18fc04a8093012201cc038853f13fa333c1fd86f509ee161c3f586311a8233043b785290bc60b5c1c886cf079a0d6433e831299c328644858d19143a19044f686a1038e07540e98a051a3e1fe45008d3713d20c544f889a512c60214670893b1282200c40388ab109235041bd8d3507220d6405a80bd13f206cc178804d07ba0f8c40b83a3044a1fc4092883901f9350617682bd06b11fe64f48a0513da287435084f30a7214dc4fe8a0d19c224ec4a08803100e22ac48188490ff20d6269fc6f50f711fe6019831513e226944b1808505e20af40d98127024a02c404c82ed06f60f741f18189056203f441c883d0fe21fe44188827018e01bc0b284d10c2934f60fb86709a77151c29e89fd199e280268fc64113da346450e86a103aa27c446e81c71a3e27a42a3853d13fa28041fd8d3b016213ea69dc091011e04dc17780e5020e0e444fa89f9064e0e7c3c28b1705ed347e32089ed1a32287435081d513e223740e3833d1a3e14dc5068d3b06f60e4469a89f9016206cc1758787057a24ec4fa8803073e22ac1ee4d3b9432344c1734d3586f634c268fc11703aa27c40e38a011a3e0dec69a89a912ce02c41758d398582003269bc6f707fa191269ac6a11a62283429f89fd1a670fec27d4d31867a06cc3c3893b1282200c40388ab109234961f18225024d347e027896705ce0bbc16080de9a3319044f681d513e2242c46e81c71a3e349468c4d2f8b0e13da68cca191a4e28042a889fd0d463462696c6af1a571f9c3c94d29912225444204d199432191437a8d189a4f344c27d80b105d534963c6878f1982191435189fd0aa234945004cc1812a024c6604d25943213ec68980b11a45347e32089ed03aa27c40e581d311ba071c50c89a512c6021402789671a3e27f42a885570aba280450689e907fa0fd469084f90b2a013440b87f10fde001c04b80df1a26348e68a82ec9a4326944b18085016a02f458e4d1f9a1e281432089ed03aa27c40e383fb140215342aa8a0d13d200cc68f83150f1e0d0c4fa80ef03660494420880b11220be417b81f7075628545c48a209a3f286468ecd131a3734541734d199a260bac2838d178fce1eca68ac39119e9344e15f8cf49a231e743d28a21077a27e2687c5450a7627f41fd8a008c83190450a8a190d6634365c48cfc9a170c54684c3ab05f5341e290843f024534160d680bb0241340e00388650fe725243f94d0183622096412806e99ff03bc290466f84de09a41f14641943219bc3204cfd8f3a2882337c79d0cdd33a60d583a907c119be3ee8a208c83237450c86410cde1bd43218ce90f6533ee40589370efd33a646e8ce90b4633e63d18a0899df02ec1684ce98b0e13dc5004641838e024c04786910d261a54320824f143a27f41a685510aba27c450089e9017e13ea337c6671216071c049808f0c8a0fac67789fd07f628043378a1d19d20c541228cf919f60cbc4f84cfb862a0af417580d9067627a267cc0731352085a679c32313e933a650c81c707d633bc4fe83fb140219bc50e8093011e1e1449b893b1016200c48a890319d209140f6866d0ce21c7438f841d087a288450285370a7a28344f487d10b7606cc3094ce99432071c1f58cef13fa0fec500866f143a1e144a08807109224ec4018903115624dc405891511220fbc679871d0e3e28846748671083a281429b853d141a27a43e9839d05ea27d419f83bd13e227e40d98cf786fa0f72674c71f14421c8438e81c719ee33e438f8ce91441))) (q (ReplayFast.packedGroup 6 0x2540478315067e35c63c289ed0d221a946b4c47113f92f2e048808f00e226a40888115068205025b3c0e51ae228122b6ca050b0e01d403889a900a6013c4b3856d0bfe16e43ef86171ae62d9c6b48bca9ae302c45984d6d8a3e359e5f189369797024404789a912ce2f2c4f481390146003266fc6a50f092f2e500877919be1ed42dd8bcb09f202c405f89f105da359c3e9837313f20c546b68d7513ea23bc077839f100e226417b4d67862a1ed42dd839d0f9e359c4778807113235b45a289f49adb01444b3833f0e1e079a5e5ca010ef2337c2dd8d6d11b6202c47387d306e627e46ba89f106fa2f2a6b6c8db1016239c2dd87cf1acd35ae1be89f89acf1dd404a808f00a6259c28f851d01de104c4fa83010d1e285420e89fd08d211bc32b840e99bf16ec04a80930122023c3ca813f143a27a419d8cdf09f2236c46e880b1002239c49c8d710f0a1f3c348877099bf02c405f82e913e12d9e2b68053009e16e430b807100ea17fc3ef8a090ef2280450285bb0b0e1ec45b38d6713d235ac6b687951ae22874473833b101624dc66f87849adb35b4473880b11b635dc66989f09aef0e443d389f89adb1f4c1bd807313522f2c6b689f09aeb01cc4d48d6d8a3e03bc4fa8313067e1cd41094bcb817e13e45e58d6c9ae701c402780ad02b535c618689f51adf03bc28f4d6d862a0b426b5c071135202a40884d679402024404789a912ce359c6b281391ad302a40064d67940a024404780711352359c09c814101520d0408a4d678122023c0588d6696cf02540498b669acf13e417088db027e357e40580e51abd35960278967014603826b1c8db01de35864058d5f91ce147a6aacd5505a135760398071072230ec1e34d5b812a024c3978d578dfe1dba6a8c641102e35443238909101624546a1863f012a024c047805312ce1f845c48771142a1c743358413083a27f42a88ce5881e11aa660c37b059d205e3208a19198228843638ce513fa191c484880b122a205a66dc5dd0c6133063208cc10d8e27f45ba8cdb14013306484880b0d8e1abc4fe8d451429141e28386c71a861f6c6a18d570a0e15445008641012a024c0478cc10c8e2424487880b100a245447084fb07d611ac2098b890ee2285438e866a9aaf141c2ae89e90c821a446a18d570b761f845c487930faa285418a839d0d2e27b41a3834d13ea27c407782d317e60bda6acc093011e0d1c6524d578d22350c283855d13d219043f08b890f26285418a869713da0d1c1a689f513e203bc169851f1aab2f8c4424d538f3a28626a4c41308d5141e28389fc9a1b161c30545078c82354c500850719b7286466d8cfc99cb0254049807500e61bd46a887890d5e339266dc54d141a3434320809501261f843c986af142a10746a2880b1212191c37a876f0e3a2c9c66d85a31236282440285bd11da14726a2c41d0fc2239c48a851d0cd616ec38e87d09a1b190450c809501261e343c78cc10ee2191c38e8909101624543ce8a2117123512283ca190d221a5468640e38c82286405880e313d2141c5008d490aba27f46a9c3fb09f62384402890f0c962dd43488d518fce330263bc69f18ee2dd26a4ca1d1432190407189e90a0e02c46a486910d2634366868a149a9328043bf89391002237448584f90c8e161c6a745078aaa03642a98507143a27c44fe869f1a9224e4400890b0c8e353e37a8d4d964e33f26a5c37b0f71352619787849a8f0d343c94d45973e285266bc093011e0c541948cd699eb31dc32340e39a861f7407148af96b6191a071c117115e28640398051009e259c3db850701c6037c160809f04c60ddc67a48178d221abc40b8a149a8733f450c4cb9812a023c34886a3197134ee2cf87b69a470cec3c14d1d8902161268dc33b0f09346631e877a915f045c68c4809901222ba68cca1900ea014c02789670f4a1e8c4fc8a090722038c06e85070a02027c68ac4810b05344e3a6877090931abc50a4817883a1fe638f866a8c8328640e387f9143a190440b89ed03aa34744f846418ff228743208801118e22a44498843038e286418a878f109227c41a68343069e27b44fa89e91a2627e41cf82f705ea03bc0f6821f043608740fb8a05142a15042a28d0f141a27f422581b308260f64093868b06f602c43bb82ec9a271fe450e8a190c822004449884913e20d3c4f4834313ea0d344f683151086071c15f8d15140a03bc6898123024200cc0d989fd0aae283268aca190c82200444987f9143a21244f882bf069e27a41a689ed062a210c0e385410a8a28344fe81b30066049c689c0b111970e4417648498f1e1e3418a81c70126023c0ea89ed068e0d4412489f513d207b417c82f501de0e741d58a0514421f542f68cf8902f024c04786c9049d200e049808f068e093a3fcc641100224e40e387f9142a1fee349877e8ff31fe43c2831506460ce43fd89f48ff3024c04786910d421fe44f647fb93da024c047820d04891fe612787f1862a1e0a33ec5870a29190650c864113da345433e46f785ea086c1ed467d8c8227b43fc81d513e2071c50c867d13d2036437b467d8c8227b40ea89f1038e286433e86f79a260bb233ecd19143a19f432089ed0d42346c18a87851282201c424893f100a232c3fc81cb03a6242c50c89a512c602140588d2301d21fec09381b3035a28342a589fd1006) (q (ReplayFast.packedGroup 6 0xc54191833b13ea27a4083853d027d33e60838bf6998703644f44bef8bda1f746ad8cf91431253e1aa80d906b1202e1f58512900b075432348019236201444b82f48dcb2fbc44840a180a6013c05086e50bc617b42dc46e5814228042dd8053009e28846618a0d0b7213ac2b785711a86200404980950dfe1dbc38e8d8b0b0e363c405894f0f8e0e741d283ab13f227d4161877b0dca0de26c7c69111fe242449b877f143a1b1c36486bb13fa27b450883fb0c1e19240d981d513d227c46c6c54918c520066c586910dfe161c4d489670eae1f9c3758a1d0eee00343bf8b67127227a4400810111ba11e40574d8b8dfe0254049808f1b121c743968773142a1ebc3f38a1d1b16253c40589370efe1e0c3fd869b062a0cbc50889ed13e207841274d8b8f8e1e841ce83ab13f227d416183729b13025404987710f561db26c3c09501261f9c35787709b0b1bd43224b93972601ba6c1c095011e10c435a854508dd35c60d9860e9ac702fc1694d3583ee19b2661ca210142176c3cf8a0898c31b244f64895927a225248cc93d123130f60ea82cf178a2dd2403c6ff0e5a1baa30cc6ff0e9917fe05f836d99861e12089c63b0dd5029e083813e814301d403885ff00e201d430c85f90ade28045028c3d0b7626a44b3811306da157c2b18d391352259c050820713e90286048808f1352259c0068807014e028409b4807943a27c417885bb0b0e31e404a808f126e24e4405880111ce237428e84f708260fac23586cb06a90db650085870fb6201c3ed8793140a161c4d489670d76284440b836d0e7e28546be89fd0aba27a46b1800c86db1ddc03980510fa61bcc1b68260900f1ddc5008a0500e626a43c788070aba31841a4835113fa34d41088d7114223606387865e9ae335f41fd8a1509ee1a2c46d8d6b8826303269ac05112ce0792403c315140228144f48561100e27c415e82bf13ea27e46b7856d1a69201e18a8cd5017e236c471880b100e239c4468d6f05a227d41618d6a9ac70b0416289f113ea358c66a456d91de241c44c41138ada01c403a86190bf215c461e85bb0b0e044a098c133026202ba089c77b140a280403889a91ae228743ed8d81167e18dc5988a1101c6141c05788170f2604c44f48113017e0d0c4f848178d22205a6c0ca01140a01d44d48967142a360421c800d1b0627f42b0841d0a3a239c476880b100a236c48d84f9016202bc09880ff0f2627d434886c30ce207dc4f64d83812a024c04786c108d619543b94d81942a28045028a111afa27f46bfc6c719c935f620e83fb0a3a2cbc27b4ce5812a023c03a89a900a6259c21c8ce49af71f6c34886970f2627b46ad8351069a141c4f480bf13e135c65008a050126023c6bd8c790f061dfc4f8831506720c8c34889ed13ea093c12681e1041a35c26bdc9a912ce24dc49c880b1002239c46e851f09f2039405880af00192cc64d48967001918662b68a01140a16ec2c380950122023c30b8b310c3228746ba8783126e24e4405880111ce237428e84f909ee104c05883eb027211a44f489fd1ade02fc20e83fb13ea27c450a8a111af30af46bbc6370ef535d6048808f062a0cec09f89e89ae71a443b887730e6a1c3c6b8ca15197f1a4c5084c3d9402186450e8b310b76161c5068091011e2d9c4f4813f02720c540588bcb99861e0a5b3c33b03661e0c3078849987a24ea30cc07500e2212430c87db0bf9212642487948bff17f42cf85fe90932cc45028a010b76161c048808f062a2d9c30c8bcb13e221244f4813906a202c44f68791140228146b88a1103aa0b4c65f888c9ae31b0435489fd142a10745f2cbe509f121265e589f1017e13e446d88e110162014473890f1ade27d41a389ed0f221474424869108260254047841d13fa1b042348a1107d633460ea8648979730ec1a7834d13ea27a44f680ef0a3e239c476880b100a236c48d8791179627f435d8b3d14212f2e3488095011e1ad450a81f709ee19c41f5841308d12d9e18a8b310ada28142dd858700ea01c450685fd0fb61e445e589f118760d3c1a689f513d227b407781b30a3e239c4058841024a00cc5b34bcb8f22280418a8091011e013c4b382cb179627a409c83510162038405089ed09f21dec4718807111a0b4c16881d506f6284432787b4979702fc27c88db11ba202c40088e71086147c07789f5068e27b40d98c8916cf1b1c4fe4b31940216ec2c3807500e203946b88a0d0bfa2cc450e87db16ce1e544f88cd1062a27a405f84f911ba06cc400884302412cc650280e51662147c05888e71796202c4f8893718f135c60728a01140a16ec2c38091011e18645b389f11ae2287428f8b3111ce02c405f880b13d224dc3f881409ae328042c385bb0c322d9c4f880e5140a33444f480bf16613346048808f009e259c66880ff069203840a04cd181ca2814048808f00e226a44fa8115013a02940538141062a0d444f68cd11132201c477851e99a301cc02882f905ee07dc1ce83ab073e285451089f90fa60de439f826296cf0244047807113522d9c5e58a1d1876044c1a781409797039450280950122023c03889a90a3e239c40588db126e13dc1f58bcb0226050418a834b1ae12f2e1f58bcb058203fc4f48d7319a227f41fd8a1105d607844f6833d19bd334604a808f00ea26a423884690d2210e466887849ae7) (ReplayFast.packedGroup 6 0x264256815f08d604dc21486b9062a22f44f68949103220cc02680c316af074459dc387059d21760508dec84a722446dc85a314021464103859f141a287450889a5010a258c2c386931676158c08b82530ff6376c49c893f126e0fd44a6893312a2237448d88e709f219ac5cb86710a42147414a8b57013217243f7c06f01f220a4496883e84a7081c50e8a110d26094c67d88e684a722442098db90b46081c28c859f0b0e028450e8a0d1676157c2b18a110d26280404a8093011e1fec6ed8939127e0fac1fe894d126611ac48588dd123613e41298a210fba356c3658a190c8227b432386f50ede1c7433681f713ea34443ea4253943a28443fd893b127a240c49c894d10ba108c21281170b8e147c305860f013206ac0d8843b134a02144b186cb09aa27b446a88d7128e25243f78823103220cc003806f009a030c0f881cf04a607126bdc4f7179e192259dca1114021a4c3338519012a023c4d480751bb60fac1fd89fd087211a230cc3bd0625081e6dc85a31402081c50a88911ba61f9c50886191ab62cec6a2cd7b1aa118666dc85a31402374c50887e71122167c5068207142a161c51086190b8e1b1c6be89fc967736e42d18a011ba628444488207142a161c5cc86910d8e27f41fd8b3b1a8933563f08790902f1b1c5c54575812a023c209841d1b51081e40b80a1040e1f6c6fc4207902e36e410385751bfe283444886af1442171c6c542079b72168c70086af102e18ec44885870ef6280431d851912ce26a403a8053081e081c4fa8d3913e2382c04a808f08e211ac2ae8cd5082627a446d80ef12a2239c2904d3992ce26a469c4e0b886a382639686849c03205c3578c57812a024c3968c569bff205c357809501261cb46ff48df927a237a6ffc7ed0ee137e639f87d0902f1abc40b8b9899670b0c3bd490d927a243240bc891102e2cce5c48d42902f1aa440b8a10912336e45028891143a38042a484eb19661dec4d480a1166614d40388ca712ce37e26e4cdd3143932ce50280a11b722ccc70480a11b7228142758891143a2ccc29a8e0b142a1ddc0728e010a8a27f42a489e90b4628044b389a90b0e003431c810b014a027450889f50b0a343c34a8dff0dbe32cc5ba81c71c1a27c405f831b05ee372427e4e0d91222874700809501260bb417587af0f1e1dca704c4eb0a6a01d40298e091661382e03a8053166218ec7044b33940a224450e8e010a8a26a403a8b33086d211649e88449c03224450e87e7014236e450284eb112228742968791166626a403a86c7086d37f61ee88a705ed37de34b8cd0919324f44644daf8e3e34d26cfc89505ed32063d089f8912328146408891144236e44fa84eb0142367c29a80e51c020c8c6d6489b9162226a6cfc891166628542098db90b46280403980750b0e367c38e874d0dfe36bc1918783127224fc4a6893311ba246c33584f70d260fac50886390cb936be50a84130d222ef26cfcd890d221dfc49f893312361a4450a8413135201d43388437197f07dc6cf4b339b7213ac050807300a2259c4d4807500a636bc3bd8b331bfa161424086ff0e5a09843764c819b72281427580a1190214d42978cbf040e1dec6d7c6770cfe362265fc9a900ea32fc2a38436997f285420988911b72167c2d1877d09d601cc03a89e90ace348c22e893f040e3624499877b0e3a1d3448d8639197e19aa640ca0512ce26a46fb48919b7213ac050807100ea014c3ee8d5b1ae637b43ea87d1142a0e7438e877f127e24dc49989511236224433584130a6a36bc1de8481190136be0728daf13e938260528d1c9bbf1a4c34c8a1113fa14e46ef4e0793d2041c4fa4e058dd20de26ffcdff1c070eac5104dff873a37fa700c3ab13e937fe0508b629bfb01c40278dfb81560562103c9671352081a6fcc4eb0a6a37de085800c9beb0af43bd4df3814a0dca6f8c1b30c2937be0ea82d29bdb1f745ef4deb883a37a628e866b1b832c944764b8b812a023c4d48075087211ba48acb8b122936e65048db90f3e37045104db99b7228226f3c09501261c7438f876f0dfe28626f2c391078d186604a809300e601d46c486190ee5378e09c89e89bc307dc019822a9bbf1a4434c8ba113f936e63ee8db8974302540478ba09bbb05044f44ddb8efe376662084f69baf0b043bd4dd58d7a314a6e9c70f012a024c3f386bb0ee53746272852c9b9f18dc0f086ad0cc137364718bc997920b42603c69f07f6301c27b4dcb81de0c846b783ab0ada0bda5d4c3911751372658a88da9b8f0dec3da4dc585ee2d5c17a4dc386461e12413c82700dd37066ad87a314312ef65de877e9b7f1a9c32e4dbd8b7a35ba6ddc70f165935ce04a80931ae5363e6c787869b731e7c5104db78e3a1dba6dacb8b112121260d9860f10921e1a66bc33d19ae27b26d9c6910d322e2450a4db1873e36be19182f69b5b258417b4905920e24126d5c1571a3936a623489fc8dcf1b9c2404d998122023c1a785551b31369e0d98d6f1b4336843074da58d321dfa6d1c3bd0fa536865f188fe9b3f1b2c4f64d9d83ee0be25f7c6910f0902865f780a100ea01c42d185ad0bf1366e15f83729b3303640a04d69812a023c348869f1ad12fbe5f780a100ea01c42d185ad0bf5365e1ce87d29b2b02c44054d939122245417a866d073a1c743e94d9186b20baa6c7c091011e)))) (q (q (ReplayFast.packedGroup 6 0x2c4c4cd87a31315326e3f0877d0b0e2c9c3db88190e9e1e4c1a983991626263c2c4898a96231f842fb819d17922fe44668b10900307dc400866a992b2f244d487e10a3217b427587d50fa2301464a873d0106310e0cc890f8afe238e2c285a70901223e5fc8bc90fc223344d48519111e17b427587d50fa2325439e8083033a2c42447c2cb17f21f84466890f11c6310c4af89d50d761c3c3c987910f662cb429d854102fa327444783930b722bd424e81e5047e1dca621cbc913521f845ee8bf9121e238c5e487e1119a26a45b2888f165a1c3c7054bf9979226a43f087351bda2fec35787d30bee149c34689d1805e310a487cbc90fc21bfc3978b2d0fa627441b18ca30ddd238e5e487e1119a26a4471853b0f22385c70786910d920dec65a8bf91935238e5e487e1119a26a447186f5165a243c44748e397921f844d488e3121f243c65ac73d077e1f4a487ce191935238e3f088cd1c1e223c48785490f6e1b242c38793062a238a5e4c5f516bd238e70f8cb51bf20fec34a84f7152628dc47180bf06fa2f2270fca891c3b1e9c5564cb5996a0fec6fccdf9153d386e15b873d0ee1243e707853b0fc223344478b2d0dfe1bd43db8587121e1cd46f686af0fa6149c3c9868d005e0a9c1808210921f32144874e19939a1e8c4ee4e0f8fc223344478b2d0e1e1bfc37a87b70b0e26a43c886910d921d3c3e885ed1c2e243c7074e1789ca32ac6ffc01b003e144a487cde11bfe0754323890f126623841be8e1595122cf45434e0f95220df470748cd8a8a308a447c9d10e7a1cec39789a90fc2146444788cd0bda13ac2d387d5192a020c641c1991a39233644787b102fa23343f089a913a21cec39e873506f6385402f80570502385c4ec8c8313aa1aec57a87910a0a3272641cc8317f1385e04185f70faa064c0ce845916e216e25fcc02d00622fe44e04e15911e05f4165839a982f07545a1c3fb1af52bd635d8664911f1f844d489d10a322c9c142870f0e2a1d3c3c98791062a15242a0888f0bda13ac3ea857f033205bc57a48cd8fc226a44e8873b0596146436487930f220c541a885450a82343c70a82850f621c3c1cd816f182e223e3be88cd0e5e223c705873506f60fec5a18acd15ae28dc2c480bf1b9a13da70ac7b30ee605f4708c27d0735343e3a98d0e93a30dec4d487e10fa21f4c2f185f50bee38443c987910a7615242a289d1068e0f1c14e8e138ed61dc4622c71509c5274618a82cb06a60f0c04189c113a226c44e289ad006606cc05f8127188a0b42708c7e113521f4c3e885f50bee178c2f6837b0d221aec36386c91aba38441e18083005a00c44e089d517f326c41958c3d17f22712708c37b078e0a743b786f50dfe383e6ff8e0b95c21e8c5654dff9bc20cac6c44de194961e8c5294d5d8ebe343e271849d0f6526a63f08519009e014404980951122374c6ad8b270f6e28441bd8dff1a1e1f443e98d870ee21b241cd851911221edc0398071135235741e3878f0a520af4109830e9a1f1bd43f087350e9e28543c98791062a15242a28d0f0c8227a44fe86950c96242c487894d126621b444582cf13e20d341a189ed1bc227d26ffc7e10a3222443db837b164e1bd46e98a111ab60e444f88dff0e9e1e4c3c883150a7615246878641140227a432580bf12262f841684dff9ba6284404a80930fc21f4c3b883bd0d221b244fa89ed062e362264dc08316ca17dc3ea4b438fba2c9c3a78793062a1e443aa86f506f6223c34a83fb187a1914484890f12a224cc44582d1059e02fc0e389ad12d6288c01f83470492289c0f68d92911f2c9c38a837b0e7a1cec397897f193627045158b13017e05bc1688b43111e2a7c458858911ca13e2466c7350e761cf43ee88cd1bfe2c9c67d8e0b0e9e1e4429d898716260e54545872f0f4a2b0a6c4c1d51b122012705c9e1158a020c2728e0b0a2138364f080829c1701dc29c85f7086e1f54700c19d0a6937fe3978dfe962310dc29a48cd8e5e2c444668dff956a260c5938b13072a36a63d28a8896872d0c46ec4810b012336397873b119a2c9c67d871509ce145400f8481162605bc2c148cd8e3a1cd43978b2719f6233428b88dd132e2b9c58983951a231e9454948dd9bfe15442a68d1112fe263c46e898a9a2315342a88b13072a344456787a5151934466fc841d0d2a37a42de87a315b1233638e87350e5e2c9c38a874f0dea1f741f58da9119a34443c88dff95da1e8c5684823928e208a688cd111bf215443d18aec9bf31e8c5534da9803e2ba43c885510815362e3228d89978a0b3a466c41d0d2a2332688cad10aa22a7a466c66b119a191267dc01b02f22c4a588c72f13262b845938b13072a1e9454848e793262c4453348dd883a1a542de8de890332c9c3db881911ba13944738b131277006c00f851491cf13940bc83990a2214ec53648dd930e2c44530481994be260c5884253942202841298a1510321a446f68d891442221e3968d529033081c50e8db90b3e285444885a31402146404a808f0b0e376c40c83eb07f6158c4fe86b108e121766f68a20903328544488db90b462804103859f141a28742c3877f1bb624e449d893707d60ff41fd83f5129a24f44a888dd110e240c47384f91032171c42e8a20903302c44fe8117142a269404a8091011e02144b1851d0a3e182c307841301ca) (q (ReplayFast.packedGroup 6 0x218241ec935107920d649a8834902324d440848b19292249244ec94911e921e64a488d290ef252443c485f9292217a419c94910651ea64a387a890c7251c43b485b928e218a41cc94710710fa64a683e890a32534479484b929a22720e2c9510389026e458809a905f22c44254821920e20820b4c90702d120ae48388ee8f5325143d4482992961ea21f4c8b307d1208645a83e8838b216c0e2416990a205a204dc82f013501be415806e903b20a4037404d9042013240dc81b00991ff640e804c800f1ff400347f78fee001a6d6c3291b5930f63518c3c996f1a5465b4b03804e2c0a5fcc03117f102b605580ac8bff0cd42ff4dab89de36aa724c6391c91239e38788e6902f154440b4d05865a3412715c3511c55304e15f8c129ccb1a5c4024e638fba35ca439c31d10e52dae0188b6a81f7009407d42b581160ad20dac0890369031600980c4818f004c06341d9802a07620edc01503b503f601280fc81f3009407c4203804e080a100c027040108160138204884f00a4213442b805210aa214c02908510ffe00b83fe806f004401b4035802200d226bc08d09ad135604684d48073004401c40c38026030a0f5c27503d5311604a8c4498af1a9c62b4d5b8fba356a64ec01f1939356635b8d589933007c64c4439806210e221ac031086910de0188436881b007c206404180560102271c09509c5037600d80dc81bf006c06f40e18036038215dc093057506e604881b8837b02440de41bf812206fa01fc02b007d2d860188b60821f00b40874111805a0442108c02f0421045601681148813007c20441bb812206ea10ac02f0429085e0178216842700bc109440f803e103a205c01f0815104600f84109cc300740f541e7803a079a0f4c01d03d1079600e81e49cbf12542404caf803e32ba6d6c0ef1b5939760d9832d07b9396e23e857c9cb31bfc3da4e57899a12fc3b84e558ed613043b94e5388fa18ec3a086ea9ca300ec2374e4f89d614b2726c31b168924f64a18782911324f44444921929a2482725c4030cc9392638386eb092a1972723c19b06e5391612e83709047208c0374e4384f2098a720c4a10cc538fe2f187d49c7b16ec71dc4cf0c2538e633482f49c6f069430a4e35852e0a5417a4e0f9c1e199240fc04d11fa207a719c5d10a3938c6077831b05f215b429147f38fe6001a717c28d05160bd2716c37b01620b42715c6cd0aba1e6a714c5870c1d389e0778a2c9c4b09d41b84e238e3a1f6270ccd6d0efd385e15083789c2707f433647998d9a15143cc4b0f89aa2c3c0374e0f838e0b3a705c1c7048d37ce1638df29bc313ac3bd4d938826133c2344d5d8d861e4a687c4030cb9316e3898c5a815b02b468c4ca78f721d743db4c9f80de208c43d48bb928e22ea64dc20d0615325627385a30f6e32b41e5c57d050a05bc5b4806087930f2c03e83c897f310d425e84cb0ed92f762db85b500c12f262d88c9e96db171430984ad0a392d9602e805f07352bfe349878112672eec338491b85d60b9c0bc80de911f2db440cc01f0cc110f64478c95087a00b4017807700f226d45c288191bca2cb437f8e1890332fe421e89d9005a00bc44789b5170a26e43f08459136207dc46689c10d3a1f4c38e866d123624cc44b88190e9e2cb41c889bd13530c7c485c39f05e920663f087d30e3a2fe421e89d9005a00bc44789b5170a26e446689c108b226c434e872f13ba07dc3368917129a242c4d48bc90faa178c6878079192a1e4429d8e0f138a1bd43878c9b13a911663648d46887b2f244d487e117ba2f243f088cd1352116439e829d0fa2178c70986c908b20a7439e87e113521f442f18bc9119a384c6ae876f0dea1a445b28c95111e2fe457f843d132e29a45528b1307321edc6558587196e2aca21ec7e1135223345e48c9508b21cf414e83c30fa2178c7098d5d0ede1bfc21e8a810f4629e221ec7e1135223345e48c9516ca116439e829d0fa2178c7098aff1aba1dbc37f8819152a10f452148198fc226a44668bc9192a2d9422c873d053a1f442f18e1315fe35743b786ff103210f447fc7a7159d206637f8de0887b0c7c0fb8459053a1cf43f089a90fa2178c5e488cd1c2635743b786f50d2216ec1e1807d073a3254447877d0a320bd46c9889712a224cc48488ff123619c464d88190f62329c4c1843c994f14ec70b443d8dea2c4c0be84130d2223343db8cab0b0e05ec52f8a9b155e10f432681c705de0bb43c7834f0ef2329c298443d887a182a64dc7a30c8a2c461fd8a9e95ff1aec56587a7152111664d48bc9073a223c5fc87e1119a020c2fb83c5032606743e884590e3a343c58884370a66152464d8e2315fe1a4435d8a7d15be28d47058a4e95ff1f844478e2313521e4c1a98e0f0e1e264c57f4e238d921e4c1a6897315fd326e5e489a9010617dc3f08c0516ca223c64d86c90f260d345358e218f4a296a64dcbc91352020c2fb8bf9033a1f844668b11086e14cc2a487d10e3a2dc40c98459078a2d941ce8c8519362acc53a8a2d148e382e19b8df983ee2d5264dc51913521f844668bf9111e32545e480830bee1f446028df919361de46878e0b0e9e2cb40be85b900b22bfa705cc850fc21e4c1a98e0b1c1f2cb43b983970575382e3d887150b7205ec17681c71af60fec55387a5150d37e63f08b270f6e1d3c3c983530732) (ReplayFast.packedGroup 6 0x3da63d08a6e9ecf0ff44124f65817a049a7b1c5871e5134363d984cf1a193d863db87b50e362cd205bc82316023bec5e584f707fa0fd467180b70fe53d7e1fd844a9ebb29747adc6b118953d661fd8dda9eaf074c7aac82316023bec5e580bd016a3d4e67183f10fe53d2e2e3851e9e933bec6694f47911a309c5e9888b18e202fc01983fb167a3224304844e9e233c4475487a10f4a295c5778f47147a0cc405f8f49111a2f4c66985871d593d2616882d306f607545cd8ae49e8f1e843d28aef14ae3d1c578832b134628841be8117143e278c4d0835d1e9210ec2ae8eb115d63d2c57281d5135a1a5c4a6888b111a1bd45a48c0317a61ecc3248587166a0ff41fa826709f23d4606080b919c6206c58f8f4f902207c47a6c03704553d2e5cd87050c721b043d9865f05022cd27a4c9a3144213cc5548c3d15ca2e6c382863916ca1ecc59a82810812198a7a3c7a10f4a2bbc52b83330f0624e461b89ad19da2b940e387050c72197c3d986630d22161c1f58dda9e8b24a437d4f4386fa30e27a0c9ad15c93cfe6e684f89e7b152475d4f3b858a24d279cc1071e6f151c21885309e6b10cc7874f33810e022c1174f31851e0a541144f2d8f0624e45e38f2c9e5f208c5808ce31df60ff427e4f2d9046209c5808ce31df60fc43fb8f2b81722f2a1f8c3f109ed1bde49b8943162a202437b4ea785ee38d475380fa9e530dec3db4f279ba628426afcd5f026d3c961fd864c9e471aec4c94f2187f613f278fc54912d53c762ae8eb09e371c3c4c94c39817e397461c82d09e330df478bc1ab07b93ba62ca8ee89e2b0e14789c0c105a13c46754835d0f421e945108a5715722bbc2d18c950f6e1ecc578837b0e0a0cac7838ae49e1f002c0174f0d8dfa198a785c6390e12198a784c033089d3c1e0ea86a1170f2e1c1674f0583aa19321e5c7b70f660f2c2bf4f0196161ed264ac5a30f6e1ecc14284e71276325478087050e3201840b781790b061454781c4c51cbd3c062d187b70f660a14273893b192a3c040bc806116d2160c04f8e769e03139c2d185110a2a154477fc4a308153a7e46a84d48b1f163c74f4efd8e1e198a77dc5950b261fd2423cc71108d3be605f8bcd19a53b862c98ee09def1bec02689289deb14ec3c84ef39426275c4124ef183aa36566178c370c9236541694ea38f023a8c49c4eef89ca14f4776c1070a5d3bae0fa81f10dc13ba60d8860e9dcf133c3b748b7904622da772c53d0a193b8e2c58ee189a6182a76fc1c70cc93b76330865d0506079276dc70f0ed13b66083830c87070e0c0e882ce9daf14ec6044ed58e0a3b545ee87b29dab1c6c31c87b504ee1bb437884c719453b4e168837b0f7535ae6b587829da3303449b4d6b9ad624da767c17d0b713b3605f858909f13b2e26888249d93132c21a4ec78e1e1972762c6a70d093b0e3bb830c9d830ccc3c14ebf935a2d6463c4ebd8aaa3aee1a487949d731abc3c94eb78922338a75ac92f0e513ace1cf8a849d631ad43c84eaf811a02243094ead8dfe1eca504ca0900162302755c3490f253aa63d087a715a53a9e41e88269d4b1bd43d94ea3986e26b2259c029096610a400388c29d43164c74fc3fd09ed3a7653185bd14c13a6e19c832f147d3a6674c83270666296274cca3f063a29024d6c37d13593a5e3d0879f15193a5674a8e971592174455e4e978b82171c55d4e9595ba2b1c2de8ad29d27096c3774e91897e13242374e8f81de148a746c19b02b53a2e03a80710bf53a2657286a114ad3a1e62d8061080e198a742cb0b0dd53a0e35e865c9d031ac43424e7f8d42212273ec07700f617e273dc031005a14c273cc4c9087139de0cd81589ceb038c5084e738c8a23ca40cc01d103139c652b8aeb1a7a2a12737c07d0bf939b600e801b05d539ae03d80770bf939a63ab875d0dd5399e0cf81109b13067c08a4041811e01024f2c9e514820c8451149e5866e0c7c51349e189ce144428680db1cbe05642c149dd80120b224ecc51302f614324eac2c109d21dea4e6c10b061926f616089bc939301740ac49c5803a006c17749c1806200bc34749bd81a626e617582e90502079a4dac40b0a1926c635a8796935b0cac4d3c1d5059d262e360879692bf06cc19b83e292b709d40f2495183a6191a4a6c6971b11252e1038d16801b261c0064949930625224a3c977128d25164cf8944926b268c49a492d933624b2492c97f1249241e4b9890691fb25ac47e48f5932e23d2479c99311e523be4b788ee91a725ec46948c193162302041c967010522e64b288b880570064015402192ba0082452c00f114907ae00e81ea80830064020403f803200fa01bc087006d00d604380348073021c01c4037804600da01ac023006900e601180388107257c041400b8016020a006c9c9001925264e2800c928f26e4006494593c2003249ac9e5001924b64ee800c924b27040064907936a003247ec9ad001923d64ec800c91e7275400648ef93620032469c9bd001923064e6800c9173269c006407980f2003203bc077001900c6018800c805f00bc006402b80560032010c021001922964ad800c80f701ec006402d805a0032026c8a50099001e4528006902b229440a406f91fa01ba40ec92d10391ff649687fc916b24b446048b3925a22e2440c92d1101204e49688128fef24d43fb4861926a))) (q (q (ReplayFast.packedGroup 6 0x1e7c460907520ee04dc09c878d0f661edc37a837b1b1541de3bc8d89022a065c2bf50758ef206ec0c790570afd41ce8319071934641be161906d8f4225ea835c4c50b05418e02b80550fb61edc8319069857a4196161839aa0c71f6c3db837b0f661bd44c3898f0ef224ec4c18055001225dc8329067057e0d8448387d5062e362482b8d8b11fa03bc0d98d6f20c623c26c5c777003600640048139026e1e3c2ae8351103225fc477899303aa323c1fd8d8aa0cf015400489dd05ae414433d88fca0cb1f6c3db8779001216ec2de84770faa23041b082ab0afe06641e3506386420024417889b02420bdc05f839f20c325cc15f88d2a0bf1de429d8dfe8cf725ec4bb8009073e0c8433d85bb1fe6417621e800c9fe703bc17b8899105635ba33dc97712f60e7c3ed87930f2a1de400484770faa0aac1e3807f033a3fcc00685450a6a19ec21b4ff388ee1c741908691001203bc17b8897164a37b43638ff311e9416e0df81b90c3e41660c987d4a0a31f6c3ca801b003200245b990510a92362409b9057832a06ea82ac34f209e0e641c885a7040e167c03080090032006c736897b057a1e542a487a1134641446c485f320a706ec09b505188ee1f5415583c7033a064c09b504f938a1edc1038b349fcb14dc7f2470983ae191a383c7090e0e0182826c0d905d10f6615882971e620f640e3904b86f60bb2824c5211b833704338504783ee03bc20e869d006633fc47688f1180620bc44d822d024a0f5417d50458d8e11c2821c423084a1b82820c397073201825bbc7b50f660e5c1cc8b76931b1ed43d9865f02fa263281fc7a315dd40f646d88e5162a20bc17b83d3024140ee05f8dcd09f540e615a83e2a06f0df44a6503582e20dda5a0cb4111250a461b9827706f109565bc866c83870a440e182549c87366c1bb82a31c8540ce0f0865ea0630bdc81083a9104540be0a587a7151d40b60f087090e0e0b9c175817900c140ae0a58a8ea05328340058b289637073c58d4e098c763822813c0290fea408a812c197021d408e25a818d1601408617b829305f1407e20a8520a03b08341a3824aa03702cc16850198d421e0280bc4011f9d3c1e1998f06a02b1cb434350138036007c28b50118a62403e2648436a01b0fac286500b880e36fa804c08d010e113c4fd50078dea191a802c7eb0f6d400e05f8cd920032d641684fff8a3e3ff66b387829ee702fc091403d81721fda008c013002200f45d28f7312d13fee092882f11e132ee1968cba9ff311542054ff789ce166c2884ff5817e34ca7f9cb9f12fd3fc62f285e11e1d3fbe011802713a607541154fed8122025444886309fd73ccc0ea8a0e9fd30fdc2234fe38c721c1400e801f0cc502860508fe28c6b006c00f89830b5a145a050c091012a028431a4fe78b5a3f9627285109fc7024404a86329fc300a401285209fbf167c2ed862e9fbb013446c4f9b8c6e3e6a582c53f16093f6e2c38d4a9fb30cdc7ebc1b307c11bde37b8f689f8707c43364fb98a1a3e2624a840a9e830e947c84f118d563e2237bcf110fce1bda760c41d088d1bde3d08a5715e23b0449c8c371e821bdc7dc4e418c7239045914fb98f42295c5788ec1127230dc3878ced038e3ee43d28ea915de169c5914fb999da071c387835d0f4a1ee45778b65164718e4331865f0d7a102237bc7a114ae2bc41998f1106fa3c1c5728783127225044a18c37184e20246768fb90b763f5c51e8b231dde2a141cf86f696473f0c2dd837d066630dc16880b119da071c3878a2113463a542d1857d0afe14543dc849502de018413b8b231b031e945774b239442268c31c8b230eae36027ebc37d14ae2bc41998ced15ba045c0d98e5d12be0d6c1ce839f044a2a1409280e51e760c327dcc7a115ba295c5788fb91d5228f4199837d1fae14f47e480b105a22d647604fd786fa0ccc65e8903147a13cc4f189a115ba2b1c63c8939126e30dc5f18ced05a207240588f7b1f92154c5548fd5018a20c458f84150a393f560d881650c1d3ee6199837d143e278c4d08cd916ce06cc49c89371282250c61b8be3184e24144048ced05a2184c1ee895f016612241cf83a1074608947dc812510762c045b680fc9fa710147e74fd1816214527e7c4e50a7214327e6c09901f53f2e29e85109f93139c2d18510931715744c54fc7892a160a7e2c65f0cc61b042044fc389ca139c74a4fc1880a144a7dfc32d1e853ef609e813f02e606ea7ddc5490f2d26c62ae89b09f730cc41c283830fe93ede1bd82d09f4f3e9c2be4fb58dfa19727d9c66312b61bc27d8c6a70c6e36027d7c3a51f5b0df472e4fab86f634fa7d4c03308953e9e0cd858290b3207442c4fa58c2612243074fa3841e1a3a7d0c16d013e03727cccf990f053e7e34d8f9d83ee2c6658c87809f371aac6254f99928224147574f978e0a1ee27cacefb160133be209844c870b0e146774f9389a210642264f9183660f727c7c3f7089d3e364f8800b120d3e2e6b88a3c9f1318dc6294f8789ca144a7c2c189030a04927c1c18d0b8a2c027c0c6970c913dfe3fe88f69efb2f6c1684975801623ba439c87312e93dee04c851e9ef3134430940018026004400081229eef10143324f75820e04f27b9c88d184e048a7b8c1c916393dbe27585491dd93db605c84f89ed712dc28e4f5390463d4c5804f119e22) (ReplayFast.packedGroup 6 0x23d447e83251b6d2e661648b990a8a25fc82f89830eee1e3c40c899307f6002412a8973069a23bc1a788fd00661504647878d057a25dc15f897b073e0c5402b8059187e265c63784e31e461dc4343829b05753c8e39a8f049e3f1a14739c68b0e7208425ccc25512e60af44bb82bf12f60e7c004834d11de0d3c47e83150592417c4c18b990d221e2c46686bb0d5e25fc4c988f51b6f00cc1fd8c3f83ee0bd44498897185e300c6388b250c8a08b4227866d0dea0abc2678db684ab1f9c12a4c2380aa006c00c8141027a04140dd444583aa3d1c169425580120b2482f89830eee095440c87910f26264c2a285490a820c544bf88fd131e0fec05f9069184625bc1a38977036639cc21e89a3075630e41bd87b70b0e13f461f88e5088a20bc0934e7384aa1e4c164905f13061ddc40c89930f22151418a80090a9223f405f897f07f641a4611896f068e25dc2a0898f087a268c1d58c3906f61ed437a8e7284ab09547914df780121abc36488f51bee23ba12ac6c712fe0b2482f898307f61a440048f1f087a19ec35786c913460dec1be88f511de1ed446981d50dfe0b0c7c0899b12ee242438f81f704a93c7e1648315065a3c7c3ca50699222244c5e98be105a23d8c27e50678a9241961a887949eeb006c00c8f749d631b244b74c2392fe0fec0ea8c8f0c912f0e3c8867b8d7641fc4c942c99786261c02b805500121fa461187b71d621e542ad88fd059241a44a342c98f6e0bc41648973057e25ec33d8f058f42268a164c2f106420dec3bc893b130600241658d55059216ec1b4908d11823ae62e889a29d632f0c3f48c230f6e0dec3d986f50ef224ec4c1898700120c5416b890720ca25dc75c85bb2102264c6aa896b0ab60d443c888ef0d2207544a682cf132e222c7588b4912fe0fec7824d55817e35546b74eb980122f0c3f48c230f6e0b5c83282c91d720da4460506585ae015c02a90649d730c540048bc30fd2308c3db82d7120e0dec4c3908113263ae447787b30dea25344cb83530ab62fea75cc009068e0d444bb82c911fa42344d185d11b95308e5e187e900123ae4492855718453ae65e185ad1306261c3f480090b3e230475c908113260c542c383fb09ee236c58a8be3210a1e442ad861711fa419c2e889a30faa0e7417e8b4512ed42164c38bc30b5a260c84089930b0e42242dd9084a1133ae43c786910b0e261c5e185ad13061fa4004859f118242044c99089212f2fec4cb508987f613dc46d8b79083a35f433585d10e3a1f444d14eb9930e2f0c2d689830012167c46085870fd21ddc02c801d0f2a156c2ab861711fa25fc75c89931f8a1c1482ac7a313353ae63c9800907f642142e889a3211a25ec33d82bd120e0cb41be903a9b17050409e819103752f0e75c8987131e362c2c38bc3130642243bb87e70f2641543638993210a25fa5e1cbc31346002484a8d8a9d73261c5e189a30012362c75c90958b4642463cf88c0a0cf00246b78cc50a3a251c4cb841320cd3ae63f38eb8a10f06cc6698c5f0c1d3ae64c7898300b201542dc83152112161c3bb80091d7223f4843878f1032264c8489095120e0b2477c834703aa23ba84ac2bd1b9625da849c947057a25ca848c009057e0b0c483906312ed421e4c7898321121ddc004879120aa264c82990859afa420a82ac059003a18fc78d8fc49d73260c2c3877700ae0164004801d20aa0d4448388ef0f3a24b475c8791210a264c3828fc4a10b1a4400481d51af60fec829c6c712493ae6004835111de1ddc3c7855d103225fc6478c1713252f0e4c3898f001242246c585870eee015400d801900b21f6c8428bc3057e0b0c48389771b123ae482989830b72418c2f885f312d6020c1df90570fa604e43a5878f0aba23d440c897f1afa264a829ceb9062a261c5e182c312ee002484287db131e42243bc87771bfe15442aa878f12fe23f440c80ef1ade264c478889b05f20bdc0f6839d0fa61c7426684350d16421c47a4eb9930e2f0c16189771b1600248428d89057e241c3ed898f21121e4c3ca86911d7223d482985510aaa25fc47e841d198a0c6c07788f111360bdc1ce87d30e3a37a2829c2c312ee002415f89070b0e015400d801900b2260c2dc90630be6413e829896a9d731f6c75c4bc38fb6413c3e987351785419e3bb82ff0f1e1a2a5e1c0090fb6413c3e9871d130e362c842898f21121de402a805911ea419c2f9819f0b7237fc2a8855512fe23f466288f111362f0c4bb89dd0cf603bc18a834d05f207dc4774bc392fe33144768b25083a42443c983110d222f0a848c97f083a00241a388ef191e37a2833d0850fb6413c3e984cd0e7a020a827c9871b16002484287db131e422402b839d0342424404185f9078625dc4ee906720aa413c47e83151fe542464bd80090be2423a842d08d12f60024842908f8f4e2302846c7db0faa11dc15583c121171cec0415089801216ec2e385bd13462304842c7e12109421e34a8deaa10b1de402c8477180a1f5439e873b0902020c0cc8584a1071abc4cb50818eee007c00e86bb0cc141fe00486c90d8e23bc61e897ea0fb3db40eb81cf20f7030483cc3fd07ea2c7283bc6631325418e6b78b2f19a5362e83189a3001241cc6c58906a0e70afc8364d8ba0c6268c4c3898f0ef224ec4c1907312ee171c6e5896b00aa006c00c8009062e)) (q (ReplayFast.packedGroup 6 0x6c00c82c905fa268c3f5898f05fe1e0c49c8937178e2c5430b898310322c8c4c98f2312ee0eac17b80e513ba418443f80f50132039c00684fb179625ac1fd8589124a23042a390750271418617e89a305920024791897707560bfc12a89450f0624dc58a82f503da1ddc00c801d03de07f44b789970d6609243ad868693bb2c8c4c986171306002412a894505921fac4c782ff0f0624e461b8bc705fa268c4b2800f07ea13dc3d089dd11a621f415f8efb1abe241a43fc95d001e1fdc43f89dc9e470bf48384b238eee007c00e8efc93bb206430b800904aa251417f87831286202449b8b15127230dc17e89a300b200743ce87a1125a234c37f8b23057e0b0c3dc8993120e25dc1bd83ab05ea0b3c1ed81d7043638bc15a48198c2e260c0048255128a0b2417f8783127230dc5e3877712ca257400f800f003a161c3d586631326206446982bf120e3db45e584f701820ff41fa89dd0fee206c6afc1d7167527760048777003e007416487ab0cc6264c30b89830b0e09544a282ff0f0624e45e384f707f6249417e89a30f3a24b440c88d3058625dc1d58937162a0bd40f681ef03fa25bc4cb86cb2029206617e8f048c2f002417e8617134520064a383a50586234a17fc00904aa2514197832321250bf63ee82c885af097c37642c99abe24dc164906105fe268c3e982fd0fa206842dd800904aa25143bc805500b220042f185ed0bea263c0418cb513ba0b5c3db85870b722d9c6ff853d12d52006164906105fe268c3e982fd12ee0c541ce8b1505ea07b417b8be30fa216ec004877712ca2574007898701ea03dc28e84130d1e23d40ff81fd20850bfe3bb801f003a0bfc4c986630dfa420217fc2c9062a41846af8937162a206449f8c71127230dc61782ff1e4625dc1d582f520e625dc83082c9062a002412a83551002090436586b3130625fc47a83fb0c8a1bd43b784cf088e19a483f4f23801209544a28315057a0b0c483897b10020df44d6898312de400c1a2896a85ff0024791800920c21ddc1648d5f126e2c5417f868711ea250c4048315003200741d5879d05ea24b40fb896f04920abc1ed837b1cb10bfe18a81ed05fe421240cc00904aa25143bb86911032264c34986a1132e25bc3438c1103da42164bb907787560bd26afc2c9062a357a830c2c9062a357c004906113461c741648315127e24dc59287a111a60b0c4bb907f20ee42063ce899aa0ef1c740048255128a1ddc00f801d0e5a23d433586ff0d2641da83fc413162a2efc004877907560bdc3e380e50b76146c29a800ca0c31c741648315001209544a287790eee25944ae801f001e007439a873d0e761cbc47a808313360604830866313261a4c3c0893f126e2c9458a866d0cd6104c83f87d5073a0bf40ce89770a6a384c0ff82f7130e03d4821507f801217cc3d188c0a0c31cbc4cd80090e6a23d412a89450e3a1ddc00c801d0dea1d3c3aa881913261a4c3c28939127e30bc59286470cda07b412488ef03aa1e94830505f89ea0b4a6fec72d1eb5357e00482550c3f1e0c4a242c98012187c4a482c9134620060048617803e006c3bc90950a290b261648dfd1002417c164801f00361de4004861f129214542c38dff04aa2514483805500321cec3e885bb0c2e17d44c79057130e31e45b389371abe25aa6fec01f00361de4004861f129214542c38255128a00643e987d51bfa1cf439d85bb131e020c0ca819f026e2d9c47e506f8e6e1a1a834c4e108e1187e27980090592241c30f837b06fa234c3da86ff133641a43ce89a2915f1a840ea88af0f0141a63da86ff0f6e015c65a826320d2020c1e087d503360dd2834c05500b22d7c60585f10b71417e0418cb5078627727a3c01b003206dc0ce81369bfb1f4c3ea873d0e7617a4041480187820f144ee461f80120b244838255128a0cbc30f900311f9187e00482c9120e37f44d18255128a0cbc02a801b0032200430f800d0a863d1c09b9059a0ae41640dd4f478a5204146d687d08c3f20040048255128a015400d80190f0624dc4a18b1517c6202430f813701ca147c2dd87d5073a0c1c17b89768c3f06941ee839d0c3e1f52400c00904aa251402a801b0032050409e819101ca06ec4008987022a1e0c18389370faa2f8c2dd851e900338fc7ba839d100225da6fec00904aa2514197900312d637f4791d06f128d37f60048255128a006c00c83ab0f0624dc4a18b1510120bdc1ee8db781ca27160d281369003006c00c880085930afc164906d134520060a0813d034a03946fe43b18a3e261a164c3b1001209544a282bd12ee27141bd80550036006416488010bc6263c82b83231b6e25ac09b8529184536de0048255128a2e660d983dd11563074691480185920ec415e8977001209544a287790eee006400e87d50fa21c7439a873d0e7623d410b8083033a14bc29a8323082610dc22e88190496264c477869310010b2615f897b17320b243e84b99930e0ec415e897700aa006c00c80091b122e644b5813d026e187e30f90569b5b1cf48454b99801209546d6894487630af44bb82bf12f60e741d889a30fa60b2639787a513350956164825512e60afc15e897b12ee1f9c5cc839d0762268c3e987d50e7a1cec2fb808297332e6412a8973057a25dc164905f130600243c98795119a116434886bb0d5e15244bf88ef1326) (ReplayFast.packedGroup 6 0x6d4717885890a725dc18b8783126e2f8c2ea8939162a2f1c1d589431012185c17b80f712ca2574007837b070e214c58087f521a30fdc27b85870f6d17562ea8f8f88321472429c38706f600244bb83170f0624e449b8bbf162a2f1c1d589431012185c17b80f701ea0bd449f8c710c5e25944ae800f1c5e38d40fc83e10f8e1e740da851b125a214c42a8b9b163e1fd44c983f10d3e429a69dc7f510323e3a36dd0c3001225144bb85190c5e25ac18b801b00321b6c2788d3b13460eac3c1893712862c5440482f701ca04e40d283dd06f6433269dc5dd1a760e74867c7df0fa934ee3ef8d3aa197069409c4d3b92ee18bc4b58317003600643c1893712862c5440482f701ca04e40d283dd06f634ea36dc2cb0c5e25ac28c90c106aa002436d8944a1931e1467bcd6719891b6e10c90c3130625dc28c862f12d60c5c4b2895d0036006400780090f0624e449b8943178e30dc58a8be310121b6c09c80e5022a431c81082f90a3e14840c0837b096a0b44167882701720704433904304051b6e4bb8009034a1f5c36d88d28faf0c5c1cf8cf68db718bc4b581b7034a25dc18b825500ae015400490c906f60f741ce83ab13461f7c36d815b06f2432c3eb8745854a020c3a28262a197179c04182a50fa51b6e3ef859f0bba1ecc2be862b0fae130436d50c98c5e25ac0db81a52186260c4bb831704aa015400490c907ba0bdc17a861707c20e1c07a80f71c5e432c86890cf06e5434612a805500120f3c1518377219f056c866c7eb1a75432e12a896512ba015c02a800f00121f7c3db8d3b0b0e056c1b98377077e020c13184a9167e3d4c0fe88f4a19325dc12a805500120e741d583731346056c3ef8d3aa18f25dc28c831704aa00240728115032e0bdc0ce839f218b0dcc46950c38c5e25ac279908aa183006c00c8009027a050482dc1910229407e80f87f29fe7161c49d450f803e006c29b84e50a1d1b9e2ed8c330a6a14fc2098f5f12fd18be0048977062e18bc4a286e7131e3fcc2c3905b06f6401282dc96512ba006c0078009200625248098fe50a96261c66c897f01de24e449b8c37162a2f8c80d82cf05ee408417c8521203e35bc0e087f320453fce0048977062e18bc4a28ff3130602fc5e54fdf8fd63f7a7f9c6e7131e002400f801b1fe62304273859b0a293fce4bb8ff30756268c004839f11a60e74373898f022e0b2c31a85690dce263c004825500aa179c2f48e8d01060de412f90549fe71b9c4c78977062e43043cf89a320b6178c7f98986a1831b9c4c780090b76416c4d185d1001a42fe29b9084a0b71b9c4c78117059618d6279805700aa16b431a87df0f6e1f441cd905b0faa18c41df83c12173130404146e7801218bc4a289770596045c1ab8317003200740d98cd9126e25044a18b1517c6309c40486e705ea0f840f682af048a23bc11081f7024e265c05f8949213642e4460858716ce16ec2e08ded13451b9e004862f128a25dc1ce83ab13461b9c5b38d078b762d8a373c00912ee0e7c46983ab13460ea41d3839d0c5e251466c893717c60c5c12a896512ba003c02c85872172260c68390030b12164c2ca800d06f60e1c46087f50bda0dc42758b010afa1f6425486e6a173002484d893b118213946de8986a07717147bc462f801240ec006862f087a268a317c0092076003485c862f131e42244c18977062e30e41bd87e70f6a1bfc84050bd984e22b285cc97704aa0154004839d073e0eac46989a30fb61f4c3ea85ed0bea17dc81ece8d01060a941bc503b8c5e263c4bb831704aa015c02a80090a3203bc6838949213623042de8dcb0a3e268c47887db11360bdc1ce839f0faa1f4c46984cd1d1a17e41bc807d1a671cbc1314d0792ee03bc0d9831712ca003c05f8121108621045e38c37162a2f8c66982d105ee408428f85210b26165443fc387204d18be4bb8317001234cc4c380ef0fd241fc05f887f1aaa37341688d070b76161c4468925184e155c09081a50c5d21fe699898720fe02fc4bb80ef062e42ec81e887e9a0f02fc81d82d1110a22345f18c271a0d373605f8dcd19a534ce2a09085130642e42c380bf022e25dc18b82cb21760b4469989930fd21e543c886c306a542ee1bd87e90f6d34ce2a09085130602fc165888d17a6045c3f487950f220d4c3668d3312fd42d685a8924a173150408b8977062e0b2c3f4907f0f2a1e4405f83530d221b0c366899312fe0fec27e88e111ca2d245f0864505a242de37a8dc6888b02fc22250b58d8e4282859c1231a520be2718c41d1c6142c60ea86a316e942be0e887f4a15b265c855c6a719153c6600f801d0d221a6c78c50a98542098a1dac3b501d60bda853c3f90912111a852c7832147359c29050a1803e0064270853f08e1427e00f801d213b1afc332509b803e006c84cc5a3212b139c28a489f8ffa227a849c01f00321a448348c8ea11b1054370508b801225242a78634a11314ec842c4e51bfd41fe00489490a9a18d283ac8bf085141ce3468996a0e3331447a506181ee147a791c5350a7210da78ccc8b132d1b6e02c86db09012d5601c8122964707dc5aa8255062a0c64736897293bb0e8c78c43b181ca041c1d8487f8b0e13e240cc487091213da30bc61707ba05840af84f88c2f059c17fc16309f10bf63a5808285931fd40c58b0084ab002412a894500aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4e40c98055039a415c61189a30faa00244bb8317115630743ed861e9a67095402b8d3306f134ee4bb831704aa00241ee87d706f64312611c62f12d607340ed81050012015400c801b0272415c69d852e8c3714f47c341db8c5e25ac00481db089225220edc9770c36268c1d581cd00aa06ec317896b062e095400d801900121e7c3ce88c1125a13ac0ed85490ef6261461181390c76264c1a880e511ea23bc17b869703aa224c6178b75124a1f9c46641db9d1a25dc30d89a3075607344c7805503761464317896b062e0b2c00d8019001225147958bcb0f06030449c893f126e25044a18bc718e22c54482880905ee0bd442b80e5070e04e409b81db0a8e0d541eb897f0432183c2e6842a9d1b002430d89a30f3e2304275879d125a25dc1d581cd00aa06ec317896b062e006c00c8e8d184604e407282f71126226c6178c371286187c12a800906a21dec4c288ef0c76264c47a81d520be3e02746c00912ee186c4d183ab039a263c02a81bb0c5e25ac18b82cb12ca257400d8019001e15244a28783126e250c5df8b1510120bdc072813706aa3a343e385cd0c0a172c1ee83e1070e38bc7ca4e8d92ee0eac18b8937162a0bd40f689431012161c004879d125a07344c785190032007478d8e8d03560f741f0837b055e1edc3dc875d04913c6e38e8725132e18ec6364e8d92ee0c5c49b8b151c6a24e461b83ab039a263c317896512ba003c7538b0101723bec1c382d096470e1c77d461b8012186c2f688c10bea020c02a8e8d04aa1e9c4698b2320a9393e12f83788c3718bc4b58449039a01540dd896700b23c6c1bd861b1e52267c2a487db08ee1f543db8b611c9e16e2794c389070e18bc4b58449130614640e6898f12ee0c5c165801b0032002400e877d03b61e0c15783d7126e2c5417b82f501ca07b409c81370a8e0d544bf821904923d1c46084eb1e513d1e3c18941120a24fc6388939178e1624795860f0b8610aa794c0e504aa1dec29a867716be10da224c53d2109076e3be8519039a263c317896b12ee0c5c1658965003600640078783127224fc49b894112862f1c61b8c71162a241440482f705ea0f8407281ab027204dc2a3835512fe0864215800301723cac27d82d30b260fec40d886103b510ae4b2895d001e03ec41d883f1df61fd440988b509a63b841fb83f1006a1fcc22481fd096a10aa78dc1cd00aa06ec69e839d16c534f628c81cd131e18bc4b58977062e259400d8019001e002469e82f701ca04e42a4853d128a260c3c18939128630dc40482cf05a20f741ed885704d202640d58efb107603ea69ec0091136250c21e861e90af07344c78977062e0f740d583db0a3218bc4b582cb0036006400480e5027204dc2a485470a7a0d544a2897f130608643c18f2b127224dc07d8c37162a20ec16782f510be09a40e082231eb2076a3a2c89b128631ca17ec74905f9186e4bb825500ae00241ce839f11a60dc43a287d8839b00240e6800d0c36268c42b85db2121215e3f589770c36268c1d5862f12d600240e6800d0a860c5c42b80e505ee225c44d8b2512863c6c29684131e5223d430f80090f2a0d443c888ef0d2234f2794c2550f06267c3c886770ef53c6e30d89a3001207340068d3b89d6424242bc62f12d600240e6800d0a8630cc30d885713453236433820290af0024848485385560f3a30dc62f12d600240e6800d0a86178c3ef87d10faa0aac30d8853025a041485c863290a7150c4b3801b003204e429981b716c1186e317896b1e8e36b20e6c62f12d625dc0048519039a156c860835111de214c4d187e3191a215c4bb862f12d6073400485190ab6214c4d187e30f22430c4c18317003600646c481390c3642ec33d4c8d92ee095402a8009073a0e7c3ea87d311a6179c2f485dd20792c8e12f83bf06f1215e2ad87e30f221a443e8871d1646425a429c009212207343f4897707560024317896b0a32156c860835111de0c5c42982f503ee425a429c7e90b3e1ecc85d8893186e0b3c0ea8f1a8db704e408a8d89033a1f52314c26306ed0736861898312ee1804317896b062e00244a286db0ab225fc42989a3191a1e1449c8937128630dc58a88091e2618940e683a71c5e0f840da885510ae204469d4625862e0ea407b82f6839b25dc18b90c3130600244a2862f12d61b6c2ac8c8d0f0a24e461b8f13126e2f8c49f8c7112fe0b2c4b2895d003600640e6880f1602106428e8521095e039407a8447089a0fdc1f6803504320d5409b86290c4a3dc479482ce9ee325944ae800f03a307447b841cd92ee0c5c861898300122514317896b0db6156442989a3191a1e1449c8c371e2624dc5f1893f18e225fc4b2895d001e34ec40688111046106428e8521095e03d422383f707da206c3f98387039a0b3a789c3891e2534ee3c28939178e25940078d3b06f60e1c3fa87df21a132364bf801f003a1a4434f8699191942be3f287d09a771e1449c893f186e31c416882cf017225944ae800f215e1fcc0e481cd006a34ea857c965001e0fb420a84f7088e112c24490af0069407e4ae800f05e6070480f4223855e07b400c801d0d22088c124896ea1a71e0c42ccc1b07b9214e317896b0db615644bf90c3130600244a289770c020c5c4b2895d07561e0c49c893712862f1c58a8be310120bdc30b80f70fd6175442983dd07b6) (q (ReplayFast.packedGroup 6 0x2c047968efb0fea07bc40c82f505f2308c3054d03803600642e28b6d1b6e147a64fc1db039a01242af898312ee261c0048945062e1e0c4a08905126e2f8c58a896f1a060e9c17a81ff193d340e4b78977062e076c4c381cd131e00244a28783127230dc02489831e26157c49b8b150c4a250c4048941120a2f8c69e82f705ea03d47b88d0303fa327e4cb8c9f0b7637b264fc51d0826327a681c783126e2f8c4b2895d001e3cb42e2851d2086107c68182029ee30e1c1678f4784d20f6a69ec1db039a01242af843b12ee0c5c4c3898f001225143c18983126e2c543128941120a2f8c49f8b25043e234c4b2895d001e0e7442780f505e6308c28e8413193e23d482187dd0fa6007c00c801d0e3a384c348869308d6264c3a98664993f263c00f801900121ae423584cf0c1616244608ded0be617c417e8083191b082c3464c23873a1e0c49f8b2504aa015c00485bb0b7a146c4608c23132e1f6417e874b0e7e055413183789847388c33a484f92ee0c5c0ed8987039a263c3c18939186e3c4c49b8b150c4a250c4048be3178e25944ae800f05f2147c29085bd1f0617144278827028e22fc04d8b2309ee0f9458184289647259400786051df60e1c20cc66f059d03164b2800f05a22c8c27c409b8172026a024c97703b6261c0e6898f0012251418b8783126e2c543128be30c5e25ac4b2895d0aa625fc1f683a70832012400180f505f2147c29085c5083a323441340498f06250c4048941120a24dc5f18939186e25944ae80491f063e3c580404989e625944ae8833018a40ec64f8048818b06c41e980c505a1012641984f312ca003c0048049018a0b441c387f52136134c46085bd0c2501260248389207110664bb800907da0e9c0ed8987039a263c4a283170f0624dc58a8625128224145f1862f12d60b2c4b2895d0036006410c835518463e0c5808419207636dc2914c23859608641aa800907da0e74279897703b6261c0e6898f128a0c5c3c18941120a24e461b88331a7a308c1c482d11faa3ca62de8f1ba136230269ec00907da0e744bb81db130e251418b8783126e2f8c58a82f903ee265c28f85bb0e6a1f62611c97703b6261c0e683170f0624e461b8009043e234c317896b04aa015400d801901ca03d409b80c50376063c1688bc386f60dca1f6c977039a263c0048945062e1e0c4a18809126e2c54317896b0596015400d801905ee039436d83ed04320d5409b8857834a06ec0c98813831e34ea36dc3890362434a1f6c1db130e25dc18b81cd131e1e0c49b8b1505ee03d417a84f30c4a25044828be312ca2574007800907da0e1c84d88c10b7a3b8c28e87f51036106420a8b0103f21fda1f6c1db130e25dc18b81cd131e1e0c49b8b1505ee03d417a86251286202449f8c71127230dc317896512ba0b4436d83da843f25dc0ed8987039a263c317896b062e25944ae8009073e0df410f894907da15542a9894512fe1e0c8698939127e24dc4a181b1035630dc6388b1510120b3c16882f505ee0f6c04c821b0db7088c71780c5106220dc4118813006a3e4a1f6c00908560fb44a2442b83b60734317896b00aa006c00c80090fb6416436d421f843e0fb44cf837d12ee0c5c3ed8bc287db0b2c02b805506ba0e6c1be8977073e076c4c3862f12d60c5c00d80190f06434c49b81a5162a431c09c421f8596015c02a835d07360df4317896b12ee0c5c004821f18f2267c2ae897f0856224c5e38c371e260b3c16880b920a21f6c1a887b711de161c27b83f707da3dc2215c62f12d6087c63c899f0aba25fc1be8977073e0d7418b8055003e002400e82f520a21e3c1a888ef070707dc4cb8c8b187a264a10fc977073e076c4c3862f12d60c5c49c893f126e2f1c61b8c71162a189417a842b0aba25fc4bb831706fa0b3c0e082d101723c4c0e6898f03b6261c165805700aa0d741cd862f12d625944ae800f001241443ed83510f6e23bc2c38383043e07cc10e8f931ea510ae4bb831706fa24e461b82cf03b6261c1cf8937162a0bd40e081ed0c4a3c4c4a1880917c607344c784f312ca257400c800f001200744a2855f07b60abc1348e2f04363cb44b785c50492147435c842511e9076e317896b12ee0c5c0048c230a9225143c189431012076c4bd839f06fa1e843eb89a3034a34f20edc977001218bc4b581cd131e076c224898310ae06640cd818f02aa23042c4842b07563a365b189a288570024317896b184615244a281cd03b60414224898312ee0c5c4c78f2b0596006c00c813706aa08643c18939186e3c4c4a188091282241449b8b15127e31c45e3854712fe060428c82f708560bd242bc977062e18bc4b581cd03b6041422489830012308c2a48945131e1e0c49c8c371e26250c4048941120a24dc58a893f18e22f1c2a3897f03021464165801b00323a341ce81a10782064c17b82f5134604dc1aa879f04322304275857f0b0e3cac215c857070e10aa746c1db12ee09541b9837b1d1a0eac4d185f716c53a36317896b039a076c224898312ee0c5c0048c230a9225144c78783127230dc16880b9059e250c4048937162a060428c8965001e34ec17b83db034a03ec13488571df620ea611c62f12d607340ed810500fa25dc02a801b0032002409c81a520ae064c0c78c2313461f6474687d71a66234a746c1db0c5e25ac08280190036) (ReplayFast.packedGroup 6 0x2400e82ed06f60f740d2813911fa03bc0d9800d131e0e444bd80091fbe423a062c04912e625dc12a801b00120074175834d11de07dc4cb87ed17f501264bb804913460eac10a80c5039a255c4048856839b0854317896b0032006c4bb81db130e0c5c02489a30756031417b80e50272069431290c1039a263c2e3896512ba003c00487c70f3e38d442b88c1115622b484d888911d63074482898318f2267c5b6860f06a22c044778b571df5031610a80c503b6261c0e6898f0092268c2e38977075618bc4b580550036006444c8895105622ac28f80e5043e04e210ac1db130e07344c780491346171c4bb83ab0c5e25ac18b896512ba006c00c800f042a090463c899f0aaa15744c1897f05fa224c44c8895178e30dc41589051156254c30b851f0baa3b847b887c701ca03dc3fa81371602069463342fd92ee0734317896b042a01244d180c507560c5c02a801b00320bdc0728137034a06ec0c782fd12ae202469d42fd839a015410a801b0c5e25ac00c897703b6261c18b804913460eac17b80e5026e06ec0c781a501ea0bd4312898f048231e44cf855d12fe03142e3825512ca257400780090f421f1c4698e3506e634ec1bd88ab111223ac16785d50a3a07048464241818a25dc02489a307560734317896b062e015400d8019126e250c58a880905ee039409b821f834a204c0dd421583b6261c0e6898f0092268c2e3897707560c5c1658009042a0e0c4a283550f0624dc5df8b1517c61f1c17a879d0e3a147410f892d082619a417e899704820fb21c1c21503b6261c0e6898f0092268c2e38977075618bc4b58317003e002400e85550aba0d443c7898312fe23bc647838305ea07dc4cb8c8b13260fec0ea84190e3a1f1c4a9890d0c911066343863b21010e0e44c88951056254c662851d0f8e265c209871d0d1908560ed8987039a263c02489a30b8e25dc1d5862f12d60c5c00481ed05ea226444a889b1056254c4a187c718f21e7438e899f0a3a24b41a8878f0826317410a40c592ee01244d183ab0c5e25ac18b801b003200241c1807d033a064c09b80c503da084417a8351113624f44a240c58706064c317896b0032006c0ce813700fa07340ed898712ee01244d183ab131e171c18b80570012031415d8351048225143c18937177e2c545f187c705ea14743ce871d0cd2104c496899707db18ec34440c58706064c317896b0032006c0ce8139026e060403f81cd03b6261c4bb804913460eac4c785c7062e25944ae800f00120bf44bf821f0aaa0d443c6898311de031438e87c712a62554444889511d624145ab8f1305ea175477081f310490e0e0e681db009218bc4b580550036006400481bb022a0f3c4298139026e020414e82a705fa087c3c680c585fa03144bf421f92fe25dc02489a30756076c0e6821e85fb076c4c381cd131e01244d185c712ee0eac317896b062e0b2c00c8009003a15744a283550f06092449b86b9177e2c545f188f50f8e0bd4334851c818b25dc02489a30756076c0e6862f12d6016421d84e3018a25bc1a8821f87da157a062c2cb04320d543c787708093076c4c381cd0c5e25ac00d80190012087c4698049018a0e0c44c882b08320bf41df83c10106045409c81370aba0d443c6878f12fe08446d687d10b761324662907288330124317896b0aaa10aa17ec2fd039a002410f88d300920314317896b0036006436e8139083204da36ec2fd00fa002410f88d303b636240cb8d330fb110663c687d30dba1f5217ec383113220ac0e68009009203140ed89870c5e25ac00d8019022a04e409b855d0f1a25fc3e987d505fa16ec8384383839a002410f88d3009203140ed89870c5e25ac4bb83170036006420c8139026e15542ae878d06a225fc4778c8f0706015402c884f0f6e0e741df83c10b720bd404185f103ee1f443a4899687070734004821f11a60124062801b0c5e25ac00c8419026e04e42ae835111de323c4bf855513061e3c3c6897703b6261c18b801f003a0dec427839d07060bd2427c0090fa61f5438e85bb0dba0bf46f588f48dbb095402b805500b201f42f9819b0b720de43d986dd04c51066024800903b604546c4819d0fb61f52062c0550fb64162024c00912ee076c4c381cd131e18bc4b58317003600644a287831282241402480c51292404c2c3841902720694794860e8833012400480c51292404c4a2897703b6261c18b8783126e2c544a1880910ae0e746c490c70f5e1f52062c009043e07344c7894512ee076c4c383170f0624dc58a89431012012442b8c9f17c624e461b8bc712ca25740078f1308320be428f8521109e3e0c0628b23017213dc80f83f710fe0b3a20cc1db130e002410f88d3039a263c4a28977062e1e0c49b8b15128620240248857073a327c3128941120a2f8c49c8c370c5e25ac12a896512ba015400d8019001e03941798139184606940dd818f16da183c1b98b0106f6106477d485792ee0734317896b062e015400d801905ee039442b8138993f25dc317896b062e006c00c83a71c5e40841f080e5219501264bb81db130e07344c78009128a0c5c3c18941120a24dc5f18b150c5e25ac16580491306327c10c83551a0634f41d381f305e934f64bb831703b6261c0e6898f0f0624e461b8b571e2624dc58a8625128224145e38009043e234c4b2895d001e))) (q (ReplayFast.packedGroup 6 0x3144c9804904aa1e1c3fd86a1132e326c4b74c2381ca00244ab8783126e2f8c61141918012266c483801b003206442a7853d131e261c63c893717c604bc09b80e518473c6c604c5bd0a3d04be024825500aa04bc0dd8193061906462798055003600640a0813d0322422c0dd46278092015400d80191d7a15540a0813d2026064431381ba980f01242a48f74964703144c9869500920954186830b01ca041c0f68987083a41224abc009062a266c4838957065623ba4abc957133e1b2418a8d2a938b16ec3ea499b84aa39b24bbc0490032007435b901c92cf1a843bf4957862a095400d801d065e24f6175897287bf012400d8019073a0c244e283de91cf1a0c29a48958fb21d5c3ea4857820e150c6194855837218ca2eac2a7042510ae004842b006624942ab8551131e260c26bc1b3017e0482215c123024a02fc0d98269a0fe263a062c01f003a42b400f801d018a3bf20e6c37b00920e741e183c507ba020c0d98c0b131d031606286391336199c02481cd134609a43ee804904aa1f4c3ea8dad0e7a067c1f6c213062509a61de87a512f5088e024825506160c4c083835a839b00243ce8fe3125906d6149828b07b5047631c8f0c818b1c3c84f404984aa259c00d801d009225cc062899305da04744b788e7213d0476004811d11ea03144c983ed12ee17544a281cd1e323e7208ec0c51326007c00e90aa818b00242ea894507da25dc0e6804912e6006400e8783126e250c58a880910ae0f6c1ee82af023a249444a8987018a1b2c0da824f03da0d2c21540c5839a0fb400485d5128a03143c189431012215c1ee811d124a22544c38937162a21541ed822304da25044828be312722f1c4b2895d001e23bc13482b11306135c49e896b0ab2263c0d58957104e206c2e2848b0922182a4abc0090baa25144bb81cd0f0624e45e38937162a2f8c1f689431012215c1ee822307b609b408e892510aa22544c388ef056209a44c184d7127a1a8449f8c03009225740078811106a00dc06184fb0c860fd411581ef0fed24f61f68977039a25944ae800f01de069c6b782fb0a4212d40f788231d6e3d4a44ac0c50012151c29f88fd0366263a42ac3ed12ee002406281cd05ee039c07a896b0a8e003226bc0090baa25140e687831286202449c8bc707da185a111c009023a24940e683ed0baa25143c189431012215c1ed82af127230bc42a81ed044606d4477821b0c8d09a62ea80c5009225cc12a801b003a154c6c841b5803200743658248823b073400485d5128a1e0c49c8c2f0d3e04741348d31036909a600485d5128a215c08e869f039a0fb43c1894310120f6c49c8c2f04d2191a0dac1cd07da00242ea89450f06250c404885707b6047442a828b0d3e0f7449f8c71127230bc4b2800f112a05843fa887d036a0ad44c1821b1e49047600485d5128a07341f689770f0624dc58a82f512ca0474248800f039a0fb400485d5128a1e0c4a1880910ae0f6c13683dd02c21fd446b887d0d3e24fc638828b036a0ad44c1822107f6113c2258609095a135a08ec1cd07da25dc00485d5128a1e0c4a1880910ae0f6c136869f07ba24dc58a893f18e201244b982550036007442a889507f2122c227822112de0bac1a588fd023a0bda44ac0090baa251442b88550d3e07341f68783128620241ee83db127e31c444a81b5129121564bb80090baa25140e68783126e2c541f682f4836b259400788550fea21f412a801b003a01244b982eb0baa031414582b504320d642a781b50356263a42ac0c5036206b44c7854f12d506d612a801b003a01244b982eb0baa25944ae800f19c61fd4411885510fa0ad410c822106b2045c22481b51f26261a44ac0090baa25140e68c0690ff2f1c59e48578092204e4b982550036007482546dd8c2a12bc26a43ed80120fb22eac5d5134601244b9825500360074176839120d91756062825500360074024897305d61e344bb8057001217541ce839f11a61f4c65a87d51b5a1cbc131819b06f11756004905d0012175447a804912e6095400d801d05d60d3c47e834d11de03140e689770dba263c2ab904712fd1b7600485d511ea25dc024897304aa006c00e82eb069a23bc0fb81cd069e23f407782fb112a1b722eac009009225cc12a801b003a0bac1a788fd069a23bc062878f0f1a07344bb801f1916264c21e898701de1754409898f0a9a155c4c1897f191e0fec17b80331126225c44c8bc718e2309c41584f71e12049428f8587099e069466e481392ee0734062825500360074024897305d610f44c38009069e23f4077878d0baa367c36ec8ab05da18be1bd8f908bab0e74600442b91fa03bc17d44198bce020a062c009018a0fb64bb839f11a601241c1c97305fb095400d801d119503160e680c4842b1ecc2cf88c0839b01244b98255062a39b2062c04912e6095400d8009003a07344498897112a226c6178bc7164a22ac4a18783133e0bac176834d069e0dec47788fd07ba0f6c15882b3034e06cc0d6898f018a1fb48498bfb11ea30244c98671048208544a4424192ca257400786710cda12dc58087f507fa191410fc49109ed08560048bfb11ea42244c3841d20a61e420e6c009039a22ac60e861f12ee0bd4024897304aa006c004801d05d60d3447781f7132e076e3f38bfa839b25dc17b80e5009225cc12a801b0032) (q (ReplayFast.packedGroup 6 0x2c8e2708468909f25ec12a801f00360074427499b8f4e25ea427c4e50a2a421417685870a6e263c3d78b6703663d042dd83dd13460e743ea422380122304024822307070ef43cf89a284470024333805507da056c4278383001223bc062899304462f14732484f8012015433383ed02b62304062899311de1a5c097895700921bd417e89070446223461b8bd312721e1c4cf8349211223f44c180bf09f2161c2c487b30fd2263a111c00911de04bc4ab80c51326012412a82cb03aa088c1a4908911fa260c05f8bc305a9088e33382550446385c10943ed8092095403e810d07d9189e07680e920850fc629c908487630314668899285cb133c157876c842b0fbc3244191899e11aa097c12f12f600244cd890706fa189c4a280c5132606444c18957009209541d88925042a0b94619830d061624e461b89ad05a225bc05f8209109e25aa172c97b0012266c483837d07e2189c4a280c51326255c00c801d073a1e0c783894312de202412782af07b508561f880090c4e25144ab801f003213642358413085a10bc4c388f50f06359c607412f87e2095400f801b0032002400e821505ca241c097800d07622494850898f16460f7c26c842d08d52c8e0048627128a06444c1895700920954619830d1282309c26b43df80920eec1dc808287630fc40048627128a06444c18957018a264c0248019003a1a7c1fd87871272250c61788090cf625bc125820d049e23d41578b75180e02fc166896b07be2c8a097c2150012007412a801b05ca241c1f88627128a03144c981911306255c02480190f0624e449b8c2f17c604bc4bf869f0cf625bc125820d11ea1074607412f83220024313894512ae1e0c49b8be307e2012412a812f0826148460780e5132e0c34187820f085e0eec041412f8a32012400f801b003211ac23684e109b2158c097898f026e039408183b11e96020c2dd89a30e7a0ee43ec4c0f92ae03144c9804904aa148457f80e5181d34c60f6824a9a0703144c984cf09c225fc1fd8ec0842b0dec0248255042a268c1de87dd061a1f4c3ea819f1b59085600482fd120e340c06289930322260c4ab8627128a1e0c49c8c2f07e2012400f8019003a085437a8ccf115e24944b784e10496083423581ed11ea104c57f421580120bf44838d030fd606444c189570c4e25143c18943101224dc5f18939178e0fc40248255042a0c341ce83bb07720f6c04182af1ca908563f580091a62085269dc59f0f6534c60728d31130e34ce2e8851e9a6303144c9804900124284083897f1fea23f2681c1911306255c0048627128a1e0c4a188091282309c49b8be3131e340c07284d71e96261a681c98f0092095402a801b00320c341ce83bb1cba413a26bc0490012039408384d711f924f60d9812087e3095400d801d07e224f2427c10301050fc64ab80090c4e25143488787127e31c46018939186e2f1c61780c5132606444c1895d001e213c4b786cb0d6625fc47a83fb0c8a2dd413881cf180e02e405f80c11a06122c24883f1089e2c7c40680349a0725944ae800f0fea338c4078cdd963e00d420b844a980f2f1c27d484f8d2203144c9800903aa19ec49286b111ea3e041fe87e387ea03144c981d512ca257400782d316ae02fc7a8467b818a264c0ea8b748c4f03144c98191130600244cd89070c4e263c3f487950f26156c2ab88fd12fe02fc1fd84fb11c22d246fb46278322255c30087e3134633744b58c070c4e15744c3897f130600244cd89070fb61e4c348884f12f60df433d484f8fb601241de884e99bb1f8c4d186010012266c48380490322260c12a811718ce0c343ed8cdd0f2a1f54294856099bb1e542a28e670fa9319e024839d077a3efc4bd47e38012266c48380490322260c12a87e70f2a1e4c34887e311fa319c186830f073a337449286cd0d6a175266ec0c5132606cc05f8cdd19123ac266ec0bf108621145e388ab1e423d8c72e4c67836602fc062899312ae00240728121108621046178bc717c63d2c006854512fe0fec7908c238b0e3a9432247e380121f9c3c987950c02266c48380c5132606444c1801b0032301c2ae812f130e25fc09b83fb01ca3d2c4748c2f1bed189e02a801b0032362a0c8c1910fc6268c3f380090c4e23f43ca87930a9a15444bf9089130e263c2e381b30d22002435788f5083a319c3078c231205319e4c785c70012161c6f487b30e3e1bfc49647e38012064431388fd2112261c4ab87e3131e06cc3ed909b0f2a1e4c46085510b7a25fc61188ab1206183c2c387b30f6e07343a787d2984723ac66290828fc715343f187948323308c85f8009128a266c4ab89870f0624dc5f18c230322012412a909b1182106418680e51cce147c31ac6351d711066004909b118201243cf89a3078a18d41e18418984700244a2819111fa255c0248255003e00644c781b31846319c4c38783126e25045f18905213623042de8b670a3a184c2c38413099e404c2b2830d08d60e74869837b194d319e004899b120e012412a8c9f0619308e4c78009032223f44cd8907184600346338c9f873a13944ab80c513260124004909b1bfe24ec46085390b0e25fc34f87871092250c2e0880913463eb4645c3bd11a5319e0048191131e308c00684e511fa06cc6198941120a426c6ff893b118214a42c3860f18bb17047464c3392ae) (ReplayFast.packedGroup 6 0x24dc5f18b971282309c6018939185e104c20e851b124a049442782210a9619b443c898287b30fb40628993001223bc34b8223130e25143fd893f164a24dc5f18b97128620244a08c27180624e4617812f12ae095400d801d07b216f42e488c109ce260c22488fd06b606cc24282ed0a360dec090812512be02f442a43d987da03144c9800911de1a5c1118987128a1fec49f8b25126e2f8c5cb8943101225044828c03025e255c00f801b00321474662851f0826108c49280e509ae252427388c107b225ac2a9901308d204e42c384cf1c6d0f66062899300122514477869704aa25944ae801b001e045c0d98b6701da03a41ad858d0b163bac336889d07b2209226bc009018a264c4a287fb126e2f8c1118987198a249428e84130c022504482893f180624e4617801f003213cc22488fd0ac606cc71d846887db088c4c3800911de03144c9801f00320fb44c784d709e6174c33d89450ff624e449f8937128230bc6388be3120a112447e856303661f8c492867d0a3a364c309467d801203144c988ef0446261c26b867b128a1fec49f8c710ba624e4617844911fa1f8c49284f307da158c4c7801f003216ec2e385bd13461214209846908da1d943ac87d08cf7088c4c384d707da263c00488ef025e255c02483430692241c47e80bf0366188c42188e91202322449286270b8e268c63387db1389189e097801f003214743098413099e11a43c7846a89af0fb44c78223130e00240978049003e006c4a484d7069223f428a8dff0366161c2a8897f083a426c46085bd1b42147226bc00912920fb41118987018a264c4a287fb126e2f8c78d8009128a263c00f801b0b7a33144928dff0aa623f433e8b6687db00241f688c109ae252400f801b0b5a145226bc0c5132600244778697025e255c02485d309ae24444898b4917a62f8449f8787133e0d0c1a4890711fa075405f8cd305aa161c85d45d3818a264c34b812f12ae0124004886d180624fc3c3899f06860d2448388fd017e188a26bc0c51326002447784d703aa25cc17e899a89af002422480c51326088c47786970cce04bc5ba89250ba6267c2ab84e109ad174e0628993001223bc7c083f507fa1a5c32386f5089223f4111898712ae25944ae800f0ff624e449f8937178e2c945f18b970ba619ec336889d0c4e3cc427c8b010b221fd233dc223130e03144c987fb126e2f8c2e9800911de1a5c49f8b25172e24e45e3896512ba003c77580b501d213e469985871785174e07685d28c4f02f41158229023621542e9c5d30a3d11260628993001223bc34b812f12ae01241a48341128a241c3fd88af03aa24e47c08b75186e1b9a1f6c0c5132600244778697025e255c02483ed130609041a48341128a241c3fd88af03aa24e449f8c2f186e300c33d42418446261c06289930ad2180400488ef0d2e04bc4ab804911fa11241a189450ff624e449f8c2f180631c459284850daa19b438e82411026189c0e5864704521bd41578d030fd61dba409c71d0e4e268c2ee90ae848303144c98957001223bc34b812f009211241a189450ff624fc60186010ad223f436a889d0446261c592866d0e3a121449b8be3172e250c4048941184e24e45e38c2f0a3e16ec4098879035a090439390af1345227615981d3045121e61118987018a264c00488ef0d2e255c4b2895d001e048409280bd016a21541f08229052e072c8214855818a264c4b2895d001e0acc15882251ece1922409c5bb009200240d385d7031a268c1ee87d91026322a36ac4850446261c0628993001223bc34b87fb127e2c9449b8be3172e250c4048941184e24e45e3895703ea07c4313851f0daa069c0c6812504420f8236ac1f503e2189c062899312ca25740078b012086227405a84f909f604841fe81ad0b2d189e4b2895d001e189a242c223130e03144c9800911de1a5c3fd893f164a24dc5f18b97127230bc4a0895712ca2574007852115fe19ac07680e903ea3bac58083f5104221e432284850daa11d2427c01f00322c8a224c00911fa088c4c388ef025e255c0628993120e0d6c05f8623118e1f8c492855708911f8e34b841d07f63ea2224c957001223bc48388fd017e188c463812f06b6088c4c380c513261a5c22444d780aa007c00c847108d21e2c21c8e7900fe2152224c01f0032340c82243ed8b3624ea111c12f0092255c11184eb0892263c2ed885709ae0bf41f644d7801223f4477890706b642242a089830a5e02fc07286231086048c01990b488930fb411184eb00920024477812f12ae007c00c82fd120e11244cf8349211223f44c181b3017e188c421890109ae322449285450a5e38f48224449818a264c00488ef07da0bf448381d50d2e04bc4ab877d0ff622bc1ad8939127e11246178c371806260c33dcf810cf61b9e24787e28c4703144c981d517ad0fb64bd87a11346255c4bd8813001204bc02488ef0446303c4b98343128a0d0447e80c513261fec4a18809109e260c49f8b2518e213ac34b866700aa17b45e283ed131e14fc4bf80330dce0c0c08687d502b2188c2bf43ed83660f741ce83ed1b5a1f62607c97b12ae03144c98697135a30dc49c8787133e00244099089130630f44928545025e222c5928f05178b13ac02485ed0a5a14bc20983031c4619aa409c37d10252f0e59389a28447002446082231335)))) (q (q (ReplayFast.packedGroup 6 0x23bc0ea8349128a255c3508787127230dc67688d30446265c1de801b8fba300200cc73f0fa5003e007897305fa25ec782800f12e6095400d801d05da255c004812f00920d0c4a280c513260cfc47786a10f0e250c4048223132e1cd40e68b4c801f088c4cb8227001e007c4558387003200244bb907f11de263c159895e803f22240628993001e075c4ab8b3a801f00241138223132e255c00f890d108a21bc4648c1d0c3e00244a4907f131e06cc0628993001225dc47781d52112261c4b2895d001e076c2a8842b12fe323c076803319120ec47c9822b045e02ec1fc828b1049007e00482271292426c460890300ae0fb437a8019211241fc3f38987131e06cc2de860f0b0e1eca00cc0570012007c1bd837d0032234a02bc8ab0012089c4a481170596012412a838309ae015c189839d1cba10644c74057822e0b2c1118997025e012402b820d041e0d6c15d86ff0e5a1abc3f3876a89af0024113894904aa088c4cb81170c761dec272909b00b20444242c07f08fe201a1c1c009044e252412a80490446265c08b863b0ef61394481909b11820b2c097837b06fa234c242835b041a0e0c1898373032e04421c1c38300911216004894904aa088c4cb863b0ef613944c3909b118204bc83f848487db240c00482271292426c460812f07da0dec1be88d30032422483f8987090b263c2de81b30c1e161c809878d0f6d00660048117044e252445582cb025e0d6c242898f036601241118997041a255c12a8057003200743598249055e0adc1f08263199112162d6900487db240c4558009044e252484d88c1018a264c111899712ae25944ae800f003e25dc844907f03b623bc4c3898f0aa207540d98e5d12be16f44bf8c8f051a3b8c30780332076191c2c6891119c6309c7c28822803f22ac00482271292045c16580490446265c097895704aa007c00d8019003a0d6c10686b304920abc1f183db034a06cc1ce898f062616b43f585151fca1dd473386870f6609063a98630844f02fc06289930596045c1118997025e255c00f80190012089c1c383d9186e22a449c83ed11de0d6c159895f0892263c49285570d6a41a2113c0bf018a264c4ab824103aa2f3405f822709f511261fd8bd12161089e4ab80bf018a264c12081d517ae22a4421812f0596045c10c835b00120fec49282d311162d2466985870892155c3c6898f0366049c3db87b306f61bd41f182270c8d11261208223132e04bc16581170432076c1ad42418446265c4ab896f07da24e44a08c2704810fb60048049025e0d1c4a289570f0509064b780bf018a264c4b2801f0032003c0048c3705a63c4c0e78c0707fa0fec1fa87f5124a0fb440786b9001a00e4218812708da06cc29f898e84470024024812f04460cfc4838347128a0d1447e8241130603144c9895704321fec49c8941184e30dc05f83d920060df44698f13089200345e58c07009203144c98965001e0ff41fd87f50ffa203c47b8039024e06cc4c785970f3e268c2f183bd219d1126062899312ae0024024812f04460cfc4838347128a1fec49c8c37068a23f41208983017e0f644a188091282309c49b8be3127e2c945e38693043225944ae800f172e13ec1fe83fb07ea0b4c0e783ed0712185c68281ad20360f8c07687f3051a2c021f6c96512ba003c67187f5163e203c0748b5487b30e1c0eb82d4848303144c98009009204bc1118347128a1fec49b8be30482263c84d88c107b225fc1f6898707e710741f8c5bd0a390fb6004909b118204bc0248223068a23f4120898f068e251427283ed1fe62d9c2dd8c5c87db09044c78009009204bc1118347128a0cfc4838345193e23f21ecc00907b20fc400643d98012426c460812f0092088c1a288fd0482263c0d980c513260d1c4a287fb1282241449b8be3003e00642de851d0c26104c2678cea84d310dc29a4241818a264c0048049025e088c1a389450ff624dc5f1833f068a16b42879013130e152c4bf8f1b198a16ec31a422387b20904134800907da09044a484e711820f641118987003e00642de83f30a3a331420989250aa21b1c23643f380120fb4120894909ce230411189870b7a012409783d9069223f40d98343120e23bc062899311d223ac61789031cca183c37a858720261e343d942418012012409783d9069223f41a1890707da088c4c380c5132623bc34b895709e602fc27886230482210c46388e91202245c4c787e30366249409086270a3616ec2e3866b13461c7463387d887b30fb41118987018a264c00489450ff624dc5f183d9131e112447e83f30a3a331420984d688930f644c780c5132600244a287fb127e300c49c8c2f0892422a1f9c3d9131e00244a283ed0446261c09782550036007408b835b05da0dec24281a7035a0fcc209841d09af2494427854b1306090427843f3818a264c00488ef0d2e088c4c387fb127e2c9449b8be3172e250c4048939185e255c024825512ca25740078aff0a4207b40fa80e501d22c041898eeb073a0f6c159821b0fea0fcc7c0448584aa006c00e812f022e0d6c176837b018a264c00489450ff6250c404893717c6088c4c3895700920f741ce848515fe14840f680e5062512160628993001225143fd89431012255c12a801b003a04bc08b835b05da0dec1ee818d07c60f644c788ef0d2e088c4c3893f164a) (q (ReplayFast.packedGroup 6 0x335c4f689e9049a050409f820d180d30ce039807100ea35b42e885c717a228242cf8a0c981f050409f8c07813a0452600cc571aa52e862818a150d4e1a441298bd11c312bce2818a150d62140c579825317a2285404a808f08de104c5d08bf79da21e0a5eec6f50ed92f4604a80910b76171c3168a0c97430244047831519ae27a409f8141013a2cc2579c503142a0254048808f0d562e8423784711402104c1f58af311d220ac5e3894109f61e0c058831519ae3772579c503142a0254048808f0a3a14842dd85c701ca2834316858709ee2f1c49c87830aeb0c5409f8cd713d1140e04a808f0aea2bcc49b8be30a062f144fe851d08261af42374bc597c63312281c2530a052bce28c877f0cce025404780750d221a645cc89fc8aeb171c506807100e601d42e88a09012216ec04a859f0c59140e5e68a0d0b8e28445e68a0d0ff624dc5f18939185e1a4c57989e917ae2f14048808f12ee331428f857513fa039428185d2978b40343248bc50cce14640ea89ed181a10744fe86cb17152f363f580a095e728443fd893717c61ef428c807100ea17f45eb8bcd17a2403408b87fb127230bc349807300e201d432286f50f3e282402880530f7232b457983911f412f5e029851d081e15d25e8c511179b01cc038807509ce2f263cf8a08978b27c45e1c0d90a212e6621c846e970f1a8c0ea8cb113592dde1c882bf06e12dbe49b8b1505f203d407782f5031224fc5928c030cda107471a90431046072c4068f4c96ab0c3c2ea830c966b0bac173817916692ce615f82e7071f0e341c78060966b0a140304b23858e251a58ec4a502fa018258dc2bf20992c4e4e285b3100e1d64585c3930f6927163db87b3072a1d624e0c6e707321eda4d1c6b304161a1a4cfc9f50016251a4cdc4e720d632b24cbc0c11dd2317c27c49938152399a4c7c9e9001623f24c6c31705e9261e0bc80dc8a4b149417a82f703ee03bc51b4525966e2b02280c051009e0ef41cd40a38de61dec05185010af21494278498385d6028c402497f8126023c124878f0489189e3ef862692f70f9428e497780e601c403a84e70a3a16f4504400980122dda4b9c009208125be0048ff08e0f0024383496b80123c024b2c00920592576004898c879700241e5495780123d8249dc0091e69246e0048f0e9223002474348c980123b5203cc00900f122a60048e7c90f30024735485580123a1203bc00900ed00b6004802c80f7002403d402f801200ba427c0091cf500c60048030908700244e0482180122f72409c00918b5201e0048bc8900b002448d4801801232aa3b0c00919411d660048b128ea7002459a474380122dba030c00900c11b9e0048b0a8d6b002459c4689810a258c33ec0bf03660f640938f49101e00e2313c0950122336a311c17d02e20dd2215d07d09f10da600487790eee00bc018802b16620da437a86230cfa23cc34486b50d1623d42158551128a1a4c3fd8939185e189c28a846b19f61d843db442b8c461b9c3db842b0fce2512215c0090c461b9c3db877906d219f477f8515005e00c43bb86b50d1623d447989250d2a1bd401587fb127230bc32381c70856036c4838e6511de1d8c124442b801210ac1b446e78c461b9a35ac6890c460da43bc8b310d6a1edc3a1846319f614523a1c6230d6a1edc373c67d06d22cc43bc871519f61b5620585148d6b1d741b4468980120da45988b1300120da43bc86230a1a128c33e840b0a2200c401581790f6e1a243ae846e8d131d841b4467d8e1e0da2313c3eb0c89188e0048369166232a22e9c5530271165e24a847e86d3002403b802d006201ec2cb8b290ba61ecc3dc8b270fce0dec49a89450c46189c1b485fd17ee23f433dc33b173118d665e88aa86d31de42bf836902de0562313d0911269188e1d588008ba7168c46085d30012168c4608b3117ba0e4c30fc7a711a5174e596879f1269165e2d68d1e8a1f1f3c29a44d784ea0982242c17102b511d618e8b8688572cc458944198c761a3a1f6c2e905da0d340f343df8b8e182a1d8c7df0f650e0e1fe83f516350bf62d184e70f7238b428a42d7801200bc01886910d2623d4145c63b0e5a1a2212acb97084611d441041cd8106015c09781cc844f1ac423542238a4212d428f40578c8e254402b41cd9dd62c04114826d0fe904be0fa8f310cd90316076851f030e0482041c1d300af072c58e4055839e0b4a024c0ef0241007e62084fa803b0d1c618400f817e1122004c01d1346420400480c513260124097800f12d60d04483834511de07541a4894512ae1a843c38939186e33b44698223132e18ec00f830107be1d0434784c3168d007e00480c513260124097800f12d60d04483834511de07541a4894512ae1a843c38939186e33b44698c2f0446265c00f80550dea394c02c80570105016631d874305ad015e024800f12d600244ab812f069225140628993068a23bc3508787127230dc1a0890703aa33b4469825502aa0dcc1bd8be680ab03144c986a11009007e00480c513260124097800f12d60d04483834511de07541a4894512ae1a843c38939186e33b44698223132e18ec12a805500b2007c1b9848502b5007e0048049025e003c4b58349128a255c0628993068a23bc3508787127230dc1a0890703aa330200ec009018a264c024812f001e25ac1a08907068a) (ReplayFast.packedGroup 6 0x25c0e380c514020fd41fe89a5010a258c1ce8ca113e21fe44f6861701051fe6049808f00e601c4122833f0ff20f3a650c39d018a28043278a11134a02144b1861707051fe6062864f04a61a040398071067e0d2c6f285630fbe1eda17ec66700e61b2c10940c58d0228743278a1104a61dd4039807100ea03141f582fd0a2202c43fc863b142a2cc434980cd01a627a47c683350f0224e46178c370c8a1bd47db87b893c30c4c11e830c8ff328646508a0513c2193c5088681143a014c062840b05fa0254047846f0862285434984130ff22c9449f8d8e8ff3193c5088681143a1a4c04a80930ff219ac510871d0fba1dc24f0cca1140a1dd4327825305fa144402980c508161a0450e869108aa2e44296809d0d9627b44f08b49127e1e04199833d198627c24f0c2fd018a0fac3278a1104a601c403a86450c921bd40ea87b30f722c9c4f887eb0bf60e444f04ca185fa03141f58681143a193c5088253023628847318b270dea333217ec64f018a0fac3408a1d14220bf450c8641193e1e747318a20993f1dfc371cb5b0c910bf63408a1d00a6193c062840b0a72152c23183eb1422094c3ba8095012601cc03880750c7628543fd8693127230bc32286f51ab628842fe879f14121b8c3b640c58c9e094c5088775012a023c03a85150a1a038c31d80c505fa11ac599cfcf08710bf665082fd0c9e094c3ba8515142214340718b31019a1a0403a809d0aca327c5994ca1818a193c5088681143a1dd4129850d0a2a038c31d8a150ff624dc5f1893f164a014459880d31cc203344f4809d0d261ddc049808f0a9614dc4fe8a05083a19c467f81ed13ea09241ad830e818b193c50882530eea145428680e3018a25fe37f8d1e818b01c4039807505fa282432782530eea1454508850d01c62cc40698f8d019a27a43408a1d066a02c431d8a150ff624e461b80551282309c49b8be3127e2c9404e80970d2626940428963141a32845998a05018a16f428e90431ab625fc3938a2099430bf43278a1104a61dd428a850d01c6327e6ad8e8a85fb193c12987750a2a284428680e3166203344f48681143a01d4039807101a63e3419a863b142a1fec49c8c37013e160c36f82fc991f168c6dc4c8b812a023c202846a8c9f18dc31c864f012a024c03980750e1e1db43b987dd0e99193e3408a1d0c6e285431c8a19012a024c348864f0efe24fc59286bd13fa322c448841d0cd61fe438e8a210fba1dba645c6391a9a2862644c15706ed319e1fd89fc988302440478315026e03fc6794b7d8eea151c0808268966718ec3ba8f2292ff1dd44d2808512c619ac33684130a6a281420e85cf084627f406286cb1dd627b23c6ccf70efd057e0af86d99fba135236ac8d709a91a067938c41040e1ddc039807100ea014c31f86810f1a285436c853b0aa21b5450289fd0162107459880d3013a3e344bf8b330f1e1b244f68b5503aa2df44fa497f80ea01cc03886d900a6081c620863f0daa39d459880d31f1a027c3c68a150aa227f429d8a05083a153450687750dbe25fc2c1890914122f8c1f84b33812a024c59946d98f1a18fc62086d913fa15146bf46d98d02310436c8d51140a286421e8cfc8db31b646208789012a024c6ab86d918821e2410389b58e9e1eca36cc78d142a1a046208095012626d45028d51083a317c38e872f0db237a451087730b8e1fb45064c5f812a024c63349b5812a024c4da8c5f18cf1bfc3b64c5f812a024c36c8b338fce1dca4dac78d012a024c03980750fce10f4689478d8c761abc59946818c7e3104029878d0aa227f420586950d0228523c6c6910c7e3104029840f0d02285434a89fd0a8a3392340c6910c7e3104049808f1b0e1a0433f8cb913da26d43c6824c8dc71b8c2be497f942a0144165863f1cc2310403986f51cca27b44bf82170d92200a62ec37b05a91b563ba85510da931063f38c4097a31dd404a809100e601c403a85bb17a218b45028a0d0a5e1704504857f014a2cc262dc7751995315e0ab85829883310451082070f661bfc6a94c418f221a44103877500a62fec35d86c7142a28444fe840b0a1a28041fd87b3087a1bd43a78a050c8a1f4448485bb178930ce0588126974315342ab8503140227f420e8ba0980f2bcc50a843d140a374c6a28a1097430fec28e864516a730bc4744af38e6a361a4dac05108b239844bf4503940a178c7f640a981520452244c093011e08341a2824c8237140c50a811b0d4e12222bac091011e0d0409f448982361a445d08af313fa2844129877f127230bc5e3848901ca024404783fb09f630cc05889f1027227a407789f5057a1e845ba89f9038e232a08dc503142a046c31d8d5282372bcc4fe8503142a2e8407285750f0624dc5f1893f18e2300c49c8bc716a62844129869f17a2046c244ca0100e601c403a80530f3e282427389b4823703944d28091011e02144b183fb0a3a13dc27d8413082a02c40b28f7b027227a4077811b13ea113c244868b03da08344f6808304552d4e3878af30a0628545d080e50aea1e0c49c8c37178e01cc03880750cba197c1f581c7180e3e346198a0116a601cc03880751f922f22619c091011e13ec05880bf1bc5301e32e805308122cc40698fc91b7115d6048808f0ae92e8657989fd0a06285428c80930122023c0388ba118661dfc3c186a5062a))) (q (q (ReplayFast.packedGroup 6 0x191c1fa84f50cde049c40d8b311022025c02b80388dbf1a0450e811f04aa193c1298a110d260314500877f000e10ac5068941120a3ba431e89fd0a8e27a419d807300e201d437a87b906f61e844fc839120063e3231ec42b141a193c5088681143a1a4c0628a01023e1dfc4a08905127230bc003808512c62dd46678ee10c8209c4650442b8c9e28443408a1d0d260314500811f0efe24e4617825504a614fc4fe8ccf030f1bd468f411f823e2f34506411f823e09543278a110d0228743498667018a2804129877500e601c403a877f127224dc6178b15030e27f421b8b75199e14c40e386f501ca1ee4215810713ea18f47c6831d05ee0eac655463d8d0228741c88db113f110ae1bd8681143a0314500864f14221a4c3bf89431012001c12a877700e601c403a89e9059227c41c882fd13f20c547a08b67144216242f68a0885fb0bac04e880485930cd480141878d022874062864f14221a4c3bf8943101224fc5928939186e047c12a8053081e094c3bb8095011e11c423484130a5619c40f682c90f720bf4215830f030d10ae4f4837b0d021ddc18a81b307ba0e74494831313f20e441ab42fd86f60244047807300e201d409f8139062a02c417082d11f190b2632786670dfe18f208fc2550c9e094c3ba8095012218b42978a0d023e193c5088681143a1a4c12a87750a5a104c06280950efe24fc592867100a6103c04780750cce10dc2388eed030f32fc4fa411f93d22cc432782530d0228740628a01000e095450886930eea01cc0388075021602944fa857f065228242c48848800f16ec12a864f14221a0450e86930cce0314500877500ea1dfc49c8c2f000e27f466786f5086e14b408f82550cce031434080750ace2df4598411f8c9e094c68f40078592193c5088681143a1a4c0628a010efe24dc58a893f164a24e461785bb04aa014c2078775012a024c047843b000e071c08f864507ea10ac36f81870396070459889ed0ce2104c235853505fa042c12289f5062a0be236fc71d0c9e16ec1298bd116a228820c3c93f164a10ec21584b9128620242dd82550a32193c5088681143a1a4c1298775134a0214039807112c601d42a3853f0c8227a45068b31012e1fcc3fb88bd084e19c414a88270b86061c50486df0af910ae12a85190c9e28443408a1d0d2626944b1866b0cda12d421381c1117a1fcc04b8b30823f001c3278a110d02287434980c514021dfc4a18809127e2c9449c8bc70b7609543ba89a5010a258c37a8271023e19ac3368413096a070429a852d0a8e14fc4f48a0d030e2cc408589f5065207fc7aa411f8c9e28443408a1d0d261dfc4a1880919620952003c64f14221a0450e86930efe250c404893f164a16ec12a877519ea001c338866d082610ac29640078c9e1a0450e8a110d2633d437a80c51402327c1fa843b05921dfc4a188091282309c49f8b250b76095428c8775134a02144b18cb10cd6104c25a84270a5a230c45f85470a7e20544f48a0d030e209c0fd81f5000e00e405a81b3023d061e32782530f720dec3408a1d031a061c19d83dc99731bd45934cb18c9e094c37a842b17a232ae5938a208857193c12986f50f720dec3408a1d0a8e14fc4f48a0d164e28843e2833b1f210b263278a110d022874349877f127e2c9449c8bc70b7609543338775012a024c03a80e5031614bc29a8413086e117433586710a8e14fc38e84b9052a27a450682c917ba33d2164c1ed018a28043408a1d0c9e28444d28093011e02144b181c7038209244f6833d1ead09563278a110d02287434980c5140226940428963140a1dfc49c893f126e30bc5e38c71164a2f8c5cb825513fa2dd466783fb083a331413884f709f619ac3388521214e059414a82c884ab01d433384390c9e28443408a1d0d260314502877f126e2f8c029840f012a023c235846904aa039428f864f14221a0450e86930efe24e4617825308561ecc37a8ca98dfe2346320864688571f743f58a210b8e283212ac6670eee095418a842b061e0c3436585d488571a046798a1c84ab193c5088681143a1a4c0628a01140a1dfc4a1880912722f1c129808512c60bf421586f50f720dec12a89f1072227e4494861707b609b446884f7193e12443208ca1809a1b447a248d18856193c12986f50f720dec5088681143a1a4c0628a010efe250c404839113f224a41ed826d12722f1c30b88d092531ddc1ce839f062627d2468c0c51402193c50883fd04a61bd43dc839113f202144b1804d12521e9437d47f9819604da12ac64f04a61bd43dc837b0d02287412a8be68c8709b41ed42558c9e28443408a1d0d260314500877f126e2f8c49f8b2512722f1c4a089a5010a258c320864304e2073c36884f709f6124405f80c1017227a440d8ce30ab21fdc4688a0d0b120952215c64f14221a0450e8693018a28043bf8943101224e461b8bc7185e1ddc4d2808500e601c44b180750c8a191c1fe83f51662025c3fc831313ea32847c6842b070613d40b382d09943193c50886411662025c0e38681143a1a4c0628a010efe250c4048939178e26940428963194227b40418d5b1c06185a650c64f14221a0450e8693018a28143bf893f164a24dc5f18b97162a094c04a80930122023c0428963048a0d2c4f485631ade03bc2dd86310fbe28842eb8b031a151fe63278a111662) (ReplayFast.packedGroup 6 0x141a3cbc3431a551b7e31380e90d2218fc0288a150d2e27b44018e610fce1162344c6910c7e014434486df143a1e5c50a869713da398440147978dbe28746ac8d8313da1a8c4fe46df8d22001c35086930d3e27b450a8afd13f91a263488093011e1a2450e86a10d2627b450a833f19491a2634883430f2e15144fe86950d4628546ac89ec81d303a41d289f90c4e0b0c003877b00e601c403a879f02c22822327c00700e601c403a879f0ef6139c50440e98142283436f8a150c9e287442e8a050b8e1f1c4a98955121a237c422886f111223ac48c8905173e19ac3368425084607b44fe8a05142a03a440b8a0081d327f40508a0d0b8e189c31f89a5010a01cc038896300ea13cc7a580e51dd22f5c5c2855d1f1a27a4843832d04aa03a42c981cd0d11217642e862691a3001c65948c381422834039807100ea13ac2728a09140217042c4860e90bb001c039807100ea1e843cf89f90c9a2822327c62701422834003807300e201d432746df8c4e0284506800700e601c403a86df13da356450e864f8efe24dc5df864e8dbf189c42e8953183a259c36f8a1c910f028416182bd0dee27e242ec0a1141a001c039807100ea193e3e387a10f3e171c4fc8a09140a19361618de08c4f27d431389ed063e193c40a8a150dbe287480c8937177e193240ac31f07561a5c6fc46df910e361a33fc7e71bcd193e3278a150e3a361c33f468182c21dea33fca1d13ea189c4f6831f0d4218fc129807300e201d433f8f8d03aa22bc7d584748cff1e843ce89f914320e44595464f93ea189c4f6831f075607dc6f387e717d22872313c0950126189c38e864f143a1b243f387708c9f189c38e89f5014228341918783126e2c545f1864f0b8e1e7428e9077143219a462f86b31429193e038807300ea27d4313871d06461e0c49b879f14122c5449c8c37140a193c50a871f143213ac038807300ea27d43cf8a0907561ef41e780070dfe1bb433f87a105ee27e40728c1316623e3416380af1c5a0dca33fc07300a22cc40ab82608c9f001c359868703da41da313c9f50c4e28741918bad0c9b27d41d5807300e20284506863f00ea1f1c3d0879f0b76171c4fc8a0904a62814275857f02ae2cc2313c2070f3a28643f38eac8a071adc10b82448a030c8c17d44f186721e12182c3bd0619095607685d70a3d089e25c8f6a830f13bc590416189de2cc2050c7eb0141028e1d58b448143061c04a8091011e028431885bb044e1bd412a8a1d01460c5419d89e90a8615642a78a0513fa280438786ff1422190473a83fb0d3e04dc32680e51ac22422051c255143a089c37a80a10c9e28440518a050a6e14fc50089fd07f61a7c3c28939185e0c12051c18701461edc510816113e210ae1c88c8082c3095450e8a11044e1bd4050895902c228042a589fd0d3e1e1449c8c2f1951058612a8a1d0f06095450e80950122061c31885bb01422f8c28f87b706f6089c37a8939185e05841fd869f060b193437f864082c325046138939186e2f1c4d2808512c627f42ac89e901d202fc66984fb05aa01541fa838303aa1fcc0b0880f0072049a051c1870f6e140c0c38627012a024431885e304aa287411386f50142001c215864f01460c8c19d832f13ea27a44f8854f06720af44f6877b041a2f5407f84f08147284473185bb0f0a24e449b8c2f162a2f8c28e841311a2001c039805100321cfc20c81ed0cfe14041de8301060a083413081e701460baa33fc39d05ea27d2327c70f044d18f63568afa8857089c6488255143a28546b98503030e025404886310b760284215854f0a9627a44fe833b219110ae50a8503030e095450e82270dea025404886310b760284500842b0ab227f46628b53199d10ae12a8a1d1ae6089c37a80a113d20cec3c28939185e191c6ad864084ab089c37a80950122061c31885bb0142155c4fe825515e628546e98a110d2a2e8212ac2270dfe350a113c7b3030f167c6dc411f982227b2062cb151689015e1918d750676381a003c0c51402193c508811f13fa0fec3408a1d00a6103c02b8d69000e285431d8a1904a6061c3c38939185e353c322418780ae2cc43408a1d064627d46ba833b01fe27a208fc057000e2854029864f018a103c04a808f08e219dc234405780a601d40038a150c7612043278253023e283402b85bb18b6217208fc007142a18ec3278a110c82014c062840f14021a0450e80950126023c63b89fd023e33d4348846b0cfe1fac3b8411f8c9e094c0c3405780ae27a43278007142a18ec73a811f044e284432080c514021a0450e87750f0624e461782551e6e27f434f8b7484ab1a0450e864f000e285431d8e7500ae27a408f8783126e2f8c02980c5081e02540478a050abe1ac46a4851c844f2cc43408a1d01ca04047ff8a04823f2cc43408c411439015e0038a1500a6193c062840f0d02025404781170ac6159c2188226800f193c129863d144232e42158a0d0c9e28443408a1d0d260314500811f0efe250c4048941120a309c49c8c2f000e09544d2808512c61914667864707fa0fd44fe854713d22cc404b8ee903660cec5b380570cde13d440d8127102200e231ec64f14221a0450e8693018a280408f877f000e10ac5068943101225044828c27127230bc12a89a5010a258c774863d13fa151c4f481b306762d9c2c986df0c8a)) (q (ReplayFast.packedGroup 6 0x27b43648cd48a4b015c510843d140a356c433863f04a61edc21c856312122c540428a15022e0e4422c89f913da1a5c6a88c3b13ea0e7c29248678ac62d2449f8085142a015c51087fb0fc22872340c2bf0ef519be1ee83e3051a0ad22b1c563010a285402b8a210c7e0284506807300e201d41298d5b0fba1ecc37a866f13fa1a5432283eb0c0e13942738a05141217e42de87d10e3a37aa337c05714421f7431f82530f661bd46ad8a150cde19042a88a1d0d26191a337c66f00ae28843ee863f04a61ecc37a8a15012a023c66a8471171628741f58ddf0c8919be31f825300ae28846ad87dd0f661bd404a808f00ea1a4432386450c820fac59984688ac718fc12980a1141a280402b8a21010a28542b18a1d06761a4c3c28941184e24fc5928d5b143234dc04a808f0cde27f434086470c8a19041f583f508e211a4365841313da19c44a881cb043a3484632468180ae32e4510466f9402015c5108563143a32e4667456380ae28846ad894b180e1bd466a86910d8e319c32244398fb60c543c9833718c1044603a8438810b04444fe86b1010909562768b30810b19bc042811113fa015c51081170c7e1cd40508007012a023c0298c4b0ac6103c2384085822227f4039807100ea19bc50e80850d020cec10689ed0d4209547c68bb703aa015c51080950126191c37a87350d621db212ac00713aa2cc2042c66f143a04444fe808504a9217649b8b1505f109564fa832104aa258417c466f80ae2bcc51046078a1a39d428a411180ae28843ee8110840b19bc323411180ae28845798a1d0e6a04440038095012601cc3b886b313da0cf4102868f176e181c10841f380ae288405081f28cff17e43e846078126025402b8a210e6a1dc435989ed0ede1bd45798a1d022202843238645199e07541f58a0113e20af40f9c1f309ca139c27488a90fa10816019833d02220214209820513ea2e3c209811107f6181c50041f38c7e094c0f9850c8c0f001c3c2893f126e300c5f1822b108a07546fa89f0840b104c019833d0222028450680850c7e094c3c2893f126e25046018c7117c6309c115844d0896075430383eb07f627c45028a0109ca143469c81f3967e1902088c05714421a7c5798a1c810b015c510800703da02143488c68810b04444fa83210142283433f89fd03da001c102868f0d0e104c35986af13da28740f781f300661e1449f894118e2309c226844b09a20fbc67889a5010a258c07580e70dc1181e0778e8f0c0e0492422c0a1141a13944bb8a048dbf0704323420580ae1cd4510411180ae288439a8111143a07b400386af0d0d044633f89fd022200cc02b8a2106761a7c0508a0d03da18fc12981b30f0e24e44a08943186e309c404812501ca0814189839d07ba0dec586420580e601c403a82bd05863e344d689f8822307b431f8093011e01444f68111057a3984673411180ea01cc03889ed0dbe3e3402b8a21067619fc4fe869f05e2028450681ed0cce06cc3c389391282250c6178c37184e24144048845062603940928d0502220a4c102885b10ce21ec450885d031a0edc1be8ced07c619bc15a485d8d3e0284506808512c6184c7d284431036075c324411180ae288442280a1141a06cc08b8071009e3eb41ee89f906f60dcc6f9815b022213ac4684845814228341ce83bd1f5a27e236fc1ed0126023c19f86b3049919fe0038057144207b433f4681800e015c510867f8e6a31ea12ac0e501de2e8c502411f85f230b411540e98b121a04504405781d2015c38e811f1b0e285208fc0570cfe03a202bc0a1141a287408f8a150d261dfc4a08905126e2f8c49f8c0301d21c7438f8a1918be1c9c39289a5010a015c50285c702361b7c42e8613108a045c2b2843b09aa235412a8822908b02845068057140a171c50e811f142a1a4c3bf8941120a03a439287270e3a1c7c50c8c5f127e300c49b8be302361b7c42e86130c1e02144b189e90a3a331433489fd09aa154c36588d7140227b44228efa90bb1a4c0508a0d134a02144b181b10356208c671851d0cd210744fe86cb13da211619c889c8dbf1a4c3bf8941120a24dc5f180a1141a3e940d989e90a3a10744fe85531402164c244c3fd1bb5015e0508a0d143a047c50a86930efe25044828057091227a2313c26d04e60f8a1ecc4910916185202bc0e9023e285438f8a1d0c4e041c36f805707b11b7e3138107143a047c50a86930a8e14f436f89fc87b31a4c3bf8939186e30bc048808f010a01cc038896300ea04e409f857501620d147c683d913da07544578f8105aa205e24783891ded047e08f885d1409200e13582b48dbf1b7c500479787aa08a236fc3fb0efe24e45e384fb07f6189c048808f00e601c403a80b1026e0d041a28f8d13da1a260ea8c9e8c9f0d0417344898366230c24445078b963de2244c6270f4223444fc411f943a046c05085190c4e03a438e811f0f7a122435986b1110e193c2af4489943a0254049876d18be1bd43208cf4823f001c34886a1023d03a631380a1141a18fc00380e90d221a245028507143a1a84349869f023627b450a825313fa1224608820d13d2158c396868b0676038c20984530f06145449b8be312ed141e31387bd0dbe356444385070c9e2802283c62701d21a443448a050dbe01d403980710f2e3e34695834913d202fc6c381db0e5a) (ReplayFast.packedGroup 6 0x246e05281589233001c005802c921b082418548df817e0cb449e41bd837606f40b9803b0279234618b80ef017e06cc5a28d290241230e5a08b4488df11b4237849b081d22be0ce8b6091530aa444f48a1821a14ba44fc0071235224600385f70016267c017802d062511161988444910f0ce473f40a38642028a384c6f90e1121ee16289cc90df001c0b68060888b1a8c2224083802a020a1c1c0150705219e18f9046909300a482148458dfa39023fcc0271dd51c4634c8dea8cff0ccc457465586363552320c9951de5181e19d88488aeb0cac81b452586562d5a278c711201512ce34b895087cf0f9c25942dd8e72268a12ac0292045081e39f8418823714dc7f3409385420982048c4c3086d023e32a8efe80eb02948124073800e002c47a407198fa0146003800b1085013e4e8800780a227f40278a110d7a01d40398071011e3e3412a8007065e0cb450e809313d1001e0278a111b92024408d804f1422001c103865d07d61e0c49c8bc7186e34bc292425580ea01cc038808f1f1a013c508800713ea0c5c2ba8a1d0f0624e45e38c3705ba280412a83eb09ee161c278852580ea01cc038808f1f1a013c50881c70cb619fa16ec07500e601c40478f8d13ea0c5c2ba8a1d0f0624dc5f18939186e01444fe804f1422001c2028c8b191e198420981c7108a3f4416940a1905e2392049c05113fa013c508834913150246500820700a227f40278a11000e314a047cb310aea2874050809313da0cf44f4832713ea0c54048808f01fe1fe2049c0a1062a01444fe804f1422024c04781e10d8a093a0b0c0b105d103a61d58b36814302842928a0081430b740278a11000e05840508a0d0aea28743c18939178e001c039807100ea0fac27b8d3901d115d60278f268a4b013c508805113fa1014103804f142201444fe80071d0510ae39a8f9a85bb013c50880510d7a27f208dc04f0a4a2842029c317059d0146103805107d6013c5088dd3143a014c5108b271b66161c6478ddb1401014e0278a111ba6081c21d8053023610ac3dc411b943a02844488c8f0a3215d2029c04f1422374c50e86070efe24dc58a87bd0142014421d800700e601c403a80531f1a0cbc08d86bf0d4e27b437b8a1513f20b745028641196627d41d581f71319190627284088237013c5088dd3143a181c3bf8939186e081c003807300e201d432f81c719da1e7c4fc8a090236281427586408237013c5088dd3143a0cbc303877f127230dc050820700a210ec28c811b0abe141433fcd4b059d1906003889119661ee44fa837b08e9181e0278a111ba6287434c8c01142915d62af811a8ac706ac6804525800e13c6103865e85b700cc19b822e80a3014412ac04f1422001c0b0c2070cb901460278a1100a21aec50e4051809e28443538255140a285420e8691009e284435f89ed00a227d4193878703ee24ca028c207009e284435f800700a209545028a15014228340278a110d7e0b6c039807100ea058450485bd178a25620b0c00702c237d216ec0a1141a171c86442db867227b212ac04f14221aec35f86a7143a27b412a831506660cf419389f113d227d416cc2bd020e2d5212ac04f14221aec50e86a7142a1afc4f6869100e60b6c4f8821309e2140c4fa81f704aa039442e878484ab013c5088007040e198c12a8091011e1dec16e82d9026d140e15e810706820c3a278c04f1422001c103866304aa071c50e89e900662fb40fb89f5000e37d216dc207009e284435f82cb009e2844003805180a207943314207809e3242071c2bd05fa2d52054c0bf06360b4204ac4470c063312042c0d906960baa02bc6a70d0d013e02b8a21012a1f8402b8a21012a02144f48d5b009e36646318c071401013e04a8057144210f45028af3142a356c02780070ef602144f48091011e01c407182db13da1a5c6a88ebb015204e2071c09500ae288421e8d5b040e1ecc02780070ef60284038807501c635943c884e70e9e19fa16dc095010a27a408ac3511861013e04a82070a06045416d8d3f0a06015c5108095010a27a402787e118c5013e281804f022a0b7427889ed016202144f480951b3228042ae89fd0d460fec6634115810a27a404a8503069e0b040278091011e01c409b81410a920452281c095040e015c51087db0f6e0dec3d986f500ea01cc0388f8d009e27d431f8051062e398427889ed129a2bcc50a44f1812a02144f48093011e01cc1a88503049d013e04a820700a2013c15e82c307361edc04a80570fc2288204ac05714421f7404a447187221ee21c5c89f071511a606c8514812b287402b8a211cc60252129c0d905d907ce2758bb4812b025450e4111978e13da04ac111142a015c5108b890d6227f404980950e6a1dbc37a86b313da356c31f825309e224e46178645199e191c1f58a010c8214343bc81f28223199c02b8a211ab618fc129808513d20254047877f127224fc6178b250a4a27f43d986f50c8a191c1f5864108d211c420981110d9619c44f68e6503ee27c44fa81070ae9149602b8a211ab61dfc49b8be3127230bc31f82530f661bd43228ccf07d62804303884509ca107450244398b763012042c563169224fc0428a15087228743498d1a8873015c510863f04a6219c2b1891317c2021450a807300e201d43d987b70dea0dec21c8d5b0a4a3e34167894d0c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c288401f803e1dfa6f3ccc51585379674c87809bc73a6c3c34ddf8f3a2bb26eec94310121e740a58a6b1cba28e26e9cdd314dd376664f8ae49ba72bc452b868915c936e66dc8abe9b972b5c2e38ac09b931c7c6f44dc5958a171c56d4db98b8e2b526dbc2e705da0d2c06f4db38b0236c61b287b89b5b0e540304da188be367e24d84089b332c0c17a4d9380c211ec42a4d9183aa0cac11549158d2624543364d8f9bb21e0a6c4c7750c6e14c4807852e835306a4307818b0249361e0fa8d838e4619b25c9cc7d0f6d232e15f88ca96df07dc49f8b250cda12dc49b8b1516de0be417a8e35084e06245c94d7f89ce266c72f85829aeb14540588f7c9ae7168c27389570f661c14409816f02f2266c2c18e5f0a2935b639887331231228e630853d17850416296852f0866041448c43b791460eda6b4c0d90c35359631b86ad0d0d339e2188ce6912317dc4484bdf8fba3242448c5f5113d1f2607f835a8d07066c161837915fa09dc13146778cee17dc2fa86830f9a1f243e588910eee01423e5c5f70bea1f2c10789750eee00c43474975841e35223e5c2c50016083c4f646838cee17d42fb868302160b1400583c317111a0e33b85f50bee1cd43e98975077a0f0c4e68333144201445e886370d223a8c47946778d0619dc5ef46839a1e1a0c1e183c519f51a0e68782c50fb21a0c4f646778cee1f6466b80310a6a1de401783128cef0f0c1e287cb00f600b433b4d61820e150c2998e3f0fa20f145b04d5b86f20a841894d598e7a2d324e8c53913a1355e441866e9aab08241894d538a26276406e4d51868a35326a7c6b9085d2c1e1de8b62885f1d24217450f8d72083421889f1160e1a343ba8d4919ae143a6a6c3c502060c42636c73518d9335e0868cd69a930c4c4f6802c9a8b06cc56e4d4391521a2a31ec6370c7934f66ca89389a73042c0164d2b853a1dba694c7b318fa4012690c00b1269346e13782b3045d344e0d68f649a1f042c27685349a1713b449a4d038e6e1ce448c427f8ee21da413f82ba90c3218440d4d018bee0434341853509da01da67ec2bd067e326a67dc433001600c267bc00b001933ce15e833f197d19de5e880510cee1dd429a4cf1841e24ec29a4ceb901a00e2486c2bd067e2432402c80501be016c0f34c29867a00cc3c38c290245339e35c868c99cb12f421a45ab8a9e16ac2884cdb841e0f0c1854cd78e921d2c48c4cd18e660adc3b64ccd8d260c743c2426184c21bba665c8191fd11c4638f87109993428c3bf4cc3996a1f4c39d89188f631ec46614cc7872211c4661c2e901aa1d6265fc20d061d32f62c48bca997315fc2be814f08f60182658c4ef11e932ae29d8dd099530e4c7224ca586760c8c5134ca1867628e264ac7a50f462a32648c80118fa322a647c5510d8e3352645c7b50f6616d44b94c818f6e1ecc63ec71512e531ee3438ec90d15318627284e7157631843d38a8a82b70ddc0cc815a98d31de406d82ec98cf1ee4632c39507260182631c7b70f660e544094c6189ca317c56384e70f3e2aea62fc7dd1882200462dc393104131063ee89c4929f0b9c4a782ec96271fac589464384e6190a137c26f1e8d30c63988733001530b63ba8b04963b2c74527869b15bd2c7634986a114a1001e0038b1c9673001c59c4b13800e2c4a4e2c00713890026003800892e7001c4b9496f800e25ba383c0070e0d25ae003896a92cb001c4b2495d800e25721e5c0070795255e00389569823001c64a493b800e24ea488c0071221232600388c890ab001c42a400b800e002a410c0071041204e0038812900f001c4034c07800e33ea400c00710011d8600387608eb3001c3ac4753800e1d4a5b5c00716d51d0e0038742807f001c01f4b61800e2d82030c00700c11b9e00386e68d6b001c35a448586ee0dc40cc848498030b3c169864902c6123c40d4be98d26075c3238273059d2f5e3588737085f10bc3464bd1800e227c00580310d192f363498644814f0d140534bb78dfe1bba2d2c0070b4a16840304bb5868a3b625d6c32d20352e863f28e3e972b001c4b987b5171f0a0c1764b8b800e17c42f98e0c97131f4c4548312966b001c0f090330cc2128c59a4b7d8fda23321c7c007071d2d5e142828305dd1b663058fd50db125d600387d30fa231340d083c312e92d4e00386e70dd92d06003839507260d94030875308f61602120c75104812cce003897316631c3c68748af800e0c3c34588af0d0d2c860b8891a821f02740874afd8342391a489c41b09a211322d7c31903ee1a5c0ea86491212244c58a887517c20bd411483d1059d0aa615482108b57001c2d585af00c12bee2d0858295e7171c6e54a0d8dfe283250ec6f10dd60a941304a0d800e28743da83911382280474b8a99072e28344b94a21800e002c4694a1d800e2704500835d1d5239641cb89730f62283624b8a0c943328143774a15873e28461918dc4906720cc41d4a0d8e5e1bbc3e98a0585460982500c0070b4e16a44b9896a9383001c4e087b293fb001c3878d0f12b927e60fb869d0ce127d6261847e93e31ae45ca49ed82160c4a48dc197123527a60d081990afd2746216852c939b0f141e18f8c934b03bc51249a38dee296a4c5c5410a5925de140837092c716f43054955862e34924a5ca9103aa290a49ec31706562902494c19d078d) (q (ReplayFast.packedGroup 6 0x196608189188a532c9c2948d80812b2ae43bf893717c624fc6388ac71bb6107404a452982261a9c0898b270d7e1ecc3dc86bd06f6196432880ab0d221d5c3f58e690dda125471e827712e6139c488809302de05e42bf8fc91e1a378c49b894317c6202437b8a87151e2a4c54c8a5b1e9a14f4294835b14520c4471b8e5c9e9b16ec6628a8a9e93227c48c83109e8f02940164eb39d662a627a2cdc515e105fe0bf80609e83035c2884f37951e171c5454f35865e29ba798ca210f423482794c2bd067e0b9a1afca8f14f60e7c1af4f2786aa04da792c41d13f13c865398cc514fd3c6e5598aab198a2a6a78cc0bf003d3c3e7578a0a90c321840ec4ec9873e29d2760c01f02ca376a75cd0010f0126964d28a60995f02740164c3186b226e2152c6eb054a1bc25a9c31d066a289a50cc7a1152121e63d08a928cf306ec2e94455858a01da207c1dd05cd044e05586911d823ae4593840f02263a3c365805d00be12542068ec90b063bf47d387b9028639dc0528dfb1f923ab41bd8b65186219e430e82610dde020412885fd0a7a11543d08a97151e28a4538877f194a06cc1d5885888ab2a645788a850efe0e7c49c884b06bd103e3ba84e71d5a32bc73441139d82044c358845508c602ac75c8b2707d61a4475687b90eae1fac20784011f9225cc77e8a1902f20e6c23e827716a61ddc78785fd10f201f40cf80cd04260c4c6e980c58dee031471bc3ab14e1103e75c840f195e017402f857d0b063e9c1308e77014a020471b4f0f8a620274427415382a601da3e4c31306161f240164f0d952e3c163d08af09e0334e42984efd8afa3b8c2c141139f121b3c39681129de7024c1894a198afe286404f80769dd72a1c5458cc515253b067608d8093271de4189830b0682264a771c19b1bed19e633c86cf067e379411b83108cf31dec33c8312937b1e8454b4141828226f482d813c9dab2a4473586489da30e945484ec99f12102c250857c9d832c9c75cc5a319313ade00581589d63166c64c4e8b89ce32ac745853088c31aec2304ea585460a74143462987720b0c3144ea384ba1bc274ccddb1c593a3e35f86cb08153a3656185c715b13a2e2f589189d0f2b9c5298f9f150102ae05585a31d0d35b648c8d6d08fa1bba3c5c2bf0f153a1e0558e859b6632621b7c36f0b0939fe0ce89189cfb1d4c1c989569c632a3c5388a431532296c5438a93151628a40fb85c71c61396e1938f9e9ca71bdc54c4e4795ba2ae45379087147938b655a8e198f3a2ae26ffc2ed05ce0d0406f4df382f605f41764de5867e39b26d9c6bd193936c66ed8a889a570d0473640c58dee37945458a7114522a5c49b832901892c260ce819900ee0b140574a058942102a4e4c2ab1a551186363840a882304e41a940ab8156118420886511f2e0e4c1ca836300c21254378478b871e0bb2208c4610822139c3dc8393072a0d947e380608c9b1bac377877506de160a230c0ab08c21944703864d1c321e2c7038cad1392056402d8a050dda1cbc1e6478b8f161eca326c0ab08c2194435e864c939313bc72d800a8c9b38f432684088f171f341e6446188c202ac3c58e19079a02ac3c58e1908c2139c584800b11e60e741f58a190f9e1f342ee8e531392118c723902900161a4464f877f128620243b786cb055e23bc0ea8f8d17863f6447e49c99f1227242054a1989ce15f42bf8f891bee37ca230c0ab0f163864273808106c23e2403c846308aa11842888df7013a32b45c88dff1a3e17f23c5ccaf1bf20d843c58e2d0afa133420789c980be28623c5ccaf1392160c20787750c9b017c50e436185563a4c50c40ab9b6239f40558e7f0f661ee41b28393072a0d846bf8061092a100c62b8db3005e00b42dd87cd079e0c3c3c5864c9d07061c73cce790af939fe0408e5f18ae01e273ac00b098a315a326c6510c9a38f462b89450d4e1c4262bc4ef18ad1c4649a800d125a249438888f49c7b125420440ab815636024b4c2bd05fa0c3a000c00112d102ae6d886511c7a139c05587cd1ae538f671e8e749cfb01fc72f8df89ceb39d473e84ef1c7601dc1e34e7d8afe15f40cc8e5f1cf702041e34e759b62196432883c501561de4277802f005600b473c830f0b0237dc0ac805d02de05ac2048fc505da118c362813906b502ae3bd857f0afa02ac73c4db1882239d46d88d7e9cf301ec72f4e75882238642738d7f0f6637dc7e484631f1215f43e68d809cdb0af41754e6b9296296a733c00b109d398e1a582e89ca7118424d84e2882310446578db30f661f343f58e529cb32f8c3ce8de7954e379c5734e53995e10342318e5309d613bc43c4e538b06055c42788789c8f1b1c4a24e459e263bda71fc32f062e2a0a208ccaf1bf210441e68caf1bf238fc4e48e3d0b0138fe2f8857d1c5b13bc03d49c980162724207441180fa32bc71d85830afa38f42068463053a0aac04084111c5a38fa6c0cd810f4239063ce8a949b03360454c4e3f8ede1fac2fe8531123605bc3dc4e3d8f9a1eca6fbc09f1bed38ee27780789c6f14c42fe441188c2126c2084e2d88aa1032293c5270869388e271876e9c3306840cc8cac9c2f1e745704e0d92ce295a6f2c6f71bca2a5a703c2ab05461bb2701ca5715e229bc1998a5715d62bc47cf8a849bff0a7415587cd0edd37e60d081990b0137de0b681589be7) (ReplayFast.packedGroup 6 0x30bc5df89051012317456c83390f423ba454a8dff0f8e1c943938e9904da3c5a74cc3fd0b263a6278bc7f507163c5c5804dff857e0e441ce8eb116ee304c0a781571bfe3e4e13a81e69f231e745298ae706ca2b844cc89db142e3004367843b0d221dfc49f89411286300c5928b4917a6202462e8ad90b8e172c2e6833915863e4c55a81d30f7e19b47e181f51f213e4e2d18c911f9e1d740554f91816e09b632184b283a70ce42e685cb0f8a0eb47e18e45104e12cc0e9826d04e62044117895f006d39162e680b69a5300140f884270ce131762cf87eb1a5130061b286910f3a285c4ed899915c22b9c5358a530cfe075419986f50f0202ac49c8c3718ba00f455a492386661bec4938f87103d00f60ea83330f0224e461786490cfe123c49f8b25180604bc4a18809186e00f43928923075e190c72249238666208c4918be90df500f60ea83330f0224e4617864907ea24fc5928c370cfe3f0c2928c01007a0b4a62ec5a3212a1ee40588c5c9f0f03041c482d48373063c0b581b89efb0ce419d8a229ecb2a4c38f8a949e43034c84a4ea59d4a078c3a98f969d4b0a04382863912e611ec50e4e8d83c61d4c3dc4b298f422a2246ec7a114b5177e03f85df11b90d9632b870f06ca2ca474686390cc6078c3a98a1d1f2e11ec4b94e8d8e1e0d946c04b298e1e0d9432b8d810e1e18e43318b290f66255c14087529a3f1c3c2cf8d1e92cb078431c89650cc53a0e07f802c9cfb14d422ec45d0a5d06b60d688248caf195c0554e77817e0cc409147118e222bc2716c3c1077a0efc005839d077e0f044cf8e8300e5380e2f88b5c9b5f34d4039436581560d9431c86631f0a194c594c6390d7e1d5c4ad86ec8ca739f43d9446187261d4a1b2c6910d7e1af45898f870eea1ddc329836515e2295c56e833908c211c446585870b4602c45e58ab888c3295c5778aeb15e20ce45548787127e2c946c3893717c624d40ab8a6f08c216ec594839d0342380c1dc8d210bd63c82594ca6f14ae2bbc5758d87126a025c4f189a1143e0de414882511d1a07145428e0303ee27e41d4866d096e105c370446197c6055c554833915d6278c4d08a1f030e16142d387530b461204133839305223a9455c807f095232241ce83cf04a239dc0e28ac7083a148436d8cc503163cb21b2cddf1f0e194c3bb836508e20e4446585870b460b9c0588315179638b21b2cf870ca61ddc58986bd0d7e02ac348836508c236bc3d987b90eca0e541c98061094e15ec7be8b291d1a0eec7b24e8d86f242a43e44b299d361e745944daf8ea615c41c9829115fa3a946d5c00b1ef911862f58e8c86cb3a6c3bb87751f2211840c387b90afe00b4477892d11ea00bc1b28daf0626251a230c4370eea169c6d58f4d08c13e4603f808100f6055c0c385850ea6024414883cf1bc6343c72c4f879f0e1afc05586631f0a256c0f282811f1f322449a4daf83ee36bc5a790769d1b378c72cc9371cb21e747464f878d7e02ac3318f8512b607941408f7d19130b1c6444f8588e2078c3a94f7d8f3a24b27bcc79d15cd3dd6005894496470b0c591497792ee07927b5c0910a6909a648c82689ecf11f439886ea9ecb0ee40054f638a1a145406c85649cef39dc743cd0f1e992ca654083ab1d0d07160e481f103891186230800d0b8e2ca27b0cdf31bfd3d3601685349b37366c1bb82a304c53a0e4a28e5b11dd39de048858502ae00c26d9c393165932665748a551cee2b8a055ce831b6632640554f27874a3aca747c0411e4d36ce7418db301553a2e52381f714e919463c582bf04ea1942741c5a3015539de2d78a829a2f14ec7454af9954e294c5358ab5001e28e2483ca5f03aa291a32aca6b156a2b6446f8a388ca30e3c1b8452984120ab2206c32315f10dae25f84cd0edd02ae68b80aa815b2a045618655147102ae0568e83081a1ee40558e8f092a160c1b586ef0eae1eca055c7b9015602b47418e770ca21034294869106f63d343bb8e0518ae2514483802f005a23bc479831303aa11d44a34e058eee15ec70246519d063e5c3288e83081a02b47a6cf4d092a31927a6c58306d61bc273bce771d053c866628ac69dfb294438f8a529d630eac5404e83881a02b47418f0318ae24b4620879d126939de20680ad197226a61c987b8881b139c2068e7713513a165728a5714de16bc5424e778d761032231caeb14ae2aa45638a8510ce28f2206c4ef09ce14a41f5869108c61034365868891fb1e745354689928a241c479868911dd118e05684e711fa118c2758b130abd38961d58a7e91fb02b458984e70a5213bc35e840900ba03841f58691128a00ac4a48907005a01dc00f80bf037604e447e4afb9e4229da294c0ad01560afc57d85290942142c2d2838f1c4a1e2a57dce850a511c461d58a828a5311c405644618e222512089ca9114862a4c2d78a70815b044c3578eb102263d34273852915f61b1c2308f8900ba017c2508efd0a7615f42c18fa71cee17f405680810e620982737c0811cdd3bf62738efd0a213ac60898f4d0a9a3fdc2948eb109ce1b1c7c48efc9eaf139c77e8d7f1cbe3d5603f8df695f702ac0898f4d0a522bea7a8cadf14a226b45344afb89ce1b1c23087e1112a3e2402e8afb0fa617cc2f8873d1d6d3d36089852913531b1c20645298d76044e08985290b4636ca488c1f71351))) (q (ReplayFast.packedGroup 6 0x24922cec6ff06ce11c42ce83d491eb2cf46678b750b2a352a2cec1a114ba16744928be91e2639d43fa83b910fa2c0453982b519d10d9e3bb86ed06ce1ee226fc6ff0fd6137c63287ba8db31bfc2c387530b4615bc2b8877f12722f1c6db80c587260974751877706ed0036052803d0d960d94348800d15be2a8c3bf893717c633146fb8abe801b003443c8cb111e9003634886cb1b961b64368897f0efe24e449b8941185e2f8c4828c551e1e1e847d4800d150e2a241fd8ccf18ee3b847a2400d8d96372c062818709d6003466289248db31dfc49c8bc70b0e1b646dbc7a11c2902966db80a512fe3712052cdb70b7600f436584eb1b7215fc2be8091128a029429a4db98ea616844de4db786ca00f46db8e6f12fe36e2737c5bb1bef13ac74c8a189b6f16ec6db8dcb8dfe02ac27385a3195a15f43dc909508f621bc0a983931bed36de34886cb0dfe02ac6db8e6f12fe372a737c6910efe24fc5928c7112722f1c61786d10d9631544bf8e6f18021efc7d48b9f15560fec63b8ccf1d423d167608d4a9cdf2a742e38aa08db31d4c37f86d9018936de2dd86ff09d636dc2d18cad0afa143484a847b0a7a072c7d04db78b761dfc49c8bc7185e13ac3688c55018a1e845438a8913ee0fec63b8b3d199e3b04248c4911a9709c477b4c99811a022430a40c58dfe32e41c982b904ba03146448948980302340438a03083a11322cec32f14b90fa620b83e889bf137c2ce4ae9871a077415f82e693d307746db499b806a113a388c1750c611b663ba85731d4503161438c89038e31dc492403d807a031437f8dde8c2325cc3db40c5807a03146ef436f9dd2182c3fa84ad11ae084a062c0ab007a0d943678f9f018a168c3dc909502f21e840308393152d031601e89bd06ca1b3c01e861101563e7c21d80c514da0dbc5898adb0db20b0c1ea81a107723dd423e8731176e193412e875286df00f41b286cf01563e7c0628a6d0c2210ec4bf8adb0db20b0c1ea836f07720eec3ba8f671ee91b6652a832b15c6075455b8ae9143626745418711193207dc40a898d07fa1c944498899186e2414169852509ea1b62062c973039603143a946118b7625fc7a284eb137a32e42d0c393018b0974062436f87760ee47ba847d0e620dbc37742738e4a10943354213960213540d58610818b32244a2403d86ca1b3c600803d04e6139c34885a30dfe3ab405587b9039614347e790950fd6154c7d0817906b6261c2bf899b00c202742fe8e6f072627a410983110189117652d867f148509ce380847b09ba10042d084a683a7099c030415f8112022c1f0403d98021b441b286cf0d2200f4509899514a22b7c55986ff01563e7c4bf8ad70efe24e45e38c370f423a84549845d14d20754199867f17ce09cc491403d83a60d9460086cf08761a4437f80ab1f3e00f44c88a0f156225fc56a87a11522057c4c0cc651655057e3bf8941120a24fc5928939178e161c6ed860b090e057c05b48178dee2a4201ec6ff01563e7c348897f007a291c526877f12722f1c3d08ea11486117440b8a3e92db002c47748178efe25044828939186e30bc4f589af12da1bfc3688ee9065e2fa440f89270df62f34323838301723cac7ed82d0807b25fc37f80ab1f3e1b4421d86910f4200f44ff89811512117452f89070cfe0ce44b38939185e30dc1678525102e3e0222ec6ff12e6072c15f8a0d0ea61d5c12e8fa7176d00f67d486ff0efe25044828f0f0079057e39284ad0cd502de2c3875309f2183c305826702bd00f63bf893f164a3e746878939178e3a846178c551282241460187a10da20ce401e8ee91a960e743e083af075611743358587016e3eae256860a9f4f15dc1bb4f9f8dfe11ec26e85a7094d36b626e84a688bb072c52d8a5905860f5622e8ca91b59072e4b987b8816f208c40683390b0e1d4c307888704ce0f5401b80b7039608ba6a5c937177e1e844a188090f8e09b43928f1688bb0dcc1b8814f1f21074e1b28c010d9e16ec22e897f03a6372c275887911eb32e412e8393191223d20e9c5bb12fe074c52685c7149213ac6a58d6d8f42290a6a5ccb904ba0e4c64488ee83a71a4419c87810d2225fc0e98aaf0b8e2aac275893f164a16ec6a584eb0dfe16ec3d087bf1f3e2a243358a75058632e412e8413072632a41bb8535077206646b64d4b873a0e941d58a8914ea0b0c6548cb887b325044828939185e06cc1ec8615090e2f320e9c94310122504482897f0dfe074c0468089117f022c50586150b0e352c1f141d38d2225fc37f843b117e24e461784b3127e2c946878c55128620246018bc70da200f432181d31f4e299245fc97f0d2210ec45f8fa98f4240aa7d3c39d074a2a3c15f847119521d4a2cec70101561672722c4d50c2922fe49f8b251f3a343c49c8c2f18aa2f1c2e385cb0b9a391445f88269f3b07d4393866c84db250c4048939185e09b27cac4910c893e4612e80608b3b1c0423d859d094d343e01480270ce111762dd836518021b3c3488adf149e1dfc49b8b1512fe36e42758e991522244453e88f3021611746874e99997209741c98c8911e532e63a98cb892ff167c4bf4dff88f6129a45fc8bf1a5130061b2869118021e747c88dff0b4632443ae87a108e22a526c2c69107d636140554dff94a62b9c570899913b6285c1658ab50efe24e449b89411286) (q (ReplayFast.packedGroup 6 0x2bc44f189a1143e1a4455c83fb02d22b7463b877f127224fc4a08c2f18e224146678ee91dc209c4671881b1022031453781cf003e02e405f8cdc818b0d940068ae515d604443658aa915e22ae4348809502d22b743bf8939185e333c2dd8941120a3b8463b82711342287c774881f124e1bec36880c51b0105a62dd8c5d0bb63cd48648ac6822300341b28af1012a1b3c47a8add0876295c2dd8ae515d6278c50f869106721e0449c893f126e25044a18c2f164a2f8c61389051012361408884f309ce168c28a8ca71f9e1434058837b158e154c51e81b30cf6257c7d28613024e04840c4828d044a0884324866d12f612c445b83fe82230d940068af111ea05a4729847306ca003457283e9022105a6006836515e21b3c47a8add14ae0ce4348878115722b945758939185e361461b843b1342287c0628a6f1ba6075433f875f091e0b0c10986d102d2248c1ce826c84272bc452b869106721e0449c8c3710fe084a0b4cf9f07a9031604a839105fe1d4c2b7857102d21c5c06248f594ae2b943488c5d14de0ccc3c2893918ba29bc3f58c37135a251454c475f95ca295c0ea8aeb127230bc32483f5127e2c944f189a1143e2a145b78e708b3b154c5e1436f882619c204ac00d06ca2b9404a836f07d20dec57886910b3a29bc79a8f070f023ae452b8939016230bc6c290950d223cd43c089390d962aa45e38c2f1342287c55c8d810da225fc56e875f0b2623d22cec095001a0d94572836f07d211ce2ce8d8087d32bc42c385a30b4e25cc3af436f812a0e4c0068753126902568668095194e04460068a9915ba0d945728aeb15e21a442c385a30ea62ae4133877f127230bc3af81111a6e11cc348877f128620244a08905127e2c944f189a1143e10ec3658a570672361c1b788d703620e0430a83e907b9235e67187f51046235c0d58e448ebf2ae454c8a6f06fa2602088c69115e22ae4133858715322b94575811108e73d64554411195ba1a4455c877f128620244a08905126e2c5449c8bc70b0e2b944f189a1143e10ec3658a5706722444542811107fa0f646ec84fd147a071c0588d2a8223161c0888ee903620e0430a83dd095e0e841f4c3a3161d044615e8c2f0b0e207c49386fb0222191c1fa81c70106025c7b04095a19a003456e8af115d60d943af816905fe3cd404a88010eba1ee204aca6f0d222b945778af10f0224e46178709186e278c4d08a1f157234dc109859519c621fc3658aa907f631dc04a81cf003e13ac05c857d163e11cc1f4487f94de2b9452b8dd303aa417a109caf115de1a443c08939185e2b9469b8a6f0e122504482893f164a300c61b8bc713c6268450f887f1eda084a17fc4710eba27120b4c00d15de0d945728aeb15e2278c4d08a1f0d22161c2d185a70ea616a42cf8ab904ce2b743bf8939127e25046178c3718062c944828d3702d229bc79a8f2b10fe084e55486cb14ae374c0ea8d8707ea0dbc7c381cd99c61fd40e688bb163e235c10985c91a5105a6348800d15722bc43bf8939178e0afc0b4837704ea11e43c54169801a2bac1b28ae506ba2ae41338af10d221dfc49c8bc7185e34dc16582ff057e050c0ab816913d21b3a0b4c2cb0d221dfc4a188091282241449f8b2504ce0d744f189a1143e10ec3658a570672361c1b78995036205a41ee80b1073a19424cacce30fea3c5c41188d7031a084a1b7c7210cd612d41b742ff9342287c17f838a8ebf24d43af875293031a445378f350f0224e45e38c37167a0b3c55481d50d96295a49ac18712691d7e12e8f8e8e23167c3d9875f0e221d624a2c59f13891d9615183728db32f3c73245a18b462004248cead0f661d64603816f1afe42521b3cfa12129037637387331d2500f660a8938801b00346ef8365001a00f406e8e171b021b2c348836709ce168c4e2875d015611c43dc837b0f3a124453543678efe16ec49b8367128224145f18939185e1e7462a8a17156a379c63b8ccf0bb609c42d040dd801a0d9470b800d01ba36022d0cad91dc21bec43f89270b2a207a06ec69106ca00f4365800d0db2061c2d084e7195a15f41e58b13029e3e243ae850d212a11c406e877f0a7a39622d0c6cb0d220d9c589877f0f3a24e46178c55142e2b6455a8c77199e09c42d085950b263bda36cc5870b461dfc70b85a192722f1c1b3879d167a2ad21b3c79d154d02961fa8ec0801b003405283671379167637f80ab039627043b28dfe86cf1bfc05584df06ce37fc3b287b286cf1bfc26f8c66814b00344de85a10ea6061c4a2400d814a00f41b2800d06ce286437f84df130211ec62b88f289bf1d4c2b7857101890d9e36586910db20d9c5528879132a284c37f80ab0da21a4423884df14d22b5c3bf8939128230bc5e389050b3a2acc3dc909506f60cbc0588eb88b3b3b8447a43678d221b2c36c86ff01560d9c27387b90f6642541bd876502f237fc0e5806107262374248c32f1ae90d9e36886cb04321a441b387a112f227dc5438a890efe0fec63b89391d82376c6178491199d0d9e34886d909be1dfc49c893f126e25044a18c2f178e30dc5928bbf17c624144048d0f1e1e0d9c78d85ef0b3a11ec62b89488b3b252473a825f18ca32221b3c4df1f521a4462a86d11d4223d42ce87c7073a0d9c3ab8eac86cf1bfc1b38cb107a9167638e87250e4e1674658c47b18ae) (ReplayFast.packedGroup 6 0x2a1a4d2cc550e1e257244cc75d1132230e3d28a6a91330df43d28ae1154e30f4529475d8eba2aca32ac65515122a3c5458a5b145223445384655934a230c17b8899184e1e9432a49a594ea296453d8f43144d230e47189a511861e9451c48c386fa3efc4618abc91c7389c55543cb9c0623d447183ca8f131e443e887d51c061cf43c44a4d94f624445264d278f3a2ad2644c1e11e51230e05f831b1185085e127824b056e085a62ec3c5182328845bdc00b0f4a24b2590ce3d054b0a9426b86f0939b0d0c3c949a38642349a494ca6914a228dc0078aa491df071c698478f838e2dd23c4c4eb0a8a09a40cc819d1ed6161206fc09f02da037a3afc6f71ca6268c5458a89151e28a42e390868ebb2a2462e8aaa888b1e7456c41cd894a12743b940e1818a03842738c110b461e242888cad0a1a05b405586e71ead038606286bb018a11143ed81cd018a1b24070474f9b9a28ca208cb7b00a503866d980c5088a11dc3ed87d505561b1c21e88f50e9e2d7c020875d165a169c2d4837b0ebe0f1c4948193033223bc07089cd0f1e10424e6c795026e1582477c4ef180216123afc9cd078a1d7c48c800b12921de45aa88f3124a23bc18a8c3c888b031435d84448e23042c5aa4445818a11143f48710888b031436480c50d8e03146448db3164215242224c89818a1b2406286c719122a4c6dbc7a115d5205e2ae8eba888b205c37b89a31512290c5438a8f088a28a2644c0c50fce3224388c7112199322606287e71b661a4440b8e5319121bdc2c38a8b150e2a3c756841d0b8e3d946f44c1794de2aa460b8a569913394c37b8a8b15122a1c6448a8e9b6736140624db195863d2c56c4d858fce2e9c3a98c809aff2ae46e68a3c9a9732bc4dc4d2987f62aa268fc3c5115224645c24d1d801623ca66ec1c7016239b20a0c0d9069e15540a04cb1949229841958c3c8ab7156c75d4b2189d62c842974c898b8e35f2641c37d187931f63d08ab8964314b40488b208e3f2ad438f8ab898bb2a6c53a89bd148d315638c85a70f652c862be8b210b090c9619282f884db03041364c158f4a294a603ca8f1512296c46f8a289803131c2404bcf95b206cc51c4bc383c237925c4c32315012d3e03f8e7a961f12347ca4981873e267a32bc1dd1e51031600680c50ca6260406286bd001a195c2f885dd17161cf438787dd164e2cb43a985a704fa388a50cc671140324744158cc493d31f742d049bd883a26564888b4f13f12606062800d1302194e38787dd0ca5260606286bd001a1a4432b85f10be617b42ee870f0fba2c9c59687530b4e09f4271877f0ede24fc4bfcb250ecd195e06286bd0cae00343878d1f0fba23d45938b2d16be1d4c2d385a904fa0a0427186630ede1dd439e889519061d7a062c00d0966031249ac7530e2e2c2a062c0c5001a2a5c49a897f1ab22e2a4bfc8f5124524d6062800d0fba2a5c49a8b8b0f9e248c4bdc2a3176e15bc7564935801a23d454b89238f4a2bb247ac7dd07d122de16188b691af284c60089fa916f0ef46618b8890ff146c33846b58b0e3102062c00d018a12ce62087530e2e36ca239c5ed10fe11ca22ec6f909650f5647a8aa2818b00341ea80c50bba07362cf875c818b00341ea80c50d6a10ec36589230b7617b4348877f127230dc2d081cd116e24d474d877f12822414787893717c624fc5928939186e30bc548897913762a4c54a8a8f15162a2422e8a4314b63b547748d37172e1be46c38def09ea235a0e6c77f127230dc2d085870ea6099c5d381cd126b24d44a2c7a515c124d63d28a6b14a6075467641cd9d361dfc4a089051e1e24dc5f1893f164a300c49c8bc7185e2a444bc89bb15262a545478a8b1b622a245218a5b1dd20ff41fa8f6d172e361c0e64923801a0f545af86b510fe03143ae8753174e099c36585a10d221dfc49c8c370fa2225438e873d073a248c3d28a6b14a626b457049239d361dfc4a18809126e2f8c49f8b2512722f1c4bc89bb152627dc54a8a8f151628845448a4314b6185c0c08b971b0e3f0c796487f89d60d9473e8e03112a1cf473f46b5801a0f54348877f126e2f8c06284730d6a16ec43f8de691eb2b7c6628abe916f2c9c63e8ca690ff1e9477547678e3a1cf4039800b19ee2e7c49246b5801a0f542d086910efe24e45e380c50eba161c35a475f9d6e34723aec7d10e9e2c9a35ac6b50f4a2b8455a8b3d154d1ad670a8a9088e713ac2f683651c06225439e847304d112461e187d288e717b40ce81990b0a39f47b540c58dfe031222ec45d1521031606286cb001a1cbc1ea84731c062c9c3a985a70572388a239c59f1d590fa639787d087ab1f7400640c5818a00343488de3127230dc1ea8753164d0f56006872f07aa1f7470187d10fa617cc1f4856f164d0fa61b08f8d0016288447789ad11e50f56006872f04ba1bb4377847d1c5a381444a40c5818a00321b2c5ed0fa103163ee80c485ff002c4a44101820200b2136c0b90705091637385a9044b1ad43db42218c8e0e0c32242138aa614320b4c47b18c904461978a68818b28044e0409583ba0182006c00d15e2025427385a3194e0dec062875d015604445378f351ae9044604a85a3194e03143ae80ab212a1d9c08886cb05c63c8406c82e1007e00bc12240c58b46124204ac00d02221b2c5548219012a16ec1b28ae515d6)))) (q (q (ReplayFast.packedGroup 6 0x1c7472986f71c462a4a232c4eb0f6e1ecc5b2875902de345206ece45187a24d412085ef0bd61f9c2328ead0d921d4c2b780dd0dee2882722ce45126a3602722cc3d126a09042f785eb0fce1bfc75687b50ea615bc13b80dd0de20f3444f89190eee0c4a3b2c76506ed390e080852e9c831dcc3b4829f057538b6388875c9c531f9c00e4e2783da071c124407589d614b4297809100e9388e5218a91102a29c270ac34f1f7538166fb8a5e9c070d1c6ae4dff862e0c7c51f4df7862e0bda6f7c0bf216511860ef865e80eb01d42c24245848a118262bc7af18ca11ec62b4de78a9213ac7b781070bd610dc2984db79b6e3a8a6f2c79d1585378e57e83ce9bbf016c0f187429bb313742354dd38d860d3459a4b39857e0e3c59c82e903c6035403040ab8c721c147c286630156197a6dbc57706e9186644f8919133e2c8c30c42918522098a6b9c4230cd533ae675812499a70fac2254ccb8d7628da65dc3c10fa93156523832b14ea3a2c83b495792ae31546324cb1895a19d20d7c1af0c1d32160d58612988b00a40128027209111863d984610f6930f63be8011126b1f9c49a89c498473dc467148c384da0b3a008c8c3152e00447824bf38e1e197c39f8e8c842f078410b4011918600445368b938fba2e9c3a98b93164d28de31c8fb4918700444618d8514b5230e00888c292f728d453e89239ade15b44d148c3918636147b448c3848217c42f987e11b0a3e342ba873d12f6230a424cb1517c618944c6851d03fa2122008c011152e248c7828b8b0e7a1f743d28aed12ff25ec6ac4011924600442ee87e90b3e1ecc492c6ff1b01234665d8a348ee31dc4622876a8023248c0088a931b6e2b042f985f100e62a4c1be8ad7156615d41ce83c314fe234418b8a37114e04544a68adf14a230f4552491399a628f240bca3d1ade2a123a7c3c30aeb1f8439e87d2822726b45f98910815b002c4924011924616ec0088a8b15122a3c3f388a71522044c2ba8a29015a3bac54388e907f61a546be8c2f184515d65478a8915321f9c84385871d5a3902089ca910be217cc5108d59073a0f0c53888d11452253408a8a8707f6044a056c6c7102e02b21e5c6390dfa381a008c01105961bdc3f3801d0d9202b62328d808023229c49183cb059600444a68115015a2afc10eca9d06fa32c2056c5bb079617c42f9837d015a274c56a83d5154626445078a4f132e23a447688f1083a1a741958bc7186e31c45928809059e1494665867113ba338c0da821d1226208a056c7e1190a15d42c385a70b521d4c6be84e30eb2291459689ad04fa222c4bf876e802317cc2f885bb0fc20df46b980ad0ac233543ca86c9062a00443a783d5146a23a461b8cba8e9f31f43a78bc5110935ce55e8cf7145e35641ce8c38815b1f843638793062a004421d80ad0e9e2b5451a90870b0e1e947568ae08e9f0df463e8885111a2f8c5e989050a3a3c3c21285750b0e1d3c75080b68aeb1ecc75686f50aea305263ec37d197626b451140ad8fc20df400e80ad1d5a1bfc397875305721daa056c7a501592e1e1578ee687970f2c63e48a78fce1aec453879087970f2c35d88a719a90f2e2f985f10fce16ec55883cb129a2a6c34a8115148e26b45c3888b0dea2c943d98b2d0ece15bc3a982770f4a2edc55a41158fce04524a6c6c70aba33521e5c7e706fa2abc1658a2d065a06cc1e5801d148e25344d686f5111a1ecc4828e2887973b241e54b6f9eda0882599c55909c239424fec0c109f1248e1208a971e0a23d449149ed8d2e2dba33cc03b0cf11f2e1e187ca8d07068434148c98d7a27f239fc6bd16651bce34a8b9e86cb0b144f642a39ae6232200cc73f06ca18ec00c8c4d0fa217dc15144998fd62e9c4038c808547013c347805105461bcc703849913e9366617b80f701ea366233ec32d0cf930fe34a8c3e98730cb461c48998b3e2262388c2c50e21366e15f8d9a8f971d2c3e54c298d4a30a2341c07d0d05331e15f8cc6972b017c5ca49978b2a265a6e6c2bf1c85347e1558d1e9b9716a44e2465180be19424b1c58912c51b6e19786da81bb016c06e4dc58eea3a1a6dcc7751e99274627289d09b671a4c3c248a38a32228a6b0c5e31ac124ee107893a8a4f0d7479344f18992149a142c63709e1001e14280069b430e8c0d590d29a8303046a04d7f8112022c1f14d318b9231760d5860e8f5b1eb45f4800301e63cb2393c3ad0e4e1f1a5cbc6931d422fa45cb8ce310462c8639181ff0cd9248e12089228f5b1a4c7508be91dee08823cdc6390e0a1974590865e8ebf0df4029475d805e00b418741918826064232ac7ad1c9625ca120c24101c21f9c6c2875d1d5a161c2cf8899119a119400e8eab0ebd11963f38ead0b3e2264232855d0f2111963f38ead0dfe1ed43a98d850b3e2264466827d05020dec2c386550dee1dcc23283151ed21e846bf44658f36119412748a78fce255c38787b30ea60a0413e8af51b421dca44cc5a70b521d4c3ac87b504fa1f6e3b98e5509c51d761208d808cab2a3c5458a9914522bcc53843cb94ea2abc5558a5f145a3eb44538e4c848311dc3ed87d5055623d47018c5d078e0f2c0c9859f04822c9a1e5cd8511ea10f407087db0f221e4c18a84770faa0aac1ce83c703320f2c3ba89a50caa0c541a8855d0eba22645498a9114b629c452185af07f6) (q (ReplayFast.packedGroup 6 0x2c4964265802205ac5af816b0a522c1c5b183c504c9038613a826280230d5c4f480e109660042070c35713d214a40b580e1156a26644ed8a1715b22b0c5408b8915ce2e4c062878314d624e449b8c2f178e30dc58a8be31a821d0c2598a95078e242c4aa8ae103fe1eb2070c0e109661e9454540e186ae12cc07087a514e103860b580e1128a14a426a8d1112fe1e0c49c893f126e30bc5e38c37164a2f8c5fe87a90aea2e4c3d289f714b60f1c7898b9715210f1e5af87dd134a1dd45b183c70fa125fe5c98af6928b27a42598da88e8710943a147ef857a1fba497c63d041a21246a88b6a909308346b247ef82063b2a3d4c029004a14844e34747841a353a111c823163e03d411147438b8a1472354c029004a33244e3468987f61a7c63b801f038e194e05888ca8be70fec00f40578c6e015a10bc03b042d17c6497872a8bdb1d0c0ef80608aeb1724830455f9a822e5a294c16b06ff1cf45a8435782d637b20f5c37f0fe905ae4f485f10be605ac0f58de700e90bfe354863708e507ae0b585f10be607ac0398b8b001622e44528021205217b467b89e905fe16ec1ab82f10c3228845c98f8d132e31e4197837d127224dc4a089431b420b245e38c3717c6241440482d10a3e147405c84250fde03e41d0883b1ee2308a23acf8d17aa25b21abc5f10be617b467b800b1172229401085bb133e2e4c7c6831d0f0624dc5f1851f0a3a109421189e905fe267c5c98f8d063a1e0c49b8b151b3203dc49c8bc71a82250c4048941120a2f8c49f8b25186e30bc3de8569142a0e9c4c086530f522e5c68e41eb82d617cc2f8800b113e00c4103892d03d609963d28a2083d717cc2f8889f001600c44f482ff17263b9c39a8653015a2f4468e83fb0d221acc344416b82d61d1c3ee897e82d717c44f4873d02d601d42ba87e10d5e0a9c14e8bfb0d1a1dc422b8c9682d717b44f4816b018a0994792801103d627a45558a8b15821cf43ee8b930922298457b8a7706fa1e0c1cf82c9127224dc72d8a2f186e2c5460a803b19da263415b8e2683d705ac2f689e91e4a004439e82890b761f745c9849115ee1e0c49b81eb17c6266450b8ae7152a29ac540851f073e03d442441eb93d216ec39e85ed02d6031479280110fba2e4c0f58265087624e449b8941120a3c3c68884d508ea2f8c28e84251fc22f1c5fe8c2f0512388477487a506ae2a4226ac7a5151d11d676d870f1a190d5e3498d370e1201343fa88d91602135464242ad8d3e2b7a132c16b018a1cf42f887dd0ee20a746ac41eb9b522ad20b5c5f30be205ac3538637131635620b5cb9302d63c1403c8f2503d6099410783c3058a1f22132c265128a1e945768a6b1d7e294a132ca9714b62a445388e6b14861a8433f84750dea0dec59641eb8e7a0adc1058c8d03d63c2c1248ed506ae116c1e1852904ca1db20f5c73d03d6398415682830f9a1daa0b5c5ed0be238ec73e8f2502d60f0c6ac416b93d22adc794835502d61e9457c421d843a29820b5c0410bda27a42af85f30be2303c0dd816b00ba05dc68a4f29952e2a44793ca871cd631da55bcab715122ac452f8ebf148d3c961df8d589cfb1acc73e4f219446248c5204c239df61fd440cc8190c151ea661b87a9105201bc69881890b26308a646c6b91919099613c82648ec71d8c14c86ec9e2f04944f345d38076174a217c20d085d0d9e1b385849e17082c783c03b04913c1635880c49dcf1cd4358868c9dc30d1401d824c9c7f27bc7f589ea8a530adc2944b9980762e620acc0610e1a0562123c357048d243e71f8af714d90d9e261890e8427139c1098366809306cc1908048971f072c4b98b8e891b1234243860a9dab1ae412349a983c63c2a1b3c4e706ce15fa386c5a30e1a26a2765c34106191e3634c878c9d930ae40ee824e9d7731cc53f493192621caa75bc6930d322a8a751c81300c21ee4140865e9d331fec5ad8bcc9d270ae412782830ed92ec65d8844e9d1b32943c14e7f89a63b2a73ec74b041610d43464e7b8416359273ac1b107b939be15f878b071a09d41bb4e598e6a11da72ac1b314511f661e187d89ca306ec0b981770a2126064c08a209887155483243c7878e1f3c6214e4d9ea22a4a6f3c6af1bcd10264478edd03ca017c2044805900a26e26f3c73517a126c61a789b09b6f01f403b82c70521350e7c9837686f31324266868485230a441bc429b853e0a6c3434c3d958e29bc5428e4d1479244e4898ab88e07097438186ec96fb13bc017498b88e6013c5b08686805f00bc018868a90872ae45548a6f14ae28f40078ae48c67350c42145418b4e31943a985a90dce09746db44738d1622a434241b9898e130c342412d869e2dca03ac473187a176c27585410a5e262c3f68b7d0f2a06e403a812d0c66136c21b41b98bb613ac4c58b7d012216143f685411bce10dc0dc84db0c65392e55f8aa315be29f47928a4e95f32be45704e45931e25b468e80ad05fe003c7c64e2385063982526cd21001633dc056807312da24b420e869d1b9124a66f5878992522b7a239cc3d01ba17b43f084730f1126464cc89db142e2092453c99113a6283c412489980623d3218dc31b1ac511961e68f48849b0adc104824c8483293454740dd9b0a30f449a82410bd6391445387e701ba233423285a70b521d4c44c84e30eb21b243da827d0ede) (ReplayFast.packedGroup 6 0x25b4351894907f610ec204899f116e40a413f85890e3a13dc46d8b790f3e34846f38dae916f002c4b68b1311a622dc24c8f8c916f10244cf831f00161fb44798c8312911fb621d800b00620bfc03a8a090fce1c3c3d187b306ae32746654409881222dc3f688cd1626002c48c889f079a0da418948cd8016004461148b78016102422485f9119a301400887e1116e32541ab48cd88123484319c7e70b422f22224c53b181d10263f3800b129231d460883471232227c5c28f8d16e6263c05f863319ee293403a88cd001625244b68919113e2e147c68031015a112468e86bb170610242fd8db8949b25b47c6898f0016252405f80311232227c17f8b7f11e6112405646338016252463a8c11068e34845b9898f1232227c5c28f8d006200ac52682ff0d5e391431985570eee40a418985c7079a421c2c389c4949b1464690800b129201cc03a8a090ba2293405f800b006200ac5f2841d015a155c8439028949b01d4504800b129200c401585870b1240a47568a4d0aaf155c5fd4c75801600443f08c23916e187e30f8a0896e7002c1a48c110022379c3f0894d16e6282403987931d7a3cf405690290d76252467b85890b7a35f44794c158b5a3ab2608c00b0eba0b0c2324c0f89ca213a5fdc6c718e9261e1ce898c88eb002c3c18c7306720cbc23a89468c0f1c3c593441b880a00c4015841b0a961af4236441b880a00c403b807b00f200ac81486bd08361c3c236846b0cca1dd431b85510a72154c26e80731eea33dc4c78607130e1452303c5870b46208450481df0b7a25b434d8606930f1ee40e5898690fb2c4c46942d789d62262010c6010bf213ac0088d21133e0eac00580310042345c4278949126a1524469898f1f7e36147c64021801623cc008899f1eea2fec4a48f31002234842dd83230f0624dc5df879d06ae2c5483b8939178e3a841d587c71c6a25044828ee91286202461b8c2f001622e4452802105ae1bfc26f84711f1a3dc467187f51dee216c43e864519ea1b7c33f8203056a09b43928ce91e5d2fee00588f31eea267c19186010bf2004469083ab0ad222e445285bb09e62fec29c853d1d1a02b44c7894112861a7c0d98607120a20241f083dd1f4a059c2cc826b1efd2fee2fc84eb1ccd15060088d21133e0eac1e7879d1e621f1c1ab871d0c7215047248c651f2d2eee31d872d0e052cd615e8b3484ff1dc45dd827e86cb14ac0cf8472837702f427c41a99a5a06ec1a181a8805f0834356863706ca00ba5eec4a105da37cc28585b897a3281c0088a1e9777138c02f82ba8d0318ec3404b978f3e2b2a0f5c38103d52e4e5eb8918939b29ec51989a3151d1fce0cc83cc83b71dd45be41bb8b0e1f9c64041a98fe6076c2a28d2d062a06ec4d88d850d5e385424c89cd035228f43cf8a30835306a44aacb091571240656987a1151906a62938e971342278c50f8a571532324c55485dd006613dc47088e5178e300c638882f101224047848d1312aa346c0d48e7e96131e7c55649cd9f522b723f9c1bb0fe626c615f87e7138a0e443da87591be605c46a147f3893227344d88d851d2a2c243f98abd14f6248c54747f396123a547548a8b151229c43f98a8c96133a5c51e49cd939a0d3c69649cd893215840ed485386ee0dc40cc88528a5338246c045279d66149c71b4509950a13fe3d08a7085370eac53c42118a4e0bd20ddc6370d5e00bc1608dd303761f9c4e6879109fe08442298ec68423339421a829b042241ba14dc29b192d13fe31b8e730a510bfe294873705fd06ee3578637005e13b46eb418f89fe1424584417582ea063c0dd4a05940a144a583ca7b14b2289c7d78a70821f14ec5b5810f160d2e2e3ce879f159d103e2078060960f14ec2728b06821f14ec272810f00fe067c21b8caa821f043c28885b508152dae27285131aa60274583d01116e12be65428d9d15d51b860f1806088371c3c6ea42d5838e0b5220bc41708361b820d7c58d035d2bde1f28426956f1ed43d98393100d28860038c8a8d6f1adc3c94a1d99ba13ea0d6c3db07ba0ac40d64a15833e17e24f4c4fb1571269633686470e3a2f722fec69312661fea2fcc5f9002217f24c0c4a50b7125fe2c481918b7a06424aac2b107423f620c8c939126e25045e38be3120a13dc1f8860b07d6064247ac5b112e521a60ea8d7a8fe716246d3475190021d443dc47078406219443487f300de171420f851c8bbf18e4383866303c6287424b80608aeb168c2d68a8d0b822a3a0c2c575158d060e0c2818305ed177655c8d2915c90fa61bd8d7486ff0c8451d4011802217741bf88f507d111d648c889f08e912ce1de87d486ff23d42ef837f002212cc6058c108bbf00442ee87d50b3e06646fc8b690bbd25163a587d086ff00442ee837e91eb1f9400848c38cd62eec6e14825863a333449c8937185e2f1c61b8be317d2350475087430aea2092248c69b0f0905ae39e8490802305ac00889e91cb201d2389c7130ed914a631b8ec4802300440b58b5e8483381453a41f384822b5a008c16b11ea00440b5852909d624b446184eb033a06641b381f2925b002c44c48c382d62d8a3d6cbc7186e230c27b475f838e1d7a008c16b11ea0042111c81b19c61fdc11180f5204113560658bc2878f0f14005875c84cb0e9c0ff82f480230044294816b04ca2d8c5af83c506af))) (q (q (ReplayFast.packedGroup 6 0xae4359872d0c761bfc40386ed0dd61da43dd809309263192242c6b30e5a1bfc3b54475841a1acc22a446f958e244c597881688cb1ce439b800a88ab18ec80a44498f421e9c5638011157510be5178a49153a2aac0078abe883718ec42a42479e0e091a20cc3411db1104639a8f5a87db2d9420543d18e1e2f021d8c33f15d2208423841bd87860f14217800a814f00ec7768107014e06540de4369909200bc106863d16c2067422a830e86af1a7c3bf42ff804a009c151c2f9136d0a2e3628c5284ff2adc40985b3072a1eda13cc5d11b9109a63cf8a84848b18e438287b30cba081e250895c82ff0f14005415b8f6e16cc4b5413385960df4167813318fa241a09aca4b135a2b2a099c8d1156103a6377876f09b611fa062cabf12f62a4205bcb4f0fa613343ea402b8fce00aa056c081079d01ce15f839106ee366c02d805f04f216e423840518a1a1444251886e805700ac49a805080570e443da87b7094a2ea415f802b12d601846e6809f172900ae02d802a80a30e443da87b7094a2ea415f848504f20184015c17b07d9008615f839102b62dda006ca87153a28ac4918a728017008469080111412002c018800d00e6227c10380c4804336ac00680730e5a36ac00680730c760142006c2691a4200343e180ad00563dd4010896d06721a6c1348d210f0e24dc5df828a815b003413487c11a41003600580e9128e00ac7ba802112da0ce434d82691a421e1c49b8bbf0cce246444f879d06ae1e7c3d088c111a62c8c0068cf709d60c4c5aa892d109e16ec3e3871d0dfe137c326847108f615ec1ad8c6506ee04d4099825d02fd00360158f75004225b419c869b04d234843c3893717c624fc592800d198a1efc5cf400d801614641228949004225b40158f750d3609a469083390f0e24fc592827301d21e844698b230f3e23043ce8357128e25044828939178e22e44528919113e02b400690290bf2171c18986ff16821ee42c38819016d003633382690056002c690879f118200343d088d300421e741ab859f0dfe1fac27087bb07263902122c00b04d234843d088d30f3e23043ce835709ce1c341228cb90fd617e2074c02b1eea00844b683390d3609a46908787126e2c54074426980563dd4010896d0d3609fc3c28269127109fe010896d00560ce47ba4269986e002c13488f300563dd40088a09004225b434d827f1f1a0ccc3c281d5059e24fc49b87a718062c54469861903ee26341e8822884ff0044504827f0dfe031213fc00b04d223cc010896d00563dd44b38943101224dc58a866704fe0a8c17f90290fbe0ec447a87b485ff0af4010891916aa0d044c7889f06260e740158f7512da0ce43178b2c854700ac7ba802112da002c19c899f1222234c1c882bf119611c44a780b10b0e2f2c4a4427f84d200840f38397165909a613f8269072236ea134c00b04d225240088a09004225b40158f750d360a8c81485891bb60fac3d183570e0a18e416b866308fe017c0f242d78e0a18e47d942a3962609fe00580110c3d09a6010896d00563dd434d800b06721e1c49b8b1504d2244462f88d284d300844b6802b1eea1a6c19c8787126e2f8c005841b015a0da40088a090cce246444f89470c320c4c469827f0fbe1f3481483f319ee3184134427f85462dea0acc6ad0c6e1a2a010c00b02b2234c0108d2100221e9c5044159804234840088a090f460d5c3ee872f00221bfc3e98ca3165a0d8c5db40c58f460d5a010c0212052002c3d0887c804300ac7ba8475126e2c5413f87c100563dd4208832305ea0bc43ce835700161e7c46082ff17c62efc018889f02b2031403985410cd2008428e82d719ed10463ce835700161e7c460827f0f8200ac3de82ff1e62250c4048941120a1c74018889f128e2c8c20c800d0dfe1d7418a8345131e06cc1f082e50c250bfe3df827f84fe00ac7ba828b12a63074639802b1eea1ef448c800b128e0bfc2328b23197e01cc3fd8d1d18f23e34204c39119110bfe01587f11ee90a2e3de8919113e002c79887c7073a0eac4a38b23062509fe00585bb0b8e170467b88c109d624b20d4c5891df10566359828a8057002c0158449082100ae0058031005606a405685570d8e17e413f855108da100417f88c109ce168c73c84e7001632b4288816d02b10bfe13f81a9015a323c294427f8812267c67b800b006200ac0d480ad0aae40a44a4827f0aba263c5798d21002228242c486a284ff002c018802b035202b4363846f05fe01d466a827e882306a405686c7001600c401585571232227c5bf854500ea14cc66a85fa835310446908633035110460d4843b0812267c0058de70fc211240398cf7083a2004648837b1f1a0c5c3f688f30d2a1d9c4c78c4312da27e40ea84108ecf10ec67f80ef11da23c4592889b0ece365c17b47ed8fc2324435d870f19aa1e4c3d9854d0aaa20842da835305721f6a351c5bd1b4d06a6351800b0fda23cc0d486af00e61b244b6894907f610244cf843d19ee10744ca88d30b5e26c47c646a383521abc03a827f8a5228220d4c7e7001606a413f8a090d46348445b843d19ed22de21d85190f4e234c58981150ac21e42351c27f179114a63cf8d2084ff002c018801100ea24d429441a980161fb447989490812267c4b6831f04fe23040088075126a06a44698c831f1909fe00587ed11e6) (ReplayFast.packedGroup 6 0x5fa057c0af00ed001e06e87e7000e2714131892485532c1c54242638fce001c4e280dd0dfe00e60088458803b35640858b62800f037438b87e70ec22084003875504c610f43e987d1013a0a742fc82bb0072007405b426381ba1bfc38b875302132e2c81f8ad2800f037438b88210ea61bfc3b080070072116204ec7d303421f42003c45f0fce1e4c06e809d021225340034131801617e439e8476800f1c5c37f875902e21d4c003835318a21162084c7e7013a04c406e87170dfe1d843ac87710e7a002c3a987e702121f541e084588213068408441319cae2d7a084c45904c6188a04ec0dd0dfe05b404e845f0e2e20843a98587021204c43f387910f2615741a9410981ba1bfc0b6845f0fce1c5c41087530b0e1bd47558b8b14de295c5728aeb0db2244a04ec0dd0dfe1c5c003875902e20274154875308b100b6084802c8aa31bfc22c42a9858618a41b9409d88be1f9c3c980dd0eb205c41a987910f26152478e82a9013904c65c58a5715ca2ae46498c16813b027478f8775026201da154c777013a31ec154868488bf037438b87530dfe00ac22ccc9511fe2a5222bcea9153108fe56085d11599081e52c8a7d134e290206ec7e70f661ed40be8791040e0184632827d0ee618843ed855108ae15ec00880dd1c1200446c042078fce05f402f85b10b6a1274720803908b20e6a0b6c7e70d761c3c0b687930f661ed40be827d00c2128424e8af5047e39020e6c2070f6505b638786bb0fce1dcc3c887b30f6a18840e6817d0fb6018422f828115e9027e15f839111960ddc04f816d004117de35e8b308bd31edc4c087b48bcf298474e85c7002229ba2efc639166916ce3618d468af71ecc76787b48ad718dc6df42c1858201da266c0d506820ba221acba90e0a27045cd800902fa177a067c0cf00ed0f362288d9e8217179c085424b899a17e2124c6e105cd042e2f4800a81ff0fcc557409d886a3394627403f841a1acc79d803f0626027407f8315068e00b40848d030d1a104c578810b158e0394852403f873a3cec04e80ff068e2bc41a28a3d14de11d410686b3007e2f5c124800b056e0ee454c837d0cf62b7427087eb192d092657783bb0ad500fe23a803f0776360201fcae5013a3cec07f8345147a0d1c5788aa9062a1a7c3c28943101200fc1ce820d0d661194346824b04920abc15b83cd16263f5c56e424b8d663984711823f00be1dac5fc876d0fd610cc27140ff841a1acc64d8cbf033a340c016868d021603fc2bd8ce5007e3a4c730824a8af70834359868d17ae002c15b824d1daa116c711876c813b3cec19f8cf319fa34b41ce8af1005a03fc04e8a3d05d20dec33d849915b915ae3d28a98858f0b1c03b40c7824a049c04c80c68aaf1cc4399800a89df19245a4893f09e635ec3c28af100ea2b4c2c484ef15b9150634b881b1e9e41e2277c7e90ab513b61c78d76815b01fc05642478d96091a274ce650dca2cda237c2bf06ed0f3e37684c70de10e3e276807686a31f443e98cb50342002a170c775071e0b8428884a10a2505161dc8e4e822b31943f385b5138900e63f3803881530ddc1b88199079d00e649a802b0b0e02a471486c909d200e408a8ac914f62af427783511c561adc5508ad71afa2b543d1824515b1045601c89350b0e00ac05484e90d9238a408a85410b0e00ac0a28a61210e28ba0a2c935005611bc5128a6315e629bc66a8561028a12ae3d18a6a88df24d42c3906314621e7c23787910ac205143d18a38828b1bfc39787b50ed213746324039926a161c01580a909d21b24714821906ba297c5568a75022a2aac18b8aaf13fe270c51688e31ade06cc47488f111d61e44428882f1136240c2b08049024a341431290210c1a10ec0598039101a21344118145095615aa274c43d12aa10f48338e470f3e13a22a0ca59210e289a299cbc70a5213e437a8dc70f5914a66178bc716dd13be5328abd20c628ca274ca631592421c518431b8bee002a054c93501522abc55685c10b7a2ae421e8aaa815316ec05487d10faa0aac1e0823996be002a054c5bb126a00ac74a84e915a62b745379067147a3b344728be1105e2b7426f8587147a00fc46f80e51c522a1418d80a9038e0dec3da875902f605c437a84df15521b24387879315ca32dc57584ef18de14a411c87711a16239a294c2490eaa1a1a277c7750eee02bc44c44e9926a00ac3cf8a63003a2b2414d8115146230e41bd87b50dfe1e7456744df8d9a2fd226dca5d198a2982068c0d100ed061e0c3807689272bac5428a5712222a62242c1ed130d0d962748076850714c41b2852c83cf0a0c0f3446b8ef2260a16ecaa10b822aa211dc4ef00ed01ee29a852f0862159a03cc1a11c0101de03b807b00f2002a0dcc5170a2a13942b240318dfe1cb435980310ed60ae43b4863b0dda1bac249806108aa1a140498dcb13e900c62428475150a1acc396863b15e21bfc37686eb06460b7422a8685037200c400584df0a52017c26d809304760b1c3bd8d0b08d610d2294c6b30dfe18ec39686ed0dd6115434282dd0372002c26f81ed08ea2a14578832300c21c0c54c89611215137e018863b00ba016c0a489f501262df42d48c570afe0b1c57e446b958e1bfc3758af100c2364c24a84931d2a35ac23544db8e5a18ec380876d09261baa242c7eb0e5a1acc31d8687090a)) (q (ReplayFast.packedGroup 6 0x2dc3f38c91016e00ac00780751c3d02de0078075000e1b1c35786c90d2205b405b810f022a2a6c5568a47156629d45168a5f120e3a2c1988033023e238c21e84ee821f003c03a80070d8e1abc0b6812d1566043c006823f0267081c575412d801e01d470f807509b6001c03a86c9043a001c363807507aa001c35786c702da043c03a812d14621e9c514412d90ce112454540b7801e001c36386af0d9205b45278aa315be2ac453e8a35021e219c55f400f80ea1f9c007843d033e04b405b820709321572096c00f000e1f9c0b5812d112a2d7c0bf412d801e1f9c0b5819f025a06a421e84f300ea001c36386af0d9205b42dd810b0ac230ec0998262833f04b40d4800f087a13cc00386c70d5e1b24348816d0fce2c4c4d8856104c61e541a984b3077a16ec3e9871d125104b6007843d000e1b240b687e7025a2c4c4d8819f001a16ec44a8b5f078204c2096c00f09e601d43f3812d040e156c2a880750fce1ed45b2857a840f01d400685bb180a1162096c00f087a13cc03a87e7025a0d3c30641a9801e01d400386c7153e06a41a48206869f1f9c5d38c81069e04b421e8075000e1b2415e816b0f620aec2bd849d0ede1cec0988d1f0fdd0d2600386c7087a2a7403a8a9f0d9205b43f38b1313622a842de800d033f12cc1a482c3077a0c340cf8cc28353001c363816d154601d454f86c9148a28ac19b842f162626c45508a5d03aa06a2217c0070d8e01d41ea42078f4e2a1a007c0070d8e01d40078a9f0f3e2aa2007c075001e00ac48084f3001e001c35786c902da117c231820706860af43888804840f003c015852708be081c1fd80070d5e1b243f3850914ae2bac51e8a8513ca10ba284c00f005601d474b446388be003c103802b00ea001c36386af0d921a443f3846309323a54284446389e62b1c52b8aeb147a118c3f18343118e038c617878e88bf003c103802b00ea001c36386af0d221f9c6c684991d2a1424563845f15d514262848ad7157a10746be82790b0e270456c45098b122cf446d8be306571e84775420780ea05b4284400f89e601d400386c70d9205b43f3820706563cf44218b970fce081c1958f3d00ea001c36485331496298c0078a308a6705b400386c70d9213cc3f3820706563cf4277c79f10850cae10384f300ea001c36386af0d921a440b687e70a661e7c5378ae514ae210c2ee81d5065613ba299cacb1576292c5668a6307f6003c0ea8a311f02156c4848e95178904ce3c484f3198a23a461b845f14ce2a4451a832d0265081e0b680070d221b2435780750a9a081c134c79f15d5081e0b680070d221b2435780750a9a081c13485330aab1e7c5374533800e1b241fd869102da14cc6ff81f709d241dc742454d9596292c53c8acd15a6298c0fb831f09d241da2a0c3ed100103b609280ed0ff104ae2aa800702da1f9c6c68795001a16ec5b88dd10256144428985b51ff1044e55f8a9d14ee29245608a8b122213a46488a60801b01d40b6800d087a044c284cacb040f1e7c57240e984ee09f40744113800e1abc006843d02262bac00386af00ea1e7c5664113801a10f410385410fce05b400386c90d5e1b1c089854d150a142400386c91482075434887e7138a04542c38b4318a9153600386c9127a1abc006843d0d8e05b42a68493022a1774742454d80ea001c36483ab166e1e7c525454180ea1502103c00d087a01d4103854194de1e7c5314207912630dc61787e702da001c36486af0d8e003421e8113127a15045208207216e39922a0c43d00ea001c364869109d2292c299c79f14ad13a644b8b251806224c61781f713f207546c8843f1f01044e5518a5d148a29cc5528aa903aa0c640fb83ab20ee13a444986f5186e33043da400d80ea001c363800d022a044c1eac56d150d044e0068115000e1abc364816d0226293c5488abf14fa26f456f4113801a045400386af0d920f545458a6114ee29240898ac087ab003408a80070d5e01d41ea854d15250f56006811500ea0f5426dca710f4e29e21eac0070d9201d40068115140210744fc821d94961e9c52140c594c604d4546400d800e1abc36386c90d2200345558a9b148e2acc53a8f1b03ee10746e0400d8fce03144e28587000e1b1c5898075001a045c35786c90d2205b410e89bf12fa2a8c52e8a4513f629cc5528aa1063207dc2d783fd07aa222c4468b4918062c945e98e65113a19b43698d411ded0f561fe81d50a4a3c4c1698533017221b42a0421d800e1b1c35786c902da08741ea88ed164a392a10ec7e7018a27142c380070d8e1abc36483fb09ee236c5f18afb043a331426d85af1491087600383fb0d5e1b243488a6910d22942062c075000e1abc36386c902da1f9c062821d15122a2c543845f1525087670e821d0adb1e9c54f421d818a153422f821c8a9b1e9c566445f9afa161c7568458862f3a5c22b40c5949e2a4453e83d515be15b44884075800e1abc3f385a100e9003600386c906a61f9c3ca80070d8e1abc364816d08be1584589800d018a15341318619144a28b45148a23062e320a30ccd6f11d230dc72688671e42290a2a6ca59148229d4513800f14e5117e00386c70d5e1b243f3854d022a117c306c0b70abb04c404e872f08b104563f381151001117e37b8e30885f00cc61f4263885e298201cc0391b010376605801d02d6) (ReplayFast.packedGroup 6 0x33bc4fd45618f3e272a2aec63b1bf9156e36e860e8aab220c15a434f8a7e0d3a1bccf470a69043e1bc810e8aa318ec0d6454d927e31c480445418022272a29dc6a5089514ce1c78f388a631dfc49c8bc71eda376c6a090788a131c8469a4469858e0dda01ec97305ce0bb418a80b1007a1e0a112c365014611a20a6c5c3029901ae1128c5b00d513be27a82d0844b08943d944e9819a144a0b4c28102f20182085c23b02ae160c0b4810a89b71b045fa44d58c7220b438282a50cba165c201808109ae118a266c2c70ef512ce0d983370249118e37686f1098e11fa1b8c37107760ee400544518eee01dc4dc43b59ff634ca1a8cc2f178e287432441eb88a2145a0d6c72d0dd9055631f877d1d121a4c0188aea8217042c3b2857f0b061314005410b82aa2d2a051c821072e20840f18077053d00ce15f80331042078c03b82ec80671c3c238401994b228fc0038a6d003229a401980ed1cb500ce0198a63147e001c536801914d21a6c5128a591bfe028c38e810b14ca1e1449b8b1517c624446de8a5b14c21f743e887d3077e0c6a085ca690d362c4c52d8db51221028e34d8a590f0a24fc5928d3480670064534800714da28fc00880ed1cb6296200cc0a30066289452c801914c2268c52d8555035a29943ef84630e921d2c03ac10b00e906b653085e70d6a369a00cc0330aaa1cd43ee8c4d00320d4401c40a3800e29b444d89431d1900ce0038a6d144a298c01980a31136250c69140a394b2289400880a314dd00ce530800714da28fc52c8dff14c6004453784b30e3a03b451284cd0c7637847ae871d13de25c44d980330d4a1e1c49f89371286300c6388b15101241dc71a83b51a3607b43478413089a112c16384b1090e296c58081eb035913365318011016d12ce52c87bd01da396c5348a250f3e1e8405b8a6314b618ec7468937177e2c543e38b450b7629842758cb90e0609741c982c710a501d603a87d4827b00ec2ac80cb1d0604f2254c5e113a112762f288a0852b19c414a866a89130d04826431b8bea0c6a23bc7e508c732d422fc10b0fa10a7614e800a809f1194027868c88b70eec07f4459841a2f5c0cf86b1193632fc0ce800b08ca0a741268c8d08b61db2156ceb70559115e2f785eb001510e61a2843888930e3c21ec1010a6110e6083842f833e32fa20dc537086614b220cc60b0c1e122c2b143d58fd630521d9c4f909ee3db483d43538b9a3212050c4fb0142048a1a7c43109d6176c29643498f3e2a62198c07717850b8e0358a2113810b6e01c82db15321f7c07442db8fd61bfc69d8e9681d3004437f872f1d5a201c2d880e902b50b565878488858b08340cf8312853f0b0417642998d3e0d5c5ad864484f30d14131c547014d052605c82d2805b00b40a480ae835b0cdc0d6423f833e1f22108c2f1042108761608d4a842b0bc433b4207853e1d8a0f9c1511b6d06a615e84cc83431cb420d414585860512069c2bd083101de06980768293052403b415182a201da064c0c900ed033606680768197032c03b415782ae01da0cfc2c500ed025e04b807682db135403b414d8b123172076c0ed14b105064ea8076826b21ec03b4133829a01da098c7b90cca0dec16a402182f620842d180d304ea0082096c3b31c6a1f1a095c77716a9047e7418b54822b0364695406b8f6e16dc4b5406980d201ac3944113931641bc1bc830919e1043e0d0898a81ff119434640ed875629ba062c17905020b8c1cd40b794d61e7453740758782002a015cc6310421c6c585400f8bea2d72006c0b11785001e006800f00ea1f9c0158519087a001c61d853b1612321a003c0b70fce00340158f3d001e01d400386c70d5e05b470f853b0a822daa05bc02b087a003c03a811512a900ae006800f00ea001c36386af0d921a440b687e700562c4c4d889c5022a2abc52f8ab115362ab45238ab3155616f41f981d5083a37a4474871d185e401c2bd805f16d212743b782bb05321d3c377871e805700340078075000e1abc364869102da1f9c21780b7152227dc4bc8a43151a2a4c5448a8b1d7a28a4019833701fe296c735810f08ae05ac0628801003a04c41bd8a8f095216f40d983f3005623a44788c2f186e20bc10a8bad01d9043e019841d0ba209e46f58c0d152a1c7443588c50dfe0b6c5c3844c81ff1f9c0078c91151102de00780751c3a10bc03a80070d5e1b240b680b70f4e2b345318abb026a22145f18ea908b210e466240c5883a02741e2871d16c616ec6f4401d981605fc00e40b78fce3242015c41d1431003603a80070d8e03fc08a83d501fe001c364816d021e045405b800d149e2a4453e89bd157d003607f80070d9205b436380410056043c0a0800d0b761abc08a80b700ea1a443f38113018a1bcc38e847708ae17442a640c581fe001c364816d0d8e0104015810f0282045403a8917123e30dc44d80c501fe001c364816d0d8e0104015810f028200342dd86af022a01d43f385d10b7a115c0f984770b5a26d207fc0b70056003c03a80070d8e1b24348816d0fce2ac454d8aad148e29d407f8aab087a363455c8a5f09d2315207fc41d13f2265448e8a8910562c4c07f40b7801e001c3578ab3022a1b1c0b6802b0d9201040878141016e04ca087c02b09ca04aa05bc00f000e1abc559802b00ea1b1c364804102da050411f800c8057))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc0f6885f116a19c4213800507ca076432441bd819e1e0a0c3c9e700ce01940318047008601140c389ff045a08dc453826313f614fc0de810d02da1784216838f0a59098e0678087011a0fec34f8bb10f0908de116818713ce0af402d89eb067e033c043806700ca018c0238089008601140f08369178611ac17e89690c8202c4104896f024e14bc613853f128230d44fd422d93ce016c4f580cf010e02241168231941e2f0c0588c48845b07344f380cf010e02240de80e503cb311c09241bd93ce016c4f5833f019e021c033806500c6011c0448043008a33cc3208db30d2624e449f8941185e2c946138127016206f417781c717aa07b4118823709c226920dec0cf1b66250c40485da830f279c15e805b13d60cfc067808700ce019403180470112010c0228187039a152c19888a7037a33cc3208db30d2624e44a08c2f184e049c05882eb038e19241b2880a837b0114023806300ca019c021805b13d60cc445381871406033c043808901ca06f40928641184e25046d941bd81ca152c02d89eb010e022467e86b9037a287c65783b51fee281a0e6c9e7019e016c4f5808700ce019403180470112010c02289fb039a33cc0728125195e309c5e18941114e1a7c3c241cd93f6033c02d89eb010e019c0328063008e022402180450c821a6446b88cf18e220bc49f81271b6602c45e18a0e830f033c043806700ca018c023808900860234022853709ca12740b685e109523744297841b13f6104c07286410d321134423812482db033c02d89eb010e0224005890d04120e745ea80e502be42f409240cf865e27bc19189f30676279c02d89eb019e284c09ece8319e5033e19189f3019e287c5e8832f13de0cec4f3813d1406034c1de87a713ed04f60678bd1065e27bc19189f30676279c09e8a0b00b627ac044808d0b7a184c4818c1d0ff605b450740cf864627cc09e8a0b00ce019403180470112010c0468045030e280c2e386131206307406786410efe1a440e640cf80b627ac033806500c6011c021804508ea033a0e6c13d1416022404681871406171c3098903183a0cbc4f7832313e60c5402d89eb0f3a1fec50b85df141d061e19789ef064627cc19d89e7027a0c5402d89eb00ce0194031804700860114281820d071e19040c3869904c627ea0c3c05b13d60c8c4f9833b13ce0cbc4f78503071e082406987bd027a282c044808d0efe2504482879f0c26326450385bb0b0e061c3f9857e827b04f419189f2827b04f419d89e6827b0c54042832f13dd021604283650279021602d89eb057a021409ec0cb00b627ac033806500c6011c02180451786229c09e89ff13f61a7c3bf83fb0a99021606c808503ba16aa02dc00714360ce40318065008a019c021804700b619040038a1b0d362e340038a1b039a27bc0318065008a019c021804700b6190434d85a100c6019402280670086011c02d86410116021c0038a1b0d3608b40fb89f3057a3ccc0e3808905ce0bb41a080b113ce30ac3c341cd80c6019402280670086011c02d8641000e286c34d82190112023416581e5127e25044a18c03120a202471f870f039a1fac45f41cd839a124450587a113ee255c50385c11e1d12460e68b1303d31e844fb41e5800e286c0318065008a019c021804700b6124432041cd800e286c19c806300ca01140338043008e016c320869b0f0207340038a1b0672287c0318065008a019c021804700b6190434d8219127e250c60188091c7e1c3c2ed8b2c839b001c50d8339143e1f740318065008a019c021804700b6190434d84991902282c3c085871282241464c41ad81ca3c5a02dc5b1035a27bc2f281ad0432016c0f2828103d21a9c3bb8edd0cb6073459687eb0dee0b1c4fb41e9835a27bc10c81e90bc906b602d81ad057e00e202dc05b000e286c2d781c7008a011c031806500ce010c45386a10672125202dc5b10672016c4fd86a50b5e071c24a405b80b606b431b8e810e6a287c0228067008e01940218063019f1e744c8405b8b62016c78888130c6e10142188a0308261aac10c8edd019e0d9428a833902e2429407280ae80b718dc2d785f70862280c20986ab04321c3c32e83cd0ba227bc199805b00c209ec1408773165a1fac50f857b17ed016e02d81e48ba31c3c39f8bf3165a281c19c8a1f0ba22fda1b3c15706cd16be2d789ef000e286c2f2c333008a019c02380650086018c7d888a703aa1a847998c03127e40622d7c5af0b63001c50d45af867216bc058804500ce011c032804300c606b44c88087011216c445389671282250c6138809024e279c2ed82e7068227cc0af83ab0f462f422edc37b1afd16c631b80b1010e02243c1893f128231c4613812713ce035440986630cbe0fac34886ab201116be19c8783128620248258d7e8b430dec6128d7e8af7171c50545638802145a24ac4950f01135637e8550892b2ebc79941ad8af6283c31d85630e0a19741f5800714360ce40d680ab08e2161c0518d8f13fd02ae41680ab1bbe1c1432e82a509aa125471e8821039502ae0558ea4835b08642b1857b141e18ec382882d12b606b22bdc00714361a8419c85630116021c3c0893f180608b40f684548ac7158c35783391435158e2b186af143515b613b88068ac71a44045808717de24fc6018c71045a07b4348863b010e023439686b10d1e) (q (ReplayFast.packedGroup 6 0x1d648f889b10ea022c4e3800d007a199c0138023004a01d44d985b3135e02d411581c70546038e6c6834317fe038a05ac03d001a0c545d54075923e226c48e8c27001a00f403a89c3016a26dc17f8315063235744d740b5801a00f404589c70046009479e8e03135639dc4d74075801a00f40458ed7138d003605a89ab13be00344f180111396022c4e3807506460cbc4db89b301a60ef43d389ba80eb02d44d589df00ea1e0c49f8b2501fa26dc0ac808b138e0e3c13c89bf0d32343a07ec937162a029e013802505f101d605a89ab13be022c4e3800d13c600f46b08075136e26ec1cf80a6816b277c19d80cf016a273a067c023004a06cc0f240b58116271c4ef800d13c62e844ef800d13c6022c4e3839d016a26dc1e283c3063608e205ac9df0676029e01289df004e1d1417d400d801a26dc1918027001a26dc01289611a11003600680b5137d003604589c7001a029c42b8560814f022c4e3838f001a022c4e38547019e26bc1a280a6819f0ce4082400d935600344d7833d020900364d5800d13660cd40138023004a00a457f8cd913a624fc4a08c71164a309c610812313b602fc35f86390dfa270c6ea89bf146e1a64669400d9a462504613833b004e008c012802915fe048c00689d2807b033c4d9800713be009c014816d136e0c8c57f89d301fa1a4434c869b137e26bc1e8870f03c21ddc7bb86650caa270c1f584030f72161c01e40fd800e277c0b689b7064603f20b6c7dd13c605b44e980cf13660af404589c70f3a276c0cec38f130905b600389df004e00a42fe40fd800e03f44ef415f8a723f020acc9af0d36343a067c0cf0fba278a067c0cf0fd6273a067c00713be0cbc067896105fd041634d80fd8f0224fc5928d0e819f1ef400386010052009c4ef832f15fe274c38782cb0116271c3c18939127e30dc5928c2113b618e406786f713760e3c65940cf8d7e197c1c781c7196633b44dd409d8f4226ea045c0070115023625989aa8117277c622869313a602344f1808b0a32009c01487dd0e1e1ea44768b250cea1c743e88edb0fa61dac04e84bf053900260f080090cc9031e7bb81df104102362b0800713be00444f1808b0a32009c012802919921ea4852869b0d2623b44d789d3164a30844ed86fd0c7240cc04640b5804e00a434c89330efd023619789b28117009c01486910ce224744158fe0811336444d740878f0a359c7f040858d5618dc2188c4b08ce13041c7828280f30af419f8cf3195e0ba2033c5e714c9018e03e807f06e202a2023c31b0209010e2d880cf0f06019c4a18809126e2c5402181ed010a27cc067890b008e018a033ca0b01fa287c0b6839d1a0e02d2032c539080a0d944ec40438086282c04289f3019e1e0c4a1880902be0eac1cf8063943e01d44fb405b9c721f1a023c08513e6033c045808907560f82021c1bd008501160518515080e25cc14f404380f227ec067805b13d6021c0468783016a24fc4a085bb18e2309c0638a0f0086104c22686910d32284c31b845518da287c3d085c113ee281c0ed8366808701e44fd80b50b76033c3c1893f18e2250461380c7141e023404489050c2a161c501805b13d6019c0328063008e010c02281590c821a6480483eb033a27fc2c48a0709d60de42bf419d9406033c04380891ba2318429e85151866279a063ca0300f227ec06780870112023434f8263089a27fc2098dd118c214f40d6853480f3016c4f580c71426067450581bd140627c467384310eea18ec232873500f2287c0f981e8837b08dc05a419d80b627ac0638a13033a03f450f419d89c21ae43f287351c36117a063c1bd018e03f450f80cf011602244a08943120a20241f0839d1a0e3c3a07ec08513e6033c1d580fc818f016c4f586cb010a27cc3f5819d143e0eac0638693141e1e741228a16833b1fac033806500c6011c021804500ea27dc07487a5132101d63f28477196a1cec03a418780ee1452063c08513e6033c063416d819e03f631a815e818f370c60d815e811f2da46324085810a27bc0678783128620246bf837d13ee2c4c505808513de033c02d89eb0116021c0448783016a25044a185bb046e309c4828809140632646bf83e10b0e0dec1be839d13ee0b0c1b98bb51f42279c092812701ca02fc4ff84e50a2a14443dc877b0a6a114c04740b5819e3e62042c05b13d60cfc05a80851416033c0de82bd0116022404689411286241440486131afe0f841bd839d0912034c4ff8a0312c608b205ac05b13d6033c043808913ce08c44f382cb05e2033c04380630112010c05a89fb039a1a7c13185190f0a25046138127024a031c04c883301f902d64f382bd00b627ac19f82f1019e021c033806500c6011c0448043008a10ec05a816d0c8236cc3498187127224fc4a08a03185e2c946138127024a02640ec416d93ce016c4f5820d19fa33cc0ce8bd702d9061e16580cf00b6021c03280470112010c6d98693127224fc4a08c2f164a309c09380c7016220c441b82eb10b622cc0e3864907fe001421182010ce102d60c38a0b13ce033c02d89eb010e019c0328063008e02240218045037a24e449f8941185e2c946138905024e049405a80e519e6190434981d914063abc11bc5bd045b171c5e841d980c6019402280670086011c02d89eb01ca33cc32082cb05e2146407e8bd51076) (ReplayFast.packedGroup 6 0x12744d7800d13ae33e403a8107127618dc0cf83130d4e044a013c00713be00f44d78339004e033c4d54027800e277c017808718c2271c01e89af067200344eb8023005201d479c8637137e337c0448026810f00f404389ae811324fc0e38c710a760fac3538660810f001c4ef83390169021601280292149009e00389df004e008c3528c5919bd01d6017800713be009c01189d320321a8449f8c031fde08ac4d981c7022900f601e800d13ae18dc01787a10ac226ec2738cb2807b274c00689d7007a33cc4d9807513560d1465f82c3013901d600389df13a601d44df869f065e1e044a08c27126e2f8c49f8c71005e008c0128029019e273c225812307d602c404289c71c6642644e54085823600ba01ec00713be01d44df869f007a26ac19d8d39000e277c04389c6807b00bc00389df004600940148107138e1dfc49f893718e22f8c225844d007a148c71983eb099e273c2dd89cb0a9e166c31681290a2d01d603a80850112023474189aa811b271c00389df005e008c01280290676033c4e787830a9624dc4a08be3184e38cc09189cb01623fda044c075138e00344eb819f000e277c0178023004a00a46798cbf13660c541a289ab019e33643cf89cf126e25044e5854b17c6309c2cd8523024604942dd80b1034a07ac3164085801a275c35c820d0d1618ec0464075801a275c0178d39174500be00389df001a275c0118025138601d44d780a113560cec3c1893f126e25046388be3184e1ea40918085016226cc01789b7041a2f0c67989d3021a02244df846519cd00be00389df005e278c05089ab06761e0c49b8b15004e009407140a1814201d44d7802f13c6001c4ef800d13ae009c0128937162a2f8c3d48439136e038e1d585008113001c4ef802300520222050c075135e001c4ef800d13ae1acc05089bf0f061dfc18a869f13a618dc197832313662cd44db40a180ea26bc00389df0f0600344eb86b3000e277c1978323136626dc1068cf31dc22f5c32c4075800e277c0718959000e277c01789e300ea1a944df800d13ae2f8c3d4855d011b1e744ed4075800e277c354800713be0ce400389df0f0a00344eb8027004624fc601822b038e01d44d98fb11fdd021601180251ee501d601789e3013a01d44db8023004e24fc601822b038e2504613802f13c6009404280d31356194c0914085801a275c1dc83bb001610cc69c838f0a6a17ac2b04075804e24dc58a802f13c60094684402f800e277c0138025005e26bc04289b7064e01d44df885d19bd01d603a89c7001a275c046842b13a5023600389df005e26bc04289b7064e009c012885d2031021601789af00ea271c00389df001a275c0718085137e03f44e99019005e26bc03a89c7010a26fc4a08c27001a275c05089cf00460094299808c81fb10c431b8f9b0d561d243458d0108e5021601789af010a038e003833913bd021604289b3138601d44e380fd005e26bc00389df001a275c013802319be1a9449c8bed178e071c27b83eb07f642ac4e94085805e26bc03a89c7000e277c00689d705960ccc042821505fd021601789af000e277c1998075138e00344eb889b1286337c4df8085139e02862f18c2d0821021601789af000e277c19989c31136250c66f89bf11262f1c03a89c70022272c00689d70b123b3480c84f71356274c1f58547010900be03a89c71386001c4ef800d13ae009c011802501c626cc01789bf0a1e04144db89ab16a637ba017c02f00ea271c00689d7000e277c39a869f13a639ec18d8b50805f00bc4e789c30022272c2c4800713be038c4d98075138e00344eb85ff135610e44db831d0f0a2c5c17f402f801a275c35989c300ea271c07189b3071e00344eb85e302b226fc00389df014226ac19a802e8143178c2a18e42805f00344eb8023004a02fc050812307f621044e98b150c6e0bfc01783c5022505661c78b0481c701d44e3800d13ae038c1c78159139e178c5824159801a275c03a89c701c6143c4db800713be04144d58329019d041621885470891038e4e18075138e03f400689d7000e277c0118029137e038c27b88e118e2112c348869f13a618dc0f0888e81fb00444e5800d13ae161c2c489cf0bc61f7c5d087b3128a3134308800b093e064c3184075800e277c03a89b7064602d2071c00d13ae0fac1fd8dcf13a502d628c808b800e277c7fe87a880eb146400389df0f5220ac4a0878313860c5400389df001a275c19c833b065e26bc4d589b300ea0af467e89bf19b61d1c1e340758a32001c4ef87a911da31c400689d7004600a403a892f13a6022634f8f5e80eb001c4ef8339135d00f601280290a4630242e3854113c50036006803d0116271c03a808913a61a5434b89bf09be26ba044c08b138e003401e80750d223bd44e180270046009426d87930f2226fc18a85490d3a26ac4d78e030b6626dc6f789b280eb009c0118d0f123e21d403a89d3016a0224687807513a6247c44d891d173a003401e808b138e008c01480e317fe1e644e18f5f137d038e18a834705fd02d6687807513a624745ce808b138e003401e8023005226cc05a84df069a26fc5ff8f5f138502d600689b31a1e01d44e98917185e247c01e808b138e199c4d780b5136e0d0c61d80e317fe15140e389c316ea26fa05ac03d0116271c0068d8d1356226c01380250649))) (q (ReplayFast.packedGroup 6 0x1b5220dc6a7146d08e6305851d095a08e220cc693065e01540e786df17d23f5464f848f03c907ce1618b3f03e634e46788312881f001c56887fb00f22b320d4c2bd12e606a4207424986820af44b981a90491061e3ba80a3080e061a1c1c63701963a0c1a0838287af12bc14540c3810a08ac41a80c2805f06ac0c483dc8053085c3ee8029082216ec017422f967a156c01b83d7045d105e06c8e6287d3017c41083650787101c1cfc3e90f71043e31b8ded021e006a1b1cee90399098e39787dd06c61f4a0c1c00715a2060c349826314950de62dd8dd08517176404588fa84c72b2c31c828a84371ba426284c306f211ba0d3c38f0d0106360d380eb0241007e1f5801e831306240c6851e842f085c24c8a62842f02645898a8c83830e4401c4183800e2b44352869b0d422a7c56683d1159505fe3ee870f165a27142508c64823303ac04e40e98752029a06ec34b0d8a085a04cc35d062e0d740038ad1065e02642dd80dd1592178c0e08aba81330df41ae800715a20cbc131841114f20e7c17c8939126e250c0748183186e2c544048ced05a2242c6928f7107b606d410d8099023205fa17cc00718f22b42131c00715a20cbc3c1894310121f5c2088a7883831e0c074ca8d1272250c4048937162a30dc1be800715a20cbc0e085bb062e10446f680e914f22b34564839f0306099472d85c51ee20be41ed40e9951a1fac074841683832a3406e87a115922b4c3f580e90071037654681c101ba1e840178ad28383001c568832f0a3207043c14223820a2b320e0c00715a22a341be832f127224dc4a18c37162a202467682d10f422774569802f14f20e7c4858d251ee20f6c7d6821b036a02640bfc0fb056a220441f40dd800e2b441be82cb14f20e7c1918989157631e46d08939126e250c61b8b1517c6202467682d112160f6c0e38f7b03da070410d81b5055e292c111824704c500be3ee802f0fa61cbc01c402f800e2b443ee80dd159210440bf87cf097e10645318bdf174e0af45568c810786161c5658b6714620d043d88769005e1a443658b111bb510660bf839d000e2b443ee8a8d065e0df463c894310120f6c157836b0dfe105e3d28ace88232d8c5af817e877b0ef45a683bd0c022d8c201c68304950ffe1de8d0687df001c56886a10d26292c23a8acc87cb03dc17b818d1ffd030e27d8ec101850f4635586370e1e314a1e3cfa102d20dda109c5bb1d2a16941094309861222ba18cc3650631042e163810a876f01bc1db43c587de19121e0c2bd167d0da62a98368844b101c112410f8d4e043a1b5c36b16bd0efe1df8a9700221e9c56843bf98b631021b1c3c1077e002c39d86ff16be131437783630f69003e0078cb500160c6c65d43c38e1e1f4c76d86bf005d01ce1c885e902e201ca014cc8100222ea41c882bf165a17a43d880291be60d2c7c941839286202449b8b150752060c1ee43b580de220a098c515016204c213cc38f04f10ece349864304de33d20dfc79d14a506de06589b8827f06dc081813e82e705cc0df438b811a23621c1cbc316a902d605c80c101690da62028dd50eea13a2199c33303aa2f6480c4367868a3a0c187434f8d263ae21a6cd3d0f0106567488a150bf2065409f434792b625da1a1c08d12610206040807d0bf10cf60cf8e2c818f1b142db80c680cb1b147e98065018f204c06343358eb21ee2194c4e51f950c9e04e8e9e864b078484e431d857a122218cc0770a210bfe3d58f410dcd0bf609e8cea85f716d438a84011b590be6037855482ff0f0c0bf42ef818a198a175c6bd1eed0aee46e8a6e85470f8414fc26b02d90a760d9833b10b21e1a141c2c300160eec148426d95e22b9448a8aea823f067c0ee8341023d098e6628a9e84ab273455e4245871239d205ac0b5008d010e04e8046801b00340218530847300340218418846f010c00683b284630034021852883a3010c00681d0845b003402184168457003402190788447003402187068443010c4304215801a010c11141eb808600343d641e9801a010c41241e580863bda0edc00d0086157a0ecc043001a09b20e6c043001a08820dec0430cf906b600680431421064e006804313d905b6021838a81070034021808282b300340218382827b010c00690308253010c12a41258086409a091c0431df5046e00680431e59044e021800d1e5d043600680431ea503f600680431d4d038e00680431f05033e00687f6816b003458f40a7801a010c58040a1801a010c413409d80860034411408d801a010c3ff408b801a010c40e406f801a010c037408980861ff2043c043103d0136021804c810b010c40d407580861fd2023c04319c500f60218b02805f1dbc4e482ba80530e4481a85e8804f151c218843c804b161c238402381b61d62006c00713be00344db8323014e226c4a1800713be003463989b6801b00bc1b2800d13ae001c4ef80251356008c19c832f135e04f44d940238046022a012c023138e001c4ef833b0109008e01189e3000e277c01289cf004e26ac19d80ce804f00344eb802f0a7a3bbc3e58046804b008c4f1800d13ae00bc2f18bf10836335c08687d90015008e017800713be008c0128029007a26bc19c8087138e318401389cf0a6e01d44d58089137e1a946148787016224fc638880b0a75022600689d7069e158203ac02f0a6e) (q (ReplayFast.packedGroup 6 0x1e0c0b24101858e28f4194861b07d616dc2da813900660bc458984e50202102c0578ba302a22bac33c8e84827300cc5728b1302ca0afc4518d690722105c2d183eb17ba3a2470681c70dc500ce09c8391006504e60b2832305e214f42728a6f0f0624e461b813901623edc1434139800e1c3c1b48b130a7a139419485b50b6e0b1c0808d89015e0544728813b02723a3c12185ec850f035c40987b90a1613a2139c011003506de3bb81b6808301046c54271894a125c377426b85862cfa127c79f0041085e1f584a68307001c54b417f80ee01120b2c00715e104361c9809984ba0592010c01b0212001c568802114c60264546810d15961c1431c82f9127230dc197817f06f6319416785f707d2071c416811d094238f47348c6282ff006c084802114c60264546810d159605fc12e87050c720be449c8bc71f2e161c4108aad108a13dc4ad83eb0d7e19720bfc01b02121c1431c802114c60be449c8c37000e2b4419786f10dda131c2cb811d0cba071c167817b86f61d5c5cd410d800e2b440108a6305f224e461b8223021a2a7c00d8109178e085c5648099151a1bfc0bf84831d42319455687b90b0e208412e817b0306006c10b8ac9000e2b4429c85531d2a2d9c51841838042298c0038ad1065e0d9400d81090dfe0d342a88183159905ee00d81090042298c04c8a8d04ba1bfc0e381d502f5088e1978d5e82ff043454f82171592001c568802114c60cbc17c8939186e250448289431012006c569812f0f3a309c49b8be3178e26240f28047010e013433f888311b223e4525817f04d628c41278223075e0a6c1e9809d04f22db455d426b836606f42cc855a8447085c564800715a20084531832f05f224e461b8941120a250c404801b15a604bc4c48047153e093c111842706a60272111c01b15a6008453182f9126e2f8c5df82171592172c3e382270e4a088c55d424f80360424569802114c60be449b8bbf042e093c53c847504f22b3474a8726849f006c569802114c60be449b8b15177e001c568832f042e04b413282231d2905fe52586cb0042298c17c8943101224dc58a8939186e001c568832f042e2b24167866f038e06cc518803b02fe0f6c15782b5049e38bc1a28a7882ff085c56481b3146206ac00d810915a6008453182f9127e2c9414d83ad08ea0fbc13c809d159a09cc55d412f8712091416887c31fa9043600d8ad30f3a04240108a6305f2250c4048941120a24e45e38c2f000e2b4410b8ac9065e26240398aad06ca1bfc09783eb07f20e7c410817f04ce04320bfc01b0212001c5688217159200845318099151a262417c8939185e2f1c569879d00e62ab4197836500d61bfc09783eb073e208412e87af0d3e33d433f81c702f7292c0b2c2b9050d04be00d8217000e26245688ac90042298c17c8939185e2f1c49f8c7115a61e740398aad0d3e250c4048941120a0cbc324864503ae043458784d31be20f7c305844714622aec209853d06f104360f286fb048a06c449383af075a141c03740739a823a846678c7704e2079200dc02114c60be449c8bc7185e001c568821715920264546898900e62b2c62f87dd04c62ab40078acf15763a84086801b153e1a7c1fd8c77082a1c2427d81cf016904360038ad1042e2b240108a6301322a343ee800f1576317c5568263159e01cc56582f9126e2f8c49f8b25127230dc5e38c2f065e2624290851d031616ec1ff8ded14f2076c566401b800e2b4410b8ac90042298c04c8a8d0fba003c55d8c5f155a098c567807315960be449b8be3162a24fc5928939186e2f1c617832f1312104c1de8a790c4a076c566801b090a3b9a054cfa50c1e011c0b2838905a101ce0108a6301322a34131802114c60be44a18809126e2f8c49f8b25127230dc5e3800715a2085c5648099151a0cbc4c48acf021e2b340398a4b0a4a1a6c6c38c5f0fba36ec3038aad001e0dec2c38d4115760b3c7b68743005e072408640738e1e008453182f9127230dc0038ad101322a3419780299b7605fc35f837b1c1d00860148021042e1f745068c8100e600e2014c029000e2b4410b8ac900422ab44c48ad3062e042415f839111960ba437f831508e21e0c2c389391282250c5e58bc7120a202427b83eb025e0a6c0548e6303c228c456581b3017a2d9c59e8ea10c2a0f741f085cb04d6109a054cad3053629e408486ff062e001c5688a4b1cb62b3402c80a908363e4a097c00715a2085c5648021155a0c5c0848ad30dfe11c42c3802907220afc17483150f0624e45e384f7128620244a0890517963aa41658989067e0d045258a31036602f45b386150f86121c7ec829f07b900a60038ad1042e008455680b100520c5c08482bf07221bfc238858702f62f2c27c85b9062a0c8c19c8bc7094229e4525893912ca103c5654029816200a42c38b0d072200e404fc7dd141900a60038ad100422ab45e58323067629e40148a3080432f7c097842b10420c5c084802104ba027a097c42b1042099c2da897301462b2c2db858706ca001c5688217159226245ef831702120afc46586511cde097437382e9038e07740cc8463062a292c2ab863b20321a845db8acd127224fc49b894108fe30bc6018b2517c6241410d8647025e2aec74a8238885710ac2388bdf062d10ae5ef86ff0211011628a8045080e196c0e5442780ea) (ReplayFast.packedGroup 6 0xc0c2888515072225cc7c484a3004210f43d9819b0c3a092c040826106f1090e25d8243062a12ac25984bc897712ec25fcbdf02c912f61918bdf150912ee1218315095612cc18a824309561202259c32309fd12ae1c88b1a8537266414d40e9874e03a2254c061104214440bc87b88113166404488f6894f008421e819b1bf512960cc801c89431ddc0ab8376845b384c336866b03fe08b224bc63b0e82125a24ec49d0dd5127e3758703093b0d9c030449787061baa24ac3670879124638e82608913053c010448782ae10da242c79f061112063d08182832f065c18943cd86822ce2062c7b9018a1452003c0071b75082e35686370e72082c15b868d0eda0f3432e447f82ae006e35f8437003610c41ff84811802018425d82b90e250a0e19082c31966055c3b2828308e6371400d842d012111f663187b507fe3192230c6370d5a118223bc4e51dc909262188476844b0894124447b8c6e0d9465940dd87d2037410e4411864235da201c7dd0822100c6d1433d9af20cf223bc3ff00c10386237876501c101f603e80e100c5037e1c88b771826037c17482ed067e3e4a086c32108e210c41ff806102ae096408680cb195e01ec239c3df06e2002a0ddc595037511ae0cd815c88cf10f4771802088c73c0c72f8f55086d117e1bc816488b3154c60f445780860f721bcc79d06f111561488081086d114616183910911010e0d881ab008510363d1837886d71e8c573431b885a14d20dbc2bd06823a0c65f81b682d71f74208816b06350c7e139809f09550c2e0da8d82855b1c845d9421d881a0dac18f838c836f18dc0db40798d620af4187830b055a18dc657821d08b21c5419f845916ae01841cc8078889b1a7c2f942a78a060a9c069430380be2e3a022c36500890ab618182ac889715a42fd44498ad216e2223c56908fd05762b4815c8043160c010443d8afa008221bc57f0041054e0a9802082af055c010413382660082219c56f004110c62d48020885f15dc010442b8ae200820a7c14f0041106e2bc8020882b15cc010440f8b4600821ffc5a700410f7e2f78020871f167c010438388fa00821b8c5eb00410d9e23d8020847708ec010432189d60082184c4e70041076e06481da83d707ac79f4307820639c216cc6bf0bd901160518044855b0c1c184418d8642063205ac69319e9004e00980b48457067c1b3402d833e00b20e8c34105b1005600a81d0802f005c1154221802a088212cc05f1cdd093e706816483530d040d4424d85820e0a055c639015506561618370832318dc228415f89ca057a0bbc87306fd05562da9016827f10ec156413982aa0592018c09f006104465c4837882173cd40b2410999420de2081ce8902c903265dc837e803b16040104011865e3a6c1f48315067628940848a61003a03240818a5d007600440cf86b9197e09345c941038212298400e810282130cec5128e9b07d209e452e81091d360fa40f6831506762894083842f02221a64085841312663692085ce9b07d20824083838f0a6a224422b824f1e6904261f48e9b067628940cf83ee82073a6c1f4851900ce03243c68a69020624dc1ab8a6708ca2122081ce9b07d20c545f1851f01ca10ba00ec51900ce3a6c1f4820d022200743c68a5c803b3a6c1f4820d003903261f4832f0676289408183151a9a0c4419783e907760aea00ec33b0022289200dc585004100461f48e9b0d963b8401d8111062a004400d813f09c22ccc3f58f8d099613243b48e930ec218aa00dc31507d23a6c088801100363cd401d8a6504f2298415d801d053e2504482879d14d61bfc064825900fe3a0c7de40c9899e13741ef8c6519c1007606488fc80371b2c770803b003a09e40ca841080233a6c01d86cb07d20c542ac85470aa629945308a5f021629bc008801b021216240c8829e82171ef405b854714c2154c52f855900ce0fa474d831511ba032414f879f127224dc0108bc717c6147c07281570272042a064c6ff00761b2c31c85f718ca17b474187b9019205dc09b42ab899622a43a682ab06250fe629a84bd18fe10da1f7c107068a0c3a1dfc77712e90b960d9833b0c260b941f14007800e0efa1f4c007121d09b6003826c8373001c0dc43d3800e30c203dc00700f50ef60038f0c8063001c0184247800e091a1cdc0071ec508fe003823e86b3001c1ac435b800e0d6a1c6c00714a90e260038ada86ff001c4ce4379800e2bb21aac00706a90dae0038a82869b001c2b24317800e2b12186c0070acd0c160038a6c85f3001c51d42e1800e2b8a169c0070d9d0abe31d8436853f1e0c3fd832f14cd0a6e32181e484fb0d9403b8a05063109de3fd8eba84c731cc53e87fb14fd027e37f8b2d0fba3ab404f86ff04c61cbc008817d073609f413b836b19462eda143c69f1eb109663658b988487001c652837f150505461918b18827308ec2c384f901620b1c057410d871a0964237410980221c3c3ee8369164e2cb4464817d0eee16e4741830516c904062728cb3058602bc0ab815100160ee418683131aaa083c150837102023c8c2974101800e17ec29b82e106b500ce2728a3d0a7a2c4c0198a8505863bbc67c8107099203340578fc902a217ea019ca3d02ca0c8c0198ae5027229bc09d8939186e040405880d706660b4c168875914ae071c1bd8b810f72208408681088277)))) (q (q (ReplayFast.packedGroup 6 0x49c2dd83df08e6036c0a08aef14de05944d0810b00662b9456e8aa919b22d9c0d9869f1272250461789050e1202247ea81671d71050608080cd0046103c09383df08e6036c0a0837881b7103c12f80db0dfe0d9c63341418046040400880cd081e049c2dd84f3016e052c3ce8999154e2b8434f8357127225044a18c37120a2024111812f01122f3c19480d701620cd41bd81408113183c7d28088824f049c21b843d0a7a3e847c481b8819b0574066821b0f3e03360ae8039081e057408080230dfe1ee45b2840b0a2a1434066834c82bb0404011815d081e20840c8817f14de059456e8aa9158e31e449b8be307e62eec575419182ba103c81f817f02bb0404011815d0dfe1ee4632839502ea050c0ba80110f0624dc5f1819115ba2aa4563818f07e62bac13581a1102e3e24066851483231e7c0bac36702ae00820aec17515de1e8c0ae41758f3e05760ae851502ae0aba0aec101004603341a68fa1055e14320a1c79f02c9050605b832f1d7104de3d382da826b01ac22c82ff18cd049e1848fb9087904567d082ae82030f5406ccb13007101de184817902de0abc28a405180ea03a2011cbdf0045011656e83a5151d008e01189730b6a01144518115072e0e44080822b0e1616d41848367087a0084040819b0aae0982022cbdf00ee12640118973008a055421d848307220dec09b80510f0624dc4a080d917c6241409a879f15322b1c56e83a11b42063c0d98b6d064e184a03bc02312e6011420085b507220c2428a846706ce00e2022c023008a049c0a08077038101fe26885bf0c2501de27282bd07320e4403b877b1a7201fc057414180460e444b98397008a0af4093803909ca1c542da8367087a34e41ef847301b60d8477941278932008c4b985b5069a0c6206cc943101204d43cf8d4507b901165ef802312e60e4409b8051020203640aa82fb008a0d9a06cc101022a008c1c8852712e616d40ba837b026e03643cf8add15ca28f409c829c808b1e0c49b8b150f3e011206cc1150202008c4b9870b0722149c2da817507320dec09b805106120d9c23384a7087a008428a85110336050c24d834d01b611cc12883d319a21a443c189391286212c404835f01b21e8472a83dc822b0f540804045947a011454241018382008a06cc29d1479028e18481410a21011654c89a3158d008e5ef80230582105c08a80d9008a0bb47c9831d05c604dc0288127081e20842da87ab02ba154458e8787126e2c543cf849280472f7c09b81270b5a028c0c883651042195c2db840f0b0e008c080827c8323090c093cb2b022b2f7c0118137024e03642a982c1082e094c08a81c703ce103c1b281910a2508961ce8b770a4d079e09380230582094c0e380d9022a105c2a981370b3a145c184819187d61e7c1194127804601dc24c811503ce103c4108365024e14e416081911a722e4429780af085a066c225412783ce2084207858700ee126408a81370532103c2c3813700a2049c3c1893712822c54482822484672b940818c9e83cf008c03b81150f721d446538233057a0bb4174833f03cd08ce1b285110a2a114c16082ed05d20d64119868d1a310abe0108f03086d0a6632b827d8f3e095656e8ae5147a295c0c78886844b09540c7822483bb063c30541418612119c231850c80472f7c011882103ba16d42078141063a0574115c79f04371e9c54c415d857e32a412e8063015a111c06d414183ba008c41083650b6e103c03b822b04fa0af4176814104ea34e4057821b00ff11ac0ae853500fe0aba10dc2bd00c6065410d80da84fb008c121c077014620841608190846b1e84547422b814616b41a6827c844b1e7c7c541dd97be008c207879f207d049e05185b503ba208201ec7831282309c00089050b82170c2df82dd15ca28f45428aeb036637c4090812701ce110401e8afe8323064417641dd857e1e2c0c8c1dd07a5063e2de85c1158d008e5958bdf0932008a0c3c79d1d61008e08a81370f721bd40118ae515521a7c14c8cf507d6071c0c3402386ca008c08a87b90eb20e6c7c4818e804704543dc8eff0045063e01c879f0911061e011839b18d21d62011c4e500461452080c2bd0a7201dc7808d39085a0404057846b0a5d05d64b9839106ca1c64203818705de145209bcbdf02ca04dc37f817502ff1e7c207417588e2120209bc379097d0456051836502fd01465ef8051026d036e2ab8bb680a3014408a8f7d01b601741218759076104de0288115067604d651487a11479045624c8243057a0c5408a80d9063a04d41b28e83015e05d409b8235045504d6028824308a22f7c09583391ad904ae19c8a5681b7014412182bd062a25cc18e82e905ce036c03081dd1ef901461218051044a0be419b833107190146121805102560e3419b82f9022a036418e8553050225cc410856282570c541218051031e208415e836500ee0ba428a840112e501465ef8243057a0c54028831709ca04d43bd8303071a06440958337020e0be2181c40f09ca090c15e831500ee14547c48d39087a0c3c1048472831f0e5c32b4135848601dc27282bd062a39b4174828107220e6441085110a2a04d469c818f02ba02ba028c1650f3e146418a830301b20be419b838d09320364184840f069a0e6c7c4846700422ba4028847086070c24207851902ca090c15e831505d2) (q (ReplayFast.packedGroup 6 0xe9c07c40418f420b6a01ec5d701ee3ffa019c6e7093900ae1f28e350231008e06980de8033078c32940078476121a000c0010032001c00c8165090200640b280230f3e0c2405d402388be0066011809f0031008e01c8c5f0033000408080230e1e00ac00c84051baa0da41758775018a161c0638e530dee15d45478b6714510066015822b005600f40008023020200443c18939003230dc54c8e5319da1afc0e3882d007100660118101003200ac207830900021c3c3dc803316ca1ecc008893712862c54404887900820f7c23983710f4200e42ab83cb09c618e4376820704b60a843b684a90d7e14f411f8a430552149c59b4041861210dc21e816f0122246c29a403380221e0c49b8be300d60caa015c03d00021c3c00c8023020200440158041006610146ea86bd06d20bac3ba8777009e1e0c49c8937186e2c540988821018e1ebc13a835b068e0ddc1ce85d51e8e1e7c1878c3c809f057c0aa806512b60f1a019c041007a0064011810100220004027806309ca1e0c49f893712822c9458a8c27120a01dc4d08aa915d600cc34c81b300fe024c577863919662a14132809901460ea40758df6814701bc2f8822c813302cc073812081271e8c02040778f3e0102031c783126e2f8c134879f15520fcc563404f808204048174041807a000438780230202004420783090f720f0c632403d807a008c15d403d804629bc3cf8023061202ec05b40198046040400880011f62071c00c8041007a0d245ed8cec80830004353870f1f620a141e8802308f6319416387b91042118413d827509da0d1c0318bf9015a013a00cc0010e1e15ac142802314de00643cf803d8d4e1c3c7d882850c6e0f4420783090f723a8c140807702de12a42a8872d086e13c4049868c803300041e88101004611ec63287b9104216dc282850b08c200641aa80408003000404f803918be000601e800101322a6457280a30f4e0c22051c023021629bc54c837d027624e461b82d10162028c29c85110f4e103a051c023021629bc54c837d020204ec49c8c3705a202c40b28223128620244a089051ca6086456e8ac70f4e27741be89a109e6103c2888553147a06cc7d68385011219bc1d085c507690266242800109021e7c01e80990a72008c08080110002103c051851101621e8437f855d14b62a443dc8a9306f60d3a04cc79f004604040088783128620244a08905126e2f8c49c8c37000200f4279840f007201ac15d8ba51f521e8437f8a8b15221ee428f812f04460dec072808917ce0b440d281b3129602c42e98a2880d71e8479b400186ca00f4080800102ca2b7403581550066319404c80a90b0e20845b385bb0f460b1c577825d01b6018c2ab40a980d600f40aa8c650a7214440688334813302ec066406b80460404000810b15ca04ec4a1880912822414613893717c624e461b8c2f15ba26840b28a6f007a10ec56380a9031e1e8c577806b02721bfc06b826b15d6173c1118115147a154c09a8d951de220843d781c70132295a08ac941120a06cc0b381af084e184a06bc139031e2b1c0b283f1134210ec40b8553026a088c2c38c6b03ba06c42568427091a122c32240a9958e05940808add1342008c53784f3081e02a406b8a3d0366045454282c3027a0e7436d813f1cb904560d980ef0446341404440cd8a72008c20780d701990006000879f01750006000837881b709740aa8bb713a2111a000c79f007a008c20780bb01ae000429c80cd9f9e04542884001820200f420780d70176008c00884f301521e0c49c8941128630dc61389051012036c0668001024e0b0c09e839d0f3a37740978bcf027f0e1c04440d78aa611642888c6501ae0cd209ec0bb081e008c09e8c650802116428a8fa108a904f62078335029e0dca093c023020200443c1893717c62c545df879d15862a04758851d0c4a04b43e3805b096e04660378eb481b702ec01180b68177103c37f80bb0f7103360808fa8817705d463240a9881e008c2dd8437029e0cd41c98c650802084a01ec36500460404066803d015229bc0b2810b15322b94554837d02761a7c49c89411d7230dc48282230f4e2b744d08a6f09e6103c08c8127147a16ec0d980bb011102a63cf803d019a008c08084f3081e049c2dd811901520be41bf830505c2060c1c4832d03660df47d788ab115a22244828385059e075c04440a98046040400880cd007a1e0c4a18809128224142078127015200e42dd823507be04643d080db14510466207832908ee3e2423340db881e06cc2ab86ff0f72067c69c837b167e0f74172839d13c20b4a054c03d0902008c01e840f07d200e415d86ff0f720fb41cf403d819a008c080835d01b605045378165021600cc5728add1552045c66c81b30d3e24fc4a08943164a2414404807f03222bbc37f803d05e20b0c659826b1a722bac0548b670b0e1ee41bd8e5d07c60e741468ec306260edc1ad823d0302155c17240a98b76170c29a84130cd60a541a1403d95de059456e8aa9036633644a0890500fe24dc58a8939186e2b944d08a8504460684575826502ce00f40548119027900f666c8939185e045c2e180a7116201d437d80bb0b1a04fc01e41a18c7613320c8c7a301b505fe149826c82cf162c1ec413f827e0f120aec1f307720eec69c8cfb0a6905063cf80db819a008c08084f3081e) (ReplayFast.packedGroup 6 0x37c03d80750432396c094830680e3250c4048939185e01c206fc1b3120a309c2ca80bd0c2a06341eb407b82da021c6ab407985960d74011839d01e501c637c820480a324e4617802b15ca2bbc0208add00022ae44d0803900a200fc081812b14ae037c026806314dd013649c8bc71d422504482893f1806350419981d5009a021405f8c9f17ce236440880e880c72ae45728939178e3a844d080630d1201e41dd83b9155228f423286b1036e01c2028c00100562ae40208add15ca24e45e38ea100722504482893f180630dc4d08a850646014419080e7016e3504111804d010a2364408807b0d420ccc0ea80bf193e2f9c074c4f5045d01ee4a08c27127230dc5e389a100ce009e55481bd004e28f2033c93f18e224e45e3869f07f62cf478c8603133501460158a850646000455c804115ba2b9449c8bc71d4200e44a18809126e2f8c58a8c3713422b1c0c285c50092019c6a08223008e01d404e80e91c5e26341f081f90c0a08da024c02b150a0c8c0008ab900822b745728939178e3a844a18809128224146138aef13420b2c15f83910d1201ec0818a57009201442ca81b10c2e156c1d3838a80a324e461780df00a2030a06fc6f912a1030e1918943101224dc58a8939178e30bc17b82f501d603d40f780c28093045c024835902c101ee55486b1043201ec51e803b06963b2407b407b9282309c49b8b15036603bc17e40798596250c4048939178e0d74031839d0c2e01960d982a30cf500ae3cf802b00ca1dfc7bc86931c2d019670b8001008201ec0158d27088a25044828ee9184e24e461b8bc7185e01e43ce899915ce1a4c06f82d500ca29ac0398223154e079473281bf037a09e451c4065808224e4617800100f600ac6938079007211143ce8ae70d260b5406f8321133225044828ee90f42250c404893f164a0b2c0328023077211cc0808109179e03ce1d9816d07b9037e0208937177e01ec01580011a4e11143ce8ae70e4e1a4c4cc8941120a3ba45f18939186e2f1c6178ac31b621d0c75080df14d6088c0f2899101e60d8a06fc001008201ec0158079127224dc5df8941120a111469380390f3a2b9c3938be31b622b0c5e38ea101ca1a4c77482c30f42250c404893f164a041c3e3866d073a07b406f83410621041e1658ae70f82041c18a83390212331c77e83ff0351041e3a18999076626440b6802e80f3349c1318939126e25044a18bc7177e2c5448288090072052c3ce8ee913322b840888eb115022b9c75087c7076604b43928e5b010e041a015ce170216036c03d80410056045469183570f060c5400882bd04761dec0db8f7d00f228aa08ac07b01b6042c01587a1022a0c843ce8a95058605741ef847308ca083c1dc8313077e14ac7d1411580f601044a089051dd224dc5f18939186e2f1c6178bfd0f3a2b0c01c8db10a3a03947508413022a29ac0398223154e0794358867f14a6083422d82c4822b24e45e3807b0f3a3a8449b8be3008200046d880e500720b0c4a089051dd2250c4048c2f19e6018c1c88a53073a0ee41dd86a106720a6c0058ccf0c8e2a9c0e38bd706020b9a015c02b064204541ab8c731d1a009c5394115805601040008939126e25046178bc7186e2efc58a89050f423ba43ce899902223ac45408a950f8e039c38e8a6b1d42088c83b807303ca07b4553867f19ce294a015c66700561e0c3ce811081ef331c1c882bf1b360ffc43782e8805724dc5df8b1517c61e7456181111d622a0428e87c7096e00aa031c2c30722018a03dc79f1c2e000402080db00f603dc0088d270f06250c4048941120a24e42e387bf0f3a26645358ae7019b1a4c06640f79c2e036c2e585cd00f6000402085bb01ee0c8469387bf022a1f0c165879d13322b9c34987fb177a24e449f89411286104c6178b25184e202429a81010f4203940848a39179e0b5409083b307ba02f40b64115830e385c13b8939126e250c5e38b1510121e744cc811115022b9c1d9881504ca3a84086c06f020f010c44180908203140c08381ed06de14d203dce1701ee0c8406d85bb00820004080801102161e0c49c8937128230bc5e38b15184e1e8408680a90f3a29ac7588a8105ee01cc0728aa7004e01ea086c15d021a10e479c8f26821b01ec0728c06816734dc059410b8002349a080c0410002039c01c40f781b6171c6f24079841a01e2075c6f904de191a073c10d07221d640a78dcc81b701047d440d799022e9c12440d387fe1252068c67f040103365de8c37178e30bc2e582d500e604bc5f4807503ca22f457b8bcc818f1c1437686eb12b638f408e40a982ee25c2051c9c108620ffc4b9896a80d7318c23e84311025010605480d90082028c5728139093229bc08580011572268437f86d10fd61e1449c8bc7186e2c4c54c8f150446031c03581e4818f30dc61786470c8a08c40ec85871da503160c483b7052e05fa051c6ff0fd6028a05dc001165102ce3848046815b16444fe40a980820592051c7b3071e126437f87eb162618e45cd80a916ca028a054c7eb1d5a15b40ad40a3879e111c378404196260102004c6c51786078464481790caa204c0044093953202ac416875f14dd02461f0880307b901fe25684af17ed01de373803300be072a035c48f043d0196000839d1d62008e15f802280c72ddc67e80df1f26193a027c839013a))) (q (q (ReplayFast.packedGroup 6 0x1dec69c8dc507f204cc0a982ab0eda0ae4708806107fe1ee2028c2c31a72055c028800708e60ee46ad405180d61ebc1414009864237d469c824d0e1e14d4297830d0d7a0024229833d0cca0b7c0f182490f7101360cf84108093118c23340258c6e08ec6594023802e0014020879d15ba2a146398939178e008c0128a6f1a82012401c851915d62a146398937162a0c8c132893f164a24e461b89a1009a013c52b869b15f2396c2928d3507521c8405380a10236048c41e8b670007000c07d404f80d60c84387847f0d7e11cc0ab804f0f721d9421883ff0eee0b62027c37b0f5e014c1578ede809b2bac54285bb007e295c34d8af91a6a062c25c828a80932bac5428add18e624dc58a832317c624fc59289a1158e1d0c01c806b00922fdc21181ad073a0b1c0ab829106e602043d7800680932bac54285bb007e295c0fb869b10fe2be201fc23b08fd00965428c7312722f1c002870f004900d615f839108e210ac3b2402b800a1c3c15f839108e211fc21883ff00c2078c46582e701960d62012c03908e2161c21883ff02ae13e403080b104b1008e5428c73127230dc5e380050e1e3ec42b581c707d6008c537805306f634bc3dc402389ee009401c401f8f0631cc74680dd14fe3694539401780023862002c45f00562b94002824f18e61fec00b400580562bbc3d18004802f2a1401f8aea802706c40b1855b07c60f7446a828d013900164a08905127230bc000802b1572010456e8ae515de26840118ee900920044537800515d61a4c69b8709010e01d444180170072013452b8027147a004c54282c304f20fbc55481ed199e1b4c136401394ae250c404893f164a2c8415a8ce9014e1c841568bbd1c262aa420984210d96151c01d8013003e11b2013c941184e24e461b8bc7017e11340de4017957224e461789a1128224147748693016620e469b8709126e2f8c49f8b25186e2f1c5638fff198a1d0c55484270c2606ac0d98043009a076c51e872314ae2a1407c803b122a1b2c1a288ef02910016015804914de0104008800115722b744a0890500463ba46138939186e2f1c57289a1000a0c8400b869f0d42009a00bcab915ca24e45e38ea1134230dc1118075101e021c4418943101224fc638804d14ae00fc5428017147a00d40828aa90bba2cf463b844d089e0b34304866e802f25046138939186e06cc04c8d6302b23c62002c6670056012453780410022000455c8add128224140118ee9184e24dc5f18939186e2f1c6178ae515de26845638ea10f4a3ffc5fb8a990446011c45d80170d22040c34f86a1007e2aa40de8a85030a013c00281cf00aa10a45f3807f06f6182c2c384f51a7e192a027c0f5127230dc111804710c601d420989370f4a199c0208011128620245f18b1512422f1c10a823707ce107c2c382c7014e013c7178e35131a0f6c0f681c306f603fc34686d700fa1bd4123875b0f75005e55c8ae512722f1c7508941120a3ba44d08c37158e088c02388bb17ee3ffc333893717c630bc0268a57007e2a140c28d6f002e00140e78055193e2dd467a84f5085201b411c4017958e03d44d08939186e088c03a80471286202449b8be3162a2f1c55c8215002e107c4f48c9f014e013c16681b513190126011893f164a24e45e38c2f000200ac55c804115ba2b9457789a100e200e43d28ea10d120124575869300c62b1c02881b3147a02540338a57150a11746c38d350e42010a031cae515d61a4c49c8bc71d420b2c4a089051dd2250c404893717c624fc5928c2f13421d0c0318a3d012a295c22e8d87008e05b4017809c80c724dc5f18aeb0e862b9449c8bc71d4225044828ee9128620244d08d6f018a0192024c00100562ae40208add15ca24e45e38aef004601c47508039059625044828ee9126e2f8c49f8c031342039c5638fff17ee018c542881701ea06146b780950092040c52b841f16da020c06182f30f2d01c649b8be3127e2c9449c800115722b9418a812b06760c8c51e8a85007e06a4575869300ce2b1c1a8851d07d6177420986cb00763762033c32102020a9c239405186ba24e46178ab915ca1a4c69b82cb128224147748943101224fc59289a10c2601c403c807b084e14245424023928620244a08c27127e2c9449c8c37178e30bc000802b1572010456e8ae515de26840288aeb0d2634dc01c87a50046004405b8d410e1202cc0438075009a220c4078a5700ce2aa40de8a3d011a2b1c13c8a8516420ad4674809d0e4212d4461408d927230bc3498bc71a8202cc42687091a6e021449f8b251286172404681470e460a5448a8d730a3607ec04d80ce8047010456e8001004604ac19d80951479008e55c8ae50d121e9449c8c2f15d61a4c69b85bb127e2c944d08023147a025452b845d1b0e0234563832102022a141838e5b03260294092408d9282241449b8be30b921d0c04680a700862364091855a80470b2c49c8c2f15722b9457586931a6e250c404893f164a2f1c4d081b30376008c038816d00ea2b1c18580e30cf5025615f83910696398c66382e701aa0ffc04a402386ba0b2c1908519127230bc55c8ae515d61a4c69b85bb128620244a08c27178e26840d980df004601e41dd83b90b2a02f400584fd02421774072831a81bf2b945758693036601c449c8c2f1a6e250c404893f164a25044d08a851642) (ReplayFast.packedGroup 6 0x24fc5928693075e0eb41ce86ff006a1f0448a866b03da01240e5801d06ce0134399855708e6066c010c993004101360e5836700be0af41308d49010101263fd8941120a3ba42c38fab0085007615e86ff039600cc1b38557032e0072021c43107fe074c0234035857a0e743e28f37122a07b46a44031800a000c00586ff0da2010401880db0086012400887a1053e250c4048939186e30bc5488a5b12f21a4c1d9824505aa00d2024c0430062036c00280030082012419c833b0f42002c37f8a91148628a434987fb035224fc49b805f06ce00f45928bbf0b76019c3e380810921012600587830f420122023c09d0f0624e461780c90d260b540234049928620244a08905126e2efc49f8b25127230bc1658a9112f21a4c1d982d500921c9c3e38ee90e4a05b422b40498b761efc79b866b0642104c7434043800a000c0058879007f067c11d8b3e807b0d9c1ff86ff006600742ab81990fdd00de37f872d0c760f04375841b082a00ce0e5805d01a61dd403b4031800a000c00580ba80571bfc396863b08ea1bac37b8367078210540e5400b82ae002c012c3ff047605d2005c145058631941b9837704760eec12e800b00c20e0c21884888033034c21b800d88620182001c0050da20104000800313422ae456e8ae5150a04e41918c73127224dc4a18c2f178e30dc58a8809001a2bac00c852715320ecc108891103fa008c00d837d05aa07ac27781e51d31006e750801a804706c41c083dc803708840f280b4803331cc49c8c37178e30bc191813913421b441ae801b14de35045f4882905aa021a006c005008200c400c802b1ca5000e00286d10082000401280330006149c59480110f06250c404893717c62c545df8939178e30bc0548fa90f4229c45488a5b1526005c17a82f7166e1a4c1d98ea11a8209940fe802703ca00343e38bcd039a13d439280f10225000e01980010082009400887831282241449c8c37178e30bc05480050da2052c00187c10f8638941d683ab01da29d453e8d4117d20024349891500ea079436f800790ca0342001c0410296001437f81570066009400887831286202449c8c37178e30bc05486d10046000c0038a7d14b21a4c75083b31a8200d60f28bcd04623f6c2774007800a055c3c18937162a0bdc07282c7047602bc0588bcb0b0e001c0ba8c6506e61d946f140278b961734045806f107e220c04881b30c0a3f345e540038f06250c404893717c62c545df8939186e2f1c0548adf14fe29a4750801705ea0bdc6a08f7100ea0794560883b10ca24ac33f8321004e00d43e3812d00d2000c10140358b76173421b8fcd0b0e2f2a011c041029600cc000802500221e0c4a188091282241449b8be3162a2efc0548ab114ea2acc52f8241166e0ecc13282450046022402d87c7035606cc28e8725012e03f2011c6931286202449c8c2f0b96171c2e6802301162c3c1ec883f012e03ea019c001008200940088783126e2f8c58a8bbf12722f1c617800500562ca429380a90da23ea43d08a711522296c00b807315161574543402b800a1bfc396863b0dd60d9c0ab8059093e0b1c6328373183210c40034025800a006c29380010082006459482cb1f521e845388a9112f22a4c1918c731cb61a4c49c89371282250c0a88c2f177e241440481ff05aa0ecc01187c71dd21c94021807a8047172c2e6810c80371bfc0ab839108e211bc21883ff1f21006600286ff00821cb431d8497168e1bb41b382c112e6072c2188433085e00cc24f827504b60f24176800b019632bc0b981a2800b001422f40098b262062002c00500121e7c57740098f46001601c8019000a0024026805080130d7400c804100122b640008ab515de2664002870f158600942e38ae700360044535878317ee265c49c89371282250c212841d186e2efc5f1890510122a9c393802f007e029c52988770a4a095c0e2811a803711c42c383ff16ce0f3451c4019807200240208aef15b23ac4540811118e624dc5df8b1517c6005c5618939186e001400c8ae7003629ac0278e5b14a5006e004804115de2b647588a81022231cc49b8bbf162a2f8c00b8ac306420014387802b006a11ca00cc2c70821005e2e3803d0f8e2fdc1138e3500b60462004c017000a0104011879d003201340288a99001200445378e5300361e0c1be86bf08e624e416482b7041230dc51e8ced068a382a004c79d000a008c00c804d00a22a64575804115ba268400b870f00020af4004803703a216ec239812b14ae34e451e82890f0606cc5b3893f1282250c2c38b25120a20243dc861306f6257c1ee82b3073a0e8c0918313014e07b43908cb08033006401c403781ae1c3c5e08c8917860c943ba87af009100663ce8017004601545758ac700822b744d080050e1e00640088a6f0f0624e449f89371282250c5e38c37164a2f8c48288091a821d0c01b8cc5155200fc52b869b1b0e00bc0538525024601d42468d8e805f34c47ed802e807f1af4387803f04761a0c0ab85f904961364262876d00420ae412440378f0624dc5f18743127230dc5e38d41127e2c944d085bb0b9200fc52b869b1b0e029c05088110a4a048c03a811b1b1e17fc1fb81f1039200dc5f640198e1e1024238812b14ae161c21883ff0d360db400c806080ab001401280388037067c19080050e1e006c35f804d00a2)) (q (ReplayFast.packedGroup 6 0x1c6a08f2b06d61e8c16780291586294c1f884230029004600182730016027c3ee87a315b209fc09b400f8016043c001400b800609cc005800d813e1032005c00b001a000c04f816b080600e2006c003013e00140058003063e09cc000800f00221e0c49b8b1512722f1c0038bfd205e1e8c0068a8115c22b0c13281e8801f002401c400da05e1e8c2c4899915c22b0c1438bcb1b1e3cac3c185bd01820ff41fa815912822fdc5f38905070e258c042807f20e9002e001809f01b100263ee800e800f1e8c55a40058006027c00187dd007232041c882bf17d61d646f9817101c1000e00181430016010400880090006001437f80010f0624e45e3800715722b742c484f707d6003431c865d023a1af435f895b1ca60b5c06383cf0eae023c0ca400d80221e0c49c8bc715722b74537858909ee32f405689a1186e1b4457281390b1e076467a822303c9002e00181430012000c00280410002001c55c8add0b12002c095833b10e211d451e8ae515d60a1c3fd8aa900761b2c13c897f158d002e0018001000e2ae40208add0b12002415e80050dfe1e0c49c8937178e2f8c27b83eb001618e432e856b0d7a2bac55483f3033a2b1a005c003000e086c0008041000e000c55c8add0f0624e45e38ae51d42250c4048cbd016216244d08009057a00141c882e906820cfc12a8a3d034e06cc0dd807915d50026001814300160fa400280090c72000c0208001000e2ae456e8a8514de1e0c2c48939178e30dc27b83eb023a28dc0e386bd0d7e014c0bd80c68017000c0a18005001221c410e80030dfe1b440208001000e2ae456e8a8514ae1e0c2c48939127e25045e38c03164a241427b814d07d604742b58a37038e2bac34886bd03ee2aa45f68229087e110c15886730062182a004c003000a0104000800b0f4e0022005c14307d21b443cf89a115722b745728a6f027632f42c481391272030405c81eb1bb605641c383fd03ca33d2004c0030286000c1a48003000a1bfc0208001072211c415f85870012001c55c8add150a2d9c1918bcb147a02c44658e631f260ddc429817104e21122004c0050dfe11c42c382bf0722000c36880410002001c4d08ab915ba2b94542818f0b7e170c09c832318e6376c5e58287034e25044a183fd01622bac482880911960ba400981c7016a07941d98627044a06cc7c9834b1479001e3cf8003800a01040008003000e002c00680170dee00240c14017833e005c00586390dfe1afc3cd882d047617dc15281df05b20e0c21881330f7200640b4802d0bf1002600080050006001c005800d008200440cf80170f06250c4048941120a24dc5f18bbf127230dc5e386ff15322a3c52d8f37151600fc0178a930e4e002200bc321130900265448d41152625e45458eeb00121d0c35e80a7105a01d40e38b3a800f001c1de8001000a1bfc0018007001a010400b86f70d7e20b400d87a1150a024c5ac801e8037135410584d6802f01040088527000a1b440008a9914e225e45448a8f14b631cc49c89371282250c5e38c37177e2c545f1890510123dc4789907705ee005c0f6801b1526396c13281fd1486007435f87c70f361c9421d80090236109c1a9401d98e6250c404802680371cb402b400d8c721bfc21a80ab0d7a39a41b38e3d039626a40064003800a000c0b2801b0016120200dc00302ca1204003c005004a001437f815718ca08ec003801b1832097c2508e06803731941ba825d001a1ee2003c15718ca006412e846880070014001800b0da20104000800713422ae456e8ae5153204e43bf8939185e2f1c61b801b002229bc1118f1306fa0b4405c81cd1d42079200dc041000e2b740008ab9000a2b9409c877f1282241449f8b250006002c54c802b15d6008c00d839d07460e840198ee9003a161c02480430c1612c4335401d8dfe072c00e8367006a1c74399855704da11cc0cd81ed004100d637f81cb06ce017c005804d04c20a845db403380162a641d083a315ca04e43bf8941120a24fc5928939185e2bac36885bb003a161c21883ff00c2099c018866b096a04a404e80431162235402581b10df6333c2ad403189720d0a00ec6ff0066007438e81ed04d9008e0038ae5000a000c09c877f02560cec0388a3d0b7600f40d4401b857a028c55c8ae502721dfc4a188091282241449c8bc7185e2bac0058a9900460ecc00d80310b0e1ebc6b88a3d068211e4174403195ca268437f86d10396120c1b381e5179a0fac6d685dc80372b9409c877f1286202457583b300162a6401182cb127e2c9449c8bc713421bfc36885bb006209b433581ed082612d400e8035008607d40fd801a806b16ec2e48ac706423a1a00ec6ff039600740198367094a155a018c5bb057a028c09c877f1286202457586d10e3a00cc2c3843107fe1ebc0308031051e0f840d98a3d0682047c173403189721dfc49f8b251342011c39585c912562b1c03a806707b228f2003c0050006002c17886d10082000401883a5008a3b441d68979151200d40088a5b0f0600fc49c894112862a4c6178bc7186e241440486931a8200dc3e082d50446245403a81e50832001a01bc5c70f8a033201ac00b074a2a2437f803715261a4c3fd8939127e24dc5928be3006a0c5419c833b148628a40d4806707fe0d9c79b8eeb06a2137410b4035874a002c01b8a930ff6) (ReplayFast.packedGroup 1 0x304e6003400580031b76181c0be858706f61c3c04f800f000a0c7c19782730002004430084490f06120c5b28939126e00245e38c3717c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h64 h81 h97 h120 h122 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,Z3994,Z919,Z919⟩,Z1730,Z2435⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4072,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1901 u69 69) u97 97),Z2633⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,Z1353,Z2147,(R u120 Z2782 120)⟩,⟨⟨Z686,Z3917,Z686,Z686⟩,(R u32 Z1484 32),(R Z2326 u125 125),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨Z957,Z4014,Z957,Z957⟩,Z1758,Z2472⟩,⟨⟨(R u65 Z402 65),Z3609,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1148 71),Z4105,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨(R Z550 u44 44),Z3803,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1381 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2818⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1536 32),Z2360,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z190,Z3432,Z190,Z190⟩,⟨Z995,Z4033,Z995,Z995⟩,Z1806,Z2557⟩,⟨⟨Z440,Z3647,Z440,Z440⟩,⟨(R u121 Z1252 121),Z4126,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,Z1404,Z2255,Z2844⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2385,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4053,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1837,(R Z2591 u122 122)⟩,⟨⟨Z472,Z3712,Z472,Z472⟩,⟨Z1307,Z4148,Z1307,Z1307⟩,(R u120 Z2054 120),Z2733⟩,⟨⟨(R u6 Z648 6),Z3899,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1455,Z2271,(R u120 Z2899 120)⟩,⟨⟨Z886,Z3974,Z886,Z886⟩,(R (R u32 Z1612 32) u64 64),Z2413,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3998,Z929,Z929⟩,(R Z1741 u97 97),Z2450⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3566,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,(R u6 Z1920 6),Z2643⟩,⟨⟨Z512,Z3775,Z512,Z512⟩,Z1365,Z2158,Z2786⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1493 32),Z2330,Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4018,Z973,Z973⟩,Z1769,Z2480⟩,⟨⟨(R u65 Z409 65),Z3615,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1155 71),Z4112,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1958,Z2675⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,Z1385,Z2203,(R Z2829 u56 56)⟩,⟨⟨Z746,Z3942,Z746,Z746⟩,(R u32 Z1540 32),(R u126 Z2365 126),(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3437,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4038,Z1000,Z1000⟩,(R Z1821 u44 44),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z448,Z3654,Z448,Z448⟩,⟨(R Z1263 u81 81),Z4132,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u71 Z2002 71),(R u120 Z2691 120)⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,Z1411,Z2259,Z2849⟩,⟨⟨Z847,Z3960,Z847,Z847⟩,(R Z1582 u96 96),Z2389,Z3245⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2613⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,⟨(R Z1318 u122 122),Z4155,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u121 Z2100 121),Z2745⟩,⟨⟨Z656,Z3903,Z656,Z656⟩,Z1460,Z2276,(R u120 Z2906 120)⟩,⟨⟨(R Z895 u81 81),Z3980,(R Z895 u81 81),(R Z895 u81 81)⟩,(R (R Z1661 u41 41) u49 49),Z2418,(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3353,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z945 u81 81),Z4002,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1745,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3572,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1122 7),Z4083,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨Z522,Z3782,Z522,Z522⟩,(R Z1373 u123 123),(R Z2166 u122 122),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1514 126),Z2336,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4023,Z978,Z978⟩,Z1780,Z2485⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u32 Z1168 32),Z4116,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1968 7),(R u120 Z2679 120)⟩,⟨⟨Z563,Z3825,Z563,Z563⟩,Z1389,(R Z2220 u123 123),(R u120 Z2835 120)⟩,⟨⟨(R u32 Z755 32),Z3946,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1547,(R u126 Z2369 126),(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3456,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1826,Z2570⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨(R (R Z1292 u25 25) u58 58),Z4137,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2016,Z2700⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,Z1421,Z2263,(R u120 Z2887 120)⟩,⟨⟨Z856,Z3964,Z856,Z856⟩,(R u32 Z1589 32),Z2394,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4063,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1851,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z486,Z3724,Z486,Z486⟩,⟨Z1322,Z4166,Z1322,Z1322⟩,(R Z2112 u97 97),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3907,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),Z2306,(R u120 Z2910 120)⟩,⟨⟨Z902,Z3984,Z902,Z902⟩,Z1698,Z2422,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3373,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4006,Z951,Z951⟩,Z1751,Z2464⟩,⟨⟨(R u1 Z370 1),Z3578,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1941 70),Z2655⟩,⟨⟨Z528,Z3787,Z528,Z528⟩,Z1377,Z2170,(R u126 Z2796 126)⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1526 126),(R Z2354 u62 62),(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z164,Z3422,Z164,Z164⟩,⟨Z982,Z4027,Z982,Z982⟩,(R Z1798 u97 97),(R u121 Z2519 121)⟩,⟨⟨Z431,Z3637,Z431,Z431⟩,⟨(R u120 Z1202 120),Z4122,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1978 7),Z2683⟩,⟨⟨Z575,Z3859,Z575,Z575⟩,(R u32 Z1393 32),Z2251,(R u120 Z2839 120)⟩,⟨⟨(R Z786 u96 96),Z3950,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1571,Z2377,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3472,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4048,Z1032,Z1032⟩,Z1831,Z2583⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨Z1297,Z4142,Z1297,Z1297⟩,(R u120 Z2043 120),Z2727⟩,⟨⟨(R Z627 u69 69),Z3895,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u96 96),Z2267,(R u120 Z2891 120)⟩,⟨⟨Z866,Z3968,Z866,Z866⟩,(R u32 Z1608 32),Z2408,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3519,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4068,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1881,Z2624⟩,⟨⟨Z495,Z3749,Z495,Z495⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2760⟩,⟨⟨(R u70 Z676 70),Z3911,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),Z2313,(R u121 Z2944 121)⟩,⟨⟨Z909,Z3988,Z909,Z909⟩,Z1705,Z2430,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z3995,Z921,Z921⟩,Z1731,Z2437⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4074,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1905,Z2639⟩,⟨⟨Z506,Z3760,Z506,Z506⟩,Z1354,Z2152,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,(R Z2327 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4015,Z958,Z958⟩,Z1760,Z2473⟩,⟨⟨(R u65 Z403 65),Z3611,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4106,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1950 70),Z2663⟩,⟨⟨(R Z551 u44 44),Z3810,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1382 32),(R (R Z2195 u44 44) u59 59),Z2819⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,(R u32 Z1537 32),(R u126 Z2361 126),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z997,Z4034,Z997,Z997⟩,Z1812,Z2560⟩,⟨⟨Z442,Z3651,Z442,Z442⟩,⟨(R u121 Z1255 121),Z4127,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u71 Z1997 71),Z2688⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,Z1405,Z2256,Z2845⟩,⟨⟨(R u1 Z804 1),Z3957,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1578,Z2386,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3498,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4054,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1839,(R Z2592 u122 122)⟩,⟨⟨Z473,Z3713,Z473,Z473⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,Z2059,Z2738⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2272,(R u120 Z2900 120)⟩,⟨⟨Z889,Z3977,Z889,Z889⟩,(R (R u32 Z1613 32) u64 64),Z2414,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3999,Z931,Z931⟩,(R Z1742 u97 97),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3568,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1116 7),Z4080,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1921 6),(R Z2644 u123 123)⟩,⟨⟨Z516,Z3776,Z516,Z516⟩,(R Z1370 u123 123),Z2161,(R u126 Z2787 126)⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1506 u62 62),Z2331,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4020,Z975,Z975⟩,Z1772,Z2482⟩,⟨⟨(R u65 Z411 65),Z3616,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1962 7),Z2676⟩,⟨⟨Z556,Z3820,Z556,Z556⟩,(R u32 Z1386 32),Z2214,(R Z2830 u56 56)⟩,⟨⟨(R u32 Z749 32),Z3943,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1541 32),Z2366,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3439,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,(R Z1823 u44 44),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z450,Z3656,Z450,Z450⟩,⟨Z1269,Z4133,Z1269,Z1269⟩,(R u71 Z2003 71),(R u120 Z2692 120)⟩,⟨⟨Z612,Z3871,Z612,Z612⟩,Z1415,Z2260,Z2850⟩,⟨⟨Z849,Z3961,Z849,Z849⟩,(R Z1583 u96 96),Z2390,Z3246⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3508,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z4058,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z480,Z3719,Z480,Z480⟩,⟨(R Z1319 u122 122),Z4157,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u121 Z2102 121),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R Z2298 u41 41),(R u120 Z2907 120)⟩,⟨⟨(R Z896 u81 81),Z3981,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1693,Z2419,(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3355,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z947 u81 81),Z4003,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1746,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3574,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4084,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1935 70),Z2649⟩,⟨⟨Z525,Z3783,Z525,Z525⟩,(R Z1374 u123 123),(R Z2167 u122 122),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1516 126),Z2340,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3413,Z161,Z161⟩,⟨Z979,Z4024,Z979,Z979⟩,Z1789,Z2486⟩,⟨⟨Z424,Z3623,Z424,Z424⟩,⟨(R u32 Z1174 32),Z4117,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1971 7),(R u120 Z2680 120)⟩,⟨⟨Z569,Z3830,Z569,Z569⟩,Z1390,(R Z2221 u123 123),(R u120 Z2836 120)⟩,⟨⟨(R u32 Z758 32),Z3947,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1552,(R u126 Z2371 126),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3469,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1005,Z4043,Z1005,Z1005⟩,Z1827,Z2571⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨(R (R Z1293 u25 25) u58 58),Z4139,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2022,(R u61 Z2702 61)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,(R Z1422 u96 96),Z2264,(R u120 Z2888 120)⟩,⟨⟨Z858,Z3965,Z858,Z858⟩,(R u32 Z1590 32),Z2395,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3514,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4065,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨Z487,Z3735,Z487,Z487⟩,Z1339,Z2117,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3908,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),Z2307,(R u120 Z2911 120)⟩,⟨⟨Z903,Z3985,Z903,Z903⟩,Z1699,Z2424,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3375,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4009,Z952,Z952⟩,Z1752,Z2465⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3579,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1142 71),Z4102,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1944 70),Z2656⟩,⟨⟨Z529,Z3789,Z529,Z529⟩,Z1378,Z2188,(R u126 Z2797 126)⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1528 u96 96),Z2356,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z187,Z3424,Z187,Z187⟩,⟨Z983,Z4029,Z983,Z983⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z433,Z3642,Z433,Z433⟩,⟨(R Z1210 u96 96),Z4123,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1988 71),(R u120 Z2684 120)⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,(R u32 Z1394 32),Z2252,(R u120 Z2840 120)⟩,⟨⟨(R Z789 u96 96),Z3951,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1572,Z2382,(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3477,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1832,Z2586⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,⟨Z1301,Z4144,Z1301,Z1301⟩,(R u120 Z2045 120),Z2729⟩,⟨⟨(R Z628 u69 69),Z3896,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u96 96),Z2268,(R u120 Z2894 120)⟩,⟨⟨Z868,Z3969,Z868,Z868⟩,(R (R u32 Z1609 32) u64 64),Z2409,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3545,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1095 70),Z4069,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1886,Z2626⟩,⟨⟨Z496,Z3754,Z496,Z496⟩,(R Z1347 u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u70 Z677 70),Z3912,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2317,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z911,Z3991,Z911,Z911⟩,Z1707,Z2432,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z923,Z3996,Z923,Z923⟩,Z1733,Z2439⟩,⟨⟨Z315,Z3563,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4076,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1915 6),(R Z2641 u123 123)⟩,⟨⟨Z507,Z3762,Z507,Z507⟩,Z1359,Z2154,(R u126 Z2784 126)⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,(R Z2328 u125 125),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,Z4016,Z963,Z963⟩,Z1763,Z2474⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1951 70),Z2667⟩,⟨⟨(R Z552 u44 44),Z3811,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1383,Z2197,Z2823⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,(R u32 Z1538 32),Z2362,(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4036,Z998,Z998⟩,Z1818,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,⟨(R u121 Z1258 121),Z4129,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1999 71),Z2689⟩,⟨⟨(R Z601 u5 5),Z3865,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,Z2257,Z2846⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3958,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1579,Z2387,Z3231⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3500,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1055 u69 69) u81 81),Z4055,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,Z1843,(R Z2593 u122 122)⟩,⟨⟨Z474,Z3715,Z474,Z474⟩,⟨Z1316,Z4152,Z1316,Z1316⟩,(R u121 Z2093 121),Z2739⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,Z2274,(R u120 Z2902 120)⟩,⟨⟨(R Z892 u81 81),Z3978,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u1 Z1644 1),Z2415,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3351,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z933,Z4000,Z933,Z933⟩,(R Z1743 u97 97),(R Z2457 u44 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3569,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z519,Z3778,Z519,Z519⟩,(R Z1371 u123 123),(R Z2164 u122 122),(R u126 Z2788 126)⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2333,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4021,Z976,Z976⟩,Z1777,Z2483⟩,⟨⟨(R u65 Z412 65),Z3618,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,(R u7 Z1965 7),Z2677⟩,⟨⟨Z559,Z3823,Z559,Z559⟩,(R u32 Z1387 32),(R Z2217 u123 123),(R u120 Z2833 120)⟩,⟨⟨(R u32 Z751 32),Z3944,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1543 32),(R u126 Z2367 126),(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4040,Z1002,Z1002⟩,(R Z1824 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z451,Z3658,Z451,Z451⟩,⟨Z1286,Z4134,Z1286,Z1286⟩,(R u71 Z2004 71),Z2693⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,Z1416,Z2261,Z2858⟩,⟨⟨Z850,Z3962,Z850,Z850⟩,(R Z1584 u96 96),Z2392,Z3247⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3509,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z4060,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1849,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z481,Z3721,Z481,Z481⟩,⟨(R Z1320 u122 122),Z4159,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u121 Z2106 121),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3905,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,Z2303,(R u120 Z2908 120)⟩,⟨⟨Z898,Z3982,Z898,Z898⟩,Z1695,Z2420,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3359,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u81 81),Z4004,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1748,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3575,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4085,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1938 70),Z2650⟩,⟨⟨Z526,Z3784,Z526,Z526⟩,Z1375,(R Z2168 u122 122),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1517 126),Z2342,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3415,Z162,Z162⟩,⟨Z980,Z4025,Z980,Z980⟩,(R Z1794 u97 97),Z2487⟩,⟨⟨Z425,Z3629,Z425,Z425⟩,⟨(R Z1186 u56 56),Z4118,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨Z572,Z3854,Z572,Z572⟩,Z1391,(R Z2222 u123 123),(R u120 Z2837 120)⟩,⟨⟨Z761,Z3948,Z761,Z761⟩,Z1553,(R u126 Z2372 126),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3470,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1828,Z2573⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2034 u56 56),Z2703⟩,⟨⟨Z622,Z3885,Z622,Z622⟩,(R Z1423 u96 96),Z2265,(R u120 Z2889 120)⟩,⟨⟨Z860,Z3966,Z860,Z860⟩,(R u32 Z1595 32),Z2399,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3515,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4066,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z490,Z3743,Z490,Z490⟩,(R (R Z1344 u25 25) u59 59),Z2135,Z2753⟩,⟨⟨(R u70 Z673 70),Z3909,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),Z2309,(R u121 Z2942 121)⟩,⟨⟨Z905,Z3986,Z905,Z905⟩,Z1701,Z2425,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3376,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z4010,Z954,Z954⟩,Z1754,Z2467⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4103,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1946 70),Z2657⟩,⟨⟨Z532,Z3791,Z532,Z532⟩,Z1379,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2806⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,Z2357,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨Z188,Z3425,Z188,Z188⟩,⟨Z986,Z4031,Z986,Z986⟩,Z1800,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z434,Z3644,Z434,Z434⟩,⟨(R u121 Z1246 121),Z4124,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z1991 71),(R u120 Z2685 120)⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1395,Z2253,(R u120 Z2841 120)⟩,⟨⟨(R Z790 u96 96),Z3952,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1573,Z2383,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3479,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4051,Z1039,Z1039⟩,Z1833,(R Z2588 u122 122)⟩,⟨⟨Z468,Z3708,Z468,Z468⟩,⟨Z1303,Z4146,Z1303,Z1303⟩,(R u120 Z2049 120),Z2730⟩,⟨⟨(R Z630 u69 69),Z3897,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2269,(R u120 Z2896 120)⟩,⟨⟨Z882,Z3970,Z882,Z882⟩,(R (R u32 Z1610 32) u64 64),Z2411,(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3546,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4070,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1892,Z2627⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,Z1349,(R (R Z2143 u44 44) u58 58),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z679 70),Z3915,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1482 32),(R Z2323 u125 125),Z3052⟩,⟨⟨Z913,Z3992,Z913,Z913⟩,Z1710,Z2433,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,Z3997,Z924,Z924⟩,Z1736,Z2444⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3564,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,(R u6 Z1918 6),(R Z2642 u123 123)⟩,⟨⟨Z510,Z3763,Z510,Z510⟩,Z1360,Z2156,Z2785⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1492 32),Z2329,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,Z4017,Z970,Z970⟩,Z1768,Z2477⟩,⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1952,(R u120 Z2674 120)⟩,⟨⟨(R Z553 u44 44),Z3816,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1384,Z2201,Z2824⟩,⟨⟨(R u32 Z745 32),Z3941,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1539 32),(R u126 Z2363 126),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4037,Z999,Z999⟩,(R Z1820 u44 44),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z446,Z3653,Z446,Z446⟩,⟨(R u121 Z1261 121),Z4131,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2000 71),(R u120 Z2690 120)⟩,⟨⟨(R Z604 u5 5),Z3866,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1410,Z2258,Z2847⟩,⟨⟨Z845,Z3959,Z845,Z845⟩,(R Z1581 u96 96),Z2388,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3501,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,Z1846,Z2594⟩,⟨⟨Z477,Z3716,Z477,Z477⟩,⟨(R Z1317 u122 122),Z4153,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u121 Z2096 121),Z2742⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1459,Z2275,(R u120 Z2903 120)⟩,⟨⟨(R Z894 u81 81),Z3979,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u1 Z1653 1),Z2416,(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z942,Z4001,Z942,Z942⟩,(R Z1744 u97 97),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3570,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1120 7),Z4082,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1924 6),(R Z2646 u123 123)⟩,⟨⟨Z521,Z3780,Z521,Z521⟩,(R Z1372 u123 123),Z2165,(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2334,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3410,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4022,Z977,Z977⟩,Z1778,Z2484⟩,⟨⟨Z417,Z3619,Z417,Z417⟩,⟨Z1163,Z4115,Z1163,Z1163⟩,(R u7 Z1967 7),(R u120 Z2678 120)⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,(R u32 Z1388 32),(R Z2219 u123 123),(R u120 Z2834 120)⟩,⟨⟨Z752,Z3945,Z752,Z752⟩,(R u32 Z1544 32),Z2368,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,(R Z1825 u44 44),Z2568⟩,⟨⟨Z453,Z3660,Z453,Z453⟩,⟨(R (R Z1291 u25 25) u58 58),Z4135,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z2011,Z2697⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,Z1417,Z2262,(R u120 Z2886 120)⟩,⟨⟨Z854,Z3963,Z854,Z854⟩,(R Z1585 u96 96),Z2393,Z3257⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3510,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4062,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,(R Z2617 u49 49)⟩,⟨⟨Z484,Z3722,Z484,Z484⟩,⟨(R Z1321 u122 122),Z4161,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u121 Z2109 121),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3906,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2304,(R u120 Z2909 120)⟩,⟨⟨Z900,Z3983,Z900,Z900⟩,Z1696,Z2421,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u81 81),Z4005,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1749,Z2462⟩,⟨⟨Z368,Z3577,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1940 70),Z2651⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,(R u32 Z1376 32),(R Z2169 u122 122),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1525 126),(R Z2353 u62 62),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3417,Z163,Z163⟩,⟨Z981,Z4026,Z981,Z981⟩,(R Z1795 u97 97),(R u121 Z2516 121)⟩,⟨⟨Z428,Z3632,Z428,Z428⟩,⟨(R u120 Z1196 120),Z4120,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1977 7),Z2682⟩,⟨⟨Z574,Z3858,Z574,Z574⟩,(R u32 Z1392 32),Z2250,(R u120 Z2838 120)⟩,⟨⟨Z772,Z3949,Z772,Z772⟩,Z1560,(R u126 Z2374 126),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3471,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1028 u5 5),Z4047,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1830,Z2579⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,⟨Z1296,Z4141,Z1296,Z1296⟩,(R Z2035 u56 56),(R Z2723 u49 49)⟩,⟨⟨Z625,Z3886,Z625,Z625⟩,(R Z1424 u96 96),Z2266,(R u120 Z2890 120)⟩,⟨⟨Z863,Z3967,Z863,Z863⟩,(R u32 Z1601 32),Z2401,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3517,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4067,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1880,Z2623⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,(R (R Z1345 u25 25) u59 59),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2759⟩,⟨⟨(R u70 Z674 70),Z3910,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1479 u125 125),Z2311,(R u121 Z2943 121)⟩,⟨⟨Z907,Z3987,Z907,Z907⟩,Z1704,Z2427,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3378,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z955,Z4013,Z955,Z955⟩,Z1757,Z2468⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4104,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1947 70),Z2661⟩,⟨⟨(R Z549 u44 44),Z3792,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u32 Z1380 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2817⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1535 32),(R u126 Z2358 126),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨Z189,Z3427,Z189,Z189⟩,⟨Z988,Z4032,Z988,Z988⟩,Z1803,Z2541⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,⟨(R u121 Z1249 121),Z4125,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1993 71),(R u120 Z2686 120)⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,Z1403,Z2254,Z2843⟩,⟨⟨(R Z791 u96 96),Z3955,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1575,Z2384,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4052,Z1045,Z1045⟩,Z1836,(R Z2589 u122 122)⟩,⟨⟨Z469,Z3710,Z469,Z469⟩,⟨Z1306,Z4147,Z1306,Z1306⟩,(R u120 Z2051 120),Z2732⟩,⟨⟨(R u6 Z644 6),Z3898,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1449 u25 25),Z2270,(R u120 Z2897 120)⟩,⟨⟨Z884,Z3973,Z884,Z884⟩,(R (R u32 Z1611 32) u64 64),Z2412,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3547,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4071,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1900 u69 69) u97 97),Z2632⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,Z1350,Z2145,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨Z682,Z3916,Z682,Z682⟩,(R u32 Z1483 32),(R Z2325 u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z916,Z3993,Z916,Z916⟩,Z1715,Z2434,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
