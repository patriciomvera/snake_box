import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2172568 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9372026984762365821102) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 1089543) (lf 125905692598437) (lf 125905692598437)) (lf 11806208974138999439392) (lf 122610379350219)) (node (node (lf 1302663) (lf 69826438225983) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 84023517438318590189256710) (lf 3490077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995733) (lf 125355600674856) (lf 103915996995733) (lf 103915996995733)) (lf 6241787981) (lf 57731273252903)) (node (node (lf 14832378013) (lf 3473749) (lf 14832378013) (lf 14832378013)) (node (lf 846779546229620890) (lf 126458199326806) (lf 846779546229620890) (lf 846779546229620890)) (lf 8043744303020015894674) (lf 7449960491))) (node (node (node (lf 1122437) (lf 1085497268139327664) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 13422362629) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 51133398294557)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 12483436602) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 53332555735073)) (node (node (lf 88520954929301) (lf 3522857) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 16107601972) (lf 4362543157) (lf 4362543157)) (lf 1695823) (lf 131407143526567)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (node (lf 103916399665325) (lf 136354475212896) (lf 103916399665325) (lf 103916399665325)) (lf 972894631594852500) (lf 1941613))) (node (node (node (lf 79791760533807327459983364) (lf 25233924200) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 1966085) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 15436226662) (lf 16040583343) (lf 16040583343)) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953443865) (lf 116561118134336) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 66527500738601)) (node (node (lf 87045020344130017658339344) (lf 3391851) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244511) (lf 139654620758136) (lf 35738356244511) (lf 35738356244511)) (lf 9076798002144061571222) (lf 16175177933))) (node (node (node (lf 1417349) (lf 1040475) (lf 1417349) (lf 1417349)) (node (lf 25841543503907) (lf 12483354682) (lf 25841543503907) (lf 25841543503907)) (lf 125907840344261) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 3326229) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855301943827497320592) (lf 119856968712216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 1603340847951945764)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116998273120764056) (lf 128656283091016) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 132506252353741) (lf 136904835899593)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 123709622493337) (lf 132507192090799)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026915284316102788) (lf 1089553) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691389105) (lf 121510733373595)) (node (node (lf 1695903) (lf 140203773386943) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 1966215) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 3359011) (lf 118208171532435) (lf 118208171532435)) (node (lf 846777897163571364) (lf 136350717116456) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 13208364209916567142438)) (node (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 139652339056726) (lf 35738222026797) (lf 35738222026797)) (lf 186923151433748) (lf 131407546245291))) (node (node (node (lf 1105927) (lf 1859795) (lf 1105927) (lf 1105927)) (node (lf 126455515504774) (lf 14362001413) (lf 126455515504774) (lf 126455515504774)) (lf 13356277955) (lf 12839352759550854397980)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 13422960712) (lf 4228243495) (lf 4228243495)) (lf 44535120453641) (lf 12986944728738600452128)) (node (node (lf 119307817394327) (lf 3260721) (lf 119307817394327) (lf 119307817394327)) (node (lf 4362543145) (lf 109963645616186) (lf 4362543145) (lf 4362543145)) (lf 7449747535) (lf 8781695141208057757862)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (node (lf 12685107357) (lf 16107995236) (lf 12685107357) (lf 12685107357)) (lf 52232641372183) (lf 132507057873125))) (node (node (node (lf 7379382255801213173892) (lf 206716307046456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 17046683653) (lf 101716168335497) (lf 101716168335497)) (lf 55530505183301) (lf 14832803997)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 1966225) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013061) (lf 1013430876934635680)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 106115288703145) (lf 125357211287616) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 136904835916005)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 8523358271) (lf 123709622509781) (lf 8855504637150434525356))) (node (node (node (lf 1679533) (lf 745531) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 13422878792) (lf 102816082665643) (lf 102816082665643)) (lf 8412634141899923931268) (lf 105785658228184424664121374)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 128653061865496) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 2214830101) (lf 3260743) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455803985946) (lf 117661971955796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906966672) (lf 136905372803241)) (node (node (lf 29139809902627) (lf 3195259) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287689374) (lf 136904298930377) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 132507057856689) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 11274616837) (lf 2751782947) (lf 2751782947)) (lf 106115557171361) (lf 999920078253801626)) (node (node (lf 139273) (lf 140203706269886) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 17046757502) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 963857191810515078) (lf 3227941) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 846777897163456660) (lf 109963242962996) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 131407277777123)) (node (node (lf 4228128799) (lf 3539287) (lf 4228128799) (lf 4228128799)) (node (lf 35738221977645) (lf 128657491050586) (lf 35738221977645) (lf 35738221977645)) (lf 119311307530389) (lf 131407411962059))) (node (node (node (lf 581639) (lf 17114800375) (lf 581639) (lf 581639)) (node (lf 57727112241189) (lf 15033171973) (lf 57727112241189) (lf 57727112241189)) (lf 13624729795) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 14362484822) (lf 11879702695) (lf 11879702695)) (lf 12101424440460528091144) (lf 123710025212065)) (node (node (lf 88520954912905) (lf 3424565) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120639529) (lf 123157785346106) (lf 8120639529) (lf 8120639529)) (lf 7449862223) (lf 1908841)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (node (lf 12953559213) (lf 16108011622) (lf 12953559213) (lf 12953559213)) (lf 1540282755446259734) (lf 15906726117))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 1187975) (lf 128105521160357) (lf 128105521160357)) (lf 97926681079912863791333380) (lf 53332690034767)) (node (node (lf 83418980732527781374738436) (lf 3293455) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 17046839422) (lf 132503030849705) (lf 132503030849705)) (lf 128107668971721) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (node (lf 136901614280873) (lf 136352327729216) (lf 136901614280873) (lf 136901614280873)) (lf 12396576851988690042896) (lf 132506789404873)) (node (node (lf 123708011454621) (lf 3342703) (lf 123708011454621) (lf 123708011454621)) (lf 8523341883) (lf 123709622509769) (lf 61030076833839))) (node (node (node (lf 647185) (lf 1933500) (lf 647185) (lf 647185)) (node (lf 102266259734699) (lf 14362402902) (lf 102266259734699) (lf 102266259734699)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 47830433718291) (lf 3473689) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661720085) (lf 98967321215016) (lf 33538661720085) (lf 33538661720085)) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3457353) (lf 6241624093) (lf 6241624093)) (node (lf 103916399648923) (lf 126458065109076) (lf 103916399648923) (lf 103916399648923)) (lf 14698586323) (lf 9150666052579048063144)) (node (node (lf 55528894275619) (lf 3416479) (lf 55528894275619) (lf 55528894275619)) (lf 35738356260913) (lf 9150593986187843240136) (lf 131407411994799)))) (node (node (node (node (lf 73733) (lf 1085498367919587504) (lf 73733) (lf 73733)) (node (lf 6912548903) (lf 12482723845) (lf 6912548903) (lf 6912548903)) (lf 869299194305118368) (lf 53332555817045)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 1843297)) (node (node (lf 10330428900450345598996) (lf 3309863) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 170428060712982) (lf 123157382692916) (lf 170428060712982) (lf 170428060712982)) (lf 14832738501) (lf 131407277777063)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (node (lf 106115557187765) (lf 125359358771296) (lf 106115557187765) (lf 106115557187765)) (lf 119311307415701) (lf 1071986469458690218))) (node (node (node (lf 1630343) (lf 17114783959) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 15435874309) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235375299) (lf 14832853197)) (node (node (lf 14161240211) (lf 3227913) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 15033573472) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077006856) (lf 123709890961617)) (node (node (lf 119307280490633) (lf 3359031) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023605) (lf 16107651130) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 66527500755017)) (node (node (lf 35736342732825) (lf 3424615) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084401006900703232156) (lf 136355146301546) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 118211661586583) (lf 15906726061))) (node (node (node (lf 1286289) (lf 1121531562716496056) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 11275395112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747289283) (lf 69825498701911)) (node (node (lf 117108525670547) (lf 3178773) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 105563317338136) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 119860189937736) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595529) (lf 128108608430249)) (node (node (lf 8265006124671624773776) (lf 3408249) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405471) (lf 119311441666201) (lf 13503584176538449985582))) (node (node (node (lf 9961593105864873607174) (lf 2089087) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 15033491552) (lf 3288703019) (lf 3288703019)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 2080563219) (lf 3195163) (lf 2080563219) (lf 2080563219)) (node (lf 11363464596172608667668) (lf 116559507521576) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (node (lf 102816351084699) (lf 139652204838996) (lf 102816351084699) (lf 102816351084699)) (lf 14430134467) (lf 9150666052578913616040)) (node (node (lf 55528894341157) (lf 3506559) (lf 55528894341157) (lf 55528894341157)) (lf 96716463925156082222497824) (lf 9150593986187708924056) (lf 140203773452463))))) (node (node (node (node (node (lf 286739) (lf 9372026984762097385646) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 1106053) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 122610379350171)) (node (node (lf 1433735) (lf 1720444884026638398) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 15704342535) (lf 7315234853) (lf 7315234853)) (lf 98530627489893313900199942) (lf 122610245099679)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 99517816152213) (lf 126455112319016) (lf 99517816152213) (lf 99517816152213)) (lf 7315529805) (lf 61029808136231)) (node (node (lf 12684861589) (lf 3490133) (lf 12684861589) (lf 12684861589)) (node (lf 855786745484361882) (lf 128657222615126) (lf 855786745484361882) (lf 855786745484361882)) (lf 1744981) (lf 13355938164705535279146))) (node (node (node (lf 1220741) (lf 2023651) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 13422862408) (lf 127005338443943) (lf 127005338443943)) (lf 4765294659) (lf 53332555767885)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 12885426193) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 1585320401457348688)) (node (node (lf 101715094462613) (lf 3162411) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639465) (lf 136351522422836) (lf 3825639465) (lf 3825639465)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 10671579287) (lf 3440993) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665309) (lf 139653010145376) (lf 103916399665309) (lf 103916399665309)) (lf 990909030104334484) (lf 59930565189709))) (node (node (node (lf 79791760605864921497911300) (lf 206716307046456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 1966213) (lf 101716168335525) (lf 101716168335525)) (lf 46734412128323) (lf 15101305037)) (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 15704342545) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035271) (lf 1013431976714764448)) (node (node (lf 7969822186296669536392) (lf 3522871) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 117660629778496) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 57731139051561)) (node (node (lf 87046200935750735069642768) (lf 3178861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956091) (lf 9076770979996205891734) (lf 16175177901))) (node (node (node (lf 1679493) (lf 1040443) (lf 1679493) (lf 1679493)) (node (lf 58826892337187) (lf 12885426183) (lf 58826892337187) (lf 58826892337187)) (lf 125908377215173) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 3162391) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497287824) (lf 123155503644696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 113813212455107) (lf 1603338648727093284)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1116998273120665752) (lf 16107765832) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 132506252353737) (lf 136904835899561)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 136903762026697) (lf 140203907735783)))) (node (node (node (node (lf 1204357) (lf 132507192107185) (lf 1204357) (lf 1204357)) (node (lf 1026919682362613892) (lf 1187973) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691389089) (lf 122610245001371)) (node (node (lf 1695919) (lf 140204243271902) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 140202699579551)) (node (node (lf 711652314142883974) (lf 3391779) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846777897163571348) (lf 139649252048936) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 1612345848116068390)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 123159932829786) (lf 35738222026781) (lf 35738222026781)) (lf 186922681532436) (lf 130307900334283))) (node (node (node (lf 73735) (lf 1859763) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 123709890978005)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 44535120437257) (lf 1585320401457250336)) (node (node (lf 101715094462601) (lf 3309873) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543129) (lf 116560715481146) (lf 4362543129) (lf 4362543129)) (lf 5302214727) (lf 9076843046387410583718)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (node (lf 106115557138605) (lf 136354743648356) (lf 106115557138605) (lf 106115557138605)) (lf 188022797295686) (lf 16175177963))) (node (node (node (lf 7379454313395251101828) (lf 136905775456473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 17046741118) (lf 128105521160359) (lf 128105521160359)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215841098488869093392) (lf 16643981329) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107132035269) (lf 15504023779)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288703129) (lf 126456722931776) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412365) (lf 128108608659657)) (node (node (lf 123708011454623) (lf 3211631) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 119311441764553) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 1702429935492874298) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 14227767303) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172895966150788) (lf 105785658223678075989245982)) (node (node (lf 7822230220957885309060) (lf 3375385) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 16107372568) (lf 12550824083) (lf 12550824083)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 6241394717) (lf 3342663) (lf 6241394717) (lf 6241394717)) (node (lf 105016045559987) (lf 119860995244116) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609906933904) (lf 132506789159081)) (node (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 1144019871287591070) (lf 123709622395033) (lf 140203907735727)))) (node (node (node (node (lf 1597587) (lf 132507057660081) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 106115557105825) (lf 990912328639266970)) (node (node (lf 270353) (lf 1148553160883421374) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 1253401) (lf 3162407) (lf 1253401) (lf 1253401)) (node (lf 4228177943) (lf 116560312827956) (lf 4228177943) (lf 4228177943)) (lf 14027432133) (lf 128108608643271)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (node (lf 35738221977629) (lf 16107913306) (lf 35738221977629) (lf 35738221977629)) (lf 117112149942421) (lf 131407411765419))) (node (node (node (lf 1122439) (lf 16712130791) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 15033475168) (lf 26940786663433) (lf 26940786663433)) (lf 14161600707) (lf 121510733455565)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 99135754491495030974873608) (lf 123710025179345)) (node (node (lf 101715631349909) (lf 3473717) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 125356808634426) (lf 8120639513) (lf 8120639513)) (lf 14027448523) (lf 66527500755045)) (node (node (lf 35736342749209) (lf 3539301) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559197) (lf 136354877866086) (lf 12953559197) (lf 12953559197)) (lf 1540282755446259734) (lf 130307900350669))) (node (node (node (lf 368669) (lf 136905708339416) (lf 368669) (lf 368669)) (node (lf 128105521225897) (lf 10200743943) (lf 128105521225897) (lf 128105521225897)) (lf 112713432342723) (lf 69825498701915)) (node (node (lf 99516071190675) (lf 3326223) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 92369177608216) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013001) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 139650862661696) (lf 136901614280857) (lf 136901614280857)) (lf 12396644407632502292496) (lf 132506789404841)) (node (node (lf 123708011454617) (lf 3482023) (lf 123708011454617) (lf 123708011454617)) (lf 8523341871) (lf 136904298930391) (lf 69826438291535))) (node (node (node (lf 385055) (lf 1802428) (lf 385055) (lf 385055)) (node (lf 128654538801323) (lf 14630469639) (lf 128654538801323) (lf 128654538801323)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 2080579607) (lf 3490073) (lf 2080579607) (lf 2080579607)) (node (lf 1387141674337476644) (lf 102265856147496) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 85837127663781805736280084) (lf 3490121) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399583387) (lf 128657088397396) (lf 103916399583387) (lf 103916399583387)) (lf 14295916739) (lf 8855486620552901755048)) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260897) (lf 8265118743802991411352) (lf 140203773485263)))) (node (node (node (node (lf 172037) (lf 8892402629997261095088) (lf 172037) (lf 172037)) (node (lf 3154436131) (lf 12483338298) (lf 3154436131) (lf 3154436131)) (lf 869299194305052832) (lf 53332555817037)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 12080021521) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7896134315035445444742) (lf 53332690051153)) (node (node (lf 10330428896601853558792) (lf 3375401) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1396149973103722518) (lf 125356405981236) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15906480325) (lf 135805324288199)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187757) (lf 126458870415456) (lf 106115557187757) (lf 106115557187757)) (lf 121510330671253) (lf 1071986469458493610))) (node (node (node (lf 1122313) (lf 16577781975) (lf 1122313) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 15436128358) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8338874188302428700867) (lf 14832853149)) (node (node (lf 7748434236364146507923) (lf 3260681) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 15301640209) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 123709890961569)) (node (node (lf 119309428007061) (lf 3408183) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638497305) (lf 136351925076026) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 66527500754985)) (node (node (lf 53328528777241) (lf 3457383) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 139653681234026) (lf 1564735) (lf 1564735)) (lf 122609976533143) (lf 16175177957))) (node (node (node (lf 1417361) (lf 1121531562716496056) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 12080021511) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 117110136283283) (lf 3195157) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607913) (lf 109961363914776) (lf 132504104607913) (lf 132504104607913)) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 102815008776339) (lf 3391811) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614182553) (lf 123158724870216) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 136905372803301)) (node (node (lf 8265006124671624741008) (lf 3424633) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117051) (lf 136903762043033) (lf 132507192090855))) (node (node (node (lf 1302673) (lf 8523735135) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 15301640199) (lf 3288703013) (lf 3288703013)) (lf 47834057990211) (lf 140202833862863)) (node (node (lf 47830836371475) (lf 3244315) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447603) (lf 117659019165736) (lf 103916265447603) (lf 103916265447603)) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844221098) (lf 119861129461846) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430134419) (lf 1925227)) (node (node (lf 88253503491431971867082756) (lf 3539327) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238779568176) (lf 1794139) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 548883) (lf 9372022478413690945710) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 139269) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 121510733439179)) (node (node (lf 1695879) (lf 140204310388927) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 15704580202) (lf 7315365933) (lf 7315365933)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3211553) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 128654135607336) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 1612349146718330950)) (node (node (lf 14832345237) (lf 3539285) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 16107880534) (lf 1548349) (lf 1548349)) (lf 51132995510293) (lf 131407546245347))) (node (node (node (lf 1351813) (lf 2023635) (lf 1351813) (lf 1351813)) (node (lf 95668787273862) (lf 14227767301) (lf 95668787273862) (lf 95668787273862)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 12886089792) (lf 7449485359) (lf 7449485359)) (lf 44535120453701) (lf 12986944728738600452128)) (node (node (lf 119307280507029) (lf 3178801) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639449) (lf 139650057355316) (lf 3825639449) (lf 3825639449)) (lf 5436465223) (lf 9076870068535266394310)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (node (lf 12685107381) (lf 126459138850916) (lf 12685107381) (lf 12685107381)) (lf 990910679573102740) (lf 59930565189677))) (node (node (node (lf 110512261243017) (lf 25233924152) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 16643981317) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 15101304989)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 15704662122) (lf 1450033) (lf 1450033)) (lf 128107668906183) (lf 1013431976714698912)) (node (node (lf 7969822190145161576584) (lf 3391803) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023577) (lf 119859653066816) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 66527500509225)) (node (node (lf 106113677910173) (lf 3195245) (lf 106113677910173) (lf 106113677910173)) (lf 4362592303) (lf 9076798002144061472918) (lf 15906676941))) (node (node (node (lf 1417373) (lf 876635) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 12886007872) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 3211543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827363070096) (lf 125354526933016) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416455883) (lf 1603340847750348836)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 128108474212521)) (node (node (lf 1306066984232058915) (lf 3162491) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 864796144299262110) (lf 119311307448473) (lf 132507192058063)))) (node (node (node (node (lf 1597573) (lf 132507192074449) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049348) (lf 10200743941) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691323553) (lf 999920078253867210)) (node (node (lf 927837191354318982) (lf 140204243271870) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 9371954918371161194702)) (node (node (lf 963853893275631750) (lf 3522851) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 828761849185206420) (lf 102266661453876) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 13208364209916567142438)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (lf 1531274456545656852) (lf 130307900334251))) (node (node (node (lf 188423) (lf 1728691) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 14630469637) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 123709890977997)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 57729796874249) (lf 1585320401323032608)) (node (node (lf 119307280507017) (lf 3375413) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120705081) (lf 117660227125306) (lf 8120705081) (lf 8120705081)) (lf 6375989319) (lf 9076870068535266164902)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (node (lf 106115557138589) (lf 139653278580836) (lf 106115557138589) (lf 106115557138589)) (lf 188022797295638) (lf 132507057873101))) (node (node (node (lf 237585) (lf 136905775456441) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 1187847) (lf 101716705222821) (lf 101716705222821)) (lf 55531042086981) (lf 1826911)) (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 16644186232) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906181) (lf 15772459235)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136902151184565) (lf 128655746220096) (lf 136902151184565) (lf 136902151184565)) (lf 53331750412361) (lf 128108608659625)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 136903762043093) (lf 69826438324327))) (node (node (node (lf 253969) (lf 15906611389) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 14228185172) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172896167501956) (lf 123710025195735)) (node (node (lf 1237015) (lf 3408153) (lf 1237015) (lf 1237015)) (node (lf 102266662445202) (lf 136349643374616) (lf 102266662445202) (lf 102266662445202)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 4093878293) (lf 3375433) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559979) (lf 123159530176596) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609772716176) (lf 136904835670185)) (node (node (lf 29140078338083) (lf 3277179) (lf 29140078338083) (lf 29140078338083)) (lf 1144019321196232862) (lf 136904298930329) (lf 140203773485287)))) (node (node (node (node (lf 106662426886276) (lf 132506789224625) (lf 106662426886276) (lf 106662426886276)) (node (lf 3154452519) (lf 12080021509) (lf 3154452519) (lf 3154452519)) (lf 7121298999747529801888) (lf 999919527894007962)) (node (node (lf 401425) (lf 1148553160883421374) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 9371954918370892693662)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (node (lf 170428463513638) (lf 117659824472116) (lf 170428463513638) (lf 170428463513638)) (lf 14832771277) (lf 135805726957799)) (node (node (lf 4228112407) (lf 3277149) (lf 4228112407) (lf 4228112407)) (node (lf 11658630518499585654812) (lf 136354072559706) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 121510599237829) (lf 129207851638955))) (node (node (node (lf 1237127) (lf 16712130775) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 15301640197) (lf 57727649128487) (lf 57727649128487)) (lf 15235342531) (lf 14832853205)) (node (node (lf 14161207443) (lf 3178761) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 12101532526851584983048) (lf 123710025179297)) (node (node (lf 119307817394325) (lf 3506485) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542185) (lf 126456320278586) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 57731273498697)) (node (node (lf 53328528793625) (lf 3359079) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058221) (lf 139653412798566) (lf 12685058221) (lf 12685058221)) (lf 122610110881991) (lf 130307900350637))) (node (node (node (lf 630829) (lf 136905708339384) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 10201653272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 117108257235091) (lf 3490067) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 98966247473176) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769540) (lf 15772442819)) (node (node (lf 102814874558611) (lf 3506497) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288604825) (lf 116561655005256) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 136904835915977)) (node (node (lf 7084274890716363292816) (lf 3252619) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96114251527134608856825886) (lf 123709622509721) (lf 69826438291503))) (node (node (node (lf 647199) (lf 15839494332) (lf 647199) (lf 647199)) (node (lf 128655344124075) (lf 14630838362) (lf 128655344124075) (lf 128655344124075)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 47830836387863) (lf 3522841) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387141674337476628) (lf 105564391079976) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276715) (lf 16107864148) (lf 105015911276715) (lf 105015911276715)) (lf 14295916691) (lf 9150634525732254580904)) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 9150593986187843240088) (lf 140203773485231)))) (node (node (node (node (lf 303109) (lf 1085498367919390896) (lf 303109) (lf 303109)) (node (lf 6912532515) (lf 12885426181) (lf 6912532515) (lf 6912532515)) (lf 869299194036617376) (lf 53332555816989)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 12080783412) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 53332690051105)) (node (node (lf 10330428900450345598984) (lf 3408169) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 170428463366166) (lf 126455917625396) (lf 170428463366166) (lf 170428463366166)) (lf 15906611405) (lf 128108608413863)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187741) (lf 128657893703776) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573217476) (lf 1062978719843958954))) (node (node (node (lf 40134926082057) (lf 1144050661371723990) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 15704342533) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 123709890928845)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 15302008932) (lf 12819226791) (lf 12819226791)) (lf 119310502125765) (lf 123709890896033)) (node (node (lf 119307817394313) (lf 3424567) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279119913) (lf 139650460008506) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 57731273269289)) (node (node (lf 53330676293661) (lf 3506535) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 16644964472) (lf 4362592315) (lf 4362592315)) (lf 9076798002144061571270) (lf 132507057823949))) (node (node (node (lf 1679505) (lf 136904768684216) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 12080701492) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3227925) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084346957107568115856) (lf 116558433779736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (node (lf 864792845361676440) (lf 125357748158536) (lf 864792845361676440) (lf 864792845361676440)) (lf 123709085556937) (lf 132506789388489)) (node (node (lf 8265006124671490523280) (lf 3449251) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117039) (lf 123709622493385) (lf 140203907735787))) (node (node (node (lf 1433745) (lf 8523735103) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 15301927012) (lf 4094042157) (lf 4094042157)) (lf 56630151012419) (lf 140202833862815)) (node (node (lf 5838659603) (lf 3277083) (lf 5838659603) (lf 5838659603)) (node (lf 101716973740197) (lf 119858042454056) (lf 101716973740197) (lf 101716973740197)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (node (lf 855787295844221082) (lf 123159664394326) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569923) (lf 7449976939)) (node (node (lf 88255274378863047984037892) (lf 57349) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779568160) (lf 12765570287955624935450) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 548899) (lf 132507192107241) (lf 548899) (lf 548899)) (node (lf 810742502202318980) (lf 1187845) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691421857) (lf 121510733439131)) (node (node (lf 1433759) (lf 140204310257855) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 1966087) (lf 11879686315) (lf 11879686315)) (lf 98531217821735768159698950) (lf 140202699612319)) (node (node (lf 118208171548823) (lf 3244321) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 16107503656) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 1612349146718330918)) (node (node (lf 14832607389) (lf 3359063) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026805) (lf 136353804124246) (lf 35738222026805) (lf 35738222026805)) (lf 186923151433796) (lf 131407546245323))) (node (node (node (lf 1613957) (lf 2023603) (lf 1613957) (lf 1613957)) (node (lf 126455112851590) (lf 14228168788) (lf 126455112851590) (lf 126455112851590)) (lf 1450199766641705027) (lf 12839366271999406604316)) (node (node (lf 1234000593027235859) (lf 3350935) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3154468903) (lf 13422362641) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 1585320401457348640)) (node (node (lf 101715631349911) (lf 3211569) (lf 101715631349911) (lf 101715631349911)) (node (lf 8120639541) (lf 105565599039546) (lf 8120639541) (lf 8120639541)) (lf 6376005711) (lf 9076870068535266394278)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (node (lf 12685107373) (lf 128658162139236) (lf 12685107373) (lf 12685107373)) (lf 1761367) (lf 1639370194860736556))) (node (node (node (lf 6198790635083801870468) (lf 206716307046456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 16644087928) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 14832804045)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 1966097) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125705) (lf 1013431976446263456)) (node (node (lf 7969822190145161560200) (lf 3178813) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279021593) (lf 123158187999296) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 132506789404901)) (node (node (lf 106113677910169) (lf 3309933) (lf 106113677910169) (lf 106113677910169)) (lf 4362592287) (lf 9076798001593970114710) (lf 15906676909))) (node (node (node (lf 1679517) (lf 876603) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 13422362631) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 7822122132367603810436) (lf 3227927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 126454038577176) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 13134568226422339960868)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 4228358203) (lf 139651399532616) (lf 4228358203) (lf 4228358203)) (lf 8855378520966094717072) (lf 136905372803273)) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 1144019871287689390) (lf 136903762026649) (lf 132507192058031)))) (node (node (node (node (lf 1204359) (lf 132507057856721) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (lf 106115557171377) (lf 999920078253867162)) (node (node (lf 1187857) (lf 140204243140798) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 17046683655) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 963857191877664902) (lf 3195173) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 846776247694688404) (lf 105565196386356) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 1612349146650951718)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504349) (lf 126458467762266) (lf 33539064504349) (lf 33539064504349)) (lf 119311307530437) (lf 130307900137643))) (node (node (node (lf 319495) (lf 135255098540210) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 14630821978) (lf 22542605918217) (lf 22542605918217)) (lf 15235326147) (lf 15101305051)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 14362001425) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023300) (lf 123710025212121)) (node (node (lf 119309428007063) (lf 3391797) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825541145) (lf 119859250413626) (lf 3825541145) (lf 3825541145)) (lf 7449731143) (lf 9076870067985174806694)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 128658296356966) (lf 12953559221) (lf 12953559221)) (lf 188022327394326) (lf 132507057873069))) (node (node (node (lf 368657) (lf 136905775325369) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 1105937) (lf 128104984289445) (lf 128104984289445)) (lf 97926090784102505085681668) (lf 53332690034775)) (node (node (lf 83417800140907063963435012) (lf 3260687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 17046683665) (lf 106114751783081) (lf 106114751783081)) (lf 119310502109321) (lf 15369789635)) (node (node (lf 10404369013426501156891) (lf 3375425) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973658265) (lf 16107700288) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 136905372803303)) (node (node (lf 123705863938201) (lf 3309935) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 119311441764505) (lf 61030076833871))) (node (node (node (lf 385041) (lf 1933532) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 14362001415) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 123710025195727)) (node (node (lf 1677910035) (lf 3424537) (lf 1677910035) (lf 1677910035)) (node (lf 1482805) (lf 139648178307096) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3408201) (lf 6241361941) (lf 6241361941)) (node (lf 105016045559963) (lf 125358553464916) (lf 105016045559963) (lf 105016045559963)) (lf 14430150867) (lf 9150666052579048063176)) (node (node (lf 55528357404707) (lf 3309947) (lf 55528357404707) (lf 55528357404707)) (lf 1581121) (lf 136903761928345) (lf 131407411994831)))) (node (node (node (node (lf 1089541) (lf 1085498367919587536) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (lf 869299194305118384) (lf 1810525)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 9371950412022486253726)) (node (node (lf 18143619768329) (lf 3227943) (lf 18143619768329) (lf 18143619768329)) (node (lf 170428463513622) (lf 119858847760436) (lf 170428463513622) (lf 170428463513622)) (lf 15906513101) (lf 131407277777095)) (node (node (lf 6375596055) (lf 3342685) (lf 6375596055) (lf 6375596055)) (node (lf 11658617006051033448476) (lf 139652607492186) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510599237781) (lf 1071986469458690250))) (node (node (node (lf 1368199) (lf 17114783975) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 15301910628) (lf 26940786647049) (lf 26940786647049)) (lf 14161633475) (lf 121510733455517)) (node (node (lf 12013756563) (lf 3211529) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 15033171985) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023240) (lf 123710025113761)) (node (node (lf 101715094446217) (lf 3522869) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 128655343566906) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 57731273498665)) (node (node (lf 53330676293663) (lf 3408231) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058205) (lf 16108044394) (lf 12685058205) (lf 12685058205)) (lf 122610110881943) (lf 15906726093))) (node (node (node (lf 9887797121271134814212) (lf 136905708208312) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 11274616839) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907571876035) (lf 53332690001999)) (node (node (lf 99516339626131) (lf 3522835) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 102264782405656) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 1053968771944571074)) (node (node (lf 120407060603027) (lf 3522881) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184553) (lf 117661166649416) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573321) (lf 136904835915945)) (node (node (lf 8264866511433774596240) (lf 3375481) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405487) (lf 136903762043081) (lf 13503516619794991923246))) (node (node (node (lf 647215) (lf 15839494332) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 15033171975) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 5838675991) (lf 3162395) (lf 5838675991) (lf 5838675991)) (node (lf 1387139475112755220) (lf 109962437656616) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276699) (lf 136353669906516) (lf 105015911276699) (lf 105015911276699)) (lf 14698602707) (lf 9150666052579047833768)) (node (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 35738221944865) (lf 9150593986187843141784) (lf 140203773452495)))) (node (node (node (node (lf 565253) (lf 1085498367650955440) (lf 565253) (lf 565253)) (node (lf 6912598055) (lf 12885991488) (lf 6912598055) (lf 6912598055)) (lf 869298094524989600) (lf 51133398294605)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 12482723857) (lf 3288719403) (lf 3288719403)) (lf 8486466157489772093574) (lf 53332689952801)) (node (node (lf 10330428900450345582600) (lf 3457321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515577) (lf 128654940913716) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 131407143526599)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (node (lf 12953559227) (lf 16107962464) (lf 12953559227) (lf 12953559227)) (lf 990910679573217428) (lf 1071985919098699946))) (node (node (node (lf 79790579942186610048679940) (lf 2039929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678565896) (lf 15704563818) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734143692867) (lf 15101305045)) (node (node (lf 29138736029715) (lf 3195149) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 15435874321) (lf 16040452263) (lf 16040452263)) (lf 128106595147973) (lf 1013431976714764496)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279119897) (lf 109964048269376) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 66527500738633)) (node (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244527) (lf 17047617662) (lf 35738356244527) (lf 35738356244527)) (lf 8191327264458147414166) (lf 132507057823917))) (node (node (node (lf 1286277) (lf 1040491) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 12482723847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3277077) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855234388183685070992) (lf 117657945423896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443753096) (lf 1603340847951945796)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120764072) (lf 126457259802696) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 132505178579145) (lf 132506789388457)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (lf 140200686117023) (lf 136904298930389) (lf 132507192090831))) (node (node (node (lf 1695889) (lf 8523604031) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 5838725143) (lf 3326235) (lf 5838725143) (lf 5838725143)) (node (lf 103915996995749) (lf 123156577386536) (lf 103915996995749) (lf 103915996995749)) (lf 5436448837) (lf 1892455)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844155546) (lf 125358687682646) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698569875) (lf 7449960523)) (node (node (lf 99517413531813) (lf 1105925) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238511067168) (lf 122610379350227) (lf 8855513644349823500462))))))
set_option maxRecDepth 524288 in
private def p2172568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x339e33f84f30c293396503801710e621c4323864919c71f1c0354ccb9072332a670c75706ae215266fc8b1130933763f1888c99b7191c4374cd98b9a215a261c8350ba619dc36385c10b8a15e429a88530986127266bc01f0036162a66ac5cd19a715bc2e14cd18bae214a667c01d00360bdc18a8ccd97d224b2665c56f0b9219dc2e04cc9803a0064663cc650475322e645891e998b1a0c2e34c938e66324a661c3a510e1321e643893899830b6c20f4893940e27fc44986890d160232449ca0713fe171c24c8723011a0f7c4494cbf8ae218ac3074cbd916224da65dc35719730b6c12e4cb78d161fac0464cb585ee32ce49788a913b22112658c3b100d532be4ec89f1125e0bda656c769148132ae45789829953162c653c9af13a62602652c9a71269328e4b78ca193e225f264fc35110b132766138932993715bc2e485c10cee19b45248861145932664fa89f2992f1c1464acc5313ad324e00f801d0dc630d44234c918d02171a647c4770e0932364b88c8b93a6277a644c9f3190f22cc642c9d71089245e4ea8916990727f442a4c81803a006c17b4c7f892631a2632cc65123d281623184de93fb0d3417b8a1491431d244294001940a007c00c800113fa01e446688a112ce212424389e118fb12d463dc8af12e531e63d8887098ef28944be858a98eb12042d585310e0931ce4c589dd13ed31c61a6885498df124c3954c6d919a31ae4ea89668cc3198424085aa98d315bc2e585c298cf25c4632c8ad13be211a631c8b313ae211a630c7e3103d317e4238c33986624ba62dc01f0032316a62ec3af083d316e25a85250971316641d84930eaa175c39588290b85315e191821905ee1c2c62ac92d18a727d44da4c518a3201aa627c44b0dc5313641885ed10ad311e2878c46989715bc2e685c098931be437b851b0f7e01aa621c6f90dee146c2334be58a862f92620c7f90a86023261cc97d1356162c37180bd03ce0c3a5f3c833105d2f96160808c8f1f20c444544e5987221cc5f28be718721e3c5ce885f174621945c58ab914f228cc1d483a700d631043078611104a139461e889498831e3c5ce8be517ce217c5d1836f11212f963c78b9d10ca2e2c6218159157230e45198c41074e01ac5f2886e98871e3c5ce885f174628cc55c8865171630e45f38a79182a0f8460d888d10de0ea41d3882500d614443094be78f1e2e7442f8ba317ce29e455c8865171630543f58b9e97cf30e43c78b9d10be2e8c4328b8b157229e45f38c3d0a7e18441b7887297cf30e43c78b9d10ca2e2c55c8a3317ce31041d4806b188620943068c478a2221ba622c82d06e2183a621c78f173a217c4478ba2988330e44394c3f84d20dfa61ec3e307c2023261dc58708de10f421d4c398f1e2e744328b8b0c722ae4519863b00d62f9e1d38be710e130de3f4888a986b26ac619c9f113b130c607f80fd180530be18a8707185b24fc615c9d31375300e10e821f17b72f6c0044bfb817a16225fcc83907c61a2c44a478f97f22fec3c7826d157228cc61583a9180530ae5fc8bfb0f1e21c2614c1610c1d309e45689ae984b03dc18b4c238896161a610c219062930762d6858917fb2ff44c34c098a3a1e5a5fdcbfb17f2307460f8c090f2d307e3c48870983b1e344384c1b86fa209c4464c158d0e1a140464bfb97f62e8c5fc836d157228cc6098c15173d3066454892f05e9305e41b86d1105d30563ee8c11911a303e4118796980b161c5fec8b312f52fbe00481f917dd2fee5fc837304da2ae453c8a3310c22e2c1d4806b0c72184c2bf857d00292fe655c8a3317f63014414882b07022ff45fc8ba310c22e2c1d483a70c26302e31c806a97f32ff45fd8c0510560e041c18ab914f228cc1f18bf918261e6a5fecbfb180a20ac1c08383157229e45198bfd17460f8c1f0808d09ce303a602cbfb157229e45198c0b174630445fc879f182a0e041bf82eb180a005260aca791572302c5d18c1117f21e645198c129823302c5d18bfb157229e451983e306fe0e0c175801518221e74609c3a917c5304655c8a3309d6303e1d483a700d5302e5fd8ab914f228cc4308b8b181613d45fe8381181b0bac00a4bfd87522ff2605c79d17c60ea431d8381105a184a600c7990f3e0a64288806a97f730040bc8ab914662f8c5fd4c01957228cc6008155180f2f8c4384c0194f228cc6008c0700293006600816502f621d4604c7ab173d30065c58861174628cc53c8bf3157205445f18c00980f2ae4519815917c62fd2602cab914f213d42788b8b011a21841f08ba297f72fec55c8a3302f20e9c601c06b0a1e21ba600c7990fba2e7a5ffc831111d2ff655c8a3310c22e2c1d384ed00d52fee55c8a7914661e743cd86d5002a05840ad8b8b10c22e8c5fcc7f50fe60232465c8cb113b015c44e88be97ef225c0044bf58daa13d43ce4bf38daa00525f8c00917df015c44b89e711792fb618a8beb93ae2fa64fa893897cf1f0c5cf4be58f822e7a5f1c7b90f6e01aa5f0c4f30d0a18325efc4930b792f76277843a97b701e444d89eb11952f66465807897af10bc215879697ab0cb45a74bd38af215ec00a4bd181b616825e7cb4f179b0cb44224bcb97922f2c198832d04062bd25e5c31f06122f26193832d161d2f1e5de8ba90e662ec25e2c163001601aa5e1c023015605dc0b1807b00d5) (q (ReplayFast.packedGroup 6 0x32c17a4dc389b22aa26e0c44b1b7f1b7c6decca70b0d339e2bb8ce69b7732743704db9885614342354db78ae2183a66dcdb519621f0466d4db590e621c43248d3a9a7b158469e4db38166042a658c3b3196136c628b85130de936b66d68daf8c861f144374dad99c621bc4388645196136ae62384f69b53222c44783df17c9359624c8d649b4f14746d2c64500d5368e28c84669b4320ec24b87250e561f9c1124d9f9b3e2d6c2e98b569b3f175c2f48b7c9b3b14642354d9b8fce207a6cccd990fd21f8c0468a5914e22a042eb873d14d1366654c8ab10bae2aa439e8ac90fc62b026cbc0350072171c5384d9596ce1d0c5d64d839b062ea26c5cd870f8a1f1c6c54d938e6200940138a230e7a1d0c6c8ca3b146e363e36586f89b1b361c3e187c11b17302c0358d89876621ca6c3c86f10e20ec46054d85867600f408f4d8396c61d0c5834d819afe2d7c3a18b029aff1cd439b8af69afb06740d4841a981718ec6054d7b8fd2156440f4d7986aa074c0a24d77875e0c2a6bac4910e49355e6ab892e99a7173c6694d738ea21c9a68bc1810a3a345a6b8c2db082d35be22b86f89adb0ce44224d6b986a21026b4c2d504bd359e4e989709acb1f943924d398c9e1a9a695c20f062933d615283fe99d732844ec4ce59306210c45789e0999f0a540354a1d800228345038017148a333c18f8ce5104e20c4524886310c2217c50c8a2d147a33d450a8321143a0e7c43988710c762f8a672c8551a56215a667ca450002283400e801b19d6209c419883114722924431885f143228f467a8a1505ee24cc49a88ad115e26bc4c18d39199e339442e4ccf86b20d6c50e8ccf142133d6503801706a60e944398871061606145f14ceb803a006c6758d2b1ac6285417b892f1152215c48e835b19ea28426b1c35310ad33ae00f801d0036358450a82f7126a22bc429898319d535861a9885499d7179c6754d5f8da21c9263ecc7d0e093576650858c9a57179c6958a249ab722cc4c385aa999f08641e48cce9a73179c69c4d598fba1e3a67ac01d00321cc467a4d5793e224726aac9f5135131ce63985aa931727744c54d5397fa16aa6a2c9f5130d34ae66b8981115a26bc6724cf599ea08ea682cc531351339652087310eb63392000c0f7000133966a18a349993080c3af86f6996b1f0c63bc3b510e128c61db83b51a0928a623c870491e31b34417400191e2291419988f1148a211451480ed11e229145188a1d18ee006c00c89e1115e23cc08f818f000131de00f801b107620e451c8a491926218c430885f146a28645168a3d108a1ec41cf89d910ea22a431a8c76800321145148a31143a044c00f801d003600644ec89df13c222a445688af125e25f447982f70b16047c50a8a250ade32d452480011926339451a4cb593fe005c431886110be28645168a3d05ce20bc5f980db02c202ea518c01f003a006c518883b107228e45248c9310c6218442f8a35143228b451e88450f622764454892f12fa0bdc2c58a15144a0e9464dc63510e928c6422801f003600644ec89e1115222bc4be88f30b16047c51281bf193628c262dc01d003632d2449c2030ebe1b343d486f6800328a42b781b1140e27fc00b8a39148231fc5108001009228441a482db0ea6107412e83dd112500064b8874518b6332410a800099830d246604d1d8c2e21ca682c7c100d533b617383990611234e1a482db0829229e03c88a711a523c607b88f0990720ac3cc48f181da28a46a288f093fb058430a48f1906a23c451885d319da29244308a2d123f15dc68e48f1803e006c00c88f10b9a28942c5897d115223b408f81bf19062872478c83500360064478811f037e28744fe8933126a22b4457891f130634e2478c01f003623b447888a9115a25f448f8cea9a0734ac2c64cad92fa27c44d04c8399ae25f44c188a9115e24d441a8c83123a007400c87311a0632b2676c835140e27fc33b85c510a6223c4458be50e2e067c261491f906a214c398856f0b8611bc00f8019123e25c425a8a211a0a33b26a8c4290939353e1d288749a9b05841c14d4b8f7a01aa6a4c3af10e5248645889209a8f1ea440d4d45906a007c00e801b063e0cbc192832b1422285450e8d2310aa17342eb87310ec628945108a351952313a6a1c01f003a1b8a6a0c4630de934fe3e088209a7b1ef44104d3b8f82345a63ecc7d137934e666b8a249a6f346448e4d358a86207a699c6891a631fdc4454d2f89261c9265bc88d196e223a696c2bd011934ae4bf86ad1a5322ac4d14d278e9e214a692cd2112a1251e4a3839499db007400c87310eda33b2691c34d10ad34864f8892e99cb0ebc6724c83803a006c6414d1f8e72211a68ec66d0b8127f600e801b13fa215a682c8350bae341268dc96f1a3327c44d54d178f8601aa48dcbe9123534564d388f29a2720d46254d118ece214a687c7cd0e1d343622f859c929f24e44fa894e9a0b214c1078c591a09342e45589da91ef279c47b4d09870a0ff2683c9db13ba254a681ca410e9e1da46818a389a0b28e43b68d038432284264fc76d193d34060d683ea99ff185c67ec38510e533ee2bb86810c1d33e633b888e99ef0b9c1be48f993d623e267ac21914721d3c5204cad847632b45084cf389ea184a678c2db083933be1d2837c99db08ec5084ceb8b162892674c8ad123d) (ReplayFast.packedGroup 6 0x7ac0fb8a9d1c3a26ac5668741155a1e8c70c81e7149a281c047807f00ba01645058beb152a389c30b8e1f061e30e407384450026028405780ab001213e444b8899117a015c31086131569389e3d185870b1211140604e1f958a1b6c54c81f71c3e2a72712c7a110dd38860f581f5149a281c04784450b0a002444b8899117a015c0dc8e289bd3169c0f386990bea38647108beb8276389a2ccc6db1532387456681f7153a26ac4be8ac5156216642e78e25155a1e8436e85870c2e387c43a459983ce26ac36d8a9903ee07d40f58e1d15622fac2cc8aad159a1d0454e897d158a01645058de9017a0c1407380a11c6a2ae42e88aa91bb2112c7194e358f462934503808f1c6a11140048897113222f402b8e3b8c4a162271ac6df1c67161c3d0861710e937a656289ab1c3a2b3436d8a990e82079c0fb81f503d62ac45f58599155a1e8c54a8a9d12fa1b6402e8a0b1c6a2ae471d8de9087a11ac2c384210c2e030471988729c771d043d181f7153a07ac0fa81e7105a15dc1878ab51c66186406084450b0d38d62e88aa90896161c30b8e349bd326ac70e86db1532079c0fb81f503d62ac45f58599153a37a471ace3d10e537a636d8a9903ee2a7470e8acd0e822fac6f48699158a26ac55687a3152a07ac0fa897d03ce01fc03d8a5100ba016430b864b1c76161c30084f9086211140608e33061e209c6d985c68b332a545588a99159a2a741b187410b922ae42e58aa9007a15bc1d78e430b32165c71a8e3f0dbd38d622484411c69390e5628e419c320c3a71fc7a110e938ee54c89d7116626d471d830f1c7b0ebc1b14e3b94a2282c41582e9002a10ec2378497158238e610c870a9c6b0c7c5268a07011e168c05e884913c222bc479811f1c6a06ec5f84e35863e03bc08d4e258bb2173c5548dd915592fae36d8a991c3a2b343a081f7153a25f40f38e25152a17642e78aa9155a112c5f580bd0b152fae04d8099027e0c4407683af074a2a945508331077a211c5f583169c4b1b6c54c8e1d159a1d040fb8a9d135625f40f38ac5068e38942e48ab91c6a0e141d783a5154a2a840df884913b622ac1de895307f938d65628e19061138ce1c283af1c662a92712c1130e8207dc54e81eb03ea079c5568e25070a0ebc55287a31c6a294450580bd01820c342108e3785d200523d1c7a3089a1b7a71ac7411c662ae42e88aa90896162a719c347037e21244ed89e1115622bc4a988f31c53100411b811e9c4b0164505830906220ba40734e1d8db62a640fb8a9d135625f40f38e251c522b147168aad0bc62aa43a18e1c9c631d3c42a4e2f927227d44754e1d958a1b7c3d08e1c9c5b38642c580bd061938a64288dcd0dbe1d0c55485e31c522ab26e6c09f013a3732715cc61159138a6562858b1c3202f47134e258db62a640fb8a9d03d607d44be81e7158a2934503808f00b2282c7128aa90bc617a42f78aad15722a542268445018216243128057117a226444b80090142039c70c8e279c3e0c3a060ca4d140e023c06080c917e1389670a8ab10db62a640fb8a9d03ce112c55685df0bce2ae454a803d1592389418f8851069a2a9407b81bf023a23ac459893906320c5c10c83c9158231845684e25958a388e70c8e218612387e1d28e169c3b3864186859710dd386e0df8aa49c330b9c70bc867154138562eb85cd1552112c5564e13813e02743d088208db71b6c5644e118b5e129c08d4e0f8372031c08c4e0d8012245444dc9eb1135382e0de88cb919601e236dc6db15821d4c7034e0981ee16ba703cac51c0b31846fb4e03850209ec20046db8db62b226fbc85f15a11c260db83c707fd1b6e4be8ac50db61c243d086dd10de25f46fb86351c03219455a4df9818e0bd26fbc6170b0e2ab236dc1e7013a026439887330e6a1b6c12f8acd15520d442f185ef153a2ab454a8df58196162a384c6ff1356079c04e80990dbe1c2418f825500fa29441144709958a079c6fa8aa908962ab43848acd013a026442389d7116624e44da8df704aa083c383870b0f961f3423c8e0115a137de56281e71bea2aa42258aad0e122b3442389e1115e23cc4eb88b3136a261c49c84411bee1f2c3e68ad11bf21c2c23c8e01956220e46ffc88d1bfb0eec18a4dfb870e0ff26fcc7cf03ce37f41dd8dfb06aa2a546fc83169bfb1c0c3e68ad10f9e1f2c5268a07011e37b444888390c9a2ac461885b09bf701f403d83bb07ca37ec54e83a505ce21cc2cb830e9bf72934503808f05de0d8418b85cf18622ac26fbc7050e0e11e42538477156217242e78ab9152a37e408e8df7037e2a741a48aa49bf32934503808f01de03cc6014df7949a281c0478317023a046c0c880bf18051c2604f809d013217342f3876915622a5440f825904be11e43e5820f063e1c244dd80f7115a24fc18c4df58dfe027404c807d14a21dac11482589be70ce41c382f29be31dac5644def813e02643718c4f087a2aa4564876b09b137b63e5888c98c3027c04e8c609bd722f402b4de9863e211a6f3c7e31591379632686c49bc70c9c4224de1813e02743d08ac910421f8c39887051581377e19f88449bbb17bc54a8ddb819616226ecc73f08961b7a6ebcd6b0dbd375665486de97ef22645fb4dd388f216aa6e8c333108d373e6e489e09b9b1e846e5c8211591372665585889b8f22ac4ed88449b8b))) (q (q (ReplayFast.packedGroup 6 0x39dc2c480151ac60d3c4be8433085a2b3454c88a909ae27645548e8b8e8a211a743caad105a39fc326809d01363a1c20d837d154a2a8418f8e898b2e263c07b83bd115e250418b4e87863e19341dd8e858b2e263c457894118493a0e3dd8ac89cff193404d8099028a2a5473f8e819cea162273fc0bd01960c2c54e43058bfe017402c864b0d5e2ad45568ab10c9a185c1828a950b2e261c459897b1cfe376c54e4e7f874a21a45504e7d80f6016405c81649cf713745544305955a026c04c807b14a20c1473b8e7a860b2ac404d809900f6294473d809b013202f42c4830512f60514738c8b301da39c273dc1411cf302d40884e7780b2282c05780e89ceb39844bd4e73916639c64c385ac9cd739ac17a4e6d90de01f402d82711cd939be03e805b10622234445887110de39b41b682709cdb01fc02e879b0f32180421c84f69cab0e941f24e19813e02743ee8de18f5620726e6cac507f216646e686e1135222cc4da8e4b1062381436c809f013a026402e8a0b18c2207c56087cb0e0a11bc23c8aa90bc617bc26c8aad152a11ac21680cb085e2a7470c882e8b330fe45628de115a22b243b38e5515521b8468285989bc30fe47368ac90ece2aa46278de1155939b64d488b315921d9c3a78aa91cca2b02702ce0512a2392c7368e050bc62ab41fc86d9013e027404c805d00b6373437089a9135e22cc45689b5130216242c58617087a1364237886f0f92318440f8ac10f961c12736ce050bde2a541fc87311c9620c4736864d1592318442a888f15820c7c1dd873715320d4454e80f705ee333418b4e6d8e62392c4188e050bde2a541fc8ac918c22154560831f0e6e2a641a88a9d01ee0bdc2d68e6b9a8a24b2702ce05155139a630b86a29cc718d43064e0587f2398c5568e05159237862ef8ab90bce2a541fc8de115a2196472a86e11ccf26a4730c8b31cc1395604f809d00fe01f43d08dcd0e9e201440e4de18bbe2ae472a83f9013e027441888550e9e2b0423c8e65116626a437087a1103a1f2c4378de10c6a26ec55a88ad0c9e26342d54e6588f220c44c389b50b561c1432687cb111539561fc8ac5013e02744288dcd103e1b843e589a9116626d442f8ad118c23952702cac50e621cd47024e61930e165e07b85ac8b230fe405e8591152a165c5568e610bde2aa4731c44b0b16260445689af0dca313c3988dcc9ad71cfc6b58c4e9cc32b3456283f90b222a542cb80bd1cc21cc43998e05959238145604e61955a21044ec88a912fa26ac2c486e10c2e38922cbc5e701c217942cb8acd153a2aa439f8e5b13b222a44d58e250dc1397e17c8e5d870a21d272dc327108d39661a888549caf06d43554e5594522b02729c9d9108d39466b586e09c9f30d4370459182261644562807d00b6016450588730b2e03ac07382e9015609cc1c08e168b331cc43a785991581370e04f80990e621d0c6e14e4d8c5e21ca725cad11c8f217c5624e3586662112648c4f90c29255e41c8c908b23044c2c848b19162255a2c8cac500fe017402c8a0b10ce21945508ab5074a03ac07285970b22004c05584f90c25388e402881e9c03086454c49518ece2b222ccc4790f9a1c121fccac503ce23cc56683f91c6a2a640fb8e2315390fe67238aa511e62b342cc88a912de254449d88ed03ce2b1418f8851109e380454e835106a62a6454a8e4b15420ef418b831501ee083c118822d045e08645588ac10ba6175c70a8ab9155212d40df846f07f2047c3958385017a20ac1874e4b91e62b345628599115224ec7238aa51c022a741a98a9506a22a6418f88ed03ce0b9c7268ab101ee392c08d8119007a06fc55485e9157139365628599115224ec4798acd1c8e2a947008a9d05ce0d4c54a835115320c7c47681e70ba6175c55c8aa9037e00f408f8e4b817a39261d2830e9c03213c428831f03ce027404c81f715320d6c12c8a95041e0c6418a80f707760f245588ad1111e1a047004e4791e62b347238357069a2a640fb8a9c9c8f079c4798acd1c6a2a640fb8a9d013a026c62e4e458e9e2b22721c0f71529390640e87cb1c7b08643834e35813a026412f8e338ed22b22479c599115227644794e2d8e662102714c32d108d38861dd83d108360e7c5504e1d84be1cc44204c398f9a1c1a479c1e7013a026436d8a9910821cc412f88bd863e211236dc7410662211a2ccc6db153207dc54e8599117a0ebc55248bd958a1b6c54c8e1d1872166445e83ef06c522f60fb8a9d05f6079c5f545998db62a6445e81f7153a079c5628599152a038472045998db62a640fb8a9d03ce2b147208e1d159a166436d8a990e8230e418f884713c222bc47989d7116624e405e80f71c41389e22486de9c430c7c7134c39917a387456685990b4e1b6c54c874103ee2a740f38c39152a0d1c42389d713c222cc457893911e6388418880bd01ee389e18c822f0235388645e85991c3a2b3436d8a990e82079c0fb8a9d0b4e30e454a8347108e275c4598939075e0e945528aa11c3f03dc6f4c3bd062d30e604d809900f62944070830d027e0ba408848bd9c3a2b342cc86db15321d040fb8a9d135625f40f38ac500b2282c55687a31c3237a455c88bd1c5a0c34184844b017a0e1455485890bd62a5407383470142211c4ed89e1115622bc1d7895311e6388455248bd958a25f436d8a9903ea) (ReplayFast.packedGroup 6 0x27c04e874f103d3a363d086de98db31b403c4e7b81960bda736cad1015e19b44308ab49bbb38cc54c493d93ba24f24dcc9dd1371337e0fb82f3193a313a61dc7ab1591240e3a38ac8917b1eac40248a9819622666e78846860b1b443cb40eb813a026c18f832d18ba2a92059c345108902be03f807b19be02bc5568ab10c9a185c03f807b14a2282c182868f0c02180c0598823104e20c44438acd01d6027404d88bd083a2f3455240eb93ae276448188b31152261c4be85ad0b1203b405e80bb002902ce03d807f060a1a3c3008aad15622ae474680af0c9a185c5288a0b01d620ac6ee8acd0be217d405982e9002a04444818845013a026c04c831f065a04fc5528301083d02ce54e8113159a20ac3268617013602645288a0b064e21144818c0d002a226405980ad027d240e4eb89d9116622a44c3897d187616aa44ccacd153a0c9c3268617013e026403e805b154209c442289d713b2226445988a9130e26d44be85ab0b0e11bc21e84d90e62219c562879f0f961fb456088ab843a1c1a44cca9d09462934503809f0132023c4eb89d913b622cc45488ab130e25f44d185ad0b56161c2c480a301fe11bc211843d019a002426c88971132240c4ba8e6d07de070435284ff0a4a1542736cdf106bd377655686171bba21544158ab10c2e29445058e81157a166473d87ed15823a4c55484c50bde133421d8a951cda005273dc82b00fa016c446879f06ea09c26eec82b155a2ac403e8a5110a237742f78d6106b62aa473d82251d1e2af474186f69d1f3a4c2258ac10b0e1cac4bd846f1ab539ee02d8a0b040d377618f8aad15622a542f98ddd153a0b9c1a68aa11d122a92736c2e9153a377673a8ddc9c2f263c479c9a7128103ae057882f00f601fc182868f0c063a343268617013a026c5288a0b11e63a5c73686cf0d9a005456280eb0bea385c737c13b025e02ea075c07b14a201645058e6f06b20d3408780eb017539be04e809b1c2f385c20e4e6d95822ab455883051d1a193430b809d01362af47498aa91cf639b4566859910a2107420f888910da39ba736c6170c9a2ab4558830515822af47498aa91cf61cc4746809d013620fc2fa8e8f1c321dc41aa841d083e22241ed886d1cd93a3e55e8ac101360264562859107f23a6474d813f063e0d547478a9913ae276410c88b3115226d44d587070efa1b8274dc07b14a2044274cc0130dad3a5e4178c17158a38ac388888d1c2f0f6c70b48f3905e2ac403d8a5111e62b3474b8c170d9622bc55e85910176166442a812f021d166639885989d2f2ab4558807f14a2282c5608e970d9e128400a8e99155217cc23c85ab130e263445988ad12f626ec2c480bd017604bc42a87310ec63806700870a9d33027c04e80990ec213643768dca9d2f2b045568ab1157a3a4c55489511cf53a4e23c844b0b562ff42c34e7b813e02646f78e05886a10bc26c4def813e026403f8a5100ba282c250846b09b12fae398873710aa2b2454c8e1906b60d447028a9501962a72479caa5155a2ac441f85f10bea2f3441f809f01360264528805b1416275c4ec88b31152261c4be89ab0b5a16ac2c4858701da11bc05e843d0176136409f8bf30e622b1400a86cf157a23cc6f7820917d60d7a457ca5114161b4c00a4305955a2ac43268617013602643578305115e39ec5668aa51d2621144eb89d9116622a44c3897d0b1202f40a08e958b2e2a52749c09b01320c7c1a2814515293a4640f88210fc61eec5608733157939ee5568ab1115e2b34182864d0c2e39ec54a8e611c693a365568ab1115e2b34182864d0c2e01fc03d8ab90d2a3a345528e7b152a0ccc7478e619cc2275a747c09f013a026c42387311592207c410888910da106a73dc09f013602640a2814106aa0c7c05e8a990b1225ec4be88b31152261c4ec85ab108e11bc39887451cf53a3604d80991aa62a540a28141063e3a1e05e8e7d9b9e21126a9c345037e21143538d299a52276a457c8af10ae01fc03d883119bf1a543178696915f0c145588aad0c9a185c04d8099063e22bc54e8e7d152a05041ad8359017a2a645528d5310a620cc4188ac115a208641e483151286337c2c44d53955a2ac46a98abd03ee372617b8dc91269354e3b0874915522b0423c8d530b1139f64578c1d153922be18f835306a20d3454a8a99154a03dc2d68987131a263c45988ad115e25ec4dd89411cfa214c419883115822b4410c83c9063539f673e8aa91d02308c55e4e818eb62b2273ec731013e02643aa8ac10432161c385843d08de135a60ec0cb1d010c160768aad1562193430b809b01320c1454e8e7d159a16b460e8987017a032c4598a9513ae22f40a34e7d955a185c3268305153a03b45588e7d152a032c60e4e7d81da2ac404d809900f6294408880a9016202cc0a3831f06b60d6454c8aa51cfa2504457898f0b5939f603e805b06320c5c10c83bb07920ef45608ad1154220cc44683830fda09ca182c09b013201ec52883051cfa2b340878353028d39f60768ab1013e026c04c807b14a216b44c388b312f6275c2c3843d021e051c18f834f108e2a6439887451cf3137c554430581da2ac405e8c1c815f2ac430b807b14a2017402c85ff0c961abc73e83051cf202ba73fcd4513ad02be5568825105a39fc18f809f013602645288a0b1d0e2a540a080bd015e)) (q (ReplayFast.packedGroup 6 0x2aa42ed8a950c6a2ab45058a510c2e2fcc36680b101522af430a8e150e6a3cd43c58dbd189e079c6068a9d01960c9418b8eed0b19303662e8acd12a2027c04e830d10a2372a4b9c577106a171c2ed807b14a201fc02e8f38915f01fc02e88af0da23cda1bccab118ba2b344a885d7106a294403f8379086a25ca1bccc5d159a3a8c55888350aee02bc03e8a0b14a201fc4178ec50c2a3cc41bb8379181a3ccc24b8e4b0f3e2fd43d588029d8b2ac462e8acd106a25442eb8a5100fe10c44b9c9730939254662e8acd1d462ac441a8577015e01f403d8a0b14a201fc02e85c10b7a25444478ef910ae3d041f28ec5105e0ddc78b8c0c9d8b01f462e8acd12a23a8c5588835015e223c2bb85c110ae01ec02e807f14a23be47a083e50b7a214c38b882b086a12743b38ec50ffe1e4430a48ef93ba23ba4a8c95115a13c5e218861492a302bc7518ab10aee317456688350c6a2ab42e085bd08de3d0c55283c910ae214c4a889739e522b22479c8f312e52546398831f08de03b403d8a5115822544085835b1532086418b893f13a626ec3868f1715912546528807f0026254424e4f4380f6294403f805d1dde215c4298a9d06b20d5c3988a95021636cc54c80cb1e6e20bc36686d1157a2b040fb8c569e830d64201810b1b6621c479b8785105d3cfe1fe894f062d3cf639b8ea69d970eec7654f2d8f9a38f2748c93d062d31765588e911592317441d8f2c9e77218c5504f2d95a2388455283c91d4618bc55c8635155a03ac42289db13ba27dc4ef89d3137627644f8897d158229340478a070c2e3cb2710cad11d4618bc55c8635155a03ac42289db13ba27dc4ef89d3137627644f8897d158229340478a070c2e3884796c8bd1e323cf439888830cbe197438287070b12161c21180a3180531767518ab11d222b442bb80af013a026c79d85bd0b8e03b47968c87063e0cb41938aa518ba2a7279ec8bd0e6221044eb89f5127203ac18b494392b2250a79dce9115923ca45688f3b0f9622f4560846f0e62325a79dcac108de3a5c398884113be274c4dd8f190e093ca67518577015e01f402d8a0b14a201fc02e84971e5220bc6068f310c2a13e43d587db04e21e62794c7130e3e3a5a748cac91d4615dc0578e911db62b0477c87cb107203ac42389df13ae274c4fa89bb12721c14794846f01da171a79cc10b1e6f004c0588c909e1f1ccc39c8abd1552172c78747958f2a0e0a79ac82b1d4601f402d8a0b14a20eec79a8ad107a20f245508aa5073e0df41bd816117e609ca79ac3bb1e653cb61dd809d01360f441e48aa1154a0e7c20a812f1e593cce057888e9e6301ec02c8f2f816e058a796c07b14a2042c6d98f2b81620df2794c88f01d63c9e1dd83169e4b06fc3564ea39d462b2276dc7e31db53c8e23c8f218b561c1478fcc2b1319318e04f809914a201fc26e84df08aa12824dacc6313693a8e55a88611d462b4278ec49d002610d478dc2ed105d3c6604f809d0f961f3440e87ab158922f604f809d00fa01fc74b88bd1041349e4198d269e2f027c04e87cb103a3a3c3d58ac10f9a2b12710c09d0136388278ac14115293c4e54c8219007a08ea787c7310e723c3a4b8c9df007a274c4b884b49e231d745644f0f9552281604f809914093c367808ac89e17051c54a4f0990823c1e67585869e0b20e42de4f038eba3502780c7bb013e02743ad88209dff15bc2de4e55875e395277ec6cb04061d3437c4efb9306329665282f49df320e44454ef78e7e112c672cce50b0d3bd67478ac89de703dc195859707923bc670b83169ddf027404d834d18b93bb65f4897a9dd70e144384ee98e9a1bd2773c31718620c52466c8cd00f13b9607b8ee388f216ba64bcc9710813b863a386f481d70c9c0758a9c9dbf3a445644edd86662a5274acaa90bd63a5276dc83711153b663dd88709d23027c04e87311d213b5e4fa89871dab193c2cb4ed38f962072768cdb3105d34a60df86a71a522122715c7310e7238ac5604e339c662152643cc87062d26964d389a49d9f004c0b08c909d9b135c5544ec58c0e0584762882e9d9703b418b4ec9905a13d45fa83790c293b1e3c984f89d8b01fc03e8a51141622bc5f987fe9d87026c04c83530bce3aea760c1bf0b2e3afe3538d45133d3af610c83189d4b1cc442340af9d4a02bc03f807b0c6a18fc3474cd9906a336275cc8030f2d3a967528eb89d7703840a34e79813e0264398873f1cf13ae6057807f00f618d431f86929d4b3a945644eb787762232756c0bd1d5937b649c89b5062a1c1c1dd8dec9d6b036c1874eb386c60c32758c0e115293abe1af80e106c53ab621e85a09d573a644174ea983ee1b82456c9bb115a24fc18a4d559aaa24e2752c681156a3a8e70c8865158939b64eb88b3916626d471e49f3887a135a057c05d00b202bc4f986770d02192a4f9c0af155a19345688e6d15722b247258e9d0e621eac04f809d103a1f2c7518aa51d4a27cc45989a913ae210456687670ed21d6c4388aa915322af41d7844b153a3a9e0fb86e29d4b027404d8e2111053a8e04e809f0f5620743e58e9d0c2e3a8c45989f31d353a8e398899f1352275c4208acd106a1d9c3b4875b15522a6455e844b0d4e1b8c0df81f7152a2a74750c5db1ac53a7e4eb88409d3b1eac04f809d10413a6e1e488829d2f027c04e881e9d1f) (ReplayFast.packedGroup 6 0x183c0d28179178924de41a8e15080a1fa417785a70ed22154429831f06ae0d6c2eb85d31d2e3bbc14c886d0f760ee40bc8cfb0b1f20fc2c787dd126e3b443f18385089630545c78b9b15ce18640658f179df6161a777c86f1042061c14883b89d2f202474b44059c2a20d477c888d0cee1a2434584051dde214c2eb83e505663c4e40c881f0f821592777ce15106a223477c86890d16101433b86810e621d6c3b387691d963bba66ac33519be33545364eef870a0f94159881d0f421eac776cec51da32e9c4328b8c9d8b3b14766cafd10ca2c12765c80f1d2f1594725c51510dd10161ee83b1076610140468a031a7601ac43785151039385641a85a7013a027c1bc8f011c3221bc4398abd0f420e147258e15111a207c398876915323a5c54e8ec586463a7a74bc07d00f63bbc1f24e158f4220d43f1880715822154429831f0bb6175c70a83f9152a2aa439a86e5135626bc4f889d3123a24cc1798a9d06a23c4a725c5a706f221cc1c2886f0f423c0455e8e19106a0e7c1d28aa5153a392c403885510a60c7c2e685db1c2a0fe45568a950dca032c4d98cbd05e9392e7808abd013e027440f87310ed22a641908e9e9c8b023461e8d9f8d16223a60ac86f100e215418f885310161e841c289370e6a112c66f86df135226bc4fa89d312660bd417980cb03ce29545078ad3009209641078dec926f21bc3e083850fd61fa43ee8a231b3e29a456d8d3b019605e417a8c15126e2d644ac8619130a16222c7c7e30fd21fac2c78e4510de261c74b88071c96214c2e68a2b1a760ea459687dd10ce2e0a74fc1f71c423aa274bce4b151a2e1c046856f0b3e3a5c2d14e9d951a023274bc0810b961a2c6a8888f1ccb06a42e34e4b906220e45c34e458fba39124becf1d0b8d163e3ee897d0b1e39165b98a2710de34ec1d48e4190ce2caa60acc15086f183c308843709f1163e3ee87e90b1e21bc4c387c10ae2168c0138d051a7624e60bc86128b1f1f2c3f187dd10de261c2c785a5127228ec5d78d3b075234de4338b34946334dc11d49399c82178c2ef8a31144628cc49c8a2e9463177c2f18d3b075228c45c88867165d28c671b84790e6a3c8432788651739163e3e587e30fba21bc4c387c1100e1e8421e80271a760ea42c78dcb1462167c41288531c832ee44328b949193279c4644a31946238dc2f18865177138de4328b608b1f009c1778bb31062214c2f1858f08d2004c2178f1a9c4332741794dcb88f2276e39a89da9a0b10ac27c4a31972a178c5ac49db8e0a341436f49878046060c69d497d8fba28dc5d3886f1a760ea44338b3292cb28dc5188b1a927311e439a864f1e410986437887304c224e42b789651a76259e01180270b4525962b78183076e167c2e68b22927328ac5188b1484c32c4c5138a3083832af40578261158207043988ac91db63a5c568892f8fb6391a0e0c599159a3a8c3178ac106f218d455685a7013e026430b8f09038210f422585f51552137c45fc7511591070656083791d4618d455685990c5e2ae4566861710823c244ec89db13ae10f4226844b088a27c44ee89f512fa24bc4d189870b12070432c893915a1070605e8aa902262b04526809f013602640478a070b5616b435186a708de03b40518525031e05a426c813f090a1d6418f896512ce2a644f589d5117e236c4838057019e07046a3c1f3180b0e441794939815e3b6c564426186f23a8c31a8aad0b322b3455e8a4d011e281c30b873304c238b478489df13ae11144e989f5180909862cc8acd157a1ccc1308897930e27d474f426186f211bc75186350b32169c3178617159a2ae46a385f10bea2af43998aad013e027404c8939154a38b478489d913be10f422689f113a613644d5897d137616241308ad1159238643b583f915321b843d08e4084c32b3455e8e2d13b627744d189d913e2242c23f8481022619642d686a30d4e028c0db81bd1592128c526808f140e1dac2a88a9912ea25dc4f389eb112e232445f88db001201e402b80cf042607c413081e492733a8c31a859906f2169c3178617159a2ae46a385f10bea2af439986ff155a027c04d809912722b4432c8e2d1e1216b44ec843d01da27c426c897d0b1202f409f83551c421dc249ccabd159a1ccc37f809f013a026c04c80eb108e27644eb89f113ea26ac4be892f127216246e58587017a10f426c877106aa1074765813e9b9738641fc86e10f4221c41c283af05e62a726dec587194e1b8a6a3cabd155a1ccc526808f140e38b478489df13ae10f422289d313ea3034602c9bb130e31d43858c310b5d22f678f85aa8b332b247518635155a166456083791e022af445e88311c3230145f58dcc917b3a8c31a8aad1e022af41bc862f15721664560861715a222f432c87671d262aa2602cea30c6a2ab47808abd06f2166456086171062214c39887671552112c6028e6498bb20c44294c0d813e026423784791d9916662cc8e451d3a2b225f9ca0b14a238da4d6c09f013a1f6c6a3497f93ba25fa4b9c7ed11151666722859892a3329c36f45998b3220cc42948af93ba26b22ccc3790b32381c56445998e92166455e43799d4602bc03d8a51156215dc62e8acd106a25442ed83790b8e3b4455880af18ba2b34751837912a225cc0578ea3156215dc62e8acd106a0de42e388af158220ac07689510bae)))) (q (q (ReplayFast.packedGroup 6 0x190c6d24bd38cae1aac29285aa978b019c03483b893a71ccc42189bb992a1c2a2c7cc430987009c37c44058a2e1592130c4050b1e0984040808314ba130c72a88710f563bba261ccd504c22a042028a5d106a129452c8219126e29a439e888d0f961c1c4dd89d3127e130c4038871075e0e945328a6113570ca44bec3bd0629130e41a888d0f9633541308a81080a297449b8a69094a296439e87dd150a086438389b713e226ac70a8ca5111e19dc74b80830b1e2154429834d0b9a346c53687a10f762f1453e44a58ed23962130c835194a385465b8835194a24dc70a84c30fd60acc77c86771e261da426182b30fd6385477c8677106a329449b8f131d9620743d08731187a163c2028cd512fa098451d8b1d16be34ec1db88731b6a185c6e08b7084c3385449b8835194a163c61e84c30fd60acc77c86771e2625f4765881d0f56129459b826115e5129670a8937106a32942c78c3d09861fac1598ef90cee3c4c4be8ecb103a1eac2528261133f21a45c844a58f563b32130c4c307ba20d4130831f06520cbc42b85db15b1098610c84c305661fac70a8ef90cee20d465289371e263b2c40e87a10e62193404383bb0b1e101441f85a7062a37b449f89f513a626a44cf89bb0e162f14130886d17a6289c2524bd38b9a3b12252c7a11a76061c2378731126e20d44398db50c2e06145898b5516da129437381e706220c3c4288353105a36cc2e144a5894a1a8a5e2c8650dbe112c5ac497d8eb62e344348b328987385441a8ca50776101466a8937011a1a2c1ef819f0352222c26187cb1d2e25f42bc849d0b8a176c5e28c4b17a61cc43ad8b49174a2b9463e8b0097a7101462588351c2a21541ae8d1b0f7628dc5e94c4b906a1da442a8351142e2f4a5e2c835194a3854046868b1ab230f42028bc50ed221541a88b1f10ce2c325e2c835194a3854046868b19aa06a449b897d0af212742e285db11161f2c625819f09860f7c61e83bb1b022f145a08b7115ba2be463ec341043230ba5e2c5a7106a385449b8cd5080a163c652808d0d16222c6ac8c7d178a20b474b8ca3100e21c40c3864b00c62f4a651cd8110aa0d746518d1b90e220841da82dc994721b43e0864b030a0c3c0f38dbd08962d844338b2898fb21bc439880710aa0d741db8d3b147e21945174bc5907e185c437887304c2201c42a835d076e34ec5198619145d25f641a868b11161f2c0d48c4b1ab20f7c70a8ca5187a0eec2c78cd5126e25f42e085c70bb611bc6a8849d086a20bc68d887105fe0bec60a88550e621da45e2886f0c2e31f25e2cb4915ca2c041a08bc498fb328c7668d2d1c8a31f46cb8b409c8b2cfc6cbc341130531f6225803d18f934b656c83291305328e5b88b5f15ce2c0c225803d0b0e328c25a4d1b8f961e843dd880710aa0c7c1a88bc51b023b344c18b7116be2b9c225803d0dbe346c25a4bc5974a2d74580873d1307086445687048b1f20d46528e150b4e1a042bb888f111635646cb87eb011a06940d4860f0c2a171c31c8bc4880b335441a8ca5126e38542d382ef080a1a042bb888f1116365c61e87eb011a06a44be440585de335449b8835080a260c6968011140629f43ad87bb10aa214c43788710b9a174c0c38da30b1e0e9c3258c150a2a081c12688209a5b20d46528e15196e33542028983106a329449b8e15187a163c43887bb1da1335641a8ca51c2a1f8c76d8d270e9e223434585b50e5a26be01b8d2c880b20d46528e150f561f74438888d080a0db461e879b002236aa4c1c835194a24dc70a89830b9a214c7628eed0e621da41c2839f1c6e33547224983906a329449b8e1513061e8443889af0b1d260e41a8ca51c2a260c4d7c9af1c6f1fac6dfc3e1111926be7778e44930720d449b8eed0b1e26bc2ed88730ed2185c42a831f06ae260a652c689186d260e7988dbf1c6e112c39a8587166a2b9c5a5898301960e1c6524f3196563ca64348b6a9b7f36fc2258e379c6e2d6278ec2d10fd6207a4d7ceed0b9a24dc2c788710f761eac3d088730c2e385441a89af0fc63b6c3a7888d0b6a1cb4688c037057a08924d7cd811a223ca44478c371e3a36041ef89ae9a231fac688888c9e531a2c3448f1d811a3bbe53a886515093bb649b858f10e21eec3d587a110e6185c70a883510a61cc43b488071df2223434086890d163b14688808d14d2296453e8cfb14d934461ee89af1a213b162b78db51b33008c01385a0935f3b3476281f70dc226bc4e989811afe0e1c5a08c23167d35fe5958c23165134465998b49070e3bb249bc8350bae34422c7c4050fd61fa43ee8e15106a169c2c789370d0215dc31c888f1b2e02340d281a90c2a171c5e2c43109f124de2c7886d030e24dc41a8e15080a1fa43f587e3070a2f140348061052a0ec46cc8011150235fc53e875b182a214c2ca8da29aff35fc66a4d99906a0234345888f033e06a42618c4b0c95335641a8035007229945348cd514b12f162c7886d030e185c49b84050fd61fa43f182ef1c2a0ee45e2868b011a280c5408a6914b2081c6588cdb0e7a14645368c1514fa33ee0fb844b1b7930563ad86fc978b20d470a87e90fd60e142d3888f08060f7c42b8855011a36642e6875b14d229645368a7d0646337a2c7c8351c2a10142d3886f05321eec3e0880710aa214c18f85db0ba6163c3408577111e) (q (ReplayFast.packedGroup 6 0x2c2c71c8bb49d3f021c34a4691804a008c186468d8d2202243464da1810a020434a4beb83560442548c6d30e492a361048310809702640254a8986520cac5694a858ae21b3422e84f50b461e5c53086130f662f0a540c00b05d929f636a801494f316840c2859c94db02bc3198a6c850f0a1c3cc4a6985d229a253ac02500460c42538c039006e1cba536c6010c6e29840354a6981b60c341858295041121663aa885894cb0cd40fb82f294c31e5c146879e94bb06fc1a0840094b30a241034a5583ea1b82528c83117d5293e39b8e9e945f1b4c6d04a038b3221ba00aca43002927d651589f493e3289c4f849ef943e27ba4f6ca3313d927ae52389ea93d3292c4f449e7947e279a4f2ca2313c9275650b89d4939b283c4e649c5947627124d3ca37134d266e509899a9327286c4c9498f945e263a046ca0b011925a6505896892b728244ad4033804200ca014ca010051253600b894c93ff0abc7bd404b8042012a023c021008d0126010804880830244020403f812200fa021c091008501060158040807f00ac01f40438056010a046ca0301190046008808c801f003c0464015951200524faca71002927c6536801493df299400a49ed94f200524f5ca8d002927a6548801493cf2a1400a49e594d200524eaca5d0029273652a8014938b2a0400a49a794fa00524cdca590029264e5308014931f29d400a496994a200524adca4f0029020e04180148103020400a40398072005201bc037002900ce0198014805300a400a494d93fe0052042c085002900d601a801480af253402b4009929a0022470c94d11c123fe4a688fe80f3266c03c48c3939a230a452c9cd1149228e4e688a292b327344b44929939a24a245dc9cd1175227e4ea889e9223275448848e793aa239a46ec9d511b922e64ea88b8920327ac480494593d62712487c9eb121d236e4f588da91af279c46b492393ce248a489c9e71225238e4f388e2884f27c421341e593e20792486c9f11325242e4f88944919f27d446748d192b22342053c959014d23d64ac88f482e7269c0b948c7934e231a484c9a7131d21ae4f6886a920327a443548d793ca21aa46ac9ef10d5109e4ad842683cb242c0f248d1921a0792467c90903c905ce4808172814f235c05348c791aa029a03cc8d100f1230e467807880af231c02b48c19182015a452c8c300ad002645280089147228c004489f913e0022643c333190d337e3a18cde9b831cd46e04da180223682618c02d1861300e0178c029a2f026c68b40b9816e02e2454c33f11513b3e2bf8ece9b5300e46d44f518d9a3d424b2c7bb12c9383e19b8e0e9e270d6c7894cdd906e3372677c2e719dd3aa639b8ea898b70c9c62d4c4180723102080c02d02010b2e04a82ca8387024c0e140d1803603420fdc01d03f507f600e81fc844300bc11044838062120a243c031090d1216018848488a3007c228444f803e113a020c019008100fe00c803e8aa7025c2a94551812e1542021c0190085033e00d80ce9eff0d346764f7b813a3dea74bc3491d2d101604f8404935b1d1c4d64d51807235426d1c0271b4536760138d9c9b6700d46d94c7f907631fa2b5c09f0ad5128601c84a0893700e424d449f8072127a24ec0390939012e019804a8adb027c2b64565813e15922b4c09f0ad1159e04f856681cb008c07240e78046039a074c02301d10b7e04e82de85bb027416e42e3813a0b8a172c09d05c9075604d81d483b7026c0ed40478066011a0eec09b03b90126019804883af026c0eb4be580722f92085c0350215043e01a810e821b00d40864225806e0892088c0350221119e013846685c3027417041d981360762113c037044d08a601b822888d7009c2354469804e11a2236c02708d90836012820c84130094104420b804a082a103c025040d369604d8da49a0b14346824db9804e36e2643c0f7190d3df60ff82729ef70a1c1704f79837e0cdc1fe4f77808a05127bac55509ad3dce1cf8e4c9ee312643974f6f8f5621c27b6c39f1a2e107a7b5c1cd083d3da62a28537103d3d9e40c853910413d96368872e9ec715dc2de4f61864a30927afcb791ebb217c5b94f5b808a051a6b2c9e3108934be41d8d6499c320cc67049dd907634ba498c9dd12613d6641d882e938327c44e04f5782ea10627aac83711193d4e418888c9ea31ecc3cb850d0de93d3e0bd837c9e9b069c1be4f4b8ac21b1268bc8711a2e21ca7a4c7ad0f5e01aa7a3c26d06f5232646480789e8b0a341394cf9907233e27a1c70306290ab615682ab06293b1676286fc918b015c4cd88c49e83068420e4f3981ee0c9418c8e170b613cde0e8841a9137226c0044c8399060dea79ac2a305420c52799c385017a0bd24afc9eb12bd3cae1cf88709e271db42f7885c9ddf011409f4eed81ee2b7242dc8350eda175c42d4ed190c22daa2dfc8250b7d3b3624585c29d970b9c1bd4ec583ce0bca755c83510b13a5e1018cec9cab0bac7954e45891616f270ac681112937b62bb882e9b4b066c0ba81d69b2f1d8c42a4d4b8ac6207a696ce7313ad346e23086f499ab0e0c1bd817918011efe3df8d4a817302e47554cb780f22324492496393ce258a652c06700ca1f22651c5710c6a21cc6db83e98c1a0a640bc8c4700d50f9e1f4808707cd31f615d82729897211461982f298871924323806a987b) (ReplayFast.packedGroup 6 0xc401685aea197232445a8040a19318bc33686c2a18f015c4bc50c5867a0cd45a850c38c2e3972860c341037e0ffa85fc2130e0d42f62ce90bb8856143423450b9a122168a83bc74b20ed42de45c88c0a16b06f40b786a6a167218c5df50b18ade172c2ce50af81460402856c5cf0b3d42ae2b886350b3d42a62b8863520cd429e37b86fb0ec2119a852c33b1b8940fe19b903e9d57176c75548598bde21625efc5d717bd428e3d486f4a1431bec84fca590f3942763a386cb0f761bda84dc3871ef142661c28e3ea12f00f425a5095834e02ea849c6ab0a021a9a848c17701560392847c84513c226947de508d8f6221d2845d00117b1422623784b69bf31ec437d438f871e37e2843c54d08ea12da842c73b21070864840cbed108541fe2858564a0fb06fc1fe507b888e12e283cca9d001e00444ea50778d96350283ac56f0b4141ce0cc865717b141c639b86e2a0df22944ca4cb399660bd2836c0a30b5941ae2a686aa8003006c00c8001023541a649a8d150235419e231859ca0cb07a45f8506388ba1672830c0c50b11417e29785aaa09f23248278bd89f773eec82ec8631649328e31a886f10e615c465183e8a0b720cc39750598192047a734c86f0a9239a282bc87310e21f1c60540c391922f648008e7d0b0e11342228deb0186226a82ac44b0969414e3a889dca0a3112c784504f9bd6110c44d5047a002376a822c9351a2a32ac4998d67019600f42258c231b0a1a8425c50178d9a1bda7e1c8c917b2233444f8deb2002110a7ddcfc31f6a218c4338b0b1776405c577833b0196411449a8cab1bb6185c7dd504585ea0bdc1c281f718f22eb280bc86310ce2eec5858ad11496405c5e0904316a60cd45258ad120862d4c1c38113159e2a3c5248365208a128c2f78fc9176a411c5d681f714ca1cdc5278933126a1e846138ce9195621bc37186171816113422282770b12413606680c51bd623045fb904b9172084c824c0410475411e63c87b10d9a1d8443786f7052a302a822ca4b15a2410c2c18b6719be2eb463c87b10d9a2f144378c0b05160a545fa84670df5410e8138be31b0d405e431886717762c2c19e884513b2348480b8b5314ca37cc5d681e70f621b3437b886f0df61cc430b9041887a3c2280bc86316160cf442289d91a420e3480b8d1915a22b3c5248a4b10ce362c5d68f9503ee1b84371844d139140fe1c3901ca05717bc815503d9df6162281dcad1149636345df42ab8122025411f42a5854a0aac11c5037908a27646509036a07323245ec8deb200211342c65037919223345ec8deb2002110c44f9035818a39f2221c4430b0d239e18b82ad11ce0402738ce71027d40ce22586e6a0631d6c521502f8e9e290a816c44b0b1940ae3b08852a053176c50750278c763622668c83519a140965158ffd141d408e5728b7f1ffb0d6441a8ffca04317bc7e4501f946e1eec521501d81963de4692cd2505e9406e1c39019836e0ff280bc38f202b033417a4fc39f6a0d94431886715a22c2c5bc8bbb0c6a24e4439886f1f862f041c287b1066a40245d650138342106a808c011001e00da807c6cd0f6a1bea806c03d0971402e36587470ded40260fb874118bf317c179500583ee1b9a651c3b31962311c28d8613200a168a1f4c87310de0fa430749398c6a21cc43782990ae2259c65189390f621f1403581790306184c2d190078a7a341249cc63510e621bc14c857112ce328c49c818300d6311c309900581563e1249cc2990ae218d44b3859f0b46178c28d846900d610ac49c4fb18c3e3ec2801c7db0e494006312862311393ffe19e838c9ffb176c42b4ccd999a29927f7c6231fdd3fee30c8c2293931e9c02b89c89ff3173441a88529fef2afc53f88ca9d5b346469086e31d5a0bda7fac21704262f6a4aec8c912b93fce2e7859c9fe3186c7f7c54f0d453fb637c86f5052e081a7f5c7bb102d3fa66d88564871b0e340f982f29fcf1ec47f38c4310dd3f9e3e386cd10e20a5414586fb0f321e7422e853f1b553f966ad89d69fc70f4418a4fe1830e192a7efc0cb0c3216227eec47916c53f6e36687b10dee21bc438829518853f662a688ca9faf0f446104fd5864630827e9c54309353f46365874910661c927e7c7bb177d3f363dd86f49f9729946198d6c9f9320cc7df4fc78b2e2bba7dbc5e71f6d3f162848dea9f87292c5688bbb1f722d4a7e0c9cf0fad3efe3aa88529f7b025c04986aa9f7721bc3d58bbe9f7325ac324864717c632c44384ab5956a0044007898e9f6f0d6442b4fb590c621a45cb496b90de21cc1d98be291cf239c466452b988e10ec28d851910dd0026018852b090a00244b54fb38c463ec622685869f5f2c5c3278b149b93032c6e44fad9f5a0d0c19c8af09f5b2bd419e8b0e9f570cc41938af094cb0e1c5324fa990c621845974fa79f4e3ea45c5866316f93ea6329865916f53e9e5d18b890c9e2e5a7d2c26b0f353e8e2d084290b853e8629b854109b93e7e7c484350b853e7607183ad06153e6e07b85b09f33069c0b24f9780fe01ec3494f95975a1d045854f938342075a7c8cf490f2d3e3e045853d0f3e29841384f8d8ea21c927c5c5410a7a10ea7c4c039006a170a087c1ab021d15ae29b856a9f0f15042504f85834e058a7c1c59115793e0636f89a6898700942614a85801a1b345368a849ef7))) (q (q (ReplayFast.packedGroup 6 0x7e40f8916b819a45a6226844517e1459e37d8a36a2cb218c5255163801a002c8ae5155869a29d264ecc9d22a221ca64ed155149600340059161193a27528b0c2e722bf218c50d4c9da2aa292c5158a33105a259c5138659143e3bcc507805f001a002c1908861131e457c8b0886f10e61e841c28c9ca2c320b45f581110346183a8afc82d03b2066c8a1860ea2bb1d9c00a51598a7a184a8aac873070a21bc3d08a2b146620b44b38a27104e017c006800b22a2287c8ac915b05ce0dac4ea888f06422fac8a18c9d139a03dc0df859722aa264264ec82b00460084006800b028204fc42885ef06b6130c511899b146e07dc6c9844b05e63274373515ba2a2209c02f800d00162a0417d913f229227328acc87322a2209c416800d00161934327878f111e263c1b582c10c1e455e0d283e4a2ab0cac006800b11ea250c08c831701960ef48a9ca1705ce264a8a8c00b075e0e7c176514f905a17346cc51499502286c006800b14ea0ebc50f83bd065645243268e8513ea4536006800b2297098400a5149950229d41d78a1f14360ef4413885510ae20b4006800b0f1e223c16083e5011206a48a489f50bae171c38b849ca2931e3c3e5832b0e62003400580f7062e24fc6158a431db61d9c87389c4a28f07740ea86b5228b067c447513f90ae008c010800b189a44fc2ed8beb027e450e0d081d8a2830d4c89e83b7075e0e9431c85990c5e01ac005802100461a4450d882710ae176c4318a4b227e2fac34381d9027d44fe3c7888f05820f940d4819f027d44f653a88730b32302a869c5c921a51ed60fc86e08f671ed43d9806aa26f0384185504d870a0c3a7edc5af1e3f3c7c3854fcf843203dc23c873d007a38244c6899119d223d44a1823d023a0fd418d4c5188fe12045ed48f3876a0edc035484d90e221bc1da83b718a109964198bb5106a2e24426884f10460c7c5688a4b04ca10f44798aef06b62c2c10c8fdb209a2eb489b8b6708c23f3c667c87110de1bdc0c38ccea26f2de421e84790e7a1c2c4db89bd194231ec4848587095e16ac30b85490d3644da7edc43d15a2292c8708b97209a2eb47ed913190ca2eea479c265106a2e2418f88f316a603dc21e913116f2032c89a858b227725ec4c28be911ea0c5c1f98118a2632b4452590e11f6a2cf48989139874e0ea4621806b0a3621ba870c9390c6a21cc43783a70752146c03548f3906a2e2407b8265087a20cc5da831f15a2292c1ab88f316162d9c10c8319127632848268bad1b1643842318b9717463f7c5bc51378c9a1afc5d148f3906a2e244198bb508f2099421e831f06b20d5c5778b0b01ee086439e803d063223cc25a513581963bec2c5512d8ac61372895c429094144a62b186c8a1970b2c200504d976a2b3c5478b0b043207dc39b9071135226cc6298be912423dec3838319047611e424082ad01fe03dc865426590662ed441a8b89109a213c411831f04ca2c2c10c904d167a44a43d08fcf175a293c754838713522d4c5f48359063203dc5775129961644b45da821910e21bd41c28bad05e61cdc4998ce9185608ec8958f7aa09b208c4268265161644b44198bb504320bbc41a8b89063e2b445678a8f14962924894887110de3cac37a8385074e0ea430b8b5306ba2eb41798c0b187a310c03581130e6e24cc49a8fa716f213f46748cab0b0e3a4c11c8589088a0b24826512984ca2c2c4198bb5063e2b4452587a122520e141d48a4f19c62eb2894c2651046213c4268833104e0c7c5688a4b10e644a45bc91319b6a2efa132c833176a20d45c4884d109e209c412831f06ae0d6c1328b52a253185c3d082ef176a2b445258b0b043244b48988bad0e6e3aa44d489b11366314c65589211ef6308c11d846f225144c637c8ce314b205ec1c0512d83ce07dc898426595de03dc1329135167a44dc476893b062e44b408c83f305e944de577826505de2b445258ca11a420bd41c2887110e6185c89b8ddb16f144de2d08c4321220a341c05135877a0e1c899c3171833306449d51318df22eb2897cb53077a2cf2896c92d126a351468a85af023644ae2378479225300ec26d8b66854f0df4145838284cb02f406585a116f1078e15381e304c9449e67b838105723d12892c2030ded448e18b9115078e2322890c1a103a9447e2728869166144762728b3093db2ae400789ec97df07c45f750038da2400a88dc031113a445a676c34b19d944660d1810aa22f14b40cc8bd8a22b0c5c1548318a22711c42d75111817e0bd2887c7411085443622f90b0a217004401a5009867a4022884c7db0e4d441e01180270b4944162e185411aa1440e21e859ca203119477050ff812e024425c8aa6a1fb1eec43750fb8ac21b2287cc2d9103943de0658ddf21eb30cc17a50f38b5a43c673f8844a0d3031444f4a1d8036006450e8c8120d22832877c1d30d85371619b8dc4a1db0a641dc50eb897e10a423450e98ae218ac2cf50e79452288a450c83311414396218853b0935438e3228872a1c317a4057876110a6208c2618dad0c8a3622868c96b0c8a434286fc02b005e29ec86ec1f70475436e04d809f06f21b12671c7c519c5436615581f71575433e22384ae815f02bc86750d78046009c513863f0b4902be04d809f015e1b2286ac63f21a715bc2cf50d192d6301c1d88c3ca19f026c04f86c6a19b) (ReplayFast.packedGroup 6 0x1d3c5118a37138a454601e844b2293086418a893b127e34646748d6718561b7c11e84b90e0e1e8416285491da5411641388529f03003400580149a07017c0118021028e050c08381d8916707dc82282f6895b002c0068c9d229e289c413882b1166130c4298855146e175c2ed85d3063e288c4e68a330896032c8c1916f14260d5c50f81bf1f02290c1308a4b079240741c288730c2e16346818985095a23d408f4f81801a002c00a88271166215464e914f144e20ac2618a3710a6175c18f800d0016176c4e680cb1446112c8c1916f14260d5c50f85d31466098452583c9203a0e1443887a11f0122ce005800d2292002c0068c9d0b4e22cc812917122c6288c64e914f144e169c45990250196112c39891830dbe1e84814d15110e122ce8b18a23193a453c513844b0e62002c0068a1f2052290c1308e890e9e1da45258385138a266c43881f70f5641c451f89a90f9a22ca814cc9d104e0c7c19b902910ad460e4d889b3195632f417a8cff0b1945ee1ad8856a2ef2234345868907ba02328b8c33b22e2284a8b7ca23089607dc6c986e2a2830b6c00a503190a60054744c75b22de28da64ecc9d1456209c006800b1d1240c442b85ed228227328a4d177146d45064399141142e0b9c50d914922c945068a88a1f06560e144168967144e003400582ef1cd60bb43268c452306263c3318a4aa06332747448873070a21bc3d0882d12ce289c5158827001a002c18f82fb13aa45043269031146e39ac50785ed06b6214c4cd873103ee293c1798a3b12663f246138a2308964012735c0cb1cd6165a8aec7ab002945060058e8910e60bec176800d228231144c75141863e002c0068c9d1d1221cc17d89d5070a28ac8188a372282266c43787a1149e28ec8a8835d0bda45ea8a0c00d00160d6c1ab82ed139a287c8c18a4b0cc63bca744cc9d104e00340058e8913ca17a48ae88529d13327431f8a271456002c006862f131e3a248188a37063e185c413844b0b0e25ec5f48d452282214c2f686af139a165c3318a4b111e0eec61251419456327431f8a27206228dc30b91410c9a45528a0ce8910a21cc430b8a2b193a18fc513800b001a18bc4c79031146e209c8a09187947645ee6938014a283112c2c3897b18a611e474987050cc61f2c4458a4a9d1328ac64e863f144e002c006862f131e185c413882b00c6009442b85ed0bd21abc4e68a231d1228dc85387b1227b219451f4e89904e21548aa86631496460c8a44c9da27a28ac519800b001a327430b8e89002a289c8bd8827105621548a08767146e45545114e899d12292c005800d22fa32728c0c7ab0f2d44f65158e891496002c0068c9d227a45f631a917590c2263a8b9c1bf1bb632b4353513d9466289c031805f0c9645ec30b800d001644f44e6917305da0d347798a1ea2e7003400582e7183a27528aac00d00163a4c8ba5141801a018c01286d9203e429a89eca270c2e209c4158061001a018c005802522820d6c4ea899b10be279c89e885322aa28dc3d890a6a2ab1cc4006800b03ee36f4225915d13c944f6006800b06b6266c41588510bde130c5118d9319f628da744ca2b1466002c006917b193a185c413882b00be008c010806322fa3a2417389d517d644f48aa8a270c9630743428687141e02341ac83e1228622340a087f910a217bc4e284c31446456e7498a36a2ab44f418f8a2b001600348be8a3322f6209c416882b1b32178c2f388511446273426180f70b2e28dc4c8894306320c5c10783bb111a1f2c2a2849b0e56271423c87351e4144f65158e89193a002c006917d17d60b9c4ea8a3322f6209c42a88570e6244f44e291550bc6179c51189cd08f2374c19280f71322250c18b83bb111a1f2c79051558016003417389d50c2e209c02f80230042018c513864b183a1a143438603141e023409f83e103b222341cf82bb06fd44f6005800d104e45cc42a4e8994563274005800d22fa209c416805f00c6460444685451d121fb43fc87e3011a1a1c3258d990bce2734415806100c6456c8a4887110a2130c3e44e89801600345158c9d22fa28cc8bd882d00be018c4e28e890d0e192c6cc85e30bce288c4e68dd31322250c540914901ee0c7c1a883190432266a744ca2b193a45f44139181111a1514519917b0d1e286c030800d00162a048ad9141227a45544e6831f1d12287a8c0ca2b193a002c006917d146645ec03083bb035a46048c3868f1502456c8a0913d139a0c7c7425187835a022c1f2517d905601840138063004a1e3c8c1917d0fda1f8c8ad88710f921d2437c517da306286c006800b22fa4616434898ea307209c4479181143e1e3c16083bb0f9620ac0308027001a018c005802505ce0f8c1b589d5011a21c419087f70fd21fcc4e287c90df21d843b187311446266c23c8982a2f7209c416800d0016193432c864f1496263c3c7888f22f60b048be83e306ee023429f8614a2fb209c44791810f1e0b048be882d07ca456c04481a510e21ffc3c38614a3030f6c540915b22a945fe3f18014a2f7209c416800d00c6193432c8a4b1116223c3f687f70ff245ea8bec827105a0034031878f1ab2223c3f587e922f713e40469179834a18528bbc75b002945d651d91738e9e00528b8c769002940c64158027004a40c437c516f801a002c3b487671336337c511516da0c2)) (q (ReplayFast.packedGroup 6 0x217c18a89e70432284c12c82c507f60e147b75153863e454a261c00d001612b44f5882710561cc42618a370e6628ec8b2c72722a7083c7a0c3c90629260e2db831f130532762db831f1306321c50f8c9d14961f2c2db831f13be275c6158e4f231a1f2c006800b095a27ac4158027004a1f6c4e287050f561ccc8b34e4f88de2fa464c800d0016209c41683c9062e220c076864d0b52171c4fa4c9d8f9616dc18f800d001612b44f58827105a20ac5048a01004e005c01287e30fd61fa43ee89c5011a28fc0c58e4f0df628dc399884313be275c6158be90e0e1c142378c9d111e0eec0d485c71156087c18b8a2b01fa314264ec00d00163272727c7dd147e003400587e3138a12b44f587cb1056008401287a1100e202c2618a370e66211c4ec89df1a3230ac3708707041e09644cd81f710ce454a643c5b7001a002c4138f411496321c3f587e90fba023451f83df193a223a643c827001a002c445888d035a0eec72783dd069602344e68689190e28aa814c58505ed36163a08d849e830034005885f10c6279c4c98f278f563caa738c7db20a5260e006800b095a1abe42289ea8b6f003400585b713e21abc4c18a4a9c3b00340058983804e008c416917d0b451abe4c188271c3a3c9c8b289831c3a393c50f8027004620b4005800d0b6e27c42d186171b3212b44f589d5104e017c01087e91116193435786891466450c5158d6d1aa6275c7388a0e9c3b002c0068827111a223c3f587e90fba023451f8c9d8d0e21944c745b79306209c2db8c9d14963874727888d111e1fac3f4880b1e820232727c3db1501387681485b69b0b0cf47274c9d801a002c25689eb13062754193800b001a260c4ea85b71c3a277c61589d91a3232744158021004a46246c2875f05b61dac3a98a3704aa288c4e2820f089630e438386df13ce1f2c3d0879923230adc1144d85801600344c189d50b6e38744ec8d211056009c012899b1b0a0e1417981f7231f28dc37d87a9231b217c51f4d85801600344c189d50b6e38744ec9189133646344f08d151a42107c0d8918f139a032c6c282f713ca07dc3ae8a36a31f16dc005800d130627542568e1d13b246244cd918d082e107c0cf83bb13ae2fa443c8583104e20ac011802103a63eec4c983d7044a023418a8219062e28ec07687510fca050c39784990be14636690882b004e009440886fb146e07dc8c5ceeb05e54626005800d130627542db8e1d13ae2fa44ef8ce913b2348464e882b098628dc53a899b03ee0bcc17b83850196283c8c482c50472083c006800b1336209c415821914761c9c4058870a31300340058a75133621e44c188271056105c20f83bb038e3eec4c983d7011a089418a821914761f943934a758042009453a4c9d801a002c25689eb105600840128731098628dc3a08c9c9c3b003400584ad13d63874422516f8ac6137a70ec00d001612b44f58021004a0cf450982db1c3916de2c1800d0016260c4ea8a1f0b6e0e141c3899310e21eac51f916f10be292a8c1c7411c9f07dc7278842a2e306b48b8516f90e21eac439882700c238dc139916f011a0f8c4479171834e0dfa8b7c05f00c630dc8a886850c9545960468e371501454633d8c369e7f008c01081c9035204fa793c3e3150116de005800d1306275450f84ad13d60ce42db90f7139916de005800d1306275450f9151149612b44f58339104e017c01180211e7e3c9c4fa85d50b6e04fc8a2d143228a07622dbc8270b6e041c822888a9e4f3cfc50f800d001612b44f5882700be008c010884513ae278c5f48d451162459409f80ed0b5a1934793888ea2cb209c0d883fd0776223c35a91429e7f287c005805f004600840a38143033a07640888cf907763cfa8a8c00d001612b44f5833921ee283c006800b095a27ac0118021079221144eb89e317d222c418b83fd229f03b40d8813e9e7f008c0108f3e9f03457c5254f3f828e050c0d880ed1e7d260e4c19161149532765098a7585b6097a4c1cf81001a002c25689eb14ea0e14413805f0046008464e89830d1219dc3458a33011a1fac44683dd143e450c196914f141e04fc2db8d02a29f003400584ad13d63bc60df83fd12a6342c0594983993a3e04006800b095a27ac413882d10560084012888f11161f2c3f187eb0fd22714114808d07be06a450f85c10b8e0cb4237849d098a130c12d8a3713361ccc4c14c9d85ce286c4138ef1193a222a778ca2b1f0229d4413805f004600840058beb1de2321c5078143027e1ad48a18407111a41163f587e90119321e006800b095a321c4f54ef18c9a28ac006800b095a27ac0118021034204fc4e6859701ee0ccc7784f8185ce286c41383bb07a2292c4468c9d8fba219c51f44ad904e32742568a1705ce286c7c0904507760f44525888d111e1fac3f4868b011941167c09045095a285c64e914f144e209c006800b10aa215c49b84a50e621d6c3a785db1446266c51b89c5139a0cbc8a85045801a002c00a8c9d208a175c511914f144e20ac42884c3146e112c006800b095a285c1a8899b06a6273401e85d31b260b9c50d834d143e0ef418f882700c2018c8a48a3b1a5e15948b2881f0e4e0ac416e51658fc645928b1c72b0fce0892822c4ad142e0b9c50d834d143e0ef4006800b06a2266c1a989cd063e32748a78a27208a1cc452189370eb6) (ReplayFast.packedGroup 6 0x8c8cec635233715c42d15195872a463e452894894eb00340058355002a3e041cf8021004a0b6c53a8d7104aa1d4c1eb8228a2df009c010873122de364a8bfc47117b545f6005800d13e2178486b515b8b9a45562b78d98a03f1964013800d0016009443988710c2e407c42a882310661be48ad89c4a03f19648aa901ea2ef008c010800b06b23ff40a38143038e04428b3c00d001627c42ef90d69f0304347c043d592860c62086c10d07aa459c5238f532336002c086917717d60f548b38a47001a463c4ea8325141e46548be8a1319c20c7c010802507ba08a42068254929731ac24243d5821a466c8bb800b17d600344a583d513d5252e8bb8a2b0c9a017c0318831111a0eec1ee83df011a1a1433d8e85141e3edc8ca864b080e21ca1eac00b001a04348cd9177145619341ea894b139945de41c9176929703dc2cb89911212250c4f08317108e0eec463888c87ab002c006919b0c9a043443c919d0776223441b8839118e27147c38a2b17d6211c4ec89df13ae34846158d45234245fc046829d1a8a0fbc5048a01002e16b42d580ff01fa120462888c300f222ac4a589cf07aa219c3ec517f801600348c789d50c9a2824500805f0046008400b80630316071c33e8687028204fc2d685ab1ba60d5407e89e5133617943258873070a0e7c1798a1b03d245fa8d0c64d00be009c010800d00c6002c29b86850cf6263c6e989e509ae17943258873073e21a450d519d801600348ce888d07b60f741ef8a1b011a1a148c2519f8e5a28ea8cec64d141228040068017001620dc41c88c7138a28ac42389d717d2351418a8317043e087407f80fd18a216aa8cdc10d00460084006800b004a22441dd83dd07be1e3c4458ef913d620dc515811122ce231c4e28229108e275c5f48315062e086407b8a13141e0d5412a840d027d4666412888aa2c3374c4e250e781fe16b2086d153021a285c006800b22c227ac1ef90e714564664447864d05f6008c006800b004a459c186834b139a3984422519985f6008c006800b004a20dc8b3830d138a0d241a5899b139a211410c80f72327275c5f48318a1cf0f7c6cf410d801a002c8a983df021a27d46cfc8391b3d22a62e385cb09390436006800b22a645844f580870042009408688a90e62290c3f189c504521cec50982db04b128fe6c78a3a918f00340058823106e465c4e248a9801a002c8b089eb0b4e0c9c1ef818b0f962824500805f002e018c42389d913be275c6508c2b17d235144638a27147e439c30b864b115241843438a0f111e071c41b89c51156464c8cc81aea32722ac0e3818b141228040118021001a005c00581a302be04fc50d835513360864386831522ff0f3c62850e7801a002c044886f10e60e7c50d8e1d230a1a1c3064e1d801a018c3c384f8947f0f7c006800b104a1604343888e918f0034005916113d60c9c42389d71a8a28cc0c580870f96008c0108a3f0ae2263c32785970b5a283c07681c70282231c8bf4a3f8f9601846cc88c714761fb451f82732325231e006800b13d60c9c42389df185622ac4638a0f0bca439a463c9e11a2a275c6a28be9001a002c4f585a714660c9c5048a01002e044c07b85970bee445418c85af0cae128c10c8c51119202fc45a8043023504368a9800d001645844f5832707be1f2c33e888f1046209441b89c5232e211c4eb8d45021a27c46cc85e10bba27347728a22821b0c9c42389df185622ac4eb8d4517d227840e585a703162824500800d002e002c8cd8e1d139a043407b80cb035e44542d78149118e314270ec023004217ac51184790b5e1c3407682191c3a04fa8cdc327108e275c6a28be913b232845048a010046008400b86c30c2e22a48308a0f02824666076911518a216ba8cbc027004a1cc439986f9146d45861ef800d001620c4447864d0d1606ac0d08a2b232a27342cb898d132230ac4a180f70f960084006800b004a45844ea83250632083c8cb8a1319c20d5c12d89c50e621db487351978016003410c917fa2fe28ea8cac02300420d6409f516185f6008c0129160a2a746548a9519385f6003400588672326264a8cac00d00161fac00a4c2f843245f4617519387b60e7c1bd518f85f6008c0129189875e0c3a8b3c2fb063e0c9c8b3517d85f60c7c19191678d22285a8b0c34d0619454e046800d00161fa400a42fb801a002c17d8014a0370f0480d4e4f8c2e162270ec3551425327627f85010b0d321e64383fd02d605a42c44c8782e230160b68588950317642e04983841e01840108025053a085410f82e1142628ec3ac82588b6f1fe404644c383f23012256c26f0f310bee4c189d70b6e327441384c31496223444581ad0c9a321c50f800d001612b44f5882d00be018c70e86770d021a24519808d1c6e2a0417d88730c2e192c6a98d990b9e283a70ec5b7193a209c2618a4b111a0c7c1dd8be9062a083c18b8d4511161934006800b105628245008017145603f407f85ab08de1cbc4e2821f043a3142261c82b004e00948c785b7063e321c50f8c9d1306275c5f484c313be359c4ec8d1922a60f2418a9161193a321c50f85b7063e003400584ad06be3874129876b0ea6289c51189c508961b7c3d0881d0a9212bc3818e4ea2a700340058827193a20ac2db8c87143e260c4eb8be922a61c9c4e289e311620c7c01080250792))))) (q (q (q (ReplayFast.packedGroup 6 0x6c41fe83851c993876177810d11d6283c2d38f8106be00340058e1d13d5444e42390d79cfe374a70ec22b204a289c2d388eb141e043450f8321141228040118021002e002c42289d913ae278c6508d2117d235144588e1d028203b408890d3222a0c642d685af03160e1429682f505e6233406281df122e31441104e1d821a287c006800b036237ec70e89929bf70c841de8dfa9c3b23ac50781c90362043450f832105f6018402f800b21ae0e141fe83bb0792292c70e81650706444c4489135857602343f98272a227009c010800d0016193433d86b70b56023423782bb09ae3d54511847913893876317867110de183435f88910a72387286bc8eb141e07240d89025144e043450f832105f6017c005913507fa0c5c18a8c8707fe0e4407e80ff1e6a44ec889810d05f6017c00583eb0572435c1c0513b85f62824500806100be003400b800b10e6393430b816506fa0e041f0808d04e6148460b904f043a271289ac2fb00be002c1dd911386fa435e7268164924b249416550d38b4e043450f832105f6003400580ed0222068c18b81a9077a41ae1be8992a04b23ac507858322f93e06011802100163a160a1814712cf067408848eda226226a475c00b001a043450f832111da27ac4758a3312ce185c67e8a091402008c0068017001643dc4f8910721a617745158ddf144603dc4ec89d71a422fa46a2911105e60c5c88a83190b5e444c2cb81df1136445a4b3c00b001a043450f832111da27ac4b38a27019639f24b3c8eb1466003400580270046259c4c785710c56168a4b3c10d143e3a141e48a4b001600341de8993077623ac519811305de259c2fd88eb1466002c17d805f0cf619f47cc808d070609bc89e4e8591d628cc0868a1f064240944308a4b1f0219dc7428a2aa04b23ac519800d001619347c08a4b0cc627d42e491549f0323ac519811305de04344b3c58300c2017c31f90d712ce21cc41291990772451c44786c507c20f8c763c539011923ae006800b11da27ac177810d02260d8450f8321004200940df8ddf13ae27844f18be91a8a345445888eb062a0ffc10782c504aa266c11982191486047c51d80cb13e246847c0898f0c2e354c32686531db6292a475c00b001a23b44f5810d143e0eec1e48a4b11d6354c3268ec713e246844c7864f13ea407e41c888e9d8f003400588ed13d623ac6ef89d91942376a475c00b001a043450f83bd13260f2452583c7078a0eec47689eb1bbe275c6a2832105f62824500801700c6185c7c08a2711d643dc30c86230c4a27d41c28391131e227441c868106f615dc5ec860d112a14847634f81801a002c8d08967131e15bc76a8a2a94eb195c83548ed801a002c47689f514ea452c5254a758016003447689f51f0229d4519915b144e043450f8321203a0e144388a430f5646327c0c835021a287c17d805f001a002c1dd83bd0792264c525888d111e1a04344868b1c9f3e6404682bb070523b60868a1f14ea28cc19082fb00c2017c006800b0b4e03dc47589f12342263c3278ef30b5a292c4c8883112860c5c1dd83bd111e22344c985451f321a3c1c1808704e61f7400a48eb81ee043450f81bf0642282400b80cb023223b44758ca11a422fa46a28ddb05ea0c5c88a85ad0b5e188c3128e118722446a53ac10d143e0c84006800b14ea28ac07b91670196393c7358efb05ea38443268617126a279468a85e9023206c43614e4f94ea28ac8b380cb01ee043450f832119fa44ec7274e11819644d417a892d126a351468a8e109df7032c77d8dda94eb174c8aa8a2714ea185c06588350226043450f832105de33f417a8f81146e215c429876306b93e062e99155144e29d430b883505de24cc6138113021a215c429835d0e621db4511844b1eff389436f4a758ba620d4089810d143e0c84177916710ae214c065835d0e621d8c3b68a371446112c2c68981130a309c65e86df05ea25463d08eea821b0034005810d14963e041cf89511c9a45d24a8cf81001600341cf8a75148e21cc30b8f2b004a3dfc4ea810d1496009c0118a3312a245dc4e6901f0b4215bc8d18a2aa03f0c9451986170f420bec02f800d00c6002c513864b019646ec4fa88350aee215c429882f06ae1cc4374899b146e07dc6dd82f692a328cc1cf88730c2e3cac005800d004a3dfc4ea82fb00be018c80f89f5204a20d42e685d7064a289c3258a23019615dc417895110aa0d5c4cd8d93116647168d98a369167032c45949518f421cc43748a37089625442c6501f873e21cc30b800b001a00947bf89d52346283c1ac85e70bde289c80f8a22a347003400591bb234627c28e1c11b1c5e0c628e0c2191e7311e479c51bf8df246f64118852a377196460e51b98ece21728dac1f70e86313a53acf8105f6008c0128a75142e0e6418751af844a1cba53acf81021a292c006800b14ea266c8d791b5146d46de0f9889ca36b009c006800b004a46d451d8d8f0e8e00528dac327147e210c4ef8c2b004e00340058025043230e44f386cd0df61ea400a4a3f804e0094398873b147d46ce3dd8014a35f0e7c8d751b19ede00528d7c32723061e8443851ad908a46ae73f85aea34b009c012875f0df929d61938f81021a292c006800b073e29d44e691a5144e032c43991a98c2e39f28d3c00d001645d28d2c00d0016468e8ba91a1804e) (q (ReplayFast.packedGroup 6 0x278c6508d6717d226944588317062a243c0768391028204fc4ac85d906be0fdc511822b0d4e197c24346af801600342578a4b10c2263c2bb885f13ce043450f83c9024e017c0ec88eb141e0c84011802119fa340c0a080ed062e24ec4a18d191a42278c35782fb001a002c41a835b105e23c44cd86d1146e27140fb902920e133f6005800d021a287c2578a4b0792049c519805f03b223ac507832105de282450080230042005c2ed89eb108a275c4f18c9917d222c418b80ed027e0d7c67e88830cbe1a7432e83fd07fe0e4479a908a99fb043450f83c90642275c5f48315041e278c4588617001a002c42f89e7024e28cc2d38f631d1206dc67e83fc9ec71f2c3e98a43147620ec3688ec78ea61c9a744c10d143e0c844eb8be9055a276469083c9024e28cc4758a091402005c4738bd9018a40041c882f49c730e4480044af801600342578681131e1a24046805f1f320bec4348993205e44f2257c8eb141e393c41c810d024e017c0ec8a0b00c638e41c284af1d12291c2ed878f111e21cc5f28f630c953a260868a1f07260e444758a0f1c9e289c2d3812714660c841778023004200340058025107e256442282c507ee275c5f48317062a03b41078141027e17641af8a2304560964763898f0aee3a2279fd0b7007d3b1e42289e1134a277c6b389d91942186481a86a70caa121a744c0ed10720bec006800b105e171c389849d186e0052727c5cf22a9256641f85a7024e28cc4758a0f021a287c19082ef1412008c0108017108a27644ef89d713c2278c6508d211ace2fa44d288b1062e0c541ff80ed036e050409f85d906be288c11584870006031481a858b05ee188c22588c1122207f2243ca091402005c08088e511d2400444e88bb12b2153c7f78447088600fc44d84b1043a14b42434e3990720434093805f03b2459c48fc5a7024e28cc4758a0f021a287c1908a090046008400680170016247c18b80ed0282176c2e789eb144e21144ec89e31a4222c417982f507fa0fec487827b014606dc80088e50201247e006800b1286278c8a686ae921f049c519810d143e0c841fe81b707f6169c4758a0f05de008c010800d001603b40a0813f0bb617642e7835f13d6288c513822b108a40d44ec89d7020234845f488e505e60c54487827b03be08d482881fc8b6f1fdc2db44af821a287c17d8061001a002c1dd83bd13260dec89a8894824f002c00684af13ea049c525891f0cda45d248fc10d143e049c52583c911d6283c005800d095e27d42ea83210046008448f8823106a20ec4f589c5232e210c4eb89e317d222c442f831713ce03b40a081b107fa0e148d8491f821a287c0938a4b079223ac507800b001a12bc4fa85d50642247c0768317127e250c61589e31c9e16f42378e89138a1abc006800b10ae0d6c429899b0e6238e2744c2fb108a291c4298713105d393e0938a4b0016003425789f51b2315dc8ba491f91d6283c005800d095e27d42ea891f024e469c5254917922e0882617c8b11bf5160616083ea824f23ac507800b001a12bc4fa85d5107219dc445888f058216046178127020e3b1c3634c2f8baa282c0118021028217140e48be48b0323ac507800b001a3cfc8228014895f23ac507800d0016169c25785ed1f020d6c4cd8d91149620c47278c2f11d6283c257800d0016169c2f68f8106b63644525883110a64094513810d143e0c8417d8027004600843388beb0b02050470e882f0d621adc7c38cfd10de135c74486e90ee5393e0868a1f05f6017c006800b07760ef4447888d132619ec33e86711c9d40be13783e1070530be2f6883110a61cc4031888b111e1f2c1608c2f1476349c3fb8fc9011a159c0e486c69b2300340058d9122e93876419902f10a53646257810d143e0f24006800b11d6283c2d385ed1f020d6c4cd83211b220c5410c91869b2318bc4378cfd001a002c49d8d2105e607dc8e24907828214060888beb0352223a257d025144e1a644758a0f021a287c190800d001627ac70e85eb1446364442389d913ae278c6908be91162347480a84af078a3cd41ff81c3120a241c45c8500a02b0c841e380ff062d12be0868a1f06424094513800d001627ac4758a0f1c3a17ac6c8884713b2348468e89d71a8a277c6b38a2305de282450080230042405445b8bd908ea16ac2d7852701da03f425784b7088e10fc01f822b06be04fc35d906519fa0bca832ca091402005c0f9c1f320c940560868a1f06424094513800d001627ac4758a0f1c3a17ac6c8884713b2348468e89d71a8a277c6b38a231412280400b8501116a22e446484750b5616bc29380fd095e111c21f88c111360e440f682f29a3b0e4c80a4501908e27646508a09002e14041c283911a3936465118027004a1cc439f87391b21140642389d913be34846b382f505e603145048a01002e140444d81e903da00fc83d45019412005c21f84710b0e12bc25a8501236e00fa476ca01002e0c4c0ef88ec846b0b141078021004a1cc411a82591425451e4228d0707f9347644e84471a3a161a332c665227711d42d5507b913a327483d4e1da04a003400589eb0b4e23ac507810d143e0c8401180211c3a20942c0914714960f2489d51478ce2451c8b3c3bb111d452e0d88140a28f23ac507810d143e0c840118021227721144eb89e317d222c418b80ed0282) (ReplayFast.packedGroup 6 0x1fdc2b44cb7877621144ef8c2b05f60184006800b0c9a193c2d4898f196e28ec41b88950b6e1fe43f6815f04e60e0a65bc70f0e161f2c463889494eb043450f8321090e28ac0938a33108a27646908d1d13ae2fa480a89e3116235146508a091402005c18c85ad0b5e193c839865711f223340a78c6b014e245c2c384231806121248bca09002e1a7480083911177380c17944759412005c17a8e390b11029e06280a680a7043450f84871456049c519800d001627ac190884513ae2fa480a8d4511d6283c5048a010bca288c21f83c508ea014c00180fd063216b42d7865708f2245c4664053908a278c45889e1134a275c6a289d91a422824500805320e644ec5ec40538b06282450088db117629d465b8052917706f41f980d105e9014e46d85831412003400b800b00a6034417a8391113a46842a7898f0c9e1aaa029c0530726432a23ac10d143e002c006843f078a121c5158127146627ac190884513ae2fa480a89e1134a35144758a0f05de28245008023004208ac1af88bb20e62f6423a8a75229e16c245dc2ef021a08ac1af800b001a10fc1dd8583090e28ac0938a3313d6287c190884513c226944ec8d2111b633f445d839305ea256485a4cfd801600342438a2b024e28cc4f5810d143e0c8442289d71a8a16b44acc64f2342263a45dc4871456049c0868a1f064221144ec8d21001600341c6899311d6283c17d805f0046008407680fd027e03440ec819b05ea0e141be443f824e28cc006800b13d6043450f8321108a278c45889d717d223ac50782ef00be008c010831701da22ec21f822b06be04fc48fc1b103b2067c487c19b1a0522ee1c981bd228d10fe2438a2b021a287c1908127146621144eb8be9062e03f418a8583202a27844d28d45141228040068017001610fc1c891a1131e193c7f885ab113a230423a847117b2086c44f443f890e28ac0868a1f0642049c519884513ae2fa418b80fd062a40544f188b113be359c4ec8d2111d6282450082f511760fea1c6c4871456049c51988eb141e043450f832114122804006800b077a0e1c1c689f1087e179c2f289eb144621148a389d913be275c4f181bd036e34846b38be911620bcc17a8315062e0fec051822d117708d479a80d111b2237c46488bb007e421a21fc00b001a241c21f89ea920f121c09388eb141e043402f80230042002c4189145120d0e36006800b071a10fc5238831021a287c1c38321206110fe08682ef00c2017c1b283b9143e0e1c1de8487145623ac507832100460084422914713ae06c45f490d302810e3608682ef00c2017c1b283b9143e0e1c4758a0f06420034005838d1ada291c41885ef1446243c49d8ca11a42347417982f5018a44fc1ad88731336185c2c38447087e4192487c8eb141e043450f838d1ada291c2f78a2310620e1c1de83650642017c013800d0016009418a913f10a20d6c4cd84af843228ec6c78cdf146d0e360868a1f077a121c51588eb141e0c844ec89df13ae32846908d6717d2405418a84af0bde288c418810d143e0c841c382f303be0bd40628d1d024e28cc2438a2b05de018402f8365077223ac5078a091402003400b800b227e0d6c439899b0c2e0e341188215045e421c82744af821a287c190838713b23484179848714560ef44eb8be9062a077c10790151a3a278c4588d45024e28cc2c18a09140200840068017001600944f585f107f60b1413d8f35045a40dc509865704b216ac3ac84811389121e4758a0f021a287c190800d001625642ed89eb108a278c458848714360ef41c388631bf6292c0d8891e890f003400588eb141e043450f8127146612bc7278a27121e06940d3819b02be263c30c84870792407c5254487801a002c4758a0f12b2176c4f5810d024e12bc0838e4f144e287c1908a33206a0bbc0118021027e0d7c115884513b2348468e89e3116227844d289d717d2277c6b38ca10bb2288c0c585a7062e121c18a490f821a287c19088eb141e049c25781071c9e289c006800b12b2176c4f58a33108a27646908d1d13c622c44f089a513ae2fa44ef8d6719421764511818b0b4e0bbc011802119fa0eec0d683e3033e0c5c18a8a4b027e0d7c430822b131e15dc3078617206a121e4878391090d33f6257810d143e0bec1be838519fa0f246cf8a4a99fb04344758a0f024e12bc7278a27143e0c84006800b12b2176c4f58a33108a276469082f5018a0bcc4f188b113ae2fa40c585a71412005c681831707f606c4080827b121e40044724959895e23ac50781070042008c0a0819f00be0434093914312b233f44478a4a9a07043450f832105f6003400583fd1bf60e148354cfd821a23ac5078127095e041c005800d00be00840118141228625646c885c092b323ac50784af020e043401080230282066c0cf81b1143e0c8417d800d001620e441a8a4b13d60f2443188451326278c1be88b11a111abe2e79074895f23ac507800d001612bc72789f0895f043450f84af14960f24093805f03b223ac507832105f6008c010800d0016218442f898f13ce15dc35788350bb620bc4788d0302821b4451b835b01da27144cd83170e6e07dc49d8d19189e290c49b89e48d5f1abc0868a1f095e292c1e481271466017c0ec85a711d6283c19082ef00460084006800b13d640d473e8845019a27644ef89d713c2))) (q (q (ReplayFast.packedGroup 6 0x14c52583c9024e23ac507832100be008c01089d713c62fa4458831701da04fc129c1b1121e0762046c4871456049c5198053149619640868a1f07920c84177800d001610fc23a89eb06be21144eb8c9917d23514441831510be1f2c2d5838d13ce11bc381808d1476094c2234475887e121c51581271466014c5258659021a287c1e488eb141e0c84013800d0016009442785e70bde0d6c4288a271446266c6c98475062a086451d8d8f146e112c0fb84af0f96220c4fb88af0dc512be39386d1231911d64a0893d121227dc6e985ab110628ec23787cb0e5910fe2438a2b024e28cc0298a4b0cb2043450f83c911d6283c190800d0016083c18a8941127a250c48489f713c6220c6b6885f0f96291c2d589e7109e0d6c428846f1abe089a031c10d143e014c52583c911d6283c190802300420034005843f010e06a40cf813f00c6083c112831506b6250c6b289ea80c710fc0cf88eb141e008401181a9027e021c0868a1f024e121c515805314960f24519865906420184006800b00c60b741ad825313d621144eb8c9917d2351444183150b56217c3e5870308de279c51d84478da21ca2031c43f033e23ac5078021004606a40a0813f031602240868a1f024e121c515805314960f24519865906422824500800d002e002c0468a23071a179c1ad8a271336018c3e5888313ee27e4498893d131626946a38d1d062a19947f78215119510fe0868127090e014c4758a0f00be008c010800b03b204441f58581028204fc04582b3057a018e046806314450e36511810d143e014c52583c9090e049c1c6408d890e28ac0938a3300a6292c32c810d143e0f244758a0f06420bbc010800d001600942f789eb06be211412c89d70eb232645f48d45138a220c18a87030b55018e0868a1f00a6292c1e48487024e23ac5078063094615940468a1306b60e3621f85f0811b0434177800d001608ac1af8851103e0052029c4871456049c4758a0f021a008c010800d00160e344c980531062111c23a89411212140425783e107c602340888141027e17bc1ad8851144608948a9888b0c9a15046e9919e8a03014c4758a0f0bce241a257c4af024e002c006838d1326014c4188f530a02223a257c4751282242408681270016003402984471062121c51588eb141e008c0108111028217bc5118f53111e16dc326916088eb0434093800b001a0e344c98053088e121c51588eb141e287c1908023004211d40a0813f0bce17bc1ad8a231336364c257883100be018c45d887307760f841f1864b062a0234342821911161fdc51d44af821a049c005800d071a264c0298447004623ac507802108ea04fc0a085ef06b6266c6c98a230bce289c4288a1f090e28ac1908027004a0e1445d83bb095e0c5245dc831001a002c7a9888f0f96193428085b71e462712280c2fb00c2017c03180870d0e069c325838310de1e24139447580a620c400584870a01111e418805f2289014e005800d090e28ac0938a3311d6283c0868a1f0642008c01089eb108a27844d28053088e27c4883861708ea05040d889590d4d11d6029800b001a111c4f8810d143e27ac2438321108a275c5f489e31162247c1dd8beb111e20946cc4447801600341c6810d143e049c51989eb090e28ac190884513ae2fa44f188b100a6247c4638d4513b234846508a091402005c68e88bb063216b42d78a7520e611d448b80c50b0e23b42238e1105e522ee2438a2b001600341c68993021a287c0938a3313d60c8442289d717d2278c4588053123e0eec463901513c226946a289d91a4223ac50782fb1412280402f80230042005c0768313028232dc0d881d903362f4c353837d17b20e1445d9000923f049c4758a0f021a287c190805f0046008418b80ed123e0502463c8eb141e043450f8321004600841e28f35222a0ffc076914a80a7121c51581271466003400589eb021a287c190884513c226944eb8d4517d223ac50782ef00a6289c463822b06be260c4ff83c5042a0c524ffc10d143e0c842438a2b024e28cc42289d91a42351c68e89d717d240544f089a51942002c006838d13262824500801717b240dc800889d0422327418a8319196e1a8a4c1c0230042195c5e9914f0b59231e243812700a617c45138a2b001a002c4f5810d143e0c8442289e1134a275c6a28be9071a264c50988c7078a0c54107821f130628ec67e864d1db5231e509810d143e0c842438a2b024e28cc006800b13d621144ec8d2100a6289c68e85f113ae2fa480a89e3116227844d28d45071a264c17d8061004200944638317062a03f410789cf1a12077c10e82f314760e143ac825919fa193476d89ff05c236461f0837a99fb1d6441b85ab08de33f439683e30b6d342642289d71a8a28245008017206e195c2d58c5108f6383411049cf87220bcc467c27b07f5231e243812700a617c4251810d143e0c845158a33001a002c4f58845144e275c5f4901513c226946a289df18560e344c988791412280400b83bb14ea03f41898cb70b5611bc67e89c518a2120403c89cf1a12223441188c70e0e005401380250ed61f6437c8781146e07c44674d09804e008401287cb11561cc439984d9148628dc40486fc99fb28cc0138021001a018c00588370eb213642a486a30c32263c67e86870d0a16dc04682230e5933f641b88951db6) (ReplayFast.packedGroup 6 0x9fc4f089a51a8a27646508a091402005c4cd8449058e289c2438553141e17ac51981b70b6e233446086570a06142435145b7801a002c03089eb00c621144ec8ca113ae2fa46a2810d143e02344f188b1071a0ff411a83fb04fe045c4f284af0a0228ac4cd82c70892289c24385530e82277c67480531402005c45c88dd0082033c2c586dd088a08ec108889e8aa70234031810d143e2824500801701ee06cc2cb831b0b5e14b410888c91f8a413a280c05f021a287c006800b0bb217444e681bf146512be046800d0016017c031831701de03f450785d913e9121e006800b00c227ac031884513c622c44ec8ca1011a04346438a1e846b0034005811713ca018c0868a1f011a01844f5884513c622c41c683fb058a276468c8a430a02083c11a827b133608b4370444980c2017c0298a17021a0bec01180250bca3aca13dc021004a1dac12c411780c60034005806113d621144ec8d190e7e045c13d8e27089109ee006800b00c227ac1c681170e7e018c0868a1f011a21144f188b107f6276468c827b0dc11126031810d143e0234006800b00c227ac42289e311620e341fd81170a020a8439f83fd13be359c4ec8d191412005c243816b113a249c25782cb144e08b48194117801a002c03089eb00c6023442289d717d20c5450481170a12005c031810d143e0234006800b00c227ac42289e311620e341fd827f07fa05ac44e8977124e1cfc4ef8d67054212bc1658a270466112c25c84b50d4214942a9411780c6043450f808d001a002c03089eb108a278c458838d07f609fc39f83fd13ae2fa44ef8d6700a6285c17d8023004a140424384490a0612e41198a13061a0d3c4e68117062d121e006800b00c227ac1c685010e7e043450f8063011a21144f188b107fa0fec4ef8d67090e12bc4f84501801a002c03089eb00c621144eb8be9011a0c52257ca09002e140444e892705f6008c0128053142e0c34030805f021a287c15082cb04560d8c2f084af036e28ca280c05f021a287c0de81b91466178450744af85f6008c0128053142e0c34030810d1412280400b8deb113a23244828927059608ac11983630226393c0e190871455121e006800b00c227ac0318ef6888f3284611438d80a6285c17d8023004a4132129c6ad0a4e1542046c00b001a0232030c00d001600540308a4b00a6285c17d8023004a0c3c1d2915e80c3017c17d8023004a014c50b830d109e043450f8061001a002c12983bb077a264c7a98e37111e41143ee8273034e0e0a129c00d0016094c13089f484a70034005838d138a014c50b82fb004600941868353139a0d444cd805f00c6043450f8253146617a47e78a2284a70034005838d138a014c50b82fb004600941868351133608640318353139a03dc18d893d04a50e36006800b00a6285c17d8023004a0c341a989cd06a2266c02f8851109e018c0138d8f0fc628dc1308a2b01ee049c1c68a330bbe17a45138a231b26112c223831b041e1cb424d84758cf6222a223c03d127624fc4a08ca11ace34544848587201a04742d686170a9210fe0d88de4871b018c17d8023004a014c50b830d04c228ac006800b06a6273407b81271d22094e4a9830f070a043483e8a1e824f0eec66e40b3939a03dc18d405f801a002c02f808d821a287c1de899300a6285c17d8023004a392202fc05f00c7014c50b82fb063e1a4202fc053142e043450f82fb00460034005802500c624ec49f893d128634646508c2b12a6278c4228a47061a0c3c1a88353070a266c4e683fd07f60b1c16481b3037e06e45218a3300be45bc69389c5016628dc3858127011a27c2093ca091402005c38587070a5e2f6444e844d0dbe14242c340b3804e00943ad91be811b00340058d27138a456c6cc8a2b104a11e4429876713c9018e006800b00c6254c685808d13d6014c50b82fb004600340058025061a02cc507834f1336210c3a08a3f146d02ce08680b3143d023602f831480c70c5c0768053142e043450f82fb00460084006800b004a0c3c1c283fd036205044e680f7037e27d451983a51436003400590c92309017e0298a1705f6008c006800b004a0c341a8899b0432387451d4053821a287c0298a4b0792023402f806313f622c448f4063811a23ac50780210046121c515810d143e0c840298a4b0792017c18b80ed028206c480a8f81024e28cc32c8a091402003400b800b11062184156891f131e254c4aa91a11262262c68589a5144e35b45238bd30d4e0d6c5ec899b1a8e400202fc08d00c6121c51581271466014c5258659021a287c1e488eb141e017c0118021128224f448489530b5a03b41298140811b121c51581271466014c5258659021a287c1e488eb141e0c845048a010046008400b808d071a35b452385e70bde289c511843f1276250449e8ca11a4224244d2895313ee321c2d686651fde273c44180ed01fe227409f8bd9036233d221fc12711d6283c0868a1f011a014c525806307920c8402f802300420c5c076813f036207640cd843f13f622c4681443f821a049c02f808d004623ac5078021090e28ac50f832100a6292c1e4831701da04fc0ec819b036203f418a901514660e346b68a470bde288c031865905f62824500800d002e002c431888313260ab41be8d03070a254c498898b05e619942d581df22fd0e36031810d143e)) (q (ReplayFast.packedGroup 6 0x1ec03f8d2d0cc619643608ab50c5e2ae276ecedd10891cb6411872c935b26b47234a058b262b0445f8a0503821b042d3809f013213742378f0b1f8b3f9442246c1813e026c32686590d822ae2785c09b013201ec76ec31f06662a54606c145028e02a40884a058b262b0404f809b01321d2c50284dd09be2ab4237843d181a26244848ca113c2162c42280bd063e0ccc7854c0d813e026c04c85ab0b5e193432c80ed15721b0430b8587194227644228bc3863e051476e4593813e02645e18c0d13ae35142c98f9f155216ac2378f1109b93e7e6a28dd28b2707042c94c0d8b4e210437f809f013201fc39887391f222aa25e1c659157201ec03e807f0cc62ad404d864d013e18bc3604593815e2ae432c8abd015e2ae471689d71a8a27646508d190b4e21e403f807b0d2a1ccc5e18a951fe23e7c04d8099109a374c2d68c0d155203b42c98a2a9f3f440c3718f9f0dfe169c0fb8a991ab611e45548df118c52f0e55e8e2d13ae35144ec8ca110f2169c03d807f15721a547f88fc51fce440c0898e2d13b23464399807d00f601fc36f87a110c22ad402d805d10ea36dc5e183a521213fc603e807b00fe017455685ab181a10f42358db90b0e10b430c860d15693f9e2cf8fc580fa01ec03f85711f73218455a4f9f953a3e66070859e9f23137489584de9f130b6c40c4dbb8e8607dc6dd8a649d970e947654501906e14027c3c9d717d20c6407e80f7062a06544ef8c2b19d21c1c23c82ad18a223240f588b520913e0659e8f2d166d3db60c28da30026039a7b1c30d0612060c7b143a387420e8c0354f63853201aa7a4c82706fa0e0c0c3828b00d53bde2bf868302ba183a778c51d030e01aa759c2e7226d3a467278645187a3124744c3a710e1393e439886f0752312271cca43076e21ca713c2230e4d38761ef888e9c231fe41ee888c9c1b0b6c4104df98ae245646db4cad819a37546568588939b2a54008800f1399379619083149bab06f431286a69b8f060c0724db59b5a0c5418b821901ee2b9a6d6cc211701369e2258dd49b43027404c825910a209526cfc4230b55213603e807b00fe15c42d5864f1569002e005884c9b33002c8704d93801644e2479c00b11e53636005910a99c7002c67147b380161eca603c00b180d362e0058fb8999f002c66743e980160fa26c3c00b20ad359600590429abf002c6c34d3b80164042651c00b194525ae005896a9a2f002c7f340838016020a684c00b1b41340e0058f9094db002c53640818016020201ac00b006902160058084806f002c01b4cfd80163e2201cc00b007129c60058a7099eb002c7cf4ceb8016345a66dc00b1ed9310e0058c428f7f002c3df4c3d801630f266ac00b19a932de0058f489963002c6da4ca98016369a624c00b1a75304e0058cda9817002c6c54c01801636b25f8c00b19612fbe0058d8c97c7002c6054a7580163122035c00b00d5292e0058c009487002c5f14a3f8016304a51dc0cb037e0e3408f9047116e010a51bcedf108d28ce0c3817b06fd285e8b6858892cb002c413882d105600dc01c8969142e1e845198a3f134e259451b872b138a290c2f189eb0e66005471689d91a3228ec2d1898710e528de0058965147e28cc50b882d12d221cc52184cd0b46261c0c18be3146d290e5198873147e285c4b48a430029291e28d8468948720b43e0898708d2168a4b2c00b142e25a44b2882d1466167c0c18872947f46cc50b4a3b887a1b7a51bc299105a1f24652845f0b3a168c2f2830101c928ce0058a1712d221b46da8014945717940a04a278a1a13da50bca1710dd288e1a28ef0943f371c4a94a1b82f2058a50bc871001618d44c7896918860e9c509c8691325283e4fb832d1b8d282e13a829a941318fc43749ff93fe0052500c28904e127fe00589691b1a263c1d7887122ba21944f349fb8302075a4fcc17b02c9260e1938c5e92cb34ec00a49598da220dc397495586160c3c1a88208923f002c86849178cb21a8a487c44d088a2fba483c6350ae221d479985a291db002c01b80390e621ccc4e288bb8da21f6c39442a5918e22ec0c982a491d716bc29685ac91771b8452a88ba854b3fd45ec823904fe22720c9c217054a1c1a07ac0f50b5a064c08c443f8b5a10fc08c48c783ea22ee0f58bf0909f07dc17b46dd83e20bda348c0f7023111263b384488b6f17a47e4455399d6162a243c0cb090d152636887f1095914063f6888c895f20243624487889632a48da44498bd2214a1c6c39103f20be217dc4790553193c2d542a1893a171a13dc2c903ea08e211ac9d91a32313a08bc387149d04363b580148167152426c408d8c5e21ba031c1bf023101865fb803f08e612d202fc6171efd014e32785ac804f18342a28796804b1fcc342889480471c8c2e340178552005a010c1df05e5005e15083fa801b1b346fc400b85f6282c011802500a6285c5218017146e0c3c0058a1312ca4692005c00d001600844e28017146e023403089eb00c628fc8414021802e28dc5218027004a1d1c6c74017801a002c03089eb148602340318053142e043450f8021004a21144eb89e317d222c41c683fb07fa0b1408b89e50a0228ac00b876b04f6097c107834f0165005e0868a1f00c60234006800b00c227ac02f884513c622c41c683fd022e27942808a2b13ae2fa425783fb046a) (ReplayFast.packedGroup 6 0x278468a89d91a423284526808f140e2aa42f58a9501e2032c6ed858b05f21b74222890f03ee226c0b588b70086047a360c6c10dd2027c04d86c51bae2b3438f87a1015e37c473080eb157a3b7c326884713b2275c68c8be91a8a16ac2378e130a021fb44ac820f1bf93986741871e9be31c7c6f88e83157937c66eb8acd15823b7c36086e9013e026c362864d015e37c42f085dd152a2aa419991129be32b0436086e91bae2b3438f87a1013e026c362864d015e2ab46f885eb1552374c7218dd89be3375c5668edf0d821ba404f809b0d8a193454a83331cc2211a6ebc0af0bbe2ab42e98ab10bda2a542f48aa90e3e027c04d86e90d8a19347868c3b157a112c3d083f91cce1b9238fc6e910dd092e397872504961de2374c62f1d4510d65f48c2481eb03d455686e9157a37c4554844b086a2b3402e8fe70e3e39e40e08dd71092276468c8f7e9be31c7c6f88ac100ba1ba407a8fe7013e026426f871309ad1c7e6f88ac10da21ba455e83f900ba03d47f38aad086a2b3404f809d013235ac5548f971ca21cc426c8ac90e3e207a6f8c6e9157a10d456687331be221044ec8d1903823ac45644df18dd22af421a8acd0e6603d455681c11082276468c8df1155240967128dd8a0230cfc87b4df1886a2b3407a86e9157a1ccc42089df185601747f3809f0132137c26b846f0e1608646f88a989f2f1ba40e08e249d6321bc3d087ab1c270fe43704dd7886a03ac566478b84fe0fea07acdd715623ac456486e9157a10d4566805d01ea3b743c5809f013213742498ac10e6611bc21e8f97136e346470986de9f2f1ba455e8435159a1ccc04f809d0e0a1f2c40f4eb190521ba40e0878b0b3e017407a8edd086a2b343988ac90ed62a647cb8c2713be210c19e83471d622a727cbc0f5087a1ba455e81c11efd375e3c580f5087a10d456686e9157a07042c98ad11dbe21bc3d08dd68f171ba407a843d086a2b3455e878b158a0fe4772885f1dbe2b42772c841120f30d4371478b886a2b3402e86e901ea3b742e585dd099a10f455e81c11052027c04e807d00f601fc3688ac11c5a1ccc4ec8d190dbe1e847728ad10d2a21845648ab52022206a07ac6e903822af4414809f013201fc2d1859d0b221b4436a80f50f161364454d0b109411e2e483878b0dd2070441485a3157a16742c886d512d2035421a807f015217dc4548f971dcb386456449078dd22af421a8acd105207042ce85a30b221b445608e2d13ae351436a896901aa2a542ee85c915523b9455840f58dd22af40e088290b4616742c886d1086a03d42ee876f0cc31eac43740f580f601f403f878b156a1ba40e088290b462af42ce85910daa25a406d907901aa2a5421a8acd067e02f43688ac11c5a276469086dd13c234544eb8d4513be30ac05480a10e6629340478a071572241c4548ab101ea193c2d58c511592386433087d515a1241e3c586e9157a070441485a30b3a1644368843500f601fc7cb868f1c3242c43b7478b8dd2070441485a3157a16742c886d512d2035454a8435159a01fc03e807b01b641e419f86d1158238b44ec8d210156184c3c589069da718d475146e98dd22b2404f809d0f762082374c435159a1b2c560809f013a1cc4374884113be30ac564875d155221bc1bc84791da61c1278ac1610701388e2258aa891531b543688829104622a2330c829104629340478a070e0a1c1c23785c7156211e4330847f155203d43b58ff51531381e11482549bef435c4204def81aa17da6f0c1691b87431c2a8472192ee154221acac9086a3c0455e4435886a2b2478a87211b9a2ac45628ac904c237da390cac9013e02746f08ac90e4216643c2c80710dd1c8621a8ac91e2a027c04e872115621e146e64bc3813e02745e147219592027c04e87210f0b1e145e1c7ab10351e16564809f013a1e1441047218e422b2404f809d00fa01fc1308e228e432b24368874f1c0d10d636c8f1500ba10d42f18aa91dba1cd43908ac0886b1cc436c8f15013e026402e8fe70e422b0439a8aa90bae10d2390cac90db23c544118e8f0e421c7c6e18bc3153110d66f7843509b140463c8860c9fe30e1417c4fe7885e11aa7f2c1610c253c565648f1515a2391e2cc886f0f56391a78ac82310a61cc42cc882900ba2b24693875b0ece2b0455e8aa91dba1674556844b10de09843d0880715621b7c44589a90c9a3e7a785c0bd023d3b76217846894a334b4560826115623c0455e8a511b99390e68c89889b4310bc5234d2d8fc63a3a5e1c05b094a08346d04a05986a3762360cab10cee436a05ac0b50221164e2c98ac11786240c6968bc30e621b045028aa9157a070442089d91a3232847214d2d8b2634b45604bc38b262b045e18d2d8da2391a5e1ca0515521b040768bc3108a27646508d191a5a2af40e0873f1c87390c5568abd00fa01ec03f805d10c2218c42f8ab515422b142b8859d087a11a436f842b0f42184c3ce837310e9390e076809b0132112c7214e5f8ae6418a696ce830d8203b45e1884513b23484650807d00f601fc37a86f7087a079c69690791dba2ab478580bd0b36397a785c07d00f601fc8558fb89dbb026c04c858b017a032c78a4d2d8dea10f4076809b013234b45568e438b1602f40a08e429a5b11744b480db21563a8a5e1c09b01322f0a360c5a70136026403d8edd00fa)))) (q (q (ReplayFast.packedGroup 6 0xc841dc836b041a1a7c54c8a4f158234b428087c88d3f03040478a95013a026403e835b0e3e097a1cbd18f072d137e2f2859e81832b344978ad11dbe03021fcc57712ad030656680c115910706650858683770d3c2f280e11eb503060608ac1125e2b4463087511552027404f87e3103a1e843a98a991c321b640e081bb13b2346436f8dd90dc210f455683f90b3a20b450341bb837635245528343109106ee03e807b00fe396c83c40c1925e2b4470c86d90382027c04c884113b2277c68c8c2b01822aa443787a10dbe1b8421e83f909ae137c237876b1c0103064978ad11c3221044eb8d4513b2346436c81c110de1e8436f8dd9087a2ab45f9884d0ade11e4558408f8182309c4ef808f158206ec56687331ba106ee4978ad10db2070406089b3197a023c560807d00f601fc43788730f420e140dd8ac91c321a7c83c82f3149e0fe454c876918b91a7e4978ad10d3e2a9456482610db2070443981bb106203044d48be9011e044c1d284a515422a641de8db48d3f24bc56886d9038221bc43981bb070a1e840478ac100fa01ec03f83af20f2293c54c8357068107ae1fe840105460b2a060c0c11592023c560892f15a21b640578ab900fa01ec03f81c11c3221bc3d081eb15521cd436f843d17e615bc2b88ab1156a1a3c32791990f963c8a0f5c92f15a21b640e0886f0f42386456081eb07f2178c56687330dc107ae0f5892f15a21b640e0886f0f422b0404f809918ba137c6318acd087a3c3c36f41eb8db207044978ad11c3235cc43787a1013e026403f87310dc21b7c1fc843d1152135a060c6d9038202bc55c8aad159224bc568808f15821a7c56683330e66211c4f08d1513be30ac70c8ac50f46027c04c88bf1552389437086df07f210f422284df09ae1dac2378a990e163aa452a81eb045e2a74060811f1a92386a45fcaad15921a7c8128acc8d3f24bc5688e19140629443d08c5d0e621d9c71186de868320c471941bb90620c7c42a81bb154a0d046ee41bb80fa01ec03f83af064a41e2047c69f155222fc0dd808f0d3e2aa44978ad1106e044c36c8de7015e03d404f809900ba1c944ee848d0bea11ac26f4d738ae611545f9408f83762b3434f8aa9011e398472391931cc221120ddc92f03762b4234fc69f15912fce2ce8f830b452f6e70186e08d3f24bc5688d2d159a1f8c41b80f5013e027403e881f0ea62a6434f91ae940f24bc56880af00f601fc503856f0ae229363479198940f1b640e0892f15a229342ce469f88de00f41a38a07015e2ae404786d9038224bc568884713be275c4f08ce91ace351468a823b096e12d40fb869f087a112c54e8ab1155a15bc24b859d17e6293660b83f8940f24bc568873f159a06ee6968ac8811f24bc568883701ea083c04787311bce1c9a047c92f15a239840578ab91ae62aa4107883701ea027c04e8e670e5e1c9c2378ac90ea61d3c54c8acd0422085401e884713be27846b38d15096e12d42a6854f0882023c08e81bb0f422072047ca4d011e281c07980ef17b506ee0578ab9108e276468c8a4d011e281c0da81bb17b2295444e469f81ee3e6c34f811c909b02bc55c856f109a2ac2739c1df0dc1399e4978de715a135ce07a892f15a2083c6b98ac89cc30cac1978333154a2a646708acc9ae720dc3f18d729c8f03b407b8c7f156124be4318aa1125e2a941cf86d9038221ca709c5072329246e18c891b0475381e00980e49bfb11347844df184fe0a142004dd78a12140c3564d5b84fa0b2a1fac3f50471267645b804092db186435349698686443a497c96915320ca44b68c89158224bc566910f13ae32644ce4c8986521cdc10c8707185326fc4a18f40925f2b244978e8e92db25b456087cb1dea2b34564896915320ca43a086d9038201f403d807f185241e40fb91832132260a614c86310be2a8456283a517871eac43a496d9e322b224b4c09f013a2b244b687cb12d22b343b4881e92d325b43e58ac9015e2ae4196884513ae2fa46a289690cb2217c2d58f41158a1c0c5e18753158125a603d807d00fe2b244b687cb065a21144eb8861156a2fa44ec8d21156230a456087cd158a15dc03d807d00fe218455a83c910f20fbc1f580f50f561e5c3cc84f51912218c18b8aa101da33bc4b4907905d602ec799837c991301f402d896902c209c261dc431093930a607a883b0ea645924b6c96d159a0cb4644899d879201f403d80af15721b6403f888310be218c430864d0cb22b145508ab503822ac42bb860d0c1e13d40b0896892db391c564471f8eae381a0a2c09b013201640a38145015203a218dc32d06351ba623c8d5b12d919a6453899d0cd11b9e298905e8d8315fc61440f189ea1832057c6e9013e026c04c80af0d8a193438f87a11bae2b34078831f06662a542ea85eb0bc22ac45548aad15921eec3d58abd07f23e0c225873f027e1b9c0768e73135103c66eb8acd0e3e1e840578e61157a03c455885c90ba22ab4554844b0e7e211c4ec8d19187503c637486c110e62b440788a9d02d70e9479d40f19bae2b3455e871f0f4202bc64280f1155a1774554873f108e276468c816b0dc103c66eb8acd013e026c37486c50c9a02bc6a280f1108e1cfc74a40f19bae2b3404f809b0dd21b1432680af1a8a16b443983850e3e1e844ec8d1901e2112c39f8c3b8dce05ae61d83f881e3) (q (ReplayFast.packedGroup 6 0x11dc2a684b687e30c8c10c873703ee1b8c4d489b318a62fa44908cbd0e0e1c2c18a8319032608e417982f70a5e065413e83f102da23244a34e01904e20ac3958a91184b0afc112463d80b218f4320806a982318cc30948858cb23bca128c0591c06185c70588850f621eac4368a430f7205ec0c2864518220b9c7008cf707020c3c18f878d0f120ae40f3820912aa0d241a7824304a2309471ccbbf1c6721845c94c25877613943d587b10f420f8c6e58c25178e20dc3934c259c6620e461286e117562d245c68ae516fe193c4544e3391162a943268c250dc22eac5a48d5315c9372e02c800f00224572612cc2713be26a45f48847170e30945764c119c0622143d58e0b1c31221602c8c111c06382c30b8871076a23cc1d28c430a1e3ea45958b3d110a388c41186d5111e22344c9864d0a8a1fd40078dcb0d1602f40698b2d0b1239d456b4e238f3a1e5c15d8270910b01646088871074a380c7058fa9167a0ed4479850f1109386e02c800f0022264a608c0591c06382c1b28fb51c360ed4479886d0a1e3044442c8851c453886710879a910b208c442879698233ed46088fb506ca1f7470c4e2b877a38961968ee69c4738643ee879b111a388615c82709c37380c705836510e21eac70ccb3910d22e4a705c0590c7218ec4798c069c07016471c886e9c0301641d28c0710e606141854d6580b235926f3c0590f76346c6674ddd80b2118c83386f50df229e428e829700d5374641888569b9b086439e870a9b9720ac41481ab212936d629d843109ed369e278827282a70164276806b0c62054c3074c6f8eb231ba6d0c7f911292ae60d18ab89ae706b46b94d8d8e8e1c9a6bac74b0e4d35ce0d2860e9a8f123c2de4a038ed6280a2fac0450be934ee3b58820859b0b3440e4d3385b2107a696c1ad0d8934a602c8819102e0b642b08c3d17e221da084c109010133d6299907e98c703dc56a431d87a20c72630c5670d7d31467dd8b0c93b7112c4ed4c3b8f9a322260cc4f509352fce2258dca95a3143c27c4acd8c9e1a8a564c3211bd12b1659981f715e52b060d483e4957b1854306817b02c52ae60588162946f01644478a3711152ac639a8b62955b01640078d8c955314cc285856880c7032c19b8062954b1a24550c7f311152a763fa888c95330b043ff4a95864203dc06581bf184a38bc08c443f81ee032c1928c25127625046508d151212162430b843e94a330646124a4d89b61374289846a946f06a45f24a07808a097a501c04504b926be15f88b380b234ea3fec33b11651ed63d287b48e3f208c38f472d80b205dc03547298e5a1ca23fdc7fb01161ff2459c7431165231e00e88c6921f007448749ad86523f3a4acc03118a1255e0178ff4925f0c9473549038ae63e8a45fca391fed22a61a28d28822f0cd408b4859866a351a426c7bd2201109639b8a548013109400448078a8a3e3a38fc82919e91bb641c8d328d3f00c488b4599906621622cac7ed12b1164e2e490d484cb20c41324591856e09c21bcc53b18750d063768da0860302c488c416b80b2003c00889c481eb0164007801113dd03ae6ba80af80b2003c0088a70813f01644d7409d873e21ca02cc0591592027c04e8301104101fe05e830a80f70f24610405980b22af403d8f11155101f619082f280f72b241808341087a016455e8f01159a01ec568886f1c56185c7698f09155901ee02c8abd15923c0418084a300f601f40b5887480fb2b3405783791da6169c2c8407b80b22af45648f01159a166442089d717d203ac552807d00f601fc83c80f50ebe1d1c54c8ac1079208646f240f580b22af45648f01159a166418080f50dee079c34f80eb154a016455e8ac91e022b3419c85991082276469080af06020d0425185a70b2617c42ca8e5d05e51a7e1bc8875070a260a2ccc059157a2b247808acd0e7226b456045918be2164a1b5c1b71c1503ae1b58a0306d603ac54e83af10e103ae56682ef01d60dac5648059157a027c04e807d00fe2074410875f0e8e3eec4028aa1073e31e2075c341087a03ac2c8836b10dd164630b8ed3146e3c1c55643418682016455e80f50dea0dae1808ac88683016455e83411d022b321a0c059157a240c564834115622b0423c873100b22af43af8a990662212410c89ba86832b242d3837910de0c0602c87bb157905164a18dfe8183032c19282f4816b0c9473d409b8452097204cc0e1011f0d3c186405d906e20ba02dc8311f6d01664978ad1018220c40478a951592386402c8ec31ac629445564059818224bc5688ac904c22ac46968ac11c32016441880f5105e023c54a809b013201ec02e805b15321cdc6e680b502810176060892f15a22b241308e190b3221bc02c883101ea20bc057807b00fe164473b88530ae2201c526405b925e2b440608831011e2a541ad8e3280b303042cc805900b60c0471f8059125e2b440608831011e2a546b1805900b60c0c34f8a99017a023c54a80c11d862ab42f78aa90e86369a02dc08f152a030402c835305d2026c04c807b027e051c2ed811080b324bc56880c1106216640478a9500fa01ec03f907910de21cc3d0838500b22a947db8359155a051442a85ef0e622aa4225805b06822a6202dc32303ee38848024059818216644978ad110e60e1443787a100fe01f403d90790db2016c02c805d07de) (ReplayFast.packedGroup 6 0x47f626585130ac947365b091cd175d46be3ab8833235d47ee00890d0a3f334744e451f797920c845a851f58d0a18348f9c57d0afe0212203c4070d9147c68f8886310be2cda8f8cb3d10ce2eea8eec0ab23b947be2be857f010547b6265851308d947065908bb1160e2d8c57591c1170916d62da849aa3d741ac42151e9977e479e42f8bb6a3cb2c2c4b48b52a3c73eec8e38b3aa3c30b0415c8798a3bf06b40d28610a3bb05dc0b151db9f762ce28ecc4cd0b3d475e2a98840a3ab2dd48e9cb39169e2c845cf903f15d547462bb8f04a39f133425f85bca39b374c5c151cb8d0a18428e4cb1f03ee2c128e3cfab108547161a59136a37f3eb442451bb90be2ee28dad1b5164946de42f8ba6a36b2f045858bad236707dc7725197a32e2dfa8d5cb9b0cb22e028d3cbbf170a19645cf51a58f9a3c828d1c5ab1fbb3f745d851a1970e19645d0519f960e2ea45de8d851641465e32c8b98a31f20f4417518d86120c3c1a780e6a30f0dbc43a4d31906e34c28c2c3a900d545f626491778a26119a8bac83b0b8545be6018314981309b413788230aee019c2768c0922da1e5c28e861302be05848884c0989da09b42bb867f22de302483f516f89da09b42bb8ce70cfe150c0b0907f010a146421d516d80d613b46815165834602c4088516183ee0cd411d49b58e6626d438340f18afa03c2871c20306920c42600d0e31801347e19f8d1e836b06d435381970239457e10b915d8fa21c1a7c3c2db0ea60972724c2e71c9131b610c89df18561c1c29789d717d23e1c18c8315055a120c0ca8c6c9bf315c46fc8d050c2532ce2d180bd1965456e31a85711b0e21bc3d88ce302f2060c6fc86131a0a168a845c06b0756422a8acc519075544ae2ee912aa2ab1fb444a515390560c328a7c6cb0e4a1cbc3a68224a29b1b443f689dca29710f477e51459d5e173c7cc513f83fe0c4289ec1bd037e3cfa89dc0e10d5d44e6365874d0e4d432624990c8a26b36e426c512b8d961d2c6ee512190de21cc1d98ce2a2331fac4464d478b96351a53cc92b03d503962d08a7901c93e0e3ac87f71f053b1e3f18ec6a22f125c01c511180220052885c9af0e553ab675689d8a20f125c397510397e221da880c2b310394166007801113d10b2614082c9047d06e60dc9058a1ef15ec2bc89e8a1c3207c40b829305b9436e48888c0a1af13d471150d5892e12640078038a1a7004400789f48e273dfc05787131052171a868c00f0029433e45a804285c3097412d828f05c1432e3698034a1931d6439445358a6a126a72dc04b0be2050a0a9c67302a536963998e5a85bf147416f841b082e06041ac806b051a0dfc1bd8da503360bac317816485bf1474149806b14660abc16f87ab04e5431e1ab841708320b540c0806aa16f09c43cd5099993a433a84ad1ab1081422e06e830a8b8b0e946a7830b01ba31222dfc5bf0b890eae1d683ab00d5421e30c8e7ca0ff41fc30750838ae236dc83fc60d02b213b4035507d8afa15fc4e24d619ac2358c2f78772a0f720d42e68efe9e8f0e9c7a350758c7e21ca835c333065a2b62832c6c922421afa82fc86710ca2cba822ccb1208a417a831c5e30ece317282fc87110de415e32388f2a0930ebc413830910e2352414b851d0f91411e439886f208b1f044794fd38e4e3f4c3955043808e135a757c56f0ae22dec7578869165940ce412888ca0631fe44465029870206940b2439d873a0e6c035502590ea40161d48ff7874e01aa7fac87310de0ea46714eaf9d5e3f3e7278cb1074e310a757c56f1709233e1848eaf061d1e2e142878a85030a044674fb78fbe1f840074fa39f461b544cd4fa38f2e1e7415d87df1cf13e6e06a84de9de32e8430c8b9480b301647784f4980b23d22748c0591d21393e02c8e4e923f016448f400b80b2002a6ccc0591b31364e02c8d9291e701644794ce380b2338a3d9c0590f65301e02c8c069b1701646c54ccf80b2333a1f4c05907d1361e02c8d869273016449c4d5f80b2357a651c059194525ae02c896a9a2f016468b4d0380b2340a007c059001d004602c801099b7016466d47bf80b21efa61ec0591879335602c8cd4996f016465b498780b2261a658c059196132a602c8ca8989301646244c1380b2304a605c0591815300602c8c009b5301646d44bf180b22fc25f7c05917dd2f8e02c8be2988301646204a7580b229d2023c059008d012602c804897cb01645f2406b80b201aa525c0591495290e02c8a42947f016451f49f987020dec0d289f89f2f0bcc17b86e302da141c4604f8f8e6607e4370828505e53e0e24887289eff0164459800f002200e43944f638e661b7a7a6c7ab0f353cee02c86370c6601aa799c5730aea00d2791c0e102fe060489b882d0b3d3c6614a820c9e230cdc8884f0f80b223cc4388f0d852e0c3a780c059002227aa74ec0590d0a1a1c74e4ef590b22272621c05918853b7e02c8203224a1be428d8f629da72efc1e48b4e9d871b0c36385150acd3ac602c867719f23be41f18be51e0a17142bd810a874701641d14ea385320a5c1884e9591b624126e1c6a3216a370a747c05914861e62741c5bd0b8e17640854e8180b215f40358be309d2183273cc0590022266a73bc05911e639d63dd8d1a9cd714fc733c5770c2a0fe43068e6182f62ae2723c0a90215251e0d68f4c88ef))) (q (q (ReplayFast.packedGroup 6 0x18045fa93191c464c6e1458870a63309b45f153038c6a21ba7a4c86f0c0617fc28c8617099610f4398858d1e92490431a930305d627c478489eaa62f46bc3b953158cfe1a0c00852618b9a4982989c2e7105d4c465ba8b85125e2baa987cb61160a2c7c5b9848715d13e16169841a9eaf3d5c7c25031906e40c2939d27316654c3658981f715f13fde43a84591fed4c2e58f8b73169a2e740318ae8a51720dc945530987460dea161c3c916a1089e11382c2a60f0cb41988af4a60b14dc2a2881ca6071bac4175301906238da97fcb83125e2ba2374c6e917051e56415860b0f294bf61b9879ca5f711848024ea7a37e276468c885f174e2c7c7538b04a5f30f245a652f7874e21d297ac2eb105d4bce3608014a5e32ee45d38b1f25d22c12977c5410a8a1cba976c82725cd4bae5678a8f175a2c2c1f88b24935b2ed45858b6717122d4c4d68aeea36727ac4ea89a72366266a974c1f713054b9e041808501024852937d26f1081283674880148dd32d845d786e9141904ee187813b06114b963a88014a5c7057c3398610a5c347bc13952df8f2e4a5c40152dd9fca005296dca5f153e2ccc57983f116693a7e0458e9e9d7302248ee4027a52e009c75c458d8b1a24e443788710a3236745f182950dd6429a96ccba516062d2c5328b1ca5af24b496acbe9135549a60fb8dbca49f0c3c184835301cd1636934886f0c6a368c3ae87650e961bc421e8731177a302c5f186350c2e4b4c92388410b1a3eb47848b7115f24a7c842458d876a493c05e89d913ae32845f4858d16e226ac57c524fa49e0c3a969cf09168126ae10c89aaa49f0c44174831f249d3e067dd8f81238d4b4630881630afe1832967c54109394b361938b20816302c401a4f81992a3e02662c577198946868d08bc0a597068c2e352c990c62caa963c6730c22066c362402789e6009a962cb310cb22cb2961cb2506722d4a960ce1b10c64162797c1791e5d4afe59c92bd90ce2eda95dc60f0c261a14682526f93be30ac93752b99702165c57352b7970a2bac7ee8e08a56b057430752b3801e055c946806aa563320450a4f5782f23d5a957c35f027d4ab623c8dcca5572cb45a183bd1b594aa65b88b691ba62d5275ecb711d7a2be2953c0cb23ad436e7de8ab683f7436c0fd52a5877a2d3a951d1d702de3c2287ad0f51085318e6318b14a54302a401a529f877a2d0294ecb430b2e2b6294dc86715d14a661a4830ca52f1e5c15d879ca52b218c599529390c62cd2948c7f51f494a3e515814306aa0762946c7f504d61e628aac83722a94a2e3fc82230e5d4a260ff8308a4eb49d46fc927d0b3d4a1e29f8d04886b3eec21a928587922c9a0aec15d01014a0e306927d0c254a065948b2d1ba62cd293fcdf9215649f60d391dc94d3218c59d4967828e29a44b38142a4f72ccc90386e2a4f342ec23485190c1949de0078162a4eb18348ec80891a0949ce1de8b48a4e33cac1f5526f97622d8c5148b84a4db2ec43e68bb68997132c935c86f1d122f8a4fec9fd010949862b8907b106a49842e1526990de490628c9240a4cf20ec2de526584da1e72931cc3b16a1498633f8aaca48720ac92151d18d024742910c2e72441497e0d48aac9ebf3c247af525d97c60e9c6c34bd78e622f5a92dcf0913e149667dd8f3996622bcc59e8b0d16522cd45968ad70432196479c5257835a0fb292ac6010f2e151440152539f76386a928c30906220ba407352378afa48da927cce513e149361989084a47320bc1748080a46f004c27a9236910f2e8c5bc8b2516a645cc57744cb910e493426551e38c6201aa880c1ad107619fc04f801105821cba443c4cb23c6117422b8429247206b4437864d0dd6185c21e86810ce222244438685013e00448fe872f22022dd45c2858712f6468e6a291a2a49b302c1f3524b904e0ba467e523990de478c009857d24713c5e5bb8b0915da2c8c065833b1e2d49260c28187061d48d60449234a3c721bc31a84cb0de21bac43787311b461d748f152479e122caa919c40b0d8d489e4318b78a3c714648538bd78c2e10f4403cbbd1e122dd2265c86f2466489c0d68601243e132c5eb85450021132e919886f244e180490f81ad100e3cec28c84690996478c1f681ad248b1a1486851e3835a0fb40d6888921f20f92403c5191b3a3f9c4038010886b3eec8f18b2d15ae2cec4eb83330869489e4378635244d490e05d8080a48318d4235523f87560c2a880c2c1220148f62df8ab90c2948ce4378635246548ee0a0835ca47310ac91bd2230c2948ce43785191b7236747f380130afa488c9198614a46b022c1f65233a3e215f40098887246321c4917c8f31e3548b65b78f09175548ae4d88c271956277c42092298b0e2dda913cdb91b3a004c91192258afa1852911c17b034a058a910c3a3061d47662b8860d0c1e42ec8ee91d8a43f0b047d28e20a43b1b0490dd2090c193f962bf8fe49d6b0ba475a497197822d9c5858b25176a2e24577847912e2347a506cb61160a2ebc5c18a0d15d148669078bbea42f171c2de85db06013e0659a8f8115e5485640080aea42714342158466a4232cec84bc863178136b66d68afa941b11e484b400180022832907c863167148367dd8b3ca417217c5a652099a0a10ac0425207958a2c32902c3271649480e25f92018852126a8ffc34f0615) (ReplayFast.packedGroup 6 0x40ec8228f5e82831cc421e8e8d02813d7e5828baf174e28f45418ac305de2dcc42089d913ae27844f18d19193226944588ff117de2e745a6834310c6375497c88830fa61f547af888120313d7e22686231ebd406644e839720322f62834c289041140ee42f8b05175e22b45d38a3d15062b0c7cb877509461cc442089df13c2278c6748c2b184e32ac4588ff117de2e745a6865d0cbe0d0c8228b7304fe21ec38390bf042e030c440c78b084909fe1a1865f0cba22041e590bf1ffe233421281f504fe0a1445c823f14ba01027ffc65f0185084e003821309061c2a7f8c62f208d3e5e456873110be2b0c5418a3d174e2ebc58f8b051b0a07dc19e87a1108609d44ec8d191a421b8c7f8850716e6064c5a683cd04ee3ffc5f18b3713870e7c43b43cd867a1e9c4e388c5019a0bda0c9c1f7067a210c4ec8d190dc6361428389df185633a40c989e3116234847cb87d313860f343c591f893870cf446489c31f1e1e9a7cbc1f7067a210c4ec8d190dc611144ef8c2b1a42361485f88591f2e41a417b4ff18c6a466c43a80bd1fe10be6066839305f130fe8cd85e521211f3659a87cd166d22b6456903b115a30fc5df531781b6466a61fc8ad17821eec92e8c3e9f033e0498b4c3f976a1d7c5858b53167a0d0c3988c3f10914c5e1028be321193e0614a87b10d9a23cc2768e22915b22b47c0920ea5ab022433984369f03497445687b123cd22b68fa87bb24ba22b47c086cd0df608145f18e23211a13b44794f818f764b52456c7bb24ba1d7c8fa8731115a1eec36686fb10de361c14a8be2915b3e0445653098f760232981c0dd06214b7e2e384c50b81478e2b880e323c547d63778140915b2ecc5dc8b0916462cec1918f2d04320f44456439b87360a341bd42c385862f02378c6f123e94abe3428c36a4c70ddc2778614a47b1fa440e522f9c7a05aa916ca590f3130a610c8c291e593c561758f14a457353c1028be2a3fb217c4f351e39e76168a8e3c48b0875422e2be860f0c1a0564274806a9f0b09d437d44d18d8a13443614f3d8696422a780c00f1e0112b63f084ac9e7318b48f14f1786f2171a150c011155a0a82733c4f30fbe1e5a5ebc3d71f092ae62ce85a301c217da41ecf2d13cd1bc627780848dd713bc00845ff99ee0e0415c8272899727144f5924d133511ae3ab87550e92200498b4275828209d443785190c6a36f2166c57d0022057c30a427590de18d40a085190c2e10f4398827508da1d44403427590de18d40a0874717ae21ba0a0c2cd099605045ff846a82834c0c0a0886f0a32185c21e873104ea201a2c6cf0916e109d6236843d0e621dac005827488d74c0c0a0886f0a3211ac9358be3247a47c2171ca8b15962ecc58483f1175509d69158275245a3c2498686e284eb2ecc5848bab1e7a2c8a0a0c2cd099620f45ff886f0c5e4c0c92e858d08ae0b342be8429107a18ec21586151572282c28c85ff1abe1d8c0098163010e0b8c0cd808917c61bc437592df04ea0a6c47980e9241a48bc025884b0282218c79c4a0b906a171a41ed25d0b1a10a4215857d00264c0c166886f0c2e132c21e87310c7618bc30a8ab902c6066c41e8e671816201c22b85f1002610f4398875f10e2012c448800b070a1f2c07481411e2e471c4ef8c2b24c63c248fe8b70907b49742c68a0b002615f441e523da6362fd241ec6eb001620f2505c86f0a321bac378925d0b1a10ac22b8be3002618ec2be82cd0c2a058c04480871416066c55c862f08524c0c2e3923d104e17e498480e9255d282e5f78bf10eee4b7c16a8a0aa55f4abc3af92df23e14c661e8912ea55f012c957530991e604ea931cafb1c7a2e02303c82d0c0e0a9a92dd25b1e011af635e841aa453086457c51fda3fa26dc6158ca113be46fc91451fd94522d947848b54a3b74884173828926113f9e01c80350b7d3a9e30a82a705d648226dec7490eaa11b22ffc75b0ece11b225fc28b0f390b36166886f0c0618042ff8519099647f46de88350d0219fc341930323b6133425f87610eaa170c7f38ea71559476e9818dbd0d0619fc34082cd23fa21bc30186010a32132c23684670dd61d240088ea7a5be3a9c5f14dbda3fa0b34437864d0a32185c265843d0e6236f44188be30c6a002c438888d074e1f2c2c68f4923b611b43b69255960e2dd45d492691641476e3b08731170a2ec47ee8f20a393115400a4dbda3fa0b3443786030a32185c265843d0e622f8c317863524c63a7c217931908da1db43aa9255239209d46af82e323b623cc14d81e7177e46dc6de8b74a3931cc41b28cef17624bac8db8b7510be47246de531990de18bc5f19263085e3a7c8fe82cd0e92495496ad1f124bb4974437526390de180c265858d054e0bac68451fd859a21bc28c875b0ece18d42364f498d0a1a1c8188010859b21bc98182cd17ad1ba65d5926316110b3698c82cd099621bc3018be31e921ba498a8ea792e247c261fd2d513ad25c61d38c3e8dd30b34437862f0c762f8c98193191e92180c28c84cb0dd10b36437862f17c63d24342868723fa00443f582cc8dd310f439886e908da1d443b591f106ca0e9c67b91b517de3a9c8db8a8b15962ecc58483f116451ba6009864d087a1cc422b875f0e8e2fbc2f8914323e2012c1d38cf701d20d7c0a3897110be1ba241ec83d1e354c667a4842f10de)) (q (ReplayFast.packedGroup 6 0x37643368283178529a624188ad236e120c53491f09cf34a9c01f4bc3973a3fbc3d38447138e18944624a698e6222b40c9876b09062f0c534857107d129a63b5873113d63a44420885f13b234646a18ac3173a2dcc6b58dd9050629a4312862313912f0e30b8635108246dc534c9d9194227ac42f8c2316e527ae42f8b608dd31114951448389061ba453487ab20fa21ba374c48314d21eac2568e7917c61b044f54483832622b424186e9252a1eac13a907d1786019c03484ed1f2e3f9440689a70daa45b283ecbe30c02180c30246e98ed61cc4374866093eb308c6ec8c4f0c4a430a374c7ab0c2e2f8c31a86010c0621044ec8ca1232e18161d3826d24ca20ac1c04483a18a064c3b588ad0e62120c5d28b5d1082275c6a28dd323562dfa241c605252641f424146058e621dac86b86050ef640ec42089d913ae278468c8d45134a350c86d8863223a1ba45948b2b089637646b58fef23091ba63b590d701e21ba4360857713ea374c4f246059082276465086170c0a465e4318d7ea18b4314330864d17c629a473cc7ab095a39e2862c8ad032643148e3903b232d471e32691ab8aee47e494a51a1870e0ce41fd50c58c9a431486bc7ab04ea15c431a8db70c1a21d4078919b09da1cb40ae83a723b94316398876b0f5609d486290d7207646aa86bc7311082277c6158d6713b2328468c877b0ed6350c81d90d7210621ec88e8a2916d2112c6b58dd91f66461695190c2a1af2d5c32c8b5a8c0b2f8c3d586050dd1431632687ab0aee431431a8db70c1a16748cd84ed0b9e375c84850c58c9a21044ec8ca11a3215dc3bd8d430dd2218c5948b2b153e112c6b58c231bb24a8c28490c385062722374c7ab095a42fc1d382d704da1ba478a89f0a10b218c5865083812e02445578479096d3d7e2b8859c9e8f07fc8c64e8d810a13e2733c6d521ad370e2258b40987700fc25c4bab86aa074c20f408f81a6023a508c17f0d8912b636a84f51cce12b416646059052181493246e985363c540f38d6b13c90b0e479887283270b0c3d58193115a2c245d586e917de2d42374cc3b17650f366ea82e38d46227429289770d510b0e5f788ad03262ecc16186e917710b0e13a8193115a1dd47a382c30c6a21d48cd818310c601ac1d38b3a85872fbc0c98a69032622b43ba82751e8e28445918365079a128c81d8ba1161243145d581f716a22ddc5d98acb148a0b0c17182191912379422687d31276250469089a505ee21642c28dc2942323cc6eb8be304da2fd450843cd8c9a40ec8d0857704ea0f3453490bf1cf30e9c1368a10987730ec5dc4de180ae22744bc8de09caf1f4c24087049bc32f642a88e5698d7154435146a997b215440db86a894233c544f544359e76420a1e6c6d509ea471a0c9c8ad0eea3a340c983cd0ae21cc431a8c130f5609d443a8dd70b3a42c48cd85e5030601ac1d384348c672c346c28af2879b1eb4276855f08be18cc28f41f5812602541ff41939d1a1dec456873103262afc51c8b03174a2dc481d8b9b108227646508d211f66094458e81f7067a361462582850799064e0fa88ad1d1a1dd425187310f5609d47a38193146a2aec5b7903b1732218c5998a11178740145e14a11908227844d289df1856276465086171e121a8c27f8de1042d141e7dd8b3283271cc481d819315f22bfc42089d919423ecc1288af10a0e2fbc57a4881801e39e2283c84113c226944ec8d211a322a5c52b8a110f561dec6ea83391f1e23144e387a71ec61b8448780c5206a430c17a4193a0761eac13a8f470ef6128c3988193155628941288b13261a31ac6c2834312d2276468c8d2105e6216483883930a0e27220c9d11d0f561dec42089d913be278468c8ca11a4230ac4d28d431f66436c0c988810c2e085c3518de18fa6149438248819bae440c6a18fad161e3e3c0fb83cd1b09085e30b8be30b121a9c35182771bc1064e42089df1856085c98f89d919423ecc68c8d4313c226943bd8343032637541e488809e8f1eac276855f0c72147a4e2c9c51e8e46126ebc8f310e922064eb8c9910c6278c458888311021f4c80c43a387460b9c4e2c37d06f6056499041f5915a3a343ba864d263a40ec0fa91ab0aee4a4c241c7ab217e09b41d38bf51e2a27120fac64d207607d457f865915f615dc241886315e5120e3d590bf04da0e9c5fa8f15133507d63988331108607d42418c6b97de2d02241c3c921090f0e7a390be84ff27844d289d91a3206fc6eb86ad09fe3d8a0fac9e3116227844d2903b0f5607d404b8093012a2adc5f786ad1546185c72e840083eb1cc44ef8c2b042e4c7c4ec8d1920761eac2518f5f03ea41c4222827f264a196432e865f119a31ac241887b0e0909fe4ec8d19084a277c615931f1a86278c4588ce919421dec0c9878b04fe0f0c58c4f5fa0763d7a992cbef168d3d7e39884a31ebe4476431911c87870eec1e18b3105ce353c7a38be29fff15443564f5f93be30ac10b931f13b234646a18ca10cb2197432f8fff1ebe233210bc2170faa1c1a440c9e31162276468c8880a647142436f532184da01aa98fc031005e1c2a98ec64d115a3a343988ba5160221044eb8be92076465c2bb91f916662fbc4d58b48a3f31eac85f826d074e2fd478a89a6a17f2f8c83f503b8c5e19827cbc4ed0a3d3d7e63582129d1b22b43988f9710be) (ReplayFast.packedGroup 6 0x2c7c5a68b0503ee37ca0b9cfad108227844d290db13ae35144ef8c2b19d227646508d191666286452f8b35166e2c9c5988b2d248e2cac5798b0d1baa1134222906118ea457c0b951c79afe1dac03087311082277c61584cb230a2f8c3e18cb510e20e149788867166a18cc579877d1c7946ee2bb88391fe24b7c957888f0fd6497a6bfc0610e6221044eb8d45099645b46bf864d237647328e2cba51ba62dfa8ddc867250146d63e587eb02d6003c00890d3145227926bfc0611bf21cc442089d91942132c8c286171afd46ae044808b0fd20f944485197802610e478d4c91a4ee0044648444796662ca42238b2aa30b461441283e8a30b1e144454d7f9afe219c5d38b7318462d826bfcd7f166545b62bb868110723fc4957888f0fd60a8478bc6810352069478b8614a2b306fc3484bc3870e2f0a78bc83925be3c5a265c7ab0995444e0e886c4a1af0d5420e46338c662cca81dd1d91f4715c430791dd0b45132e265876b00c21f7481d8795255e21bc5f1863905ae159440e47958f2a3e8a265cbef05f21cc48df89d91a42132c7d1cbe310dd132e03087dd09961e54957888b111a1a1c7d1860110dd3e8e90f9079002203d40078e1b1f4629944d3479580ca1f74411931b1d1d132e03087dd04da2fd43cc879b09e61e541dd83e107c6003c265479590461e5444750c580ca478a804c82706153ffe41380dd23fd3fc63408ef89e8f004400789f08c4f041401a406180c2189c5df44df81be137a722c0c5121d070e0c781c29c1718d42b8887310de0e94479851b0a22367e941919a980b290c31d8a6897f71b8448786de94d328fc4394a6197c60b5420b4a5d82c202124e3c63910dd189e030862723cd25762f2859c915b13d404144df8ae2137a313c8ad0c4e01844378a3f241d22b631388728eeb290c43a462780c22f8c31383a7241d189e31d8c068c0b0d241d78be305aa120c11482bd082d113e1a483af0c6a2f8c31d81ff24a10be67058e02854b07fc035423794c210d2119c5d9227608cc22a924a846744ec35491592389084e02b89970c4d064e19383168293209c722924a828305648c6406197de37e40c98b5302821dac5b3822b042619344568bad176a2f045478a49159e1cc45bc844b04662e8c6b5884113b2277c4f08d191ace26946ec8dd51fde0a0c6f588c11172052459281f123ae03140658060829322b40c98bad176a05043b58b6717822de4398821304662e8c42089d91a32376432689e1134a3fbc6b5828314922b3c5a98dd5118a271c3d3877b029247c2119c64d1fe219b49619113171105065f78193115a2f04109877514d22e8c2518b0b0c9a2eb45da8a8f159e1cc45a98343108627644ef89d713c2278c68c8c2b1a8a34544d288b102820a942c185710c6a168c43990b10b3a02f41c28b890bca2bbc0df8a2314ba424c355811f02320654151823704661b8c3838d9f0a52257422742a583260be490682a513d10be60c98b53115a2f043ba8b0b06861cc44218b790946052417c8b248293084c1d28e4f17c6180430181490f861812534cb0b175a1cc47f88b25067a211c4ec8a6917de2d4a4c3c98710dd29a67f88b251a4229948628b3c84272fbc10949f590ee107c0e68c4885f32eb458581f7176a276468c86e3088a277c6158a8f14922b3c17c46a98bca3e62256c44b14d10be66368f7a8427064c4568bad042612b4354838517821cc45fd8b252586402442190f51616276405e8d190282466c39892c3108627643b58b67194234645248acf16f247c43bd903b17460be431189f497f7084c0c988ad175a12b435489e99c0647c2354cbc10c2e18d431c88f305f112b610983a9074e3a040c98be313d1084e1098873054b064c456863505490f366f5889d119225dc0db8ffe85f32de459e8b53164a0e1c8b642a58e622f045bc8617167a2d4c5d68bb5054a41445b342a58e6221044eb8be90ed626ac5854213832612b4727814983262eec5a988ad175a2ed45e08a8f14922b3c39886170c6a18e45f1863b0c5e2de413b8ba3108227644ef89e11a3234846748c2b134a1e8c0a48b25258640d42238b670ed62c2c8da81f722be11141e682f902e737ac44e82a512c62fdc4bb86a90cb6084a0a4c73103262de45e0884113b23284173814907020a245fd92208293064c5da88ad175a0d945bc827717821cc442089d9194234643d182ef180a0b9c0a4816102e63d1c3ba417385de1cc442089e3116227844d289df185609dc1b28a8f14922b3c251876b16160d0c8af83cd21ae06f40b983fd017a0eec8ed50d79bd6227480c88c912ee066435443cd8f9e1c1429683cc980b29245678c05072d12b63d590d7095a2f8a4f4c6c113d145b63988b252586210c4ec8ca11a42308c1798b6703ee1dac58550d78d8203c44f444ad84da12b478a89e8942318bc437880f901e284462450c58c5e393a809c1ad2025430e15c837c994f329c754504384d20dea6fcc635196219844378c49130e05e46fc919a9d3342448cd46b58d6a074c8214d5d8f860ec443b49ed802227b26a1ccb70fc23e92534cd1f019635744ec4483869207fc12a41938906064c8dd49eb9d324bd20c9c8ad0906064c53491b723e21dac39889eb0c6a393a5e1c339196527ae420864d13ae27ac4f089a51a8a276468c885f1a862b0c5b991cd1ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18145088e4c8c0b1dcc99f87310a0e48343028fbb0c2e2cb45948b310cc211e432c87cd1e413a8e5928b6719f62c2a302d20d1f762cb45958b2926462cc2227c62f1c9a21bc47985110a2e4b1c5d9413986a24cf46af8d49089e18148248be31ac604e47514f979f2e375a6b0d1df25a1039e99e8d5f069a409c1d78d4920922f8c6b082971d46039c184533fa4324cf665a8be3208d039e05680e69e2f15dc05288311e2d4cee2258b6293b72ea45c28b7516c63f744ed5339906a15dc307860d06f2485a99bcb75175237045b15335857a08a2999c37914154cc65ba8b0717522bac59081f70196315a997cb791df62bba996cb751df62baa995c34d265320c45ff888b16ca2a6278bcbff138e3be478b8aa505820a82993c44b16cd46ee00791baa5274a4c5da43d5937e0cbc07b83d492cf03841a985e712cd4c9657d8b43162a0cd466f4e618aee39842e053238cb23a4a98ec38719bd4c6e59b8b0524962d32969c3d1165539862de83791cc107060e089b6a56b2d045aa925115f1496e2b8863507d1271e41c8ef924b6223a3e2c7c5138d49ee1918b22a4b739ac54c4e618c1a398430a523f865e0c628fcc0f1256902960528173177939160668e44a26703f40629132a38b219c58251bf8a7e13e28d0cb39176245665a789ab160d3c6e67188750df60a541dc4c3f973a06fc57449ef8d9e3c6a4eac6351f45244631781e125662494412857f1c9a223c50d89111531249631783e8922314fc30848fb865a2d32435cb31164e2cb48ac8ad6814b02940b992be8ee3219c58f44ef8112004c27781630c2916361798b2086cf42343078295033705e403540a582e602943b88c0b0d9a1ec48fa86fb03ce3e0452c87990e6246fc4ef8c2b0f962ce40cd8b4b1c7a2bd20cdc9d717d227646908df323f22c72052c731014a47d43d886cd24f6302c37d8be31cce079c101908d10820ee44ec81791a42183c2bf89ef132637cc4ea40a582e601843b780a50c5e13440f087f30fea066c14fc61104cf1e1c43741e18c5e46641f440a59aca02942bf857d02e60052052c0a507d1030e61f8f5e814b0be45f187b90c7618d430b806104ce1fd43f987cb02e61dbc115877b10f21cc42fd923f180e21041c2828b13b22fd4435884113b234845e492b113ae35144ef8c2b194209dc3bd85fb06ce062c0528b1b163a2a6c52d8b1916262c543838c751156030a052c84113b23484958829f13be30ac6f9858d254a43d442089e31162275c6a28be913be30ac4ec890b1a4232841fe80a503c10d9e42089d71a8a2fa44ef8c2b13b232841b340a582d202922c6c02103e21c1c5d2429f9082275c6a28be913be30ac4ec8ca125a5099e0309199053d07f627687968187087c06140a59082276469092b113c622c44eb8d4517d2277c615931b164221044f188b1050207d44ec8d1921ea02940a688fb11fa237448888a503fa228c1338a7f16e239142c648a38a0a4c8a138c28b04e1110e1de80f4853f01844458823088507861c391a103c20a7c1b44367801e05ac83c90d3134e256c01489f106ce496a221c3e917c618ec603828b1d1d099e4eb8be913be30ac4ec8ca1263e099c22188a3043a0c52133cb6f16da09fc06841e1a56207d498d828103c22c6c58e8a5b16322c4c58a8fb318ea321c8e2831683c30a048d0838706d20784133892312494b4e5a48b4b14c62a8c5a08b0f16864b4c1b3cc7506cd4c6e0fa8df316362c7452d8b13162a3b9463a84451c494c263d08bfaa5e32d3c1c38b2090d734846508d191666286459a8a9f16622cac5868b2710d60ce47d98f8f1a3a229296fc5430a7e10ec04252b38112021c3ff415d82ba1852735c5431cd54a562458e82a4f7080480751d1891e474293bd2b3010548fe41c888f058215dc78b92df17ca39ac5564ee7869248fa1b3c445142e0c9c62583671dcd497616a841499232d9444a4bb380ce14749684b65811602241f2417382e6491c6488b3b02e61d745b2875f16122ecc0308c0b1f5a497292fc7eb07ba224292ecb51170e494623c924b935630b46e64c9182e63244923c7bb24b932460b9875d00c21cc464886850d0e1a0433887bb10de21c45f1863905221594420881d13be45e661591b4992305cc3ae91f500c21eec98491cd181621bc43891ab17c618e431d8291052a159437d881d104620a436787eb111e324427c91788337066c0ba9276a43f081479d8ab8a3f326ac5784669832e19a28f1c50f0c2947766db919b034a47720b9d16d02e508de279823682e705cc0308b3b23c647e474e911923b61e563d58794a3f347348ed51e382e6018459d91e31d3a22248ed91e785723d343008660a3c701848e68b3b23b7219c5dc51cd8fba1eac3ca888a9c2b20e470a417397de05ca8e3cabf21062a9a8e2c0ff119546ee00889a682e705cc8b6ce4f17c61f0c7444fad8d0246ec8b644258f4a10926bfd1c516b918ce00984f88997123c4f58e8282e701840b986710c5e46120b9c061099635fc251876b238e19343408731108227646908df902e6411c8e68fad108227844d290db13ae35144ef8c2b13b2348468c8b331432297c59a8b37164e2cc45968b2b0c662bcc586927b1baa1e8c63a87a522be213c2c283cc82e721044ec8d211bf2185c5f18277196a05cc8e6d1cd23b3219c5d351cd90ce) (q (ReplayFast.packedGroup 6 0x30046d78bf0a0331fb4418888b0ce21b4433d888d035a027c82d80af05721e7c8f085111b6928ee18b80ff01fa45ba19bc33714753ef60fa90189bc33ef46f051498e6a452250bc01f142d487e93a859ca42f15c490f51f78bca4a3a80ec337203913be31784ee8d6b1adc35a40c38c6a030a407c059101d298602c8a6098530cd4614513d90564bb22ffc2e70bfd21b693f8f5e8033006489e4713955a1c4a2e2c2e70b890b7e43682de9e1f01a47874eb190723ac2656c6251959449e1739126a3b718ec72751018da644028dfc835242d46164149242959b18645664149905a052226fc63709bd350e0328d42846715bc119517d8cfa3872241c2d5090543e63e190f8a28b48dc0784ec7906e3b1a7cdc5751f35351e2b78d469aeb1b2c6ba509f8e66211a80bc5a7228930462b88c109b4320dc6d04c6f907631ba7b6c3652631078633881e09ebf18d47af4f2f85de47da2dac5410b69369e0458da69c23166c7b64a27906e3842426c6cb10990dc61b88f2e940f10ac513405985320162466c355140d07be81c88cd03de227a1e0c3c1036e451a71dc0cd1c753bee0498095080136a63d890168ffb196c3eac1b70d4d03ee3fe8f8f000603ec81b43cb87961f544414bb38e663ecc7c78c751bd623243e8c7d1043e1c1a4f7c13723b51ff63998fb30c0b3e3c4e48bfa89a71b343d886f51df61bda227c38700f90a7e36687b11f021bda059c46f01650a4e28887c882bb18bc2278e4d10de0a643028bc50ffa0ee209bc15d24320574052829f02561b348ac412b8f5621c43308be305162fd431784ef126e0a447b384a124820a4c2f7885310ba136c4118825104e04ac09b879d0c1202ec01942938cc21eac4388be3267a18bc277893705220a541c2861717de0a4c7dd882109a60c7c82e8863265d134e42e84d304bd1e466c387bb22b221bc3678be3052a0a4460a917d104113be31c863b17c631244388291054320847b38564853f05748f8429396622cb45938b3d110a2b5a0aec0a510622154149815d05f24caa0aec0a510620a4c42a831f0f1e2ffc16082a11aca0f940d2829f0c2e18e431d8be3246e301c5218385051605743c88ccf09de0d6c42844efa65a2c82257cb6d16d22d045898add064b426c4a78f6085430294418885305260a8442a8bff0f1e24449948a992566302c6af835706b236a420185390a7e2ecc02385f310e613642779223244a4902149c78f17fe0b045f783e50526067c31784af10dd0a4e5f7933d239a0984052883110a6215418f878f17fe0b041dd83e5034a27bc4149159064a0c7c1ad85ef0526427c54f8b3514be2ccc5868af307e2112c59451598f8a1eec667509f8526318c3b8838710ce2e9c5b08cdf16090a4e1498b70864b0c945958b31165a2c9c5868a9515ad0c961928c6390ce2d32192c325062e250468a886726150c967768c6325360e1c81f832516f93bb67768b6893df4abc8e683e90c2a27bc31c863b09de13e4624843924610a8641a8ef9138e2ffc55287f50541412641a8ef917fe4abc3f582a0a01f2d8c39e8b069e43080c12f825b059e08a257fc9ab15fd294628886f4864b032c1928a509e2f484c84f4efba426398694b8a010f39387e1ad88549ac31b3c37a49ef8c1e185428784f91e4227ba666c32b1c3d1346190832515b10a8641885770bae0a840d281a926661852223c29500d50a4e59592b516d107065d1813d90be2e72074c51d0a2a2082052c0a51272029426880e90eb604f43e28d8717fe1e3c1f4886f0afa1ec467191bf153205e48e5413d814a03a43ad84d11b0e302c8fa8be3052a403c99440e9814a134473080e90c5e39344378299101e18141dc891102f20a7a074c0a509a21e3c5ff82c10f961cc4074876d0ed23c5c09e932907ca069414f861717622e145b18b751752112c0e08a28827b0294074876909a21db478b8bff0f1e1f2c41887311abe0d5c6b287a110ae2a642f9853f1ac2185c5f1886d05aa0a5c20f813d04aa083c1498b3510ce2eba149c707136e111c4338ba716e637045b040e99cc203a4149885098ab3bec571429f853e1e3a560cc5500f905760ae88290f3921465838b3917622ea45908b4f199a4562277c0b91e410a4e074877309a202945ff878f1062357c6d490271aca0f7c54c853f0a7235845f1886d05262b044288359008e135c6ce857d09dd2b0642b841f0bde075a074ce61014a13443c78bff058220c43b38261239a2fbc02591850c7218ec1f28ac1033e069479080e92092214491d504990ae04fc2f94f21802615fc8df86149cc31344052933d05f2398409c93289cc30294268933d05f2039c9944d6197fe21bc6528d60942318e45f188f3052e21c23fec17902fe10dc30885330d89134605284d10eb64862283cd870f8a23ca268d33f0a0e18bc726886f101e0a643028bc507721f240bc817f0c221b1427984d10acd1816726862f204e2fc46238517258e4b42283d33f014a181441a85070eda1da499c8e6110a2176c02487fd16ea3b4c8e947fd97c618e46af8bf105aa0a5c5308255083e48d40cf809e8a0f029450880a50c0a20d499f8e610bb61ff42834605814a18143b492188c0b029430287671e422ec2302c605252531464318bb48ffb3eec6288b2b15e62ca459887fd15ad3c86052860514231d9c90c46058ee6) (ReplayFast.packedGroup 6 0x268c4fb83cb1fba2ac45b185ab08963fbc4c4898d1a3232846b386df189e37d425a82831e7d0f2e7c988ef234e2ec45df83cb150e29045cf84a31da6220c3e98f1315d606fc7bc9093072237825f9cac7148224f44c585ab090211fc4bfc3c9064228ea477cf9317523e4c590883f080e49ac60287a11f262d3c5cf8b8516ea23bc4d1897e952b00c4016802f1fb525fe5d88bb712fe185c439838517e62a545838335149d2fce67f8b630c9a2fcc3e5878e952b20c47898aeb26222a54326916692ff37044bf8b071d5226a44d889b318a635146558cbd1c761cdc5838ac7150e290492a844d18ea457c77a8bd912ee06dc32d85510d4925fe99b91331e26261457588f501ee018a477c97f1c76335c49888ef115e2ec45638ea9160e44cc30b8873070a3c4439a8ab1066e425a788cea9160e2b1c54386df17f6112c788909716c544ce6ed9337212f3c4c575502fa12e0bac0b0902ea25313d416650b387c2428e1f191faa12f1fd413780830daa13d43cf505d96ea3e4e41f916d080d3d5e4e78dea93d33914179492d925a3d5c09b86710c5e27a27abc1370ce24172717c20304b51ad63d88f81053e47d437d44078d6a101c591933d177931465f1860e84b7097c12d82b1045127be0df832b199a38bc34841398d9a428a073cc0b1aca04e407346b5880e1ad4496cb0d267a2ce235ac4070d6a2c8417c92bc8f9b2b943b8c5971c2e333235ac6b5267a417235ac13710621a14343933d20f244643f591e70ee110465f48d45202a37942d5821d12b1101e02f8b3b13de425c5de8e9d0fd6219c5dc87950313479c88c417f83a60d642f68c0c822f055c0c4405f93de017c338929313de017c3388117165a2cac59e817f0c5e302c6b28d5f17de393459987cd0f420a645f88bf30526146c28b8407165105fe59e82ef0c5e21bc4398299077205fc2088b2916721e8459587910f562ccc3e68bf288233e4c59c411793de017c338866f0c9a18bc43788730532045c6058d6517de2fc4149851b0a2e2dd42038cff1709101e33785e90d92101c208885d10ae1db441286b50c2612840098f56822f18bc437887305320e141778bc5077205fc8598b75022e159c36485ed170a218c5b3892d18a1045e2f487a110c647c45a987b1175a045c585876d19bf337c42950b38c5e21bc813c7ab23e13e4e2f491289b8b03dc56d4cdf84ca2172628cb531b8a2bba54ec35910a9101670b8f60845f1ec46d48a010f3102e640f84051031017e4f7805f166a3144342868702d602e46dd8bb081732cd46288b810d0e1a140b58b3516960e1c5cd8bb110622dc488c83bb152a0c8457387911c3e48ec5d28b0319be2d7a02fc9ef045e017c6b291f080bf2fbc5ba864d01722e141ac8831181621546e887310bde017a50dc3dd153902e634386850c9a409c7c980b92166434a05ccd5f1aca302c41883dd111a0ad420d8bf100b214448f786130172286a859cc55139942661ac85ef23713e7e6ed8aee9b7720c450ec3dd223108be1178a1d1671360696b8a6499ff2ea4558805e943b08bc85989ef045e2dd43268a1d170a2d3c67f8831205612bc5838b631fba492a4f2c00f0022279202fcba916c6112c6e98e9300be262267fc38705de2a1c5cf8ac717524a944288321226632b47898ab116c6374c74989890c2e3464984886e943b27bc117864d143a2d3a62ac92f19fe307250ec387262112be1ad8d96845f27bc326822f165a2cac5988b270f222ccc50e84af25022ca44c4844b0e6a3a4c02fcd1900bd287659988310d0a1a1c70d911907762a5456b923b1c3e2ca422592da895f1e443b384ae845f0bbc1178fbb0ed21e44257c12b23e108be3c889ef106212bc1778a1d2476387c1178b4316fe11de5ab8387264908be32684af10621a14343822f01ea2cfc3f5911908f2479c433931a845f0e1c62a8a7b173235fc5ae8a3515762c046568989131a264423c873d066a32846908d67185622c4179885921321c2c80d8deb002e08bc23b88c898ab360491386170c7218ec5f18e930aca312457b887114ca0a4449991791039287634386851062193450e80f50fd644648f38c62943b20c41c392431b7617cc62e88570ed20c7c50e8c551afe2b944c48d211b8931568de8c55125b3e7c496524396fa434c56f9119077640726ddc8310ece215418f8a1d094636ec62a8b9915ca45cc30b88670cc22e9a62ac387237a24b449a8d45195626942d590db0902489c30b8c551f66085a913c86f0cc21e8408b91c4a37b0e1c6e28a6515a536ee1c38dbb0cc21eac3ee8be305ae20626ddc86725fd12be25792268f231d6c3c891bd22b112be257875b0f223172257c6870d0a20c45a08b6f095e48ec5aa87351c3e2be45328dbb12661e84615886f10e246d43008be30516219c7a68b729c3f1da470f523b8ece17bc62e44af85de4a7c2575237a0c22fea918c01305d9489628b85689a7f157c69f5223819a16224f7c137177a04dc59d9097239a27ba636c73718d9487e2b8921ea3ef01148fb513d85d644f2436c63510d9006604980188e2720ec38942df85be3caa6f3c75d1bcd39de3ae8e76a30b1cd45145101892e44028b7c6d523092a9641c8aa49a2f456c68b4ff18fda3fc436885010dda20e4445868b015e0ae43cf91e10a22027c6da872e9b5f32d461e90469803))) (q (q (ReplayFast.packedGroup 6 0x44f42468c4d0e56088c1664a4f8c7240145f1863b148609b45274a6181ce1d5c41986c113722984622c57d25cd2986417860d0c1e298489e49b9937220b44e287b709da21d497e8610937320bc85f8c450f7221d2113c0e7044e1b4422d8ecf0c721b0222dc6d30029089e0738757026e20cc22d863b0c722f8c2368607105e0bac1138c29137231365f184310c121c944b888009373039c3ab8833059a10ec111846f0e4e1f2c5a78b85173e469c5df8c73137130a65218ec888b71d5c41986c108b615f4306860f14c310c40af8a518e5626bc392445b8eae20cc113413781ce20cc3658749026e15dc41782eb09f2445c3958725244e3804111853f09ea200209bc0e70e921b2c419813708ce022c22d8224925b14fc29d872488cf1c9c2a1872a88b71b2c7f791f30d82183c306815909e64824530413781ce04dc60287490d9620cc21b8be311e2181c22b913d105d10de21b815919c61bd497d8874826f039c3a486cb106624b422d8137156230a222dc0e70e921b2c419863917c6181c41788f108ce480470041378d961b0421b815919c61bd422d9201026d10de30884370a1a2942614c7b11b523c5c37a492d81ce1d2436588331fde1b04113908b0f8e116a113c49b026f00dc39540e7844e039c33881368ff70d4c62643738c2a05841bb91f5105d089e073805f0cda04de17c813680bf039c41f805f01ce3dcc11342e5833e1b1a113c0e71d22089c602916722f10a4e1468f14844f089c49680e70bd21db41a8885c844f24b4073822722ce0a4c317887310de30a4802836f0a2247bc3094227844e0a4e07390651259089e927916701ce24b4317887310de301478983a70ff60a4c1728373044d493e49680e720ca459c49680e718530be46028f130cde19cc83c905902d6003c8dd88810e6e30a2832c5e90c5e21cc1d490050aba41928b3d16701cd47f63678082a3eb1b3c0424d4d85d635328b3c62f0f8941fe11482e0925b039c41f892d00bd0dce1b992e10c2541265bf8b5d174a4ab45804fada61e2e9a496c92d1d22039a67bc2e719ee0dec0ac816120d2493a614c88101ea00440b58c2913cd3ce614b820c9d9b0994592492f96f22e24592892f15dd276e36082692116020a496c0e7107e276c02fc05f125937d60be841e93b7039c31789da9a871b3413687b30f39276e6028bbf0f8a21bc3d0926d13b5339e2f6917b15ff1dcc42947c58f8a21ca530c8f10dea144403549db93b62ec251acf3920fd23c637c82970de90be63178e4d24d602741d490050a2e311c36286bf25c617b40ea40e785f220d4073868111e23eb4824885293d70f6c44748f185f2039c34081370d0220d43c78c05111e25fc54c8be50a7e489a012c57711e200941bb8ce681cf27ac07391f093d735940954937947a2a0c56188ca8f2328d453d8abb119513e601c80350b8d039e27c812b05f220d42bb8d6518160b7c7fe89eb07b2039c2eb8ecc81cf0be40958ffd09f20b7c1ec8577106a302c6b289eb02160f5c073846f0b8e19fc98a91fd20b1039e0958bef09f2425c0738c0b05f23ff49988bb089f30be409583571abe0e7c04e8ffd17c6298416a8df485bf0b7c04e44ef96622bfc5a3412ba2ce4cf417c9255026e19fc8b388350f2204ac49b84f90c7218ec5f184ef0aca31243b48871052220743e5920d1f7647d459a44f98aee21cc4378bc5189205e430984f9002610e41768dec82570be492a81370d0619fc8b38791025619843b48be30c02350c92950c3a1860e0292ad16d22cd490e4108817056a0b72915c63b18913b3667e810b1d99489e2bb91bf0c293e4e10781e704b10de62bb85bd0b820de47c951f5964e2bcc6448b32a3cf0d4c75551c38eda0d6c7554f978dc21b8c3d0843d1f2d459e8b39218a37b2d048998b1295a322cc170456d8c2a2b4430745478c1a151c31c856ca373136c2178a4ca2f32efc5a78ba924da2ec46448b0695e30c841948af0a2cf30148f4451f90ea147c802513386420c5a867c0cb2385425e8078bb0a0bb13a4802445b8dea21d422d90049fdf18ec5f18ce31fbb080437b4f938602185279fc5d70eda214a788c2b504b93bd628d846c980b30149354e578bb620d48bd4a4f949e49926fac41f07b227ea17cc2f917de0be441f84071bea390e1ed839f013a18e486382de9beb47a46b282f89b0f00948fd43cb90be2e0a17cc3cb267a0be2508c83109490be641f840707960be46c382e7074a21c44398ca517c628441468f15249d37864a383ea85f30be41e54d878a0e0f2a67fc55f10412fce3b183511dbd2ac636687b124561bec13a86f6949f18241bf49f7854e09ca4dcc6591d3526ce23f87049363433c08e49a9887a12d24cec75b02710f2e41f8407115e0f2a4bfc687122f0f8c44748ef95f20cd49148f40915f361c3e2c7c520090f2e7c98b211f262ea47c98b4f1f260f2c5c24509836e1aaa1e5d05d11de3e4c5d891a707962c1c0fb87370a12374c7218c4e8a130cd45cf91a7195a2b1c5208bbf176222bc4a989a313ee217c769888312fe1e2c4e485030a12245a4bfc73703ee0cd47548a4f135226c44d983911a8a32ac4908cbd0b563ecc73d8703113a26748b048af8e6e07dc5638a41115e24f44dc86e31cae11144bf43cb9f2623bc82e8b9f234e32b45d88ac714822efc1158bf312a6) (ReplayFast.packedGroup 6 0xa4c41b86850d0e401c9008a510da618d496e4293906e22241b88a5d0fc622541f18f7f054e0a4c648c6c10de10a4e7bf85711e7602140b086150a6614ec394822505ae206c14c8292854f20dc36982a698830bac01b4a5d91120dc42b886350c1e1834360815f0dd60052444c8370d0a1a1c44487e3232d25fe33886870d0a20dc1a086cb11e21be47678a51242e081c7888c41115b088c89c48899ebe0d0433885f70c6a20dc34286870ae2168c06a919711123d221a0c3411b0e178c4188fbe868320c41a086811a2628dc83d43419b0e390c418897f0da21fb452e8c910d0a1a1c45680af240239547e883410f3132463f686d11062455464891450936165439282bd235d22b64bf8a5d1b0e15c460b87ed0da220c4342868714da02bc2d19283015a22b252ecd870ae2305c3f686d1106240bc1758a5d14e23c448944ecf8d0a1a1c76751f384461ca28f1c1bd07f93d267a48014a37f0bd459051979b7e3dfa8bcc2e724420e84144838099231fdc648513d8da6126a4bfc9391b0e25fc3428687227a4c04700513da27a25fa8b3c083222144f634386851b0e20c489e800f0ff236fa89ecd871abe4446788801492ff361c4bf87e30f1d25fe6c38371106215c47a2897f0e464442868ce01002942ce8688f118d0a1a1c0084a5d8ae21a143f984f3046e185436a8a5c95a3003c00880328887110c70d49af95a226bc7884f9f81aa16826c3cdf91f3e20c449c897f205e361c7cf8939106237e4859913d111542ce34290b2a27b1fcc8594341a1760d043cf4f9f9f3e1a1492d510b8bce45ea7cfc8311f3e37e43ff888b0d0e47ea880c3e51112069430a91970ad941965a58ad916862cfc1ea8af4a0b74b6459a4fe5868209d27cfc8311f3e22341f089389f3f3e7c2f38d999b323d7a7cfc2c105763e7c6e3c5710c6a382c4398d991b8e168a7cfcd4d12713d862b892bb23353d163428d309c87390c6514e018e9e38021eac4791b9a08641ea4f1785d22f9a713c7f11c4d3b3e24d8a5097bf20cc5ef4ec9925a10c45284e9f8fe21e7a22dc0e7106604dc4bf813701ce20cc22d874f26024abc700c7e31efd116e09b845b0d0a039c7008d5f001d16661a985989c0304dc22d868501ce44446afc3e1206134263fc8083091a2a4222dcd0901ce04dc1b89111026e116c0734d0981ce04dc1b8800f08b71fdc3c7437187c23682153c7f7092a1c9209bc0e7026e0dc436986d1054e057c0d68dbc854f45b470080e706e204dc684867f08b6003c1eb82a69a13039c7648e0106e21b4436981371d3e34246af839f1e8a3c52700c0e706e2116c0b086d11056380486180e706e2116c80283a717c63a9a764c1370cde039c1b8882b08b6058400790c30c5e4014753cc471fc938061f583829b7b021c04082eb070533ce834838099c308949774371a2da0dc24fbc5410a8a1c921b8c0e7106633841b8857d180a4b9a1b8c0e710663384700813706e2057c0d6808123d2293c67944e98b562e121b8cc0501ce04dc4198ce1105e27dc973921506e21a5488b91011caa36f44b8837f17c613a48024dbd81ce180c305886f0876146c6de43718c5e3934802837109d313a430949f7906600dc4fb8a510c5e10c472683710c25395615b82bb20b527de34a911714a10e0e4fb838285630ad415887269c0304dc073883301164bbc2a085450e4a1d5c1124ded96fe3d8457242f997122c947b08aee826f0be409b4c459f3e2de2614c26d0f5e1e6209bd16d026d1c8e0b08c290d810dde391881a826f0ddc622882901ce1b4c04281610c2a1b0428786d10116022409b90051e2a3d149384cfb97524cec2c34c45826e0ddc073883323e633844179263010930a68f18ece97cb15f42bf80369373294404f8be50e4d0dde07389b906ed11ae160880086ef039c09b883319c20ddc2be91ef25ce02046b283ea86ef20cc6708c45105e0ddc30786150c7630a4973843108d60b0415e905a98530dd46b28c291d1e02042c04ce18afe4bd2622c833006e15f4417860706ee18ec30a8c29086231ca09bd16d026d00de01b80390e55181e306860f02be29442188038826f039c153813688db12545ee42a799c20b7a113c01109f104de07382270c0e15dc09b88330c724014153849924ce282c2eb8e550a8e11b2153c6390aee20cc15386d11d9e151a153cbe30c7215dc4198a4f1bda3b3c89e82a7222e3a9c6228c728c0f15dc36082a70c1d151e36984f8854f445c8df422781ce089c2a3882b0da602140b086c1054e2f8a2a3c22701ce20cc04580890a8e1d5407587ef23d1151e113813719f611b60738a4f01160224419863917c611b4303882f05d644f496f84950dd6151a67dc22719f6022c044857d0dd6183267dc2270d82021267bcb7916ce2c945858aef090e2eb2639c72b0e4a0afc4004c4d81e20052530d10b14e1089e073822713731b444dc86391d9e116a4dcc0e70d82116a113c22701ce20cc4dc8be3149e181c417913d14c21d542468e00988b2f8c3038a4f087618244b8846a94c326e409b82270c72401467b861716ea2c846c18b07175233ec5b149b981ce20cc4dc86c1188a0fa2113c13701ce1d5c1138a6110521b4c3688c4d0c7249042b48ecf007200cc26c4c4d8d82183490e803900662aa426c4a61844e039c3ab883314c22f8c303882f149e)) (q (ReplayFast.packedGroup 6 0x2f0c2b8863523f2045a087c0ad015e03c422f80c30ae21a04342868717c20ba406d800f0fea076c7cd810f0176182c0ab806b1f4a0a6414b8eb483b73cec300886b1f49045e06d80af0c6a362c6eb88f31f36076c08b8a42815b496c061868517861a1c00787f5205e1a0407880af068218d46c58f9b015a0c942318bc70c6a10f45e491eb14ba27643d08d2110ea09d41c289d51642133c17a80bd215527565e3836113aa0c965d08b2316762e1c5768b51077a0c924eacbc914ba1e8443a83851e32096c59089d525b502b60578571106e1b4460b80ad215612f4266872493ab21044ec89d71a422fa417989d5255607dc5698ccd15e9297642089d913ae34645f489d51ec62e045738b1d16962cd407b8ac893ab297458d416380d627540b14be181e202bc22a9166978702bc8e480f090d7016478640f18c6a03c21d1c36104ad03c643580c3015e15c45f080f10c1a183c2768bc30d52431498b90b1233602f466283a301023e8a1d1c0c30682057c1d18f0107b62fe2662c087205e058a5e1c86b052602ba4f7cf2f17922c8a435c681018602bc1a085710c6a3d7c8ce85e5180a4a0c27a84ed198a21ac8628a431bad21ae6c5886b0d9a3c6c0c1908c90d702f46c5864d178e21ac5d08b3b16a22e1c4f78aec90d721044f08d1513ae35145e4886b1b062f0c94e4d8396322b5458a8507161d331660b80ad12c9030e061867124b5328e174830a9923080412b48f18e961b2c478456d8a7610c42b6495d86aa3dda149c57112ba0a4a620c3e12085276e4ed8d909823208c44740c3a4b60d040618bbc8a0f06fc1958690818718d4061850718212fe64f690d3139a03d419981bf17f22f3a02ec6cb00b9304605780c308c6302c8cd80bd0ae2419c2f28681173e2e145908aeb169e377c19f81bf17f3278468a8690818702bc31a8e0b10de21cc06182990f91141628284ff0d452a16246843a94db1b7c5e387290446467a52ed2731bd9291e02e86d301050d9e3ac8256818715c422f85110186184a149c5711d32183a057ca5d015e291c05282930ae218d48fc836694bb291c1498435886a275631a87b925ed0d9e2b8863513aa03c493c846506ce36a2523cdf906822ef4057864d0d022d8c5d88b850e7237da4e8c5e121dd25fe39c8b628fb32d3c5c28ccd15d51c5e16b81ff04bd1c4e4e887d88e231ccc39c8b5c8dd7338c0358875052a1bda149d25b1bf20a4a2b5ce2d186a3d8a2a7c34f1dbd11b664684b88527456c31a8293194621bc4398e0b194a43b2149c635068202bc3408671016e15c455c919b017a02744398385046f2f1c5de88411792276469091be816f364c43940af815e02dc11b8681052618d48aa86d1106e15c45f0860f23ba069443689b8852702dc057868122aa08dc8a2857112fd08de3f686d10d020dc411b8bf90e2502de057846d0a9e0a4c41b86810c6a1b2c2b8882f0c1a183c94380b71f46445c965454f88da02bc14986351c2a20dc3658571105e1a043078711034a02dc3788712852718d4149446d8c6a11b40578681106e15c4306860f21763e8c77b81a3222e3312236c0af08da1a0441b85710a9e1fdc39185470c6a15aa303d193108915ae41b86068a9f1a041b88bf91efe18d4648446d8c6a02bc34088370ae2183430790bb052611b438b92cb207511b6340854e852715c4340860f0c1a20dc1b886c102be1bac27c40af88da18d414980af0ad645548a287ed0da220dc2b88be123ba126c43687248ad70a4c2b88c170fda1b44057883714da15ac5428a7110da02b48cd446d852602bc2b8846d22aa45144bfd27922aa18d48ee446d85261fb436886850d0e11b44bf84f50936165404f850092ff1b4474f82b90a012226835884490db1bbc13a47118ae2183404580871a0a3e8a149c29324b5153e41b91dd11290a4e6fc82928a3f153c7ec4293852615ac31a851e8b6b20dc3fc82230e4e44f4394456b906e1b2c4bf845d1d9d147e28f86d30ad61a1c922456b868219c4057886d0bee1a1428f86d309360a4c3fc8083144e1ca406a820f04463d84025916502ae450c09f831f177a2ce46c1884913ae2fa495283148a3f0a4c3438685015e20dc2b88ecf14a23b242148d9e852718d43428687052642ca176c51110e90a4e33880af06820a4c36986cb1fca487c0418def23350a4e41b8671015e0d042b8886d105e0a4c945877905da259405680b71ec10bb6009845d15720bb2149c5710b6a10a42188d9e815f20dc14986d10fda40bc236823722aa0f8c057446d906e1a1434380ae852718d472782930a3e11b43658635106e15c441782eb06e2183430786f102be00442b5446d8a3e15c423690bb1cc511b623686350a3e4bca2b5c83712ca01743888e8d112a14448c3446d8a3e0dc42b886d308da00440af86350c1d147e41b857111121b2c41782eb222220dc44486cb0ae220bc17583410ce215ac041863508ba466c2ce85f701be338c43a905d0a3d2226342829306821de4444920304ea3f94523928b1e212226343868521660d0433885710c6a222404181611ec237bc2ce488986820a4c3bc864d0e621b4c945846f177a0b3642089d71a8a13a2149c8370ae20a4c52e90bb059a1a14343888924021f8c5288f7f15223b74041816118212976365845d188220ba166c37124f242ec15382cc9113) (ReplayFast.packedGroup 6 0x2b4342868700ba3c4400780f121a2039a08bc7490d962942078c05d0d0a1a1c078816b1d3a27b405686850d0e3d1c34090d31e22003c4ad894d0052193400a933d20f20c9c42289d913be275c68c8ca11a4230ac6a28e3b0b5a16ac07e80ff090211fc08b80f5181646ec3998fb31766181208bc0ad1e8e4cf483c8327108a275c5f48a3b01fe27646508e3b13c622c44f089a51a8a277c6158d211a3221e42fd83ef1c560f1422192470c162ecc8dd40f180ba3c443438685001e22cc01c859513ce03c44338e1a81e31a1c3428f11001e0054459800f007202b47a3933d01861f8c92389e51efe46ec22587310ea646ca02ec05d01e202b407381170a01062636887571c4d045e05680e70da220c43fa86870d0a1a0415e82b9137216543cf8755183103c602e8d6500ba03c43ca811681e30174078829f0d9a2f1c0c4429f80ba40bc34080ad01e2101c2088731178e1ec414f8da9251a2c840f38be3211a0e145e48c4a882303c40c442cd8f623e146d44189969e0b342fd8879015a1934340829d00ba1dec81784071082275c6a289e1134a436c0c48be914822e145d892a5090211fc1968a3a86bf00c45cd848108fe38aa166c0ad0c9a1a0402e902f059a101a0c4ca5f166a2cb42d585ad090203fc0bac90117b103c602e883701e2045e3fa818881e32ef402e86d1106e03c442288410e62389c98340f180ba1a04817864d13ae2fa46a28b4f167213a42378595041e4a94196831480bb01745f7805d257e0f741cf860310e5017634280ad00ba1fac07880e7106244643a782bd0566349c39480b90982366a078c05d0d0202b4078817302ea045c203835f015a2da45968b4317024cf458a8bc9070e21141de901113b2275c9268adf1a422fa48e280451be637941688f9286bf03c434080ad022e101c02e829d0c9a4cf45e4884513ae0d7c6a28a3d15862d345d78b37163e16b41de80fd08210d7e056864d00ba1fac34080f102e6045c203933d06be05d425189d913ae27844d290db1a6e18cc38085f10b691c064338b268b6b35142d5847f090243346508cd717d2346414e85b51c562c322dacdd510ce16d4599463390ce2cc22f8cfeb0f7639a22dac7330f461ed402b889d12f22f642a8850882eb017499e817488ef1c445af83678e7e2e920bac11700ba03c40b987eb0d0a02e416882b320664464411915902e90d7e7208b72822f01741f086031c9d03c602e86870d0a20dc07887470d9626e488c40f180ba4cf441b805d06be03c471b811706ce4764631886717722c7c7e58b0486cf2cec5868b33240e2bcc3a08d8512a2260a08bc2d1044611dc08b836106cd11de3f5820d052e20621afc68100ba1a148f785b50e0205d605687fd109e0d7c0ba88671f59076623b8b1482eb012c34080ad0be21a1c3428c0d03b205d40be80670302396c309863317d5213e59d8b331652481c6b547fd96ee2d045958b6f16263f2c57c4701906e38da2dac7530b69085e3b88ad280bb017405681ed88b64afa02ecbbd0d022e1410b81ed00ba19343808731176225fc39d8b0704062f3c4eb8d450b2e2bac1a7804504b51c0610b86d903da017417780ad053a19345ba8ac7150e2e7c5a78bb11082277c4eb89e1185635144d28c750b5a16ac6e98dd508fe141642089e1134a275c6a2859701fe03f45ec88db12be033c8eb850508a1085e3408b85176e07b45e380ad1082275c6a2864d00ba2dd44ec8ca119ae1c0425189e1134a436c4ef8c2b1a322e7c5d88ba918ea1e8c10b8237074a21ca380c8412346275a131c0ad16e907b65db805d046e0f8417391ef19de0584523405d977a1a0402e80ad053a19345ba8ac7150e29045cf8b85176e2d3c5908bb1195a35b44ec89df13ae27846508c2b17d235144d285ab0b5a12040f68701202a03f40f2895917b2098c3fe41ed8d022e1423f8481015a29045438ac716ea0a743268c3103ca1e0438341e589023284656901501fa25645ec81e503da1ff6800889d0f8b3274351460b9a42235c46a80790ffa06543118f5685c721044f089a521b6275c6a28be913be30ac4ec8ca11a320a745ba8a8714822e7c5c28bb7169e2c845d48bb11c763ecc63a87b51bd64054464405d80ba4afa11bc8671671017611b805d05c62ef202ed1ef106e1d2c68482eb00b90b8e1f087f9106e08dc340864d05c61cc45908d091a9a0adc394846f169e13a473f8d6c85c702b43fc823709461a0414e864d108227644eb89e11a3232846908d45134a436c5ba8a8714822e7c5db8b4f16422ea42748fb31c760ce43da846f05c618ac3058b068c5707dc42785851dc9182e3ac91f2846f08dc95f449f96c637645d442378d020f8411b87cb0ff2180c3e28bbd178e49ba11bc3e10d0a1a0432680ad1b7e20dc24f86030c1621cc437838507521e846718237177a2f1c4208bb113b2277c4eb8d191ace30ac6a291c716424c7c6bf898316ea3914536460397c6180c4b8460b9b7e20dc3e2876e8bbb2e6c5ad8dd316f915b6043808b106e455436889b8899f04745494341883604cc20b40ad9bf202b2192c9fb0835076e0228a2a82af15b430a41178446043e022825881e31d440b940c38fc61d4439440af9536436454b40ad815a19c40578cbf0bba030c05590e88187030c05686710c563132056c0c3015e03c422f80ad021e)))) (q (q (ReplayFast.packedGroup 6 0x277c6158d190fa2029c5a78aa3267a491c5ec8b0f05c62d22053c84513ae35141e6827913b2328466b89e317d2277c61580ad03ca1c1c4d98e3d22da32841b285fb158e2c1c5ec8c31180623e418b80a10776029c59082e7074a3b2c6778f7d0281029e71d814f014d07968b68ac703ca2c8417383a5158e0794590884513ae35141e6827913b2328466b89e1134a2fa44ef8c2b13c60e243c0877f01ee2bac0f782190e0630c45838427069e11141848203175107be07e80f71192236466b870b08fe11e42d489591baa234406781ef0a09079642289d71a8a0f3413c89d91942335c4f188b113c226945f489df1856348471d83890f02079410e8313139e40da0f2cca119ae1c2c2d481e48adb45b45d844e9815a2dd48b68e40879b12041e6401981e2017441b8019111e34c41ed83df0575131e018802d0b5e29ba00cc01900ba3b6c95f441191922fdc07e88ea879b195c2d54371806200b484a8a6e8577003c0088e1b10ce279a00cc8af05760f8c02e8edb01e2104405680f100ba3b6c15d83bb07c600645ba84a306ca0dc45638a8714822e7c5de8b4f176e2ea458390a3065a25a43a0852113b2278c68c8ca111621e8c64384c70e8225a44ec8d190f4627844d289d717d234843da8de50c5608541e644c7898e1e9426ac2811ca1131e7de8397058e0fea1b8c83701e2017405687591efe03ac153849110520dc44fe44118fee47ea00cc05d1db602b420880ad05760eec02e8edb16ea2d3c5cf8bbd17522d8c5908bc908961cfc6b58d6d100e475c0fb81f905e2277c31191471ace1a8400c84b888232dd45de8ba916c60fa6225873f1ad6475c0f380bd1c910d8622591d6857720dc02e888e856b2ef45d4873f16c503c602e80ad01e2039c3fc878e853f004c94a40f181e201740a68bbc853b1b2c6c640f1853e022c02e814d05761fd46b280f1014a0a745e382b50aee20e470a83bb057a0acc8a2836117622d3c5d48841249a0cb44ec89d7160e34645f4831701da0fe42e0849d098e13042ec825907d2474a1b0c8390aee02b40528b7116822dbc1968e29249a27644eb8af91a322fa418b80ed07f2170424e85d90982131c12e825906c20fa60f381ff17c63e5a15ac05d029a0ad21b8cdb9155210442fa84d481e301740a682bb0fea03c405688371b421b442b682bd05721cbc3cc87310f421ec45c284931082276468c849f16e9053676d814c86d32cc41de8b4685770a7c95f42b581e22e1214fc5f109d201741f48371029a0a7c1f0902f010e022c5e4884513be30ac30185771072385439182bb056a18148fe836901064a542da8069074e1f1c812829b0c2e08043bb90411fd918161f08e150f96022c02e902f0aee1c8c41c8371010e2f1c382846f07f216f4741810b0ede04b40978e3d135e2c1a301c05d01e20dc40a68b848be301741b8814d176116d65f1908a89d302b402e8371029a2dd21c4d0950e060c62171c7a30f6a38ec44e42798cb6439a078c0f105c601740a68279169e2ce46b292bc85c70174078814d04f22d3c14fc3e1073e223c4138388829b1fac0b9814c84f303c402e82e3014a09e495f829d810e022c3fa86cd0f623d449468e6724ee47bc6284279853e03c42d380ad05c6101c14e88790bf62f1c42089d913ae32845f48d4519ae43341af8ac717622ce4196897d000a09e42d540058cae0ef4715800500a90d7e42089d71a8a43344ec8ca119ae2fa44ef8c2b17362adc598835f0b56425463a866885c70b8c5de43e985ce0e941c442e387c240bc078808b00ba0b8c1f482bb1a9a47f42748369976225fc39d8369160d13a617183e100ba0fa415d8d4d23fa3b2c3e5829f205e0d94078829d011617ec42089d913be275c4f18ca11856351466b90cd09d22ec44d98ac7173e2c8432d86570e0e28a471d88c30e0a2d8c47e85a906d2053c0538957160d13a6078829f1082275c6a289d91942335c4f089a513be30ac02e83e90f9616ac86d8bb104f21c1a1f4c3e1205e022c44a8825104e1c8c1c483a9074e3a0404142e3853e0f8481783ef01e202b414e8bc70b6a0aec76582e3176e0fbc5e4884113be30ac4ec8d191942335c4eb8d45219a0fa46908b9f0cb62b1c27443e9957e2ebc5d287a307d116d642089d71a8a43344ec8ca119ae278c45889df1856348468c902f07c20d941f7829d00ba02b443c85fb112a209c1c48385200a0e9427e8bc91df60b8c1f48c7509ca196c5ec890109d32ea459084439c762eca1f4cbaf17362e9458e865b0cae1ed471d88ca85c7169c171429f81e2017414f80a504c61fac0a6c14d23320acc40c922b07d110de196884913be275c6158be9136638aa208caa922690e264ed8c4117c50da63b28fef086d0a7e056805d07c205345ba427988fe120461885ac829b1fac44840f180ba3b6c5138b4f106e1fe402e8da1057a021c1b8829f01e23b6c2088443177a0eec14e85fb0106028402ac6570cb60cb442289d913ae278c650890b17d235144588cd7219a321c0fa88c3119223f40a68b39062a09e466680551bd509e61c483fb04f20da202ac8c311be21144ec8d21194201543118e7d209e033c0ef8df2853f004c369829f0e5d110e02e8da1057a3b6c1b88bbd065a21144eb8d450b5611bc2ca92be8823017476d8b9e853f15f42188abc81e3017476d826280bb) (q (ReplayFast.packedGroup 6 0x10de1748d76884f0ba477344118136101e0458087059e097404f841487f30d540228f5b09ba136c0e6851307cb0eac89f806a85ff0bfc082848b00690bfe1aa804505fe09741bcc2290116021c1bc42ff88de03b41b98355008a39641f282e904b6044417f81a9038e10621f2c2db0a9e2f1c1c4cbbd212a2e121bcc4a1002604421b9c355104e35da1b8c103038e3bba1b7c2c7077e4302059c9d913ae27846508d45134a161c15486a3087a02ca1afc5390a8a1b1a0a3c0e306a6179c7918146860320cc41a89ac85f321c443782e38c8623ca170c8331c610a1e30c8ec084cf088448a8919113601e432b847b0b55098e59282f915de24f44a98f78840b1b343d986fb040a388c287806a845f1b2c7ac419184f22e220aec191031e0c5a0a0cb79264e2eb2096c00523d102b61c28cb2800b02b40028671025a039c22d901902b904be1958aec825b04bc0028671028204b409741e18f5e0a1c40c414d840a1bda096c0050ce24734096814d111e47ec002862f03c2099c8ef41ed8e9a44920c9c011001e279a097c193025a04bc0028671045e07b44889151057507b6002862f03c207b472787fe845f064c00286711e8a3b6c8fd41ed800a19c4096888f0c5e078429f91cb06de39320c9c0050ce204b4447862f034a477c62392d4829b001433881e1025a0b04447412f825e05320c5c8370ff2222a0a6c0050ce207840a687f9122104be002867107c2223c096c825000a19c449240fb8e0a325471440f1864e36944ec89d71a3232846908d451f1e38ec7d983cd04f2232a02ec1c721ad00665f78014800b017400280ad01ce1e3c3f68edb03d9001600c805d03160064002805d05c620e461b8bbc804b1b2c3a38724803303ec6058019000a20e402e812d004a03c2096ce6b16ca3852078c0fb18160064002883900ba30dc044857701e20b841fc85bd01da04b414f85d91d064a841808db30d820e0c5f18639077645e444489d717d208ba096c00500ba15dc41c801901f60b842de83f901da03c41318c0b186e02b40c9812d025e04148fa80850de24c4c5ee8617179210f4436884520fe275c84b8be91e123af2170c8390aee150c29d83731c29098e41c84990fee453a07dc01900ba03ec0a0cc05028103ee1318019000a20e402e8c37138e098c00c8089000a20e42bb805d01f6132c0c9c839015a17e41bc40fb8032001407d85d923a103ee02e8019000a20e461b8263178e02b42bb884113b2275c6508be916ea03ec1dd82e107f216f4076812f024a064c59083a505ce0c2a170c83900ba30dc2bb853b0c1a185c67d40fb8032001441c805d186e098c5e3884113be30ac3b780fb0aee03c470a87cb0a862ec438383f90b7a38f4107812d025e0b8458342639e8a0062117c1931641006602e80f1000a15dc41c822700320d7c1718d7304c60f7c117914503520fe424e837120d6185c0d280ad239a0eec8ea92391d0e45ba131c05d04c60b8a1b8c10715010da62778b9a86bf00147f882e380ba001407885771072089c00c8577035206940ab83f8844f003c113422f907215dc85f87b904da0e9c78a8bf509f1006602e901f000b006402e8005031747345de4175994234844f4858682831fcc0a04005803200143f9805d05c605066b28b651121001600c805d239a00145c2405583ce113a002c01900ba473417180ad00aa1fb4052800518161b343d886b51b521bd45e481e7087a21144ec8ca11a422dd42c38617211a0e142c640058032359400c805d239a01543f68bc705c6062c1b887cb0ef621e42fd8b4f108227646508cd7028205d44eb8d4504f2278c458832d077a07d400241759082275c6a2827917d2277c6158a9f166a2c9c1e689b302ea38920c5c0ad1082277c61587ed0f9628945558a6b16562dc43828481086e35945a0405585c60064078805d06be0da402a80a503161b34117418b803201748e68d65169e17ec43c82e3003201746b291cd178e050407883e51082278c458837103160eec3bd832d03ea2ce4002c0051761050642089d717d205045cd405580320da402e835f05c645141dd805d1aca47345a786d1106e0cb442289d717d20154695872680ab0cb442289d71a8a2fa4368883700ba47342fd8b9f167225f418b820f01fa1cbc237849b0b561d6402a8215160d0da602e801904c74734131435f80ba2242002c32d1082275c6a283cd13b2328466b8be902ea0c5421b821f0e0600142d54175877a0f140ba4141968e0da41af832d02810b8e6028018846f20dc4b941ef8f9639b20f2c8c11bd6227c20880fd2229053e1e28141843e0c5200cc05d003203ec5f792be81f70f6c1cf888f10e2209c1cd8be30139029e14482728033006405680a7080e45b45de40a7803202b4078805d014e2dcc51e8a8315862e745c18b4d176e23ec5d7933d02e6211458f89d913ae34646508d2117d2351471d83cd22da2cdc0a7897d15922e9c10f80fa814f029c5c2916d10ce2cb2053c019014e017405284e901e218cc69b8141108a27644ef89d71a3232846908c2b1a8a335c2638279046e4cf44338a9f161a053c3808d1d17662cca0a7d1ab267a45644118829111e440444540a7814e05065e4832d267a2d3a053c0f1003215b427484e5108a275c6a284c7014e45b44578bc6814f21144eb8d45079a09e44ec8ca119ae) (ReplayFast.packedGroup 6 0xbf617e835305c10bf66d785f31a4d0bb61c0837b034a1602167c2250e510af680191f0857344bc7b69284853f0f245a2425b84b61b2c3a788331cb2215414f84290866363c17e8be685633db418a425b8d961d3c419803705d22fcc12d8853053e0ac425e8fcc856314d424d82b1044a119a158c2b11b350a7e36591630049045e41980250fca045a12dc74f0d9620cc01b857b1e2d093e1c38d251bf503962e6856f106a33f2054c5cd01ca02a20e6c85f10c22e42072c0e50215071e944806a821717342b78835220a344a072c5cd0ade039404481ab1aa241ea072ce470216167c009864708d102a62b788350b42039405480131a264b3c2e141bb8bce15d47cf41a990e61ee461e41498f763c0a09dc87110de0e9c61e4135a26e415c7cc412990661d5c42a41258b162de2081c48d08ae1362052c06b19c6346a02ec04506aa0bfc16d8f87119a22cc0e3805d052a107a02ec045006a0b6c1aa8f87119a02940e3806b00ba107c0d48183027d029603380690abe083423087bf06ee136201ac125020601ac0528355008a1d6417f8371006a034c4ff848d08a61362081c0a50eb2040a052c125014a0d5402281cd02921334262813b07ca01ac09a8483266a04a209dc3af06aa04ec6bb82e913fe08cc28782ec82770ebc1aa80d3026a27fc09d82cf082a0b0415c83d7257e1b54747413b81a627fc09a83af06aa04ec0dd8309105620b429541bb84b602244018069049e10541ec92bf148613ac85b413b81a627fc09a83af0022138c11981bb027508ce415882d087506ee1d78355049e107a0a4c3af024a02942ec85ef06aa01140a482d5059e01ac01a80d3026a27fc1b884531c0a06ec26c84330466463c12dc3df083108ce181825a806b00d41aa80451aee3bbc17481c7037627fa0a4c3af024a00d41aa804504ba08cc6bb8eef2012026c41582e7038e052415f82b71d1e47c2119c355008a09741d780a5026a101c11441cd875e049405285e50bd60d5416d876b17de31244fa8e0d0a2a192a0ddc4530022122424e4149814a17642f5809b01160afc15e81211129049601a835501ba0734777409b86aa011404d410383fe0b5446640a5806a25740e3804506aa050c06980e106f235e41d789ff014a0494081806b03fe0b54466918d0eb21db41fc882d071204841f68692824b122c24481218d1e001434a40a5808a0d5401a814301a627fc1d7895d038e02942448011059e048450182bd1ae1048601a804506aa050c069837913fe25740e3848900220ebc09083d7180e4afa090c03512ba01141aa814301a627fc0e3848900220b3c1d78340814b01141aa80350286034c070837913fe0ebc6bc810300d607fc2418ced05aa23343ac8229056e02943b5829b008a08a4045922513e602f446687310eda2dd440391d71de1040e22984db09ae1dac2aa92250a2a21d201ac355008a049408183110eca1db41c481bb046604140838379075e00d42458579082205247418d770612208c09081ff049e01ac20a8453053e0dcc26b4411824a040c188876d071206ec1198379020a00d4245857907da0ebc083804507f22ab434982cf17550fe604585370452135c241845300d50fb61d78d491e0a21c433b83998a3a192a14fc1bb020e041408183110eda0e24092837902ca01141fc841107320af4241806b006a114c275848b053e10ea1cccaad07da123c1cc82e7070209b4035803508a63dd2208c10508210fe61ee8aad091e0fe4208c57900690fe63448f0486f30d5406e81cd1eb50dce8f6843b0a1614cc27d429f837615e4245810702060c443b68389024a0114411882b085e0a7c26b8537155a027c1ee84830d26157479e41bb824a0dcc0dd80e11e66071c2d086a902221464213437382060c443b683890ed61cc409280ed06aa01141b98c0d0362074c5cf837916d22ddc5b5889700a50de65cf8379172a2e1c778864f1d7e014a1bcc84106f2275a1c4c00500c10dce188876d0ed61cc409280ed06aa01140e38f5b01ba0dcc237838886f335142274373835204a4950845309ae0dc628a8517075e21d2188c12506aa0c440e38f5b01ba041c081804501123e4412d81ff060e01ac28a851710e90c46081812501da0d5402283111eb60dcc1fc837103a6327c1bc8aad091e3e842a1822904ba0b6c206889109010de609283f906e6040c1aa8045059e09741bc8105091616e42dd84f88623040c0928355008a034c06e812125420c4426d848b02210c469508453075601ac16a8410820704941aa80450eb20bfc0818aad09220fe426e84db01c2034c950853908ae46e44ee811082071d641aa8045024a040c0d481c701023d6c24680dd09ba136c2898129875649740354125824a02241d78128824b0d5409285d9086e044217fc223059e0972094c12505fe1d641b98355008a04a41888407155a040c0d480812196105424682410e5512762aa84d8889f2e4c5cf805317090bfe17f8355024a176409483af08320f7c651811085ff0d5409282ff075e0c421b8c7651e410bfe07685ef0bd6176417f820309010bfe094812506aa011416d876b119a080c20883ab075a0bfc2af8e05006a1b5c1b88cb71f6e206a17fc2030bb204942f585ef01da0d5402284810ed6157c17f844e89032f1c5c28bbd1082275c6a291a70b59113e26c8453006a))) (q (q (ReplayFast.packedGroup 6 0x34840b183891f710af60bb90d30cda3ee215dcd1f0196154a106d1fb05b605dc8698011001e00e40198aad11661d4c7c3883b0902298412c834910521b2c1068227052e1acc41042558022003c01c80330ba200542b1876b09b905de008800f02ee00520dac005156a219448f819282ef2ab445980291e020044007803305b606d43b587530ebe27940b589a708f205dc83c834904aa0aec4e683331c1239fc84f42bb8692074c5d58307027d05de0da875302d6004400780291e021dac4f284790e620b6c0bb9059000a2ad4193884713ae35144348e09132627341cf8baa836b0b6c0bb9059116600a47808011001e00e4019825d04b20d241aa9079139a03dc15d89e5036a05ac3f187288577158c26c88210de63ce20dacee31cfe347a0d4c2db0ed6352a0bbc011001e21840bb898e82ff1d4c45d4177923e3dcc15d41638022003c01988b304ba096418f834906aa079c83c8e7b1399045e51f81a881cb22f43864029801e004400a8011001e00a4072849c805300440078039006600a44f284910ece048408b85e309b6117c0bf898f0ae218d490d8571001e36dc2cf817702c505fe08b802913ca418c1a04117a1a600440078039006600a44f2849102fe03d44f689f1022e17bc4e6888520b2001455a86190369045e008800f007200cc01489e50ece293408b80e718ba0af224ec02913ca1d9c008800f007200cc2488aad116631642eb80e70b7e31743494029893a41640148df91f71127601484a302fe03d4008800f1062380424e816b21a611e46589045070a41e419084bd134e1cd425f89cd221622046e681f7158112fe2518e0901ee26344c88c2b128646d475b8316897b4114418875b0f76317442a886f0bbe179c621864706ba0b5c15041b58c9e3b02014c4bf0022003c25e89a7036a1d3c0b58769110227c4225817f01ea256c014826121a611e4925899307e20bf483c44bf836a1d3c07382bd86822ad20dac011001e06d415e8ab5098a41645089079097e20c425185a710d2264c7488e1f0be6337a262c2bd1f710d064309058857b00440078039000a039c09b8833057906d6008800f097a269c4f8817f01ea22041948341131e00140738137036a264c98e90788683004400784bd134e22043a189f10896128c0bf84c513da0d0430c87cb0b0e25ec629886120b2380491744c58022003c4408e91132613146d79078898b05fc07a83290022003c25e89a7263a27c225ec4a30022003c01c811701ce2ad43dd886510de064c6d1899c82ff12f40bf84bf84c2434a0bfc4bd106205fc6389079000a2ad4008800f007200cc25f89e50922418c84c89ed13e2273430c864f183912fe25e883102fe38040b588b30022003c01984bf11020f5454e89cc82ff22cc008800f006612fc44084bd1c0205ac10c8005156a1cc43b389e5098a434c23c870b1fb626f407b8909139a0bec0bf89ec898b098425e44bf8ed232ea25ed0592582304c09b8fb8893b173424e44918bd21242250c63f0cc112762b78cfc89231d9c896448f87763792245d0750c7e0a6443744898c7e167a240c71f10761caa229c84508a62f3407a4467840646ea229c8410e620c7c008800f006622cc229816b0e7647ec65c899a88a70c7c008800f006622cc198899b1f0e0052227c011001e4164431899307d621844e2898e886f36ac3cb442b80ca09b4747442790be064a203ce91132509f62bb84f880c31a640908577000a416407a83c9001e004401c8061106a498467e89f1026e176c4c989cd207e41e499e91fa80c3004400789a7000a03d4780806113e24b0400290590c9a0cb442289d71932217c0c98be91e8227646508fb30792220c15689e1134a37544f188b11a423464008800f12b6253401491fb11da1eac83e8d4f20f2273c6f5889d1392244c49386df1ca239cc6c28221059639143e9870920710186008800f134e3c0407a832d0d3204840029059079217ec4ad894d0c9a160c03085cb0b9e22244f289cd13c2278c39f81bf1152269445883ff07fa424c0b8862904fa41ba030c1210aee0014007801100722ab47af917502d601842034411800a416407a83c907d6217c960888303261f2c3668a4f1ea240148464407a0b21a4c7808011001e269c39988411e02004400789a70e6610f44ec89e31a3222c436f86e310be218c3d081931326079c5688f01002222cc007907d1a9e41e419381f71336096416289c301ea0f2472e83fa87f31b443ed8c28868302e41a090e0835720ec2dd81ab14a1096e0648588836b096c0da43ed906a3a821bccc250e550dde28c830f2492166c3254373830207521b8c059030e1b5437d8519085612fc035436f9566001456743418aca01a416e4303987e2d32170c82917c90a1e4318b2684b7185c82341b5850e349c2eb82e1063e096c17e933d0e9e479c6d7883318e20d040da830286833ea45a941b5836a2bbc4308ae0836b06d4188ced116f106d60da82c9972e06e64318b2e836b0ae44308a49151e2b3c5858b3d1b2a2d9c0a0803d0b0e26044c28ca119d2359c47a88b1134240340dc836f059206d428f4303a23a2e8a143c25b050e0bf61738e4f074a21c4624924902f633ca143cdaf0e9e20cc63882fd0b324cf47d38303050e2df45a3877116610a1e1818fa71f6a2cb45958b27050e2cba181cfa915dd) (ReplayFast.packedGroup 6 0x33c2229c7651a81113e418917d143610e600784378cf62a8221ac3db05bd109e09d8ce30c8a0ea443944118cc64692203c6cd0f620f0e43786f50683146466742bd96c62bac7898b06850b21cc3228c0684fb2d1457e8a65171909c67d48ecc844f1e6c525881d0872156c27b41b596fe2d243e68b3283272d944468545111d05ae17383a5070217fc032816a82e721845c7416b80d20a343258d4e82c70e94439816b02c6001409bc635026d05ae1d2887110e6147401c82e7027e301c035912701563c3a09fc065027d058e1d2887110e6147401c82e713f20a34035813f830a2552086c2e7074a0d4c75983090616116c06e80d3021a0a2403588710a3a21ca086c2e7074a40a47654039874a21c44398c7919c61f1c0bd85fe80673f4c219872a80232ca45ab877115b5003e0199059000a2ad4008800f007201ec0b588b30b2a05ca07ac2f705e605b4142919480c3312c3708ee505ee05b41428e128067217c0c9800f00c2004401980f513fe21e47dd827c806721e403d816b0022003c1f784270da204fc8dd87b100661f2c538879907d6209c430898f059a058c4e28a00806704fc8dd807b02d6109c36880291e0201844408343036a275c64c83ef0022003c431810d10c2264c019898f156227b416682070c5e0e9c846413f884e003c008807b02d600a4780806111020d0c0da89d719320fbc1138861131e09c4086803313da01ec0b586d10022003c09f882514e1089e008800f044e279403d816b116600e43e592e50e51089e36c842700f605ac368800f11660044014806107de21e401c84a3044e27c44b282bd0f961ca43bc87ab10c21e5c4c784ed089d0af621380291e0201844408343036a275c64c83ef0022003c431810d10c2264c3268435131d089e251842700f605ac008800f0896089c138c7db0029089e0148f0100c222043a086d9084e01ec0b586d1001e22cc008834307de21e401c872914e20fac3bc88270f56218467287990f2e263c30b84ed10e6271413841b580522114780407b80523c040308881041a03d41a1873b036a416442489d717d201ea106c2270022003c106827d93260e7c8d842278022003c0148f0100c2220439d89ff20f20cf442389df185606d441e9058841b00a4780806111021cec007801113fe41e419e884713ae2fa40da905906623f5a0dac061110200a4780873b041a211c0da89d8841b0184440802906623c020dacd211a32004400781b5134e00a478080611102083483c833d03ee3aa44a882f2841b001455a820d1b9605ca106c011001e06d44d38061110200a478089ff01ea25a44eb8be9041a00a478080611102003c00889ff01ea0d0c4d58993074a0b9c7248d4f119e02f430b8e7d13e108360da806118ee08220dac20d036a0e9476c91fa836b004400781b513e2001455a8061110200a4780873b044e27b430c8f09087a21940c987b10d9a095437d84f700d2081a12ac7b10d9a4282113c20d0022003c506420d800a2ad4008800f142506d6030888100523c0439d8011001e06d407a83431092275c5f489ab13263f3c8fd41fd906e075e3a686cb0e5505de07e826680c3004400781771326018482c800510d22ad20bbc06120b2001455a8011001e21940c980150fba00143d58177111a36ac438836d1e9905de411843682e721940c94117822e04ea030c06113da47ec008800f10c6101a0b1c7b703f904fe008800f10c604344c9864d085628d2030c0291e02006407a8bcd027e1f2c34c801910f2004400792c110c2217c4c7819307d601844118825104e10ac66a844f217e3024090406193ae2fa409f887d003203d40148f01065a0c5442f8193001e0044430898f02c6351464c8039116647ec0bf817302d6104438180610b5609f4869416390f604fe00c803300523c0407a8a0f021b3a6c07a403390f20044007864d0cb2194c869898f0aee089c41383eb10c6217c4c983c3032500660078011006600644c74033868205dc4f680291e0200440078039006622cc0028ab5021a1cc48fd82db027e097412c816b063e0d241aa81e70e721ccc83c89cd13ca46ec0b189f108c6136c22985cb13ae3b5c86941638c323722086c0291e02210445981770022003c01c810d02d6005409fc2db01861d4c3f180b8821b04fc106810d105a275c6a289d91942001455a817713da004400789cd03ae3b54033817d1d5e3b9c4f88fdf20f104fe0b189e513ae35144ec8ca1155a001455a817713da00440078039027e273476a90d3107231a44f88fdf13fe41e209fcaad000a2ad40bb89ed00523c04008800f006600d44ae8355027e41e42f280bd064e27c430c8898841b058c4f28177036209544e6810d8022003c0b189e5021a083212ac9e1134a275c6a28005156a27b4008800f00722ab476a90d310723a0c634864d12da27c2106c6ff0022003c8a0809a82c7275c6a289d91a4232840028ab502ee27b4008800f00722ab417d90d3107208344e68cd313e218642c3844b237647ec16d875f02c508364eb8d45000a2ad40bb89ed05f6434c41c84a313b232840148011001e044c0da89f10bf218647ef8cfd0b12161c83c882d017a112c2339298836b00440078c13002905de0bb81b520b105de008800f02ee434c15e8fe70b9227c412a89e500523c04106816b0e7247ec16d884113b2)) (q (ReplayFast.packedGroup 6 0x694117451f975a2ed4585832307d5043e3b5810e87d73aa46aa8c2086230b9c1c042e38f3214fc3ce41a78fde3dc20d2c57b0af202020c4c0df030e167a0a1c5e706a603840a14027804e143437590ba8183380c171828480870e041bd81a507d5008e28f845b02c6185c01180c10ed2062402181a717162df42b2835b1e2604a45ad8b9b1d262e6443284071739069e021845b0c2e058c28f8023018206243b481a70c2e058c1888523162a45cc56f452388b6058c2958ad5162e22145928c5d0be6148c2a3c865163d14ae22d8617183a2b8443084f919be17cc291886515d1148e3d587dd10e2205c2af900486232d0c5878c1d15b1069e021845b0c2e058c28f8023018206243b4835b1e26387c0948831034e2e5c5b38b89176a3a4c5d68865080e2eea0d3c86116b22dec5c78e9310be2e342038b908087116c30b81630a3e008c06081890ed208ac1b28b1316822dac0218e1f1062069a021cb6906422db45558a6b15ba3bb42cb81bf1de626244c8898b19be243447a8943134617cc283811d1c1e405488a86a5094602fc02188b511ee23240a585230bf9062613081890621069e4308b788313098472b854681832dd40118617031203047898e5706b6069c5b1438399420a9c1c18588834f069c5d4844b0b0e25ec6a28b851ba62ec20d3cd970ec620c420391e8818306245ba845b02c6185c0d3853b15d62c846ed8985197a03041c288710f422d8c5d880b51b8231e45d441a796ea008c0b181a715d50e0e3d08eeb02e90a9e68c8ca1246d092660f9170834f2e1462a8b2083132dd4011851f08b6058c30b88330eae04a4429835b0aaa17cc2ae8189054e3d545ff90310fee04840d38dbd07061b4c246882d0e5614ac124864b200a15a408184d9994a21c2153c3e307c2003c3fb8f831a62150429b82a7229e09246ce84d883131d5c41987ed046e06243688501035a03aa2b2cb1916fa3074571455d88b6151a2aac45b02520d6c5ba80230a3e058c30b82470a8f221c4308b17168a2e2c8b98ae0848f1bb412383e307c2003a123c6ed17fe40c40c2c68b001d008e22d802316da2dac329864f16f22da41308b748047193422d80231062222c44782c107c6003c61b87f3016b2e4c031c865176d008e326851f08b6058c7d38555172e2e8c5928e5715de3f7c4c28cbd11ea2e8c5a9853b0c2e2bbc024806301da2efc05a80c103ce0e144388c49030a05ec3d0853b16ce20d43b487bb10aa2eb46e08bb50a8e34bc2ae8247017243dc011455d84b2202c3934547905220ac05d85468aab116c28f816310c23e9c58b8b8b168a20d414f8b931c3e2b8480e838510e21eac2a9c85f172114ee41a8f3e8a3f116c1ab839f1e5614743258181083e0b6c5c9845b1e5614741cf90c707b60d5c3258181083e0b6c288c861177d13ee5888dd316290e6e1be839b02f601aa06cc0d90101123e5da8b53161626ac59e420d87be0f741064483904a454221dc20f091d105e2ba8573010106ae369849724ce19d40d543e588d22f4404041aba2ea06ac93340e381c619042cf42ff987a1afc701886f0a2e1f2216acce1001d0a5e4fb8a5084c72d6c3298b66838f0f641bd41778fe2003a0a9c3d9001d04b6035864b05aa2eaa06dc57f0afa0202042c5c70b82124c2fc4083835a399201bc349006e021428d85110a2e147406d83af226e02043698573150a10ec0248495222e020c17f800f025a2ae44198c70825b072c696841881b7036c2ba85a281071c6c41740818102020a042c3491f3a0eac0e34037825a362c41382e9105600dc41683491826054c77e8ca5010a1f241f2829701c21f2416a825f04ae0124111848d150a1c944968801000a13ea0a9c34908ba146c65287c907ca0a5c0708152825b0d243a987590e9a04b428d8d8b194a0f940708e111a9104b609680858a3a3522041c0850106003a096c74d0eb21d4c17482e706920eac6c58ca50f9225941f282d501c20124241871d0e3208cc0bb8263025a13ea131d235082d05de413882d1056001427d8f8b1115054e28d845500d601246b440b38b4a168c2b785f680431eac3ed875310320b5c40b8f8902a61b4437f8bc10f321e5c2858cf500d6414c01084e90e4a16448ed8db480432e245a9832d174601940108aef01ee02cc43a8be31f4e43ca059c06716a60e141db90050572098a010c06500ce2e245a9832d174608ac5678a8f1492011428f8b251ada27644eb89e31a422fa46a288b1202a02cc43a8385200a2cf41588de9002e00840bb40b397122e8c30b8c4317c62de45cb8fa70165147e03388f31ffd05fe3ed86d10f5a206c285879682a71d4c3ed851f05a2054c007855b0f56205a0a9c51f05ae1f6c3a9854f0da214ec0bf8727104a054c8c0454f8f5a158440b453b8a3e0b5c3a987db0da21eac61e87990f2e205c43b85910a16401228fc7530fb61eac40c4513873a0f6420d415382a636d2282c3591d5513e65c48c4517fa3f1a277c7e70fca003a274c6d12211138e4318869171200145bd43a395be2bec5ab8b69090e2dfa087c10f074513763f19052899b2f14234437386e61afa265c0e1098b178424444bf90c621a45a98005168912f61a780450eca080c2a78e2f1b1e209c1748457006d127639f884080f71a2c344807a892300b401783188903209c42b446786aa) (ReplayFast.packedGroup 6 0x14ae008826107d6147c011876906421d3c00882610ece09342958b0b091e26ac7e7814125d514ae0da80230ed20f24610886115f9147e0da851e87d7004413081b507d6147e5928861162d0fae12680230e621da43a78767002209840ec851f047724fc6158ce91276346457a82191b9a07dc19183eb0475147e13081b500461da439884c115fa13ee4308b0a898324fc6158ce91276346410c8dcd03ee45841f5c4a720e107665ae8b1115ee2cfc5af8b6703ee0c8c10c83c91e820fac49d87a11a42462a008c1b500461d9c0088fcf03b2126e2608b2883b300447e780230e9e1da412681d916022ccc5bf8b4924a22e920ecc0111f9e008c3a7876903b22cb458a8b4315f636045c041d980223f3c011874f036a076424d8b3483b3008c3b481b500223f3c0ec84791b9a09f657e886915e509c658b827d165d07664de89091ba50046011874f0ece1da4398801116d22d5457c8b712552086423c8f1e80230764727861700461d9c7488365036a0044089874f0ed21cc4126827114ce28845ae8b1115ee2a9c59f8b5f16b60c8c10c83f1089a0e0c4998935184e33a46158cab1d5209ec383877d09a338ec4e44383889a07dc42c8d1d05ee0e0c062891d0a5509c601187670e9e1da412682711afe2634615904884e30764727861700461d9c1b2874f0ed21cc4225858712f626046a28d67098e471c1388dd309f60fc457d42718046112c3a787690e622c749348b0283b306d4011874f0ece1da4126827103b22cac5968b29092a2cd20eccf2903b213064348b5883b309c424d849503b22d0a24dc869171d125674986170cc204fa180cfa90a4509c65808b33169235fc5d28e171355085e7d481b580461d3c6fc80e68023008c3b4835d0e9e1d9c126801110ae2094418830101d23f3c92c8cb10c7e261c24440e990c209c2008c0230ece1d3c3b4824d092a17cc74880e900222cfa074c1b501d2085c56a8add15ae2b4c56c84d12639085e2cb89891a42416c1ea9065042e2bca24ac02310961d9c3a787690bbe3f3c92c8487832610ce1bc83c382560e8e3ee813e859f00f48a44271971a2d6457e8b1715c2121c5b540e987462c5205dc089010e201205cc0bb0101008e07480231c9e409c0118e4f01d21eac002813e804703a43e18ca9188602e4405827110620984446888b0256215420482b302420b74011819284e303a43d587c317c606060e69131172d02e607487c318862f8c3d58ca90172008c09f412b911a06b444540b9825609c442a80e90f8632a41678261078602e491d818106f3003c09087eb0f1d0606624818100b20d741ef841a817304ac16783c301d21f0c3d58ca9189202e43f5800f17c60de45ff83e3027d0de60d6837887873da461b4379827e09ce1398a32859f03a43d5824d059e04ac13887c318862f8c30b849b0f56093442987c318862f8c30b87a10bde07345928b0b175a2ed46538c4485d7073467b42cf825609c442a885301d231240c0817b0f86310c5f1824d0f5632a402c861705d60d7420d83c30bae0de405c808b09320b3a1e1c5f306f2207c2608d110e510de627783d9027d0bae42988550bb64084219882b07860bac1bc8081092a02e43f1849b839a2c2c5d68b791b2a3a8a219c49b0da620bc21983788937126c1bc88291cde02021e1c82b2462126c7e98c250e4909c607487c317c61eac0b1813fa0be267c59b412b81d21f0c6218be3049a1eac6548831104e31240bd80590f4204ac09f88311066209c8f8837d0776073428f8b248257008c8f840e9878620c44378871025601a407486430c72191c28a827102c6148c0b1886f0c723ea2138c83510623e9c41983850c2e09341388f2b05b615fe7d484c996162eb45bc8bb5125e1cdc84c8ea284e3061c9218023077104ae1e1883110de21c40c3806b11e62fc48028291104204ac31786b904e112965c08663171d04ae41882a10256192c2f1827184e22172095c833106237e409543c390de21c40c38853078601ac5f890050522208435c82a10bc613042bf80050256400c207c00523e10f0e42a818700d203a432186470a2a103c9218023094a0ee2126c75b0f7613241e1882310aa21bc43881870522103c03585190a2a3054126924287871eec3ad83c286830d0443744c98f761d6c41085c30f761d6c410882310a621bc43886b901d2061c150806b09920a5460a45c39b62333a2dfcec300ce060463045bb911e0f7c007441d8eba39d2169c2d307ba10721cdc51d00b20e6a2dccc3d076234ca2dac1d30bd61b22166c63f10ed00e63d886cd001a0b3401c437986f21c922d4c6f70dfa1b3c6d188748b370d3c9814599a4ca10ac29f8a06873321cc1cc887089b30edc26c456d962a3ebc32c8005164915a62b4856c8b2320c4815458d8ec639622c0c3af18921f0c4088df5151915fe4378fe110e115f63658ee089af0ba404042058afa0ed41db8ce3040900ee01d84d6840b30f4437403986ee21d2005c0390f62380c63c800b030e08122bec87110e61f1c61e40d781ae02020a6c7c7029912ee25d91768acb19ec2b2457b8a8a04822b6c6cd0f6231e4437818700d60a541b890a68ad31edc4378255988e146412a45658cfa003a2afc2fb16d9157617580808937126c29a8d348aab1f7c3f0800e8a571cdc460904b22d1148e7da8b3c845f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d417785ef007a3c4c6cc885101d20b5612383a7147e310c437424790e6192460340758bde42a42c88e3880e701cc03a87d68253045c138403d85fa0014094803d086a386201ec129048e09c441986d10fda140480c8237007a04ac1f082d4848f0bf400282471c310c1e08290ca85fb2efc90781371c650bae0d689b8859300445df427d892e2a4213cc183052a0c1c1dc427181d2001400891e884c32d3442f8b52849b2c7c42f8b24826f001409b845b1b3221cc2f390051d4e371a094c35b0251089e5ff8d3103160f8c00742179fea310c3e38e8883ab214c2b487728247048c0dac35f0a720dca0b9c123028b067c76141239d8616fc0ea40e9802202d2072c6890fd23be2054c7f30fea003a01ec501046e06b40c98120804711e478f8dd2802306d4011876701d23f3c24d812301d2008c3b4824d01ca3f3c054801116022ccc5a4925116fd004609180e900461da41268767009600f40728967002219343a78fcf015206d4398814502e646143e5878f0a46198c1a6417381d2008c3b4824d0ece012c01e812301ca259c7e781b5136e26fc690894304e2048c07480230ed209343b3804b007a03944b380110c9a1d3c7e781b50cc6193c29183690f1e18fc3c240e9824602a401e80e9036a008c3b387690e6209345b78b5516d62be45a0817316d209841f68b7916261304477417388f2373492589bd16562424748855e824702a401e80e9036a008c3b387691ffa304c5aa8b6b15f22da423c8dcd137a242417d817316d902a607480230e9e2dc460980e900461d3c5b88fcf0ece093401e8769009603944b380a905922ed2072c03d0ade048a054c0e900461d3c5b8803d036a1d9c3b4804b049a259c2528010807b00f4822803d02c603a40da8f30807b03a40da80230ece1d3c3b48731049a085c0548fcf16aa2dac57c8b7115ba2c4c9869229067600f448d8eed04c2218467b40a981d206d401187670e9e09341138b1d16e202a407284a5176a304c164422781d206d47988023036a1da413e80230ece06d424d80230e9e1d9c12680a9036a089c570886915ad089e1ea84e31659085e07480230ece1d3c3b4824d16022d745d28b6f15ca02a41ea8b7e81d306d410b80e902e73a4413c40e985d605cc011874f042e160c0da8769049a03a47fe83591f4e089c795887110de0e1430b857e81d3093401187690ece0bac0b9858319ee06d407442eb8046085c3b4824d05d50b3e35d85b8844f1f044088bf119d6107a0b9c0230ed2085c21a81b5106236ec113800f0fd222342c1915105be30dc29e8172844f008c3b48217086a20c40da83c2842f06d410b883104c2089c0c982c91b5e10ca113c227042e0984418858300461d9c3b4824d1d220bf42f9835d10ad089e10b82611062008c3b4824d044e3a4417e80110c9a223c61b83e306f1089e10b8227059306d4008823b8c9a356409f4227842e098441881b50ff6121a10bc0230ece06d410b8b5910c22d9a10bc1b5044e058c164822702c60ae41d1823b0896008c3a78769042e2d4c5858bb515de2a241674217844e058c10b43a3844e08ec0b181b500461d9c3a7873107da36bc7d383d107462e6c5be84791d26104430b8e0317390e8e30c8c2312f635144319280847706d412683ea844f093401187310ed21d3c0da834d044e21845da422780461da4398824d044e2d245318aa315ea2c3c2258219064608ec15883f0844f093401187310ed21d3c0da834d044e0e8c4308b248747008c3b4844b0e62093427d8af1043213044d58f4125d50d365c68afd171e2e5c5a28b1704320ca42608f4085d70d341d7858110e10b7e03480650c963572091c5e70046093441a83ed10ae00443268d131dfe048c2cf85a10c8e43aa0a2cb4316fe2d5c57d8b81165a26ac2609045162903960088c13028a00440da82eb01ca09e648f813e81cb00440a282eb036a039430b896b027d039612680230e9e1d9c0da80e5028a004417582df07461da4398827885bf0b7c7d48b6707a32e2424a8bb485bf4b4c5bc427984f22be47ea8b7084f309e465085871f52050213cc96f1312471c2ee82df098e0c8c6108dad062a0c5c51c8b5f176a09e433285ab042a084407e917e85d706d401187670ed2093479587ab1022336c1ac82ea8747039400880230ece1d3c3b4893b1282346465089090746027479592a90c2e1e8416f85871d52112c5af43a380462504484874f028a00440da87670ed2093409f896b1ede185c1c2928110c6132216fcaf715f6374c5814145836a00440118769086a36ec418814507be003c3f48c370a6e14f487c8173827e1eac7104145836a008c3b4843510620e8c44640e58022008c3b3874f0ed21cc41268b1b16022d745d28219064605cc5d6883104c22dfc23c8dd301ca26443e5814482e70934011874f174a1da45808323043205cc18a83bb07a20b7c5994173849a008c398874f174a1da45808219064605cc5cc81b5171a1d9c5ae893b127e25046508c2b12123cb417d8ba72046362c7ef8b6e82e73a4448f8b33174e0f4418a8c2d187100460da824d002209840b983eb971a089e4308bac83b30a2c148822682e7008c3a7801104c207645da80230e9e06d40b941d9849a008c3b4874f0ece004413081d907d6147c2958a6315462bd410c832305622c9c1f88fcf1b85) (q (ReplayFast.packedGroup 6 0x20c4047885718ba026409f81650ee60d5c0b980890369064e0c9813e813304fc04c81938aca1fd41384099827e023c41881930132215c2248fc9111e48cc2ab8a98832704fc5ff82c1011e20c42248fc9060e064c428807504e104fe418835b06ba04fc418808f10ae0d4462e87fb1a46089c0ce833504764064631808f1062089c09f835d1a461fec6d782ff0c9a06745c28771016908ee0ce80050ee62e045a58ae704761dc219ac6ff06690d76418822708920d4a1adc677111504fe418808f18ba089c09f876906a50bfe4488b6502e504fe17f808f18ba04fc19ac0110ee50bfe418808f18ba04fc1138767060e3d4c23a812b001e0f744284227911a222c1f085648327058c04788311a46064c17c80110ff61594445817305fe16dc3dc87fe811f023c09fd01904e1023e113819d0ba6138c2f685e9044e0d6c0028335027e3564326808e86b7089c1a9c0051c310cd64c88943044e06742f68005027e21a42278ae1199a2d12113c33507c60f8400788310aca222c3f482270ba617a42f6835306b326f448492b686a70cd41f183e1001e20c42b2888b0fd21f2c29c8227077617a42f685df0ba62e145d88b7515d62d8c1ea843f230a2c1c590858d17510d3657080cb16d50cd602d8270864340c42b28bfe844f089c6af8564860f17a43b68c5c830b1a240c2430585b6158c69d42fd8c7a2742174c55b24790af671b82978aca222a142c2b3001d09ee33a8679001d09e6388836684eb20647b3880484cb20ec0d291750b7a041c1838296849f1d442ac8816848f1f8c1ed8f5484031a8c353850306d506360c6814a83ff074c233407b841a01ec44741d98b12161c830916a83ab11bc15441c98cbe14220ddc861167906ae3ad88528353091c82b8e02833b004459c41659062339a046c08d02c3103c09f408d811a058459e408d82ca02347d441658f562ce20b0cb3902b700143d587dd0cc2191461e864303b20a120aac8a31bf9006616d85630ed606a441087c3189232a488981d10a8a404c20d82c10031051e69e87bb17e2402c43b82011879050e53a83ad0b3504de39f849d186a1b7a04fc8371db61d4c3f18cdd032604ac33b856505d6027c78e86d30e52158c29a41358da64a82099c4890c7e397c06a408f8b4e023a094c321049d04460828dbc821b15e40d5405f800a017a085c7ed060902060aa8080820b056c04040d581aa0202069c0d3010103ae0b08080815702ac04040a181420202009c01302c903a630c87d481cf187c27f8f08816b005457540999062286c445888f0fe60f7c014408fa57216b46e98dc480eb20c402d83e307c210e202dc83117fe22343fa8564807b389c01e404b9e0e211201ec00f0fde03aa01dc5a70d32193c04c91a6804f0f4c15688828047001405a4015802a2dd401d8b63004617b45cf85db170a00f40738b930c322ec43278e93175221845df8831095e2dd45cf8b85172618643278e93175209c41288568804700f400a80e71726144400a803d01ce00ec418917b1ac6075407440158bce012c00a8b930ae204140118275148609c2011c5e7002a2e4c2b88105000a012c01d803d215609c431a8a4301aa29f40134015802a023c59085e710c2337a00ac5e710c22efc418917b10c22efc418873100b62d3c025808f1642179c01d8b63007a2ec4583877308ba1bbc00a8b9f0046250448482fb170a15bc03a8cfc80472ec410c832116c60c64076810b170a193c01140158096117423288310bf6179c01d80150c7a018c21b8a072522159400781c91d85005641885e710ae00ec08681330b3e15d400a410d8d861b2433d8566820b037c31b859e80b7362c138404b8bce00ec5b1803d176204148078f5f1726012c02d8ffd1b162efc5c28bb708f21042025c5e7020a00ec02581bb007a043408880df10ba215c3b9882319c6085c37d827910e10436082808f1642179c01d803d025224ec690810c82532d3c5838323176208648d08f4104ca085c57f410d811e2c840828b070646179c08685a1017a0bd417b92f103ee2ce410b8ba8821b06ec08641118d5e3a12082c5e722f620c45df8f5f1c6502660028b92811f179c01d80e1020a023c04c85a1021b15cc00a40998076041404783530bce12041a985e7013244dc0ff8081085a11640c4806a811f179c00982e90aea06ec0478f99040614641f2410581c20d4c2f3804b028e3aec0a1819d020a0fb4088896705d2119489b8447061904160a183530bce3aec0ce81bb2276044203ac105021606ea01dc03b00ea2e4c002803d01ce137c5df886304e22ce45218f2a810f0864191873721b901d601d83590bde37442884043810e010a01dc075170a00ec1f68b20807701d45c291c3160e2d3c17788350bde00f45d8811310a640ac3988ba910a204dc0748219021a2b1c543836507e210f40fb833509461dec16a8b75089a04a40b38d1d019a301c521893318ae40144378ce908de145401d916082532b1c52088c1139222e437080411461043619a88591aae09ea03acb4f0bde128c01e8bb102262b1c5438a41021a2c8403a8b7501ce2e4c78982bd064208644308bbf19be16443988ba910a203a409483650ef62e7c1f88619089a0e0c4998935184e33a46558ea904f61342086c5a7007a043459c83530bde358c2408825106204d402f8fb480eb) (ReplayFast.packedGroup 6 0x2b3c16e8095012627844f189a511620ffc1dd90db083f193444743e585ba0f241f242bd815e2a5c563876b15460af456783c907aa1ccc55d885f080e2b0a15ecac700e201bc0368051009a013c0478a9f02b6219c49b408f857a38dc3f4808e80332b1c20f8a9f05ba02bc54b80910126025c2028a93073e304c00c8aab156e21144f08d15134a047c35680cb0c2e352454d440585b6101220fc41f17e20ecc0578a97158e1dac16d8c4919fd107e0578a9710c62b3c563876b05b633ac6bd820d083510763b28203061220ac6b784d68817102c20e836f86de21a454f441d88160aaa208c30500321f045f8440f855e2a4a205cac707e20eec1f58aa307b62b3c7488bef156e2acc329835e87ab0b741ea440586aa280a1f8c13b05ba0e6c1f28aa287370e7c413809d073621c21f5c2dd07cb287c0fa43d59c52341c0fa413b827627841ae43b5810201aa09dc9a5076a2b3c1b78839155e0f5409d8ab70c9e436a1eac865158e1eac56142af85ba024404982ae876b2694049809707922a8c1da8ab70d56194c5598bef158d0ed61e48aa3104e0e7c09d839b10e50d7e16e908e86bb0b74422434b8c9e19641b7434185ba024404b844b0e7e11b4423430d8e7e211a16ec2dd065a2a8a16ecac705ba0c9c54d42dd815e2a5c169c3af19d63302155c863153d08f60578a970e621cfc39c8abb157e1efc0b9420b8ac20b4c1ef8565001e1b1428e923c840f02bc54b87310e9a0d7c420414d95562a9c39f884108960d72057c30d159601b4037804f00e2013402880af117e1cec04a809106620864632823c81af03b426740af815e081c563814d15360ed40a6822b01ae082c3a3882b1fda1bcc1a0420b829a2a6c115820b0555053606b80af05ce058206bc0d706962b2c16e81e7009e0144036806f00e201343c88741066205321e9c8410c32373a06bcac701ae004456540d78662035c553874505ba079c0a640d7809e01c4028806f009a01b4057893701ae20dc1dbc85f159d035e11580d7158e1d2c36591631f19035e56380af01ae081e1388aca81af081c83b87bf0d96118c2498aaf091a11bc3a5822b1fda035c20b85a3076e05ec8d680ed01710a3e4308ab2840f123436582dd083a1d2c11587bb0dea12ec1e9820700d60a3c410420780ca081a1e9c7bb1cee21c21dbc31f06860c2c1d68aa282af03ac0ab42dd85ba2a6c1a58acb076b2b1c155c33d009e01c4028806f009a01b484e879103ee1d041558ce913be443a1a5c0af04e10b7616e834795960c360088ac685bb0d1c16e80bd009e01c4028806f009a01b405789370122024c18687910db627844f18d151162047c54983b506120d2c55181f5079221941b743b5870a0ebc77d8aa2868f0c7c1a18309075e2a8a186c6cb017a0244049884513be27846b38d15023e2a4c06e8ce30df61bdc21e87310e9643fa16ec2dd15260d1c8c4830f15460e141da83b71df6254c685910f10923a2c55d8731154e1b2c05242dd85ba2a8c1a1884513c622c48268efa85bb0d2c18642af81ee04720f0c3c903e905364218c8b0555022e6d481e1029a1ec437a8e61011614349098c431bad07865588f80815f2b1c057822b0da21f6c3d587990f2e206440b81e1055e142c16e83d197e23dba057c0af07a20cc456540af815e2b2c1e8c74f158d02be0578731012a024475289df19d2359c11e820f158e1cc43688091012e1f6c3a8872f21122a9a057c3d10e621b44412882710661c5441d8acb155e02bc5538751158d02be198804f00a201b40378071009a1e441158091012e211c4ef89e119d2359c68a80af055612e40f3843d08962aac1e9830f0b46016492487970f32143c145806a87a7024c05e80e10d222a4a1e8c747158d0f0e63384b687471b44738425384a61a9a09fc13f177d0e0e16a893886f324ac165437388c6105c2d1436b8ebe3e221b4c9f705d50516368814486cf1d4c7c4435f991a471a1aec9df1ace43fa1adc84113b232848308f091c7645a21acc4551c0e16821abc7cf1c790cd62ae8380810b20ec0424321928e06ba183c6cf01a503a632a80e885ff161417a42e594d221ba11dc0d50b4106ae3b08cd080eb01d4164408b8d9a36a43d88e610dea281c2308457011628040d542278aba20ba0dac5730b3e167406f8a431fed06ae3cc879d0a7e13da0b9c6cb224902d659083bb016a2e4c5cf81731709064e05a8b93173e2e145908173880a3b520b2c53d0f3d05163ed8798827f1b6441f8f950e6600845da41238ca2186c2a586a2813320e477c888d07c20612047c565122e003a03ac8630339016e04c805b011e20c40d5801480b7016c03a844f1062023c04c8857114206ac4458bff1532102c1af4075811e026402d88311a4631743b18761114206ac32686772381016e04c808f18ba1d8441881ab024601d402d87b10d9a2d948f0856502e5048e04c808f18ba1d844508831035604fc33b814505fe4acc0914145811e3ac209fc831011e026445081ab17620264047883103562d3c04c808f18ba1d8c41881ab160e0264047883103562e1404c808f18ba1d8441881ab16c602640478c5d0ec21cc44508831035649440ce82270f960d645144099813204fc04781650fc61fe43fb83210aca003c044814482cb04fc0478c5d03262ffc16081650fd22034172800e82cb))) (q (q (ReplayFast.packedGroup 6 0x1c62b68b1880df1cc437a8bc680db09b4082815109d601aa028c7ab10e200441cf8b3b17de21a4026404f8ed63e22026cb9300222e5201bc6f90852163a00cc34700322adc027805100da01bc038804d006e1e440478733157e1cfc55382dd0122024c14b8aaf034a20ec249884506be27843268d150b7a171c2ec80d680332b1c748804f00a201b40378071009a00dc3c8808f158e02bc54b873f154e10445518733157e006410782dd153e027c4be8acf127a254c0a6408f809e0144036806f00e2013404a893710be0b7442189d717d22b1c04a816113c622c4567809715460f541dd80b10fc6023a058c01905ba3bec1c2919104520dec4139118812f2b3c027805100da01bc038804d006e1e4400c820f05ba091c1ed88bf136a1f2c1f8888c812b0b7442189d717d200641078095153e3f8c1b74095812a2a8c7938ac6812b013c028806d00de01c402680370f220b7400c820f012a22fc4da87cb23222b1c42189e31162275c5f4897d1df60f5454f838507761eac6414095958e0b7442189e31162278468a89d717d21f6c04a8097154605340478ace812f006410782dd012e2a7c7f18315024e2b3a04bc0af152e1d4c16d817f20061f6c3688019044630a41ce806b012e2adc14b8aaf04fa43542ae808107b207140848320812f074440f851304b902563ed80af152e1d4c00c820f05ba20dc41d8acf155e05347f1829715462a7c55b82db0a9e0e745d5840e811f006410782dd106e37fa01bc037158d020e3dd8bf1059900de16e8845006e020c6008aa28107278c45889d717d2006410782dd12fa07d40a68a9f077604ec0478ace806f2adc01b8aa307ca2b3c14b8aaf10720fac1dd841f06bd00de0578a970ebe1eec7068e4b00672fc44384019815e2a5c0418207006604447578095156e00dc549801901622aea00cc0e313be359c0418033155e025455b803715261754132846f021a04447578019154e024404b873f096610f411d40e380322a9c16e807100de01b4028804d009e038c186879081c7020c0198aaf012a2adc01b8a930baa02bc54b826509320444071835508161b2c56381ff05b60bac64882fc8223020c00c8aa7081602bc54b807100de01b4028804d009e2aac1a08abb0e9a04ca01bc08300322a9c20582dd015e2a5c0488093012e00dc555828f108900de00c8aa701c6020c0198aaf012a2adc20582dd0122024c75785c9006e278468a811d01da055a01bc2dd015e2a5c6ef884915361cc439f803702e62aea071c033155e025455b8019154e0b74551811115260aac75785c9055e377c4248a9b01c608f456342af85ba024404989e113c63454458811d029a03b46658ace855700645538aa302222a4c041840b05ba02bc54b80910126025c5558889051f0d044ef89e11576359c68a81d7023e11bc06584b122962a6a088c095156e102c16e884513c622c408881f482af332c2e08157159d09762ad800e82232b1c1dd80af152e07fc55183c9077a2b3c0478a9e81070064553806d00de013c038804d00a222fc39c8095156e102c563808304ba2b3c0478a9f051e0eec1de811115450a3e2058095156e2b1c12e8acf00662abc33b8019154e1ce404b809105ba21244ef8d67096e11bc4f188b113ae2fa40fa8317154603b408885c70906083212ecac7012a2adc12cc8631d2202320f0cf431105055e336828e829b0b740f0411180320b7442489df1ace43fc21e8aa7012e024425b846f13c234540198aaf012a2adc20580af152e024c0ff82db1526012408f825904ba02f40f383491536260c06583851556106c2e48eff0d621692041c06d00de013c038804d00a222fc5638019154e1ce416e884913be359c4f08d1500662abc04a8ab7107e02bc54b838915661d7c3c880830cee2184567403380322a9c16e807100de01b4028804d009e169c01988bf0e72319c84140338222006455385a708160b740488097029a00cc39883c2806720a4019414d822220a420580af152e11bc103872a8223006455385a7012a2adc20582dd015e2a5c048807100de01b4028804d012e013c08887910e7e053442289df13c2359c68a90ff238e12dc157843d08de2a4c2f08157040f1d4c56341578e561b4c11d411180322a9c2d3840b05ba02bc54b809100e201bc0368051009a025c0278845040e277c6b38111096e1ce455f8133958e1b2c2748ec7076e24da088c0af152e11bc23c81d7157d02c62f08132812b0a5c5578019154e102c16e80af152e024404b884506be277c4f0864d1ace34540418abb012a11bc25b87310e722afc56386cb092e13a47638acf10c6194c54f8ab305c2055a04ac019154e0d7c32682dd108a277c6b389e11a2a020c55d8097012626943568617155e102c41f80af152e01c4037806d00a2013402781d7117e1ce487f843d012a2aac30c8ab3071215dc30785c7158e02c43dd8d60812b2abc16e809101263bfc75785cf0b463c2c5494083955e0064553840b05ba024404980970e7e0d0425b8aab08de3bfc75785cf01ae171a00cc40b015e2a5c00c8abf012a2adc14b8aaf18de432424988290da21b4c56384ef0fc6020c567811105550a5e1a5835e812b2b1c027807100a201bc026806d015e2a5c00c8abf0eb2102c2748937076e158c3ac87e31e3a0a5a00cc35d00322a8c20582bd07ca) (ReplayFast.packedGroup 6 0x8ee1ed839a80bf004402f42299ba62d62111c39323c5017e41882c900be38ca08dc11b0129085643082c88057043404a4019805600641ad42018056006410041d9803200ac0ec42138056006415341f3803200ac0f9406180320182106c02b003245a2103c02b0032099a07ac01901e907ee00c81fa83cb00ac00c81e483eb00ac00c8fc282eb0064015817481e300ac00c80f0838b00644e441ab80560064221419f8032084a0c5c01900562fea0c4c019066d05fe015801918d905de00c839682e700ac00c88c682af00ac00c890e82a300640158a16829b00640159122828f006434f41438032446a09dc019200104ce0158019206d04c600c802b207104ae0158019209d049e015801911cd0476015801920e5046e0158bf6822300ac00c8bd8821b006401588c8821300ac00c88a681c700ac00c88c280f300ac00c807881af006445240b18032231202bc01900ad02be00c88c0813f006444e4095803237aa049c0191805017e41a883300be0e0c1384091834a4c4a01ec7590da200f2043c83b034e05da01ac0e50069016e2ec8493145e189c8ba4049842a087c581403790d22cf201ad25f001d00c6150887705b2310a015c03114c600ac6098a868063024c545832d0922250c4f18093179a2a2a017c5e1091618fc83a84cb0b3a06246c983b88057024c545802b14a638d40158a5301262a2c4eb8be906661242016c2db0ea6051a015c035006e2a3c0498a8b005e00b44eb8be90056298c1e4831a805729ac4ef8d67009229fc0438a5713ae3514263809714ce00ac53d8be9012100ae0498a8b005600c402d40918122124201aca87010e295c0498a8b006a299c42288410e7e29ec04a832d14c502560248a7f0d961d4c0498a8b064e296c10181428123021c52b8037151e024c545802f005a0c741938a5f1d2e296a01ac08714ae024c54588450122298c01a832714b502460498094810f024c5458091190a024c5458037151e021c543874514ce012453f8d45098e0e8c084409181260cc4545408781262a2c198809301222a2a01bc093151600bc016803714ae0cc40438a6723263a2a043c08714de012453f80af14f61b2c04f40af81262a2c01b8a57066200bc0169193221d027e26e8a86806f021c5378a6b01262a2c0248a7f005e00ac016803714b6027c533809714a60c9c867409f813e021c537804914fe20dc0498a8b150e1f8c39f8a7b115a0614445409f81262a2c01b8a5b064e02460488846812f1d6424985d904c900de0028a73010e29bc0248a7f006e1d648a680ae806f29ac0438a6f013e012453f883701262a2c015803114ce025c2c389811ace12d4398873f14f62a1c36582030fc600dc012409f800a29cc0248a7f0c2e186453b867719f221bc0c586ed0586003c28b819f0d89021e53580931516169c26389891942021c199832d064e0cc45298a6314b6295c01a8a67012e161c30b8d48812f012453f843d08963bf453d40878b4e024c54590f1098d016e39f90548093012402d8a6f010e025c53d87350e6e299c29d8a56812f016c5378049010e1cc47fc8a6b106a00bc015802d035621544298a67063e176c39e8a5314ae16348678a5a810f012402d8a6f005e00ac98f89bf1242025c53d809f0162295c04390df22c20cec531850514a502c698f809714f626fc4a189bd18f6012402d8a6f005600c40588cd910b629ac82a8a66813f4c7c04b8a7b137a31ec02d8a6f009200ac0188a5b013e14ec1a88a6719b24154535409f94b64c7c4df8a5700b629bc02483ed14a6250c017802d247d025e4df8943005e00b404b8a5b0632016c537804907da294c41a858d065e295a04bc9bf1286016c5378049106a124418f83231b2e295a024ca8b00922a3c543809f00b629bc04b8a83000a2194539409f9516298c19680d71515025e41c87dd154a08344464049950e01245298333012e0ccc0718a7b013e042642f8a82813f1ea43668cc9013e296a071c02f0062274a024c6ff005e00c406b8327065a0cc452d8a6314ae00d40248a6714f61c443858c950939025e04b8a5681af00bc0168606812f1cec04b409f867e00bc015802d0062274c6ef8a7b13be27846b38c2b1a2a343c08d8a871506032c3af86cd0f5229ac7818a6702721ce44d4404984060d2416d875f04be095c04f90e3083a4cd4024813111a5027e1a4875f04060b6c12f83ab075a1ef453a86fd0d9e454c23080d30091025e42189df18564c7a04ac32d151502464eb8be90921016e04a8a73005a00c404f805b0b6626444a18097151e20c4048885501630c7c248409f813e2a2a057c8651505027e54a873314f61ce45338a87012e2a3c04885a7005e00c43dd8de71046131c4c68c2b0e1e1f2c4458feb111a206409585370509025e04a886114e5016e331864f0592016c53b4095805a00c40028a8f01262a2c04a8a770cb216c448489e11082024c545809514ee00145478031005a19642d8890913c238b453d802f131a30ac6878a830f621b34048873b14ae44946f18a5a812b024c5458005151e02442d3802f005a00c4543809714ce425426391ad0e761ccc4c68a5714f630ac6878a830f621b3418291250129025e01780310e7226ec420409594c60ce452d409380222a1a043ca8714f600ac3b4808714ad02463988a94811f0f8c1be8151180d)) (q (ReplayFast.packedGroup 6 0x2e443d88c7917e2311c28c825c845b19ac071899884172e34366845283ff07fc5c881ef172500d641c8035143a061201ac8391c3a00d20ffc12d0ef62e4c0b0809d182605aa0f7c3af1edd077e6b68b448367304c5c940f3836603cc08c4199887a475a0cac195033216b20a8cd211a3a328468c815503be07bc2c4815102ea39441c881c483df16141c6819e83bf3c2437181f9033d07468228b92836b0e940b0406780ce178406f85a5036a11a2096c12d168a2e4c1188b17021e3a44597412d972608d409681cb9012202c3e08c4917e219140e8841b0d8a0b040d68545001d04b60268b9504622c5c0968b59060a2bf419e8563039621dc2da838515c2304c5b590a51a422764887825e839701345ca8231162e04b45ac830515fa0cf42b18c3d05b220843988751171e211c0f78234825b08c458b804d172a30045c6873f03be04b457e81f7039618fc1168b6a839708c458b8c01171a04b457e81f7009a077c5ca873f10ee0e1462f412d9802077c5c682b3171e01345ca873f046a1f2c1188b17025a21dc1c281cb03fe2b8468f89d913be348461582f5145202f41a6859316f5072e6008b8d05662e3c0968877073e440c16d82350582072c13d84030416495a096c231162e01345ca86170c7e04b45b584ad15c1072e11a82c10396155400787e90301077e11881de856708d43ed87e3030109ee7a59102846b08d412fcc01171908d611a8b9304be0acc15e827b0d6e204c20d42bd85662e4c11a804d172a08c458b82dd10ee1e8462481d10832106c18f82db23062bf2159cb93009a2e541188b17070a2fc42b087c1102e207439882db25d22bf212fc25f17e2190c2b087c10d8a104c40e425f84be09ec62488131e6d09ee2b08d292206205435e425f85ba21dc8898c4880db09bc136806d001e139c6d383b4846b01345ca8231162e0c9c11a412d8c7e191461e8643076204b211ac25f046a09ec5c9881d0f56060213dc3bb04f62fc42b08b9284f72e4c6098b6b04622c5c0268b950ac62d641868d2910ee1cc430b884713b2275c6508be904f62e3c6108afd059a0c6a13dc74718462e320a9c3d702a5097e11a83df07ba15940078b930ab60ba440f82dd101e21ca11ac235172620544098d28846b2e4c11a82b30aca06b413d86971d2248d211ac40d08121b1c16786c4808f01345ca87450e761d045ac8b8f008e2e32118cdaf172508b611a910e840f1eec5c941fda13a2e4a0efcb17009a0c9c5ca415d84060c1c25e415b8f7621c47278519200904a6079810c822b0f1c088410f86ca0c045c98365009a2e5419c810f0c9a077c5c58677040e2dea087cb93070e0d940268b950672043c1de812913b2275c4f1815b02ba34845f488b11be60bd44be8de9139e0fec00b822d014604540fe4129809a35b45ca410f809a2e5419c825f10861cc41b282ef07de37ec09482bd12a602f40768931127a37cc4be81e7041e08c476d8afd171e1ccc39c8b8d16b21eec37e8de7021e115c414882b18220b448ab80b884bf30bc4f142458b9219dc6658a371e09081e422815b965e27644f188b113ae2fa46908387009a2e5419c82070c9a0c0476d815b171e2e2c1de815d029e493432b89cf04be0fea0adcb2f02b6219c5c84207965e077c4318b8b172e056c0b041df965e077c0268b950672169c10388448453025c5c74207809a2e545978387067227644eb89e31a422fa44588df305ea406c1de897d1bd2273c1fd909b045a005c05181fd82020b2c49488e883bf01345ca838705de0ef419683ef145a2dec6b683c113b2275c4f18d2117d235144588df305ea25f41fd81e720da083c0ef822d002e0b1457e8207021e08a2081c31707e6094a06cc0ff062e066487940598b164a8c06740478e961b2c6a087b108c61d2c36588f118860dcc02380d90149011e0b0874b0d96105c6ee85e508c6011c77e8d4111e20cdc62183732122363c2468a851c0e040c19d8059048a31f429f837f03fa11aa19dc0470e96118c6c7848d0206091439443378e961b2c3dd8d4080b3060c02c8372852719347d38f3b0525011e3a586cb1a821eec3a586cb082e37742f2804708c623c46a0810319c6310c06c85a28207105c89584630e961b2c6a08103150a14cc912433388821b7a198ce5f01aa167a197c74706d10c8e98291aa863b0f8c1f0800f0fd21eac1908c370a7a0c743cd43218f56208c3cc831d86da21c2072c83901ca38dc0078185122d05ae1d2839902f605aa0aec9e31162275c5f483c702ba0ff218dcae1067e0d345b5856316b215845f8830d2206185c18e831b13b10c7619f88471a3e1cfc5c7802d17190c6e5ac8b6b194234848168e7b171a079c3af85a8861b1e843dd8b8d0e7e28144234307860e454a17ec7f503090bae03c892a85c30d547b542dda1f230f2166c2db17550b0e399878b09a90776051831682fb05f40ee4109821225e215ecdfb129e37a215bc2b70449046e06280cd02350abe3248c4885570cf40fb8caf221d0a9e39990f4852f3ab4421428f96d6313c5ac428599ba2e4a026c83f009905260848712810708cc2ae40318d9605243dd884d0e8e2fc40418030807700ec5cf427da2e21a4a133c56f215900ee01d8b8484cb05344d8425f80f20de212ec6cd1cc21bea12bd0851649091e5dc8327163d08f67d5927b1611) (ReplayFast.packedGroup 6 0x143c3cd41938022064a014c3e307c200a20b7c2c910c200920b5cf4f0731020636a878d01020e020a2c619173d043e0ce8b3a809b0b245e04047874e09b40b74025810e06040128b45009a2e540b58b17021e2cbc0238b8d034e27646908339028a0e1480282f303ce003428c8ff4828b021c0c0804718f22e32096c38518f1011e5c9804d172a00945a2816b162e069c4ec8d21039a065c5ac8087030232840968b8b021e2cbc3d581b909fa3ecc8028b6b10ea185c621826d032a011c0438025168a04b45c5804d172a172c2f28fa71aa62b82023c16b162e01345ca8025168a0ce420b808703021eac14b8145008e2e3a0cac087030200945a2816b162e043c597826d0f56079c0fb8194839b0ce426141b9832e04b45c58025168a01345ca816b162e0ce40d389d91a4227844d289e31162021c5cb81a110be34546508a2d038a015c6c28979132e2bf40e68ae1053e06e20e6c1bf031218a412941b9825a2e2c0128b45009a2e540b58b170672069c4ec8d2113c226944f188b1010e2e5c0d08a2d012a2d640dc81cd0366072408641cd810e2e5c0b58b17034e275c6a28c99025a2e2c32e88830dce1f4c1148b7a8373021c5cb816b162e069c4eb8be9193201345ca8025168a0ce40968027029e08a47d341a18726088c17a887f2169065e0438b9710be06040b58b17034e27646508d19004a2d140268b95025a2e2c0878b2f145a030c16a8b6a832b2bf40b7c2d70535030e71d8fb31bb235ac14181c4810f05ac58b81a713b2328468c8025168a01345ca812d1716043c5978a2d010e2e345c98fcf00922dac0728b9116f63ecc0b780c316b21cfc2258d6b08e21ed42c581f1023505be0128b45009a2e540968b8b02d62c5c0878b2f172603945bd8fcf16d601245c88087171a069c4eb8d4513be30ac4ec8d211942346419c8a2d0b5e16ac0cb864d1db606ac5c740c3804a2d140268b95025a2e2c0b58b17021e2cbc5c980e516f63f3c5b580491722021c5c681a713ae35145f489df185627646908ca11a320ce4516846f202a06ac5c78cdd0876030a095d0930d4e02540b7839305e9021e0128b4502d62c5c0878b2f010e05ac58b81a713c622c44eb8d4513be30ac4ec8d21194200945a2804d172a04b45c5810f165e0ce45168b9103422e3c0dc8afd10b21cec8af8b931f9e3b6487e8b6b01ca0e1430b8e3b16f60bcc83083cd032a07a409541b9840e05ac58b81a713b234840128b45009a2e540878b2f06722e4c0adced902b61d7c1c28ec482d72e4c0e8812d04a2411c0b581608367027c39041ad8d4616ac2928200834f01345ca802503bd068e293822c80b302bc10688dd00b106560db819507f90106611825300820fdc11f40e181c247fa0d0c1a1172502b6056887483431b2c04ec8371db60cbc66e408780922e4a041c88d188e303a024c7dd0f5621c418e888d200a0ea44118c471a05011e0268b95008e1ccc1058afc804b01245c78083010e2dec0908b97025a068c01281ad034e218c59781a1006202720d0c74d034206b404486cb024220ec1cf89470aba125c0eb8c731b5209041218414834f020c0d1802500922e3c0438b7b024207fc7dd8b2f073e45c452c81fc804b01245c78083010e2dec090883b025a1a4c24c8545004a2e4a0d1c049171e020c0438b7b024201345ca81ff162e04b45c68b9303461a4c27781a715fa0cf4887874103ee36144ec87a11a32093c609828e834f0b6c3a98f68834701245c78083010e2dec0908b9703460b6c809839f0371068e0248b8f0106021c5bd8121009a2e540ff8b1715fa3eec6c28b2f0f423caa090ca270309021e0418049171e04b42d3868d010e0eec1424087809a2e540ff8b17025a01245c780830b4e1a34193884513ae2fa418a820f010e0f6c1ef81210a8216540b04087825a01245c780830b4e0a14346408381062dec0248b8f02a62e5c043804d172a07fc58b832710c6211459789d717d22e4c0d183bb07b23f1418a84ef08de073410783211ec9068e0248b8f02a62e5c096886303462cba041c049171e054c5cb8863165e020c2a941a398260272043c049171e19340a980870301054e51388371a6216ea043c64d00922e3c0968087046e3e9a043c64d00922e3c41d89730c9a2e5c7d48083873e01245c7804d172a07fc58b812d064e054c0418499092e069a041c1a5064e20ec36892670b8e03b442289d717d20c64107872f0e56021c0d1810706fa0dfc13687890f2621bc0418c43239e17e20d3c55d06fa0dec082826f1569054e41d86d10776054c3f78499034e1c9410787312101012602481b307b62e5c42f8b911e4e2e4a0d9cb9303660124096809d85be0e7c1cc809d1ede33ac5eb827282770e7c1ed823b111e22342bd901310163caa03dc39f07b608ec4f5888d049215ea024c04903662daa024c04d172a08c45c681ff162e36941188b8d0092112c0968b8b009a2e5439981ff162e28b44ec8d19189e07e403d88b702763c2203dc73313b2346462781f7089639e439989d91a32313c0f881f91bb2277c6b38ca1089612e425a850308e6046c2c54049809a2e540ff8b17165e08c45c6812d171606cc5b5807b1f522e5c5bd905f17222d6437f8a2d17261eac3ee832701e2369402783cf00922fb203dd05f17220c0441c8aa5143601ea118d12120be)))) (q (q (q (ReplayFast.packedGroup 6 0x44cc1c38dfb21ea05a40e18e9501a1019e2f0863f00ce1dd41c290f5017a105c2cf42e9844a0b5490742e1835642f40ce422583ba178431f8225177e0cc416fc8610355089608f801102ca210c4ec8d19177e05940ee85e10c7e21840d5859d087a217c5d382250dbd09ee848827a83bb077416ec4a105b33a440b041dd816a144408f801105b221144eb907503ba06ac31f9005188e364c85c802485b306ac31f8593045a424412142d7813e04520dac4bf164d06a62a686510d55047e0d481b5023d098e0d582630b3d0b46173808f015210aa14dc3bb1d960ae213dc025200e090a131c1ab04fa09ec2ce411f8352047a0ebc861006d047e0eb88730476024e4309130800321144f08d150002269432986550ca2098c5a98bad15de2ed40df8f250232047c07784a90126274a14cc64f0ca62e220eecbe90335075e822802283371f6459c413796a60d0c5854121826e4c1c09040d183ba034208ac3c50229035e31480d7132905be4378873053206741218c47033503ae16280ea8023004401481d6802305bc0c0829b00a2219400841d783020a6c0b7805103ad0b1610586d50f2d075e16281d6859f20ac36a80eb07010b363128623072a035c4a442c98d963ba210ac26f0fea1e62055d297001e036c119819c80cb085403280aa853f1b443f7829e857b0af43cb42c590be004215fc79718520af6103806a856b218411d42b390c20a1202ec05d009d05be966816f064e060418f82db049e2c9466d9084855f0b6c62483b305c10a7e10a8796815702ac06d821504620672052c2070339026e1d980a480bb10143b582db057e026c3f2805c85374b3405a4291844e0a42114c0eb048508963d08a0881570894114806a8027004c055429786160c3c10181528523036c0ce428f9fea21c411b9004841b1b2c3a68fdc826b15bc7f940a7847e08dc03540758622430c0534069840220ec6a782e7105e08fc11b86d300d603ac034807501a604d4106808480b71d4402d420d846a0834007428590e221bc11b8bf084b7189412d428390c6043a13ec19d24fa009213dd0071a0a3ae412142798bca3432015c1bd036e00aa13bc27104e70134083c85f020d09c6014826990ca041a12fc01722b909463e78c8e849f2c8401480050a8d04de1968329026d092e39f8360839f073c624886e827700d409d406580ca350a124c5fb0c95004e2fd8012848f17ec27b40258c260092121c60f004903ae075802484831804012423f8c76009211ec609004905660ac802482bf057c012423b8c6a009211bc639004908d63418024846719cc01242318cde0092116c66d004908a63188024844f18bc01242258c5a009210ac4f30049083633f8024841713d4012420789da009206dc0db004908062bb8024835715c401241a7834e06aa0bac1752079016e04b805a83ff15cc1ac41f3893e02d20e3c1b91ef503ce19580f282371ccc728401b8036046a021c1c70085007600e81f280bb1d6402e401f803e08320fdc01d03f501a6034917882773a4409d408b8d9a022a0aec34f02b907f65ea80b483f3191c88641ed894609e209fc13f00990086002802083d31b2c0f641df91f6041a0ebd20500990746961804c83733e54026412f98b604ba0d3cc93025d06763068024832f184401241938c2a0092008c011048d060600889ee82df004411e40b3802202ca042c011010905ae008921080df00440374021802200820b2c0110569058e008824a82a700441b1413780222c22097c011148904860088b50820f00445dc4105802217da041c0110eed01260088bc6800b1f7402487ab0cc221c400283b101062fc2002c661020a1eac02487dd000a061c1dc829105160c8c74786d51b563d32082c7ab00921f7465a88711c0623cc041c0830a1e3882070c73f20a1037e008906b025e2d4205ac011177901b63cc806d0f2d02261968bed1c5102061968b5280eb0e841348310808f2efc6098b5315de01341968217175a01d4592808713b2348404080bd01be0aac17b82f518922c2c0f38385193621d46218047030102065df8c1316a601341968aef010e099c1578080810f2114026408195de099c62182770d5e10f430b85cf21562efc10b8bad18262d4c026832d1d222e8c52489d713c22fa44d28081104e15744818455085203b40838b671dfe445409b864d0d261484100408195de099c62185cf21561abc040842f0b320602040caef04ce1abc21e86490c8e2efc03a82171d2215bc1b2862708d202e463f8105176a47dc9754075842e2eb47488c13009a0b9c80b913b074a038431a843d06ee3e548f281e7120d017e090815280530014043401180220674014801100e900a60028869010d00461388117002100561138225220d004616a845b004a004410a809900520bf45ff401185aa017c0b18011164221c41c2801100760054988405f82c6004416a845b00be28fc521808105ca0224417816b034a02d2044ca4305ca05ec3d88a3f002220b40b2878906fe0b04014816f032602242a28543032d064e3c487870aba0b5422d880304fa069a0b7c2d508b6059452182e502f628fc3c4837f0776058c0c940298fe600a20b2ca4305ca05ec16a8a3f0102116c0b78c1b0f1e0dd40b28028834f20b424b8bdf1dea08ca040c82b0101065e02f85bd1416176c6d941958a3a) (ReplayFast.packedGroup 6 0x1eac6d7808d1d221b3463c886f178a30f4113828b052a0b8c3ce8371048d023603280df1b5e004434c8001108a27644eb89e31a3232846908be91162034415c808d16a62de45d68b89164a273c899813f02aa03ba094c0111ca5037e0b080d19d220192055c00116e9019606880ab00ca004406f815d0241019605a80d1015647a4032812916a621144ec89d71a422fa402a874b0eca123a02acb3d011636a402a8b2482530234032d1e901a21444032411f87fe356c1fe40d181a22efa08cc5250a4e3f12077cb3d16a6292415c8c87199a03f404f80af120a237443481c3033e37ec067858881a3023405a8b4f23d21dec34c800114822dd45d480d11642060442289d910c203bc024815081a347a443083a505ce089c3ba815901a2430c4a38231001d02ae05580b4820f20ec368809081df1b4411380d101de08cc118842b01ae003c1d4815904de430c3cf820b0ab902ae0558bbe820b135c11740ff878a0432055c0ab169d03be3f887ef01de08cc00740ef8fe21fbc007815f032e081c3c39024811b218c04640d98cce03fc87940d794860af2068c2270522082c06340aba41e3b4c8f4800103fa035c43080658d9a1ec4032822701a202ac103900481af1dec5b18b751752112c0b2884513c622c44ec8ca11a32321c6728ba902ca2d8c5208d6b03e6228c14081c481ab036415680ac81a3089c43a40c781b608a205fc2c9245902ce05f80ef023100060008d17042e0582021c005016900be0028b9e8003010c017800100cf00141a9404790d22ce2021c161005f00040148fcf10ca0b545db4015837a187469c4001800200540218b3d175a00bc43481aa805f047c0e88b25167a2d4c1c3808713b2348417a80bd005e172c2cf8869047500be08f81d1164a2cf45a98387005e021c4ec8d2105ea02f402681cd13c622c44f089a5241a08ac5d18b8910d2406c1c38a490b0608ec2cf85e515de06fc84d838f016e07ac1df865705d5010e16f8043002a0a0a021c8610002010c2e5811f0302005411d82630b3e02f490788630f560e8c5868b3310ea2cd41c282a68087218408f802f030221144f188b113c226944eb8d4513b2348400a80010b0608ec0b0804304ae3204907911d10c61eac5968b27166621d42d681a1039a0e1407680b718960bd40d881bf158a02f40ed8ad68087218c9624015882e000408f802f00ce01345a98bbf174600540fc85cb008e401408980b3018e185c62186491aa607fc32688650aba2eec13680d500861552063c015000207e406340b385aa02ca00ac11f00ce07445d6808713c2269468a89d91a42000400a886505aa2eea00acb89009a00bc5d18b531492047c5928583047600540688aef037e03dc0e68e0f016d02ce2e5811f04760344059406785aa019c08340d584da07e42158f4d10461b546a3824680cf2184000811f04760b5406880670b9602ce858827b0b3d019e017800105aa0054059806681a309e4063d00510e502ce08f8181108a275c6a28be91932098442f8b8325f216ac80a80271106078429780ad80f23f02033c11f05aa093200ac23b023e21cc1d3900508be0a4a000c417023e00bc0338001002a2c940268b5303a22cf45d68b67070e021c39f89d913c243d469089a5039a21a45d18a49164a160c11d80ad01662bbc32681bf018e02da00ac861002902b611d8267026a42ec13e401580020a0c017811f0002019c11d80b30022058411a920f04ae15543d582c510ea1334056400180ce047c01780d103ba2c940e88047177e04145dd87ab177601345d18b6716a606fc6ef89e1134a06a44eb8be913b234845df8bad1492073400a8bb5029e035c000812b02520532000cddf13b2346408986550222251404f87a7018e187406a8000802b1f6c41d86d10042152400a410590ca034206bc61b04fd03560f6833281a3019c08f802f0b0608ec059864d05aa03445dd8b25009a29245a981d1008e2eb45d18b671bbe354c0df873f13b2278468c89a50f6a02dc85a817121e9034616a8107023e00bc0c08067047602cc326858304c20934272885f147a2d845d3873f093a27644f089e31a42269445881cd034202dc1818267017a21cc1c28178816f1a9c84980d681670b84121819d0b9e424485d80b280cf060c033803710c2019e0c181610476060c05b802f023e1eac43a8bc500ce0ee414580d10b46167413e8105041603520c1c0b7005e047c0c1823b1886089415a8b25009a2d4c5d18b67171235b44eb8d4505f60fe45da4225830608ec89881dd856a060a0e7c86100990096103802501d703ac0af85548307393c05bd219177e02d415a811f10e60e140b280b70b4602f416a817984c2093419c90f480cf060c0bc85a321760092017c067039e0b7401741cf8ade20e4122402f80ce18fc4379075005200bc1388a3f021f21a4087402f8c7e019c4379075005200bc51f819b90d20232017c19b082e00ba0cdc11f0c7e004442289d717d2073c7fa819a839f019c83a8385023e093c31f886f091600443e4851b082e32ca033c63f03ba178403382250ac6073c3644225977e0b7c03381dd0bc218fc262859d08aa0352033c2dd00ce02d2068d0bb1dba1e72033c63f03ba178403384170661019e11281dd0226047c00886990b06059442189d713c62fa445882e9164a2d4c03382b9167a)) (q (ReplayFast.packedGroup 6 0xff44ba82a30219001e4f089a513b2346400080d516f200dc5d18bad17762d4c524812b00e2375402b8181164a001c5da87330f461ed4058809f12560024020801715de2c2c4f188b113be30ac3e882cb0e1204443e78251192e22ac5b3846f08fa1dac2ec80450036066426d401793c234544ec8d211942032c125818880132de44ec8d19149227844d28dd50e661e8c3da89d71a8a277c6158d2119422e246e983cd03661aac0db81a6800f035402b8b25006e06040008b7916a62e8c4f089a500e2375468a89d91a4232845d68a490256001c10080090e7e1d0402d400996f22eb44ec8ca11f66292469081cd013e22dc058892b13c622c44ef8d6700822c2c0048aef007e025c5b38141184635ac12584b905e21a840f5400993c234544ec8d21037e02cc73d8157254d001e37f80d500ae2c9401b818100022de45a98ba313c226940388dd513ae35144ec8d21194234645d68bbb14922e247d990f31f8a073404a8963002e1cfc0c88009000e07c436e8485189604641c286a30c2e161471f86e4801303f44ec8d21039a0254491809f13ae219c37f818113c622c46a28be9138232840f281d9001211ec30b811101fe3cd41568de507f6078c1c28e3f0f05005e5bc8bad13b232847d989e1134a37545248d211712073404a89631f8a43cc37f89d71a8a34640c88017000e07c436e8ee5189e39442c2848500ee06b200bcb8901fa29244ec8d21039a027c04a89e31162275c6a28be919422de40f2801f08f60494772811101fe0bc400b8de480af01c44ef8c2b13b2328468c800101aa2de401b8ba3175a2eec5a98a49025602040b08fb307d201645da873300ae06fc57780dd161610948af8e3d0f9e00aa02cc00101aa2de401b8ba3175a27646508bbb00e202047d9816105de2d4c4f089a51baa275c6a289df19d229240958069171243cc7e28fc701fa06442cb80dd00fe06e4585847b17a605cc02c831307e9015e1b289d91a322de45d687330f460bbc4f089a51baa278c45889df18562924355805701ee0d5c0d9407193c622c44ef8c2b13b2328468c800101aa2de401b8ba3175a2eec5a98a4900e22ed439987a302c203240c0824d1c761ed404680b1008224ac3e882cb0e1204343e7852d01f5032601b8ba316a604ac00080c9026e0d1406e8aee81932de45d683e910ce276468c8bb50e661e8c4ef8c2b1492032457780dd161610948af81c7249a05fc374814281930bbc4ec8d1916f22eb45da87330f46278c45889df1856328452481bf04b6032402b8177013e2e2412f811d1445037617383a5069e47fc2e2830901ba08dc15240c986ca0bbc2d38b79175a2ed439981bf00ae276468c87a313c622c44ef8c2b13c229243e880c901ee027c115924d028e071a02bc9e31162276468c8056819306fc4d28d150c4a032435680f3034503de0bb80b114f1015e3d28bda808327646508fb313c226944ef8ce91c760aac0fb8057015e032c7728c4b12f222e40204071800203545bc803717462eb44ec8ca11f6605844f089a513be33a46908b53149204ac1968071040201a41268e3b039a015c0578979117203dc3a082ab03ee032c7728c4b0083161402040f793c234544ec8d211942292407b805b96ce062402d8aee81ef277c6b389d919421cfc2258c23254e1a6c61d407181aa2d4c196800116f200dc5d18bad13b232847d9816113c622c44eb8d4517d234845248b890322195c03f80711c76073404a809f021a045479a8de507fe086c34e81d880ff03545a9832d00022de401b8ba3175a27646508fb313c622c44f089a51a2a2eec524812b05de0b9c1d283e901ee06e4585807f027a18940de8c8704a60f14084413d93b2346409e82d700b104f63d28a5480b30cb44f188b113ae2fa44ec8ca11a320c5c18a814d01fa084402c407f8226141c0a9807e81ef2d9c3a8822b01ee2bbc022834f0e2e04f207bc9e11a2a275c5f481bf01ee099206ac86101a904d62a880cf11c225e2097c9e1134a276465086191ff631aa06ad20b01aa04d401b80011eba2f344ec89d713c2278c6508c9917d22694458816109ca217c6ea8a3d174e077c97c8baf1f66220c16180270fa64934058815881ab09848db815d025e04d45e680d5025600dc00089d913ae278468c8ca11a4232645f489a510c6375442f8a3d03be4be459b888300d21f2c58f8fb3039a3d0406181c5041e2d846c290c91609035637f80d5179904f62e283a505ce17fc11b872d061503564eb8c9917d2351442f8b8303be4be42d588830a5e035209ac13d0ca604d209ec26102a204f432f865d00023d7443d83c9236e2f344ec89d713c632845f488b110be28f40ef8baf058632240a78fb302bf01e40acc02b1256047a0a8d1b702a2080409e864d025600dc00081590302057442289d913ae34646508be901de217c58f92f9062e030c0768b6100b60212046c7a3011905760008f5c82b304ac01b800100d205820a8c13d0cb20f2a0a6c7a505021b8209ec037038101a603483a5189205648934135806e04f2097c0372239029611b80a482572efc8f4886110c62ce4172823f046e401460340ef825e2852068cff5051e08fc671408d8f6a0252032c621244500de032803704b2013201bc065011a03440778e91006d03be04680df90c203461138201045a05ba046c06501be) (ReplayFast.packedGroup 6 0x185c054800f108a080c73e879700da13c427389d913ae278405080bd09c233bc035890d17d2269414b83bb02ce044c06788d911ee447c01386a7031a17f2013c64f1b590096000800300260062011c8390121007e36688370fda042c0f48799056e16546ba8431020a439200cc161000e000c01483a51db2018a00bc0030052001c102911e802b21945b94007800e00240338002800f000c0048005175200240018005169e000c00483a505ce023c0548099002e000c00480050052006407082e7074a0bbc0038bcd13b2277c4eb89e1194230ac6a289a50b1202f4724830b003e01242c48fb101c22ec45c28d450c9e3b54566801518ea41b409a401f80060e94173808f0152001401488370da2007c5ab81d502c5001e0038003005e002200fc3a500060b9c04788370da200f416882088033005c0048003000e00140a28028802f00240008003002700145ba40098012002e0b09047074a0b9c6618c49249205ec03a40098046000a003c0031b5e030426c816105f200a41d282e710e630f4146886b1d960c441f180128007000c0e780170022001c0048003006e00040058b5316f22e8c59288450c3227646508d210b0e10f400681e7025a01f200bc003039e04ac00380091126048400187ab0ef600dc000800b16a62de45d18b0b108a18644ec89df13c232846748c2b134a161c074843d001a15f409c81e7176a1cc43ae821916ce331c11c84a709560b1c38680450d4500260018007006e000400b88690011005e0e780110ef621845248b5316f22e8c5d68b25010e421c30c813f13b2033406281751e12055c1c8844d038a3942004c003039e000c0dd80030256001c3d5803700020e946a782e70c2e00240058b5316f22e8c6a9832d1cfa2bbc05e8e4923fe41a41c082ed02f6065412440098256001c3d58d4f0c2e0b9c1d280030ef600dc000800b14922d4c5bc8ba3175a0a643288655027e0cb45e68f091cfa038408389e113c6113405e8bb5134a22c4724830b0012079c08d81c5058637c414d81bf20d20d3c577400b90c2000e00c816b000e000c00c800b002e007c4318b52803f04ac00380030032002c00b8fbb0ebe218c02a8c331799005e01b81810572001c3bd812b00022cf450c8b2716562cc45868bcd13b2275c4f089e31942348464c8be91a8a269445889cf1a3a3d0418b803f041e2cb400f8b35249a053c10e8af3002e1d7c44184d30fa6128c02081330366072200bcbcd13c622c400b401f8fb6007a001c003009a0a0c00cc12b000e1eac012800702561eac075900501b6009c00c8d0104de0b3c8f04019a00a0dfc136801910e9009e3d580eb200a009c0c9826d04160cd2022c5310291009611b80db0049009e0528243003308fc0354003800e1dec09580370002000c5248b5316f22e8c5d6813f065a2f344ec89d713c634646508d2117d222c400c8bb5004e0ae459e82c3056226ac10e8057008a0e1c0aa817505fe07142b540459f66011202bc1bd07160ff2022c1fb038a046a013cbcd13b234846508d19065a04fc524877b06ca015c5928e3b1f1e23540aa80b08033001c0958021008a01a49064003800e1dec01b800100b601c400182b9259206d40c0884513c622c44eb8d4517d232644ec8ca11a3203bc88e886316662c3459a803f062a0c5c610873305863ecc71d814f043a005c0e2801911063d8c0c585850fa603e4098400380e2000401b805b030221144ec8d211942346407780070ef60d940018b41168e2d245878b4b0e663e3c03081551c7607c40e280191ec60b3417f4003879200dc272800702561eac075807100b606043bd80590006001c09587ab01d621144f188b113ae35145f48c990ef600fc6108317029e03b400b88830f960b142ae80db017202f473e8617018e0094802837d2186378200bc65d0cbe038c03c88e91256047c0df869d215e39f2001c84513c622c44eb8d4517d232644ec8d21194203bc5d28b1d1f6600fc18a83171c76273c04f81c51702239448a89cb1b0a080400b80771106009c0398003044101de326865f048642bc8d44059806e1394003812b0f5603ac038800100b6060442289e3116227844d289d71a8a2fa464c80ef16de2dc458991bd18420b0c0a7822300b202dc0f08883036e06fc2d587cb0fa6049c16280a080b31ccc4f188b113b23464326865d0cb2197c02c80e316d2228c13f88e9040204040c9820b014101c6000803700b6060442289d71a8a2fa464c89d919423464095800700d24b2415c80ef0ef644744318b33161a00fc0618b2d07462ca2034c00702561eac3ed86d10f2e081c16280eb0a920afc2ae900506fa340411f80c680b7001c0958057050e04ac00380570572000401b804525920bbc88e88631666286459a832d179a493439989d913ae27844f180891a3232644d288b1043e05541618059110637543e9802b01ed016632e865f02bd015e3d580eb074a353c188823f046e4c82022c12b000e1eac01b87db0da20a7c8c082c50f32081c26b88f31bae08fc120823d01ae0afc144826b07ce0c3c00780d3254205f40d740418c461f12003c007008221845dd404190ca001a01fc65901b2220c7e286e7055a07840564007807e001a001c003020100fe0688160803f20ec14e400784e603545a98bcd01aa2eec4328006801306f40b682530802))) (q (q (ReplayFast.packedGroup 5 0x1e009800d003a001c00c804c800f007c43082771eba004c23b8011108e276468c8001050a1e8442f8006803f000400687ab0565003e000800d003e304c007401f8002074c15783550baa16e487d9102801f003400084110026007406f8019001d007601a8000801f003c026401b80020b6c0e582751c1a0b042b08bf10d7a440a00ccb2516ce2de40a08aef05762ed200bcd7d20260212009c00d0002004c02f8093002b000414287c31892029c6c4401380021f6c3d58366801f00a40018268801b04ac0148063025600040148009000601ec023400990722a9450d81850b75001e5d38dd916c1000e48f8001800600a40008017016a0006004801300063b6487e81870c2e0e143dd80050032001c12781810052000400686990492211427e8bc513b2275c0728ca11a42351400a8e3b206a008c43282f302b62e0c58282a908fe0072006c009000600a4009800510ca007c5ce4009969e000c003824f0302002442289d91a42004c6508029015618642c3843d00324ac4031800d03ce0bcc1c883851be61ec4366806f0ef6421c06289e1134a03a471d89d717d2277c615887917622ce40a78215004a22ac0fa85210246003c00d808f08421572012c04500821a9c35185290055008e4328bae803f109c0cd40198026000c365809d000600a40038181108a276465080ab001218642c3843d00c6004c365800700061ec43f680bf001900260048b9e8027004c05a80030052004c00bc00504d1004e00380090006000400b8181000a004c5a78029049e00145d4884513c2269488f80e913b2328430c90351fbe01946908d1913ae03bc3bd8fb1018605d40e68095013e238c4bb80190b4e04045f48102803321144ec8ca11f6218644f089a500762e1409781190d45005e00380090006093c0148001002e060442289d717d22764650801519ae447c4328019169a2e9c5c1814f01e1005e00b81608033447c4328619147a2d345d38b8301c239f40259035108a193c066844d088a055c4f08fc5189626941c88acd015e04644a54009800600a400481170335005e07280628013000c01482d900c5001e003800300860022003c003000e00a400c80050f621b3400f8025004e008c04587311082275c5f480170c323c2421e800d04064682013c0030052009400380190f62007c10280050db2009c0458731108227644eb89e1121a2fa46a289a5223e18641e98f09087a097400684e10406048404192ab09460aa40298acd0c9e34e4211818f0146039c2fe816908a221a40a588ff12c1009e0018029004a001c00c87b1003e081436682ef06ca0e941738d4f042a0b440478bcb0072) (ReplayFast.packedGroup 4 0x1b82007c001000631e4330825517e1001e7958000800700040018c010002003400187bb0ebe383416d80191a7e00ca001c00d000e000c16c4007802600040068007001e2e24002c13b000a0582007c00d0026003c00b8001003604ec0b0401b801a004c0079131002f00040038c1303de001401087ab16f22c945d68ba3176a186414c84f91d2601745b3401390c2003e00a800c800f000400682db003a003c00387bb0ebe101c70680130032017400b801e80331eec150851521f9005e006801d001e001c009875f0f7606940008e0d05b63d9c1b580310d9613bc1068fe90136005a009c0010ebe101c3dd836b005a006a007c2d30001001e00680011826004c006801d0002001c157800f00ba00940268b79028211dc02680010022211c4ec8ca10b0e185c4e18160801f001c0078013001a00740008051003211dc011802517462eb45b38b791ff632840944025801a001c430802380020abc1424007801e004c006801d00020fbc0038019003e1e84624816700462eec5d1804d14922c945d68b7915de2ed419f80cb0e66427c4ec8d191a42084c3da82f510ce0b32011c00d003a004c00780070032007c3e1800105b61dac69f8bf110c2029c439401f80020b6c3b58d3f17e2013c13a887701760b04192401980020b6c3b58d3f07a1)) (q (ReplayFast.packedGroup 2 0xc00681ef0015000e0018001000a00a4003800900f6043a003c029000609a2002c0030002001402880b4800b09cc001c00d0006003c3dd800702c1000e000800d1826003400a800d0002001488f80010022000c1f78861175a29245928b0b03722de488781f70c32276467281d71a323484226836501ea) (ReplayFast.packedGroup 0 0xd0002000c48f801510c2000c0008865177604ec0cd40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172568 : (runProg 6 (evenMask 217) (s2172568,get4 s2172568 0) p2172568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h44 h56 h58 h59 h61 h64 h81 h91 h122 h125 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172568 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2856,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z3897,Z884,Z884⟩,(R Z1613 u64 64),Z2304⟩,⟨⟨(R u71 Z308 71),Z3231,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,Z2420⟩,⟨⟨Z496,Z3456,Z496,Z496⟩,⟨Z1301,Z4041,Z1301,Z1301⟩,(R u6 Z1920 6),Z2604⟩,⟨⟨(R u70 Z674 70),Z3712,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1479 u125 125),Z4126,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2112,(R u61 Z2715 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2911 u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z3915,Z921,Z921⟩,Z1640,Z2336⟩,⟨⟨Z368,Z3322,Z368,Z368⟩,⟨(R u7 Z1116 7),Z3988,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1798,Z2450⟩,⟨⟨Z554,Z3515,Z554,Z554⟩,⟨(R u27 Z1376 27),(R Z4059 u56 56),(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1958,Z2633⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1512,Z4144,Z1512,Z1512⟩,(R Z2167 u122 122),Z2753⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z163,Z163⟩,⟨Z978,(R Z3931 u56 56),Z978,Z978⟩,Z1696,Z2368⟩,⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4004,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1830,Z2483⟩,⟨⟨Z575,Z3578,Z575,Z575⟩,⟨Z1392,Z4091,Z1392,Z1392⟩,(R u71 Z2002 71),Z2662⟩,⟨⟨Z760,Z3803,Z760,Z760⟩,⟨Z1537,Z4166,Z1537,Z1537⟩,Z2219,(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1005,Z3952,Z1005,Z1005⟩,Z1731,Z2393⟩,⟨⟨Z463,Z3420,Z463,Z463⟩,⟨Z1213,Z4023,Z1213,Z1213⟩,Z1852,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨(R Z1424 u91 91),Z4108,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2051,Z2687⟩,⟨⟨(R u1 Z798 1),Z3863,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,Z2262,Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z894 u81 81),Z3901,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1618,Z2311⟩,⟨⟨(R u71 Z312 71),Z3257,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),(R Z3972 u56 56),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,Z2425⟩,⟨⟨Z513,Z3477,Z513,Z513⟩,⟨(R Z1317 u122 122),Z4045,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),(R Z2617 u49 49)⟩,⟨⟨Z682,Z3718,Z682,Z682⟩,⟨Z1483,Z4131,Z1483,Z1483⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2730⟩⟩,⟨⟨⟨Z88,(R u121 Z2942 121),Z88,Z88⟩,⟨(R (R Z950 u81 81) u91 91),Z3919,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,(R u65 Z1670 65),(R Z2354 u62 62)⟩,⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z3992,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1806,(R Z2459 u64 64)⟩,⟨⟨Z560,Z3548,Z560,Z560⟩,⟨(R u27 Z1380 27),Z4078,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1968 7),Z2643⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u126 Z1517 126),(R Z4149 u56 56),(R u126 Z1517 126),(R u126 Z1517 126)⟩,Z2188,Z2780⟩⟩,⟨⟨⟨Z189,(R (R (R Z3078 u44 44) u58 58) u64 64),Z189,Z189⟩,⟨Z985,Z3937,Z985,Z985⟩,Z1705,(R u126 Z2374 126)⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,⟨Z1174,(R Z4008 u56 56),Z1174,Z1174⟩,Z1836,(R Z2487 u128 128)⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨Z1412,Z4095,Z1412,Z1412⟩,Z2011,Z2675⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,(R u27 Z1541 27),Z2250,Z2802⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3956,Z1032,Z1032⟩,Z1742,Z2406⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u121 Z1252 121),Z4027,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,Z2568⟩,⟨⟨(R u6 Z644 6),Z3647,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1449 u25 25),Z4113,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2061,Z2691⟩,⟨⟨Z847,Z3867,Z847,Z847⟩,(R Z1583 u91 91),Z2266,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2898,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z3905,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1625,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z3978,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,Z2431⟩,⟨⟨(R Z526 u91 91),Z3491,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1321 u122 122),Z4051,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2621⟩,⟨⟨(R u7 Z694 7),Z3724,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1492,Z4135,Z1492,Z1492⟩,Z2147,Z2738⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3026 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z955,Z3923,Z955,Z955⟩,(R u65 Z1679 65),Z2359⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z3996,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1821 u44 44),Z2465⟩,⟨⟨Z564,Z3566,Z564,Z564⟩,⟨(R u27 Z1384 27),Z4082,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u7 Z1978 7),Z2647⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,⟨(R u126 Z1522 126),(R Z4154 u56 56),(R u126 Z1522 126),(R u126 Z1522 126)⟩,(R (R Z2195 u44 44) u59 59),(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z3942,Z992,Z992⟩,Z1716,Z2384⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨Z1196,Z4014,Z1196,Z1196⟩,Z1842,(R u121 Z2525 121)⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,⟨Z1416,Z4099,Z1416,Z1416⟩,(R Z2034 u56 56),Z2679⟩,⟨⟨Z781,Z3825,Z781,Z781⟩,(R u27 Z1547 27),Z2254,Z2819⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1051 u69 69) u81 81),Z3960,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1748,Z2411⟩,⟨⟨Z478,Z3436,Z478,Z478⟩,⟨Z1286,Z4032,Z1286,Z1286⟩,Z1890,Z2583⟩,⟨⟨(R u6 Z653 6),Z3656,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1460,Z4117,Z1460,Z1460⟩,(R u121 Z2096 121),Z2695⟩,⟨⟨Z854,Z3875,Z854,Z854⟩,Z1589,Z2270,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2907 u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z907 27),Z3911,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1636 u128 128),Z2330⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2435⟩,⟨⟨(R Z550 u44 44),Z3505,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4055,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u70 Z1949 70),Z2627⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1508,Z4140,Z1508,Z1508⟩,Z2158,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3037 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3927,Z973,Z973⟩,(R u65 Z1685 65),(R u126 Z2363 126)⟩,⟨⟨(R u65 Z412 65),Z3353,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z4000,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1825 u44 44),Z2472⟩,⟨⟨Z568,Z3572,Z568,Z568⟩,⟨Z1388,(R Z4086 u56 56),Z1388,Z1388⟩,(R u71 Z1994 71),Z2655⟩,⟨⟨Z751,Z3787,Z751,Z751⟩,⟨Z1528,Z4159,Z1528,Z1528⟩,Z2211,(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3102 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3946,Z1000,Z1000⟩,Z1724,Z2388⟩,⟨⟨Z454,Z3412,Z454,Z454⟩,⟨Z1204,Z4019,Z1204,Z1204⟩,Z1848,Z2541⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨Z1420,Z4104,Z1420,Z1420⟩,Z2043,Z2683⟩,⟨⟨Z789,Z3859,Z789,Z789⟩,Z1563,Z2258,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3211,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3964,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1754,Z2415⟩,⟨⟨(R u27 Z486 27),Z3443,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R Z1295 u58 58),Z4037,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1471,Z4122,Z1471,Z1471⟩,(R u121 Z2104 121),Z2699⟩,⟨⟨Z863,Z3885,Z863,Z863⟩,Z1608,Z2275,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2857,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3898,Z886,Z886⟩,Z1614,Z2306⟩,⟨⟨(R u71 Z309 71),(R (R Z3236 u59 59) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z3969,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1768,Z2421⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨Z1303,Z4042,Z1303,Z1303⟩,(R u6 Z1921 6),Z2613⟩,⟨⟨(R u70 Z676 70),Z3713,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1480 u125 125),Z4127,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2117,(R Z2723 u49 49)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2936 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3916,Z931,Z931⟩,(R u1 Z1644 1),Z2340⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z3989,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z556,Z3517,Z556,Z556⟩,⟨(R u27 Z1377 27),Z4060,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨(R u71 Z723 71),Z3760,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1513,Z4146,Z1513,Z1513⟩,(R Z2168 u122 122),Z2759⟩⟩,⟨⟨⟨Z164,(R (R (R Z3074 u58 58) u59 59) u64 64),Z164,Z164⟩,⟨Z979,(R Z3932 u56 56),Z979,Z979⟩,Z1698,(R u126 Z2369 126)⟩,⟨⟨Z428,Z3376,Z428,Z428⟩,⟨Z1158,Z4005,Z1158,Z1158⟩,Z1831,(R Z2484 u128 128)⟩,⟨⟨Z577,Z3579,Z577,Z577⟩,⟨Z1393,Z4092,Z1393,Z1393⟩,(R u71 Z2003 71),Z2663⟩,⟨⟨Z761,Z3810,Z761,Z761⟩,Z1538,Z2220,(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1011,Z3953,Z1011,Z1011⟩,Z1733,Z2394⟩,⟨⟨Z466,Z3422,Z466,Z466⟩,⟨Z1214,Z4024,Z1214,Z1214⟩,Z1879,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1426 u91 91),(R Z4109 u56 56),(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2054,Z2688⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2263,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z895 u81 81),Z3902,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1619,Z2317⟩,⟨⟨(R u71 Z313 71),(R (R Z3258 u125 125) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,Z2427⟩,⟨⟨(R Z521 u91 91),Z3479,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1318 u122 122),Z4047,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,⟨Z1484,Z4132,Z1484,Z1484⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2732⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3920,Z951,Z951⟩,(R u65 Z1673 65),Z2356⟩,⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1812,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z561,Z3550,Z561,Z561⟩,⟨(R u27 Z1381 27),Z4079,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1971 7),Z2644⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1518,Z4150,Z1518,Z1518⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u126 Z2781 126)⟩⟩,⟨⟨⟨Z190,Z3086,Z190,Z190⟩,⟨Z986,Z3938,Z986,Z986⟩,Z1707,Z2377⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R Z1186 u56 56),Z4009,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1837,(R u121 Z2516 121)⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1413,Z4096,Z1413,Z1413⟩,Z2013,Z2676⟩,⟨⟨Z775,Z3820,Z775,Z775⟩,Z1543,Z2251,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u61 Z3129 61) u62 62),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z3957,Z1034,Z1034⟩,Z1744,Z2408⟩,⟨⟨Z473,Z3432,Z473,Z473⟩,⟨(R u121 Z1261 121),(R Z4028 u56 56),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1884,Z2570⟩,⟨⟨(R u6 Z648 6),Z3651,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1455,Z4114,Z1455,Z1455⟩,Z2062,Z2692⟩,⟨⟨Z849,Z3868,Z849,Z849⟩,(R Z1585 u91 91),Z2267,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3906,Z902,Z902⟩,Z1627,(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3262 u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1780,Z2432⟩,⟨⟨Z527,Z3498,Z527,Z527⟩,⟨(R u27 Z1339 27),Z4052,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1944 70),Z2623⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1493,(R Z4136 u56 56),Z1493,Z1493⟩,Z2152,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z957,Z3924,Z957,Z957⟩,(R u65 Z1681 65),Z2360⟩,⟨⟨(R u65 Z408 65),Z3341,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1822,Z2466⟩,⟨⟨Z565,Z3568,Z565,Z565⟩,⟨(R u27 Z1385 27),Z4083,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1988 71),Z2649⟩,⟨⟨Z745,Z3783,Z745,Z745⟩,⟨(R u126 Z1523 126),Z4155,(R u126 Z1523 126),(R u126 Z1523 126)⟩,(R (R Z2196 u41 41) u59 59),Z2785⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3099 u122 122) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z995,Z3943,Z995,Z995⟩,Z1720,Z2385⟩,⟨⟨Z450,Z3390,Z450,Z450⟩,⟨Z1198,Z4015,Z1198,Z1198⟩,Z1843,(R u121 Z2528 121)⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨Z1417,Z4101,Z1417,Z1417⟩,(R Z2035 u56 56),Z2680⟩,⟨⟨Z784,Z3830,Z784,Z784⟩,(R u27 Z1552 27),Z2255,Z2823⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1053 u69 69) u81 81),Z3961,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1749,Z2412⟩,⟨⟨(R u27 Z480 27),Z3437,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4034,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1892,Z2586⟩,⟨⟨Z656,Z3658,Z656,Z656⟩,⟨Z1462,Z4118,Z1462,Z1462⟩,(R u121 Z2098 121),Z2696⟩,⟨⟨Z856,Z3880,Z856,Z856⟩,Z1590,Z2271,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z909 27),Z3912,(R u27 Z909 27),(R u27 Z909 27)⟩,(R Z1637 u128 128),Z2331⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z3983,Z1105,Z1105⟩,Z1794,Z2437⟩,⟨⟨(R Z551 u44 44),Z3508,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4056,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1950 70),Z2628⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1509,Z4141,Z1509,Z1509⟩,Z2161,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z141,(R u121 Z3039 121),Z141,Z141⟩,⟨Z975,Z3928,Z975,Z975⟩,Z1687,(R u126 Z2365 126)⟩,⟨⟨Z417,Z3355,Z417,Z417⟩,⟨(R u71 Z1152 71),Z4001,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2474⟩,⟨⟨Z569,Z3574,Z569,Z569⟩,⟨Z1389,Z4087,Z1389,Z1389⟩,(R u71 Z1997 71),Z2656⟩,⟨⟨Z752,Z3789,Z752,Z752⟩,⟨Z1534,Z4161,Z1534,Z1534⟩,Z2214,(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3103 u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z3947,Z1001,Z1001⟩,Z1725,Z2389⟩,⟨⟨Z457,Z3413,Z457,Z457⟩,⟨Z1207,Z4020,Z1207,Z1207⟩,Z1849,Z2557⟩,⟨⟨Z618,Z3623,Z618,Z618⟩,⟨Z1421,Z4105,Z1421,Z1421⟩,Z2045,Z2684⟩,⟨⟨Z790,Z3860,Z790,Z790⟩,Z1564,Z2259,Z2833⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u61 Z3225 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z3965,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1757,Z2416⟩,⟨⟨Z487,Z3445,Z487,Z487⟩,⟨Z1296,Z4038,Z1296,Z1296⟩,(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1476 u125 125),Z4123,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2106 121),Z2700⟩,⟨⟨Z866,Z3886,Z866,Z866⟩,(R Z1609 u64 64),Z2276,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3899,Z889,Z889⟩,Z1615,Z2307⟩,⟨⟨(R u71 Z310 71),Z3255,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z3970,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1769,Z2422⟩,⟨⟨Z504,Z3470,Z504,Z504⟩,⟨Z1307,Z4043,Z1307,Z1307⟩,(R u6 Z1923 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3715,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1481,(R Z4128 u56 56),Z1481,Z1481⟩,Z2135,Z2727⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2937 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z945 u81 81) u91 91),Z3917,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z3990,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1800,(R Z2457 u44 44)⟩,⟨⟨Z557,Z3545,Z557,Z557⟩,⟨(R u27 Z1378 27),Z4062,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1965 7),Z2641⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u126 Z1514 126),Z4147,(R u126 Z1514 126),(R u126 Z1514 126)⟩,(R Z2169 u122 122),Z2760⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z187,Z187⟩,⟨Z980,Z3933,Z980,Z980⟩,Z1701,(R u126 Z2371 126)⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨Z1163,Z4006,Z1163,Z1163⟩,Z1833,(R Z2485 u128 128)⟩,⟨⟨Z578,Z3591,Z578,Z578⟩,⟨Z1394,Z4093,Z1394,Z1394⟩,(R u71 Z2004 71),Z2667⟩,⟨⟨Z768,Z3811,Z768,Z768⟩,(R u27 Z1539 27),Z2221,(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3954,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1736,Z2399⟩,⟨⟨Z468,Z3424,Z468,Z468⟩,⟨Z1215,Z4025,Z1215,Z1215⟩,Z1880,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1428,Z4110,Z1428,Z1428⟩,Z2059,Z2689⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3865,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1581 u91 91),Z2264,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2891,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u81 81),Z3903,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1621,(R Z2323 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3259 u125 125) u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,Z2429⟩,⟨⟨(R Z524 u91 91),Z3486,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1319 u122 122),Z4049,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1486,Z4133,Z1486,Z1486⟩,(R (R Z2143 u44 44) u58 58),Z2733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2944 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3921,Z952,Z952⟩,(R u65 Z1675 65),Z2357⟩,⟨⟨(R u65 Z402 65),Z3335,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1818,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z562,Z3563,Z562,Z562⟩,⟨(R u27 Z1382 27),Z4080,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u7 Z1976 7),Z2645⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1519,Z4152,Z1519,Z1519⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2782⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3087,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z3940,Z988,Z988⟩,Z1710,Z2382⟩,⟨⟨Z440,Z3385,Z440,Z440⟩,⟨Z1193,Z4010,Z1193,Z1193⟩,Z1839,(R u121 Z2519 121)⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1414,Z4097,Z1414,Z1414⟩,Z2016,Z2677⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,Z1544,Z2252,Z2817⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u126 Z3204 126),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3958,Z1039,Z1039⟩,Z1745,Z2409⟩,⟨⟨Z474,Z3433,Z474,Z474⟩,⟨(R (R Z1263 u81 81) u91 91),Z4029,(R (R Z1263 u81 81) u91 91),(R (R Z1263 u81 81) u91 91)⟩,Z1886,Z2573⟩,⟨⟨(R u6 Z650 6),Z3652,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1456,Z4115,Z1456,Z1456⟩,Z2063,Z2693⟩,⟨⟨Z850,Z3870,Z850,Z850⟩,(R Z1586 u91 91),Z2268,Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2904,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u27 Z903 27),Z3907,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1634,(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3263 u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2433⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4053,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u70 Z1946 70),Z2625⟩,⟨⟨(R u7 Z703 7),Z3746,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1505 u62 62),Z4137,(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2154,Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z3028 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z3925,Z958,Z958⟩,(R u65 Z1682 65),(R u126 Z2361 126)⟩,⟨⟨(R u65 Z409 65),Z3351,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1823 u44 44),Z2468⟩,⟨⟨Z566,Z3569,Z566,Z566⟩,⟨Z1386,Z4084,Z1386,Z1386⟩,(R u71 Z1991 71),Z2650⟩,⟨⟨Z746,Z3784,Z746,Z746⟩,⟨(R u126 Z1525 126),Z4157,(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2201,Z2786⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3100 u122 122) u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3944,Z998,Z998⟩,Z1721,Z2386⟩,⟨⟨Z451,Z3408,Z451,Z451⟩,⟨Z1200,Z4016,Z1200,Z1200⟩,Z1846,(R u121 Z2531 121)⟩,⟨⟨Z612,Z3618,Z612,Z612⟩,⟨Z1418,Z4102,Z1418,Z1418⟩,Z2038,Z2681⟩,⟨⟨Z786,Z3854,Z786,Z786⟩,Z1558,Z2256,Z2824⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1056 u69 69) u81 81),Z3962,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1751,Z2413⟩,⟨⟨Z481,Z3439,Z481,Z481⟩,⟨(R (R Z1292 u25 25) u58 58),Z4035,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1895,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1465,(R Z4119 u56 56),Z1465,Z1465⟩,(R u121 Z2100 121),Z2697⟩,⟨⟨Z858,Z3881,Z858,Z858⟩,Z1595,Z2272,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2909 u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z913 27),Z3913,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1638 u128 128),Z2333⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z3984,Z1110,Z1110⟩,Z1795,Z2439⟩,⟨⟨(R Z552 u44 44),Z3509,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4057,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u70 Z1951 70),Z2630⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1510,Z4142,Z1510,Z1510⟩,(R Z2164 u122 122),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z161,(R Z3050 u91 91),Z161,Z161⟩,⟨Z976,Z3929,Z976,Z976⟩,Z1693,Z2366⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4002,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1827,Z2476⟩,⟨⟨Z571,Z3575,Z571,Z571⟩,⟨Z1390,Z4089,Z1390,Z1390⟩,(R u71 Z1999 71),Z2657⟩,⟨⟨Z755,Z3791,Z755,Z755⟩,⟨(R u27 Z1535 27),(R Z4162 u56 56),(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2217,Z2791⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3104 u122 122) u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z3948,Z1002,Z1002⟩,Z1727,Z2390⟩,⟨⟨Z459,Z3415,Z459,Z459⟩,⟨Z1210,Z4021,Z1210,Z1210⟩,Z1850,Z2560⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,⟨(R Z1422 u91 91),Z4106,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2048,Z2685⟩,⟨⟨Z791,Z3861,Z791,Z791⟩,Z1569,Z2260,Z2834⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u61 Z3226 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z3966,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1758,Z2418⟩,⟨⟨(R u27 Z490 27),Z3446,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1297,Z4039,Z1297,Z1297⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1477 u125 125),Z4124,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2107 121),(R u61 Z2702 61)⟩,⟨⟨Z868,Z3895,Z868,Z868⟩,(R Z1610 u64 64),(R Z2298 u41 41),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z892 u81 81),Z3900,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1616,Z2309⟩,⟨⟨(R u71 Z311 71),Z3256,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),(R Z3971 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1772,Z2424⟩,⟨⟨Z507,Z3471,Z507,Z507⟩,⟨Z1312,(R Z4044 u56 56),Z1312,Z1312⟩,(R u6 Z1924 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3716,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1482,Z4129,Z1482,Z1482⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z2938 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z948 u81 81) u91 91),Z3918,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,(R (R Z1661 u41 41) u49 49),(R Z2353 u62 62)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3328,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1122 7),Z3991,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z559,Z3546,Z559,Z559⟩,⟨(R u27 Z1379 27),Z4077,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1967 7),Z2642⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u126 Z1516 126),Z4148,(R u126 Z1516 126),(R u126 Z1516 126)⟩,Z2170,(R (R Z2777 u56 56) u62 62)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3076 u44 44) u58 58) u59 59),Z188,Z188⟩,⟨Z982,Z3934,Z982,Z982⟩,Z1704,(R u126 Z2372 126)⟩,⟨⟨Z433,Z3380,Z433,Z433⟩,⟨Z1168,(R Z4007 u56 56),Z1168,Z1168⟩,Z1834,(R Z2486 u128 128)⟩,⟨⟨Z579,Z3598,Z579,Z579⟩,⟨Z1395,Z4094,Z1395,Z1395⟩,Z2005,Z2674⟩,⟨⟨Z771,Z3816,Z771,Z771⟩,(R u27 Z1540 27),Z2222,(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u61 (R u57 Z3123 57) 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3955,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1741,Z2401⟩,⟨⟨Z469,Z3425,Z469,Z469⟩,⟨(R u121 Z1249 121),Z4026,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,(R Z2567 u58 58)⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨(R u61 Z1432 61),Z4112,(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2060,Z2690⟩,⟨⟨Z845,Z3866,Z845,Z845⟩,(R Z1582 u91 91),Z2265,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3904,Z898,Z898⟩,Z1624,(R Z2325 u125 125)⟩,⟨⟨Z315,(R (R Z3260 u125 125) u128 128),Z315,Z315⟩,⟨(R u70 Z1095 70),Z3977,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,Z2430⟩,⟨⟨(R Z525 u91 91),Z3489,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1320 u122 122),Z4050,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1487,Z4134,Z1487,Z1487⟩,Z2145,Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z3922,Z954,Z954⟩,(R u65 Z1676 65),(R u126 Z2358 126)⟩,⟨⟨(R u65 Z403 65),Z3337,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),Z3995,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1820 u44 44),Z2462⟩,⟨⟨Z563,Z3564,Z563,Z563⟩,⟨(R u27 Z1383 27),Z4081,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u7 Z1977 7),Z2646⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,⟨(R u126 Z1520 126),Z4153,(R u126 Z1520 126),(R u126 Z1520 126)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2783⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3088,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z3941,Z990,Z990⟩,Z1715,Z2383⟩,⟨⟨Z442,Z3386,Z442,Z442⟩,⟨Z1194,Z4013,Z1194,Z1194⟩,Z1840,(R u121 Z2522 121)⟩,⟨⟨(R Z604 u5 5),Z3614,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1415,(R Z4098 u56 56),Z1415,Z1415⟩,Z2022,Z2678⟩,⟨⟨Z778,Z3824,Z778,Z778⟩,(R u27 Z1545 27),Z2253,Z2818⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z3959,Z1045,Z1045⟩,Z1746,Z2410⟩,⟨⟨(R u27 Z477 27),Z3434,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1269,Z4031,Z1269,Z1269⟩,Z1889,Z2579⟩,⟨⟨(R u6 Z651 6),Z3653,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1457,Z4116,Z1457,Z1457⟩,(R u121 Z2093 121),Z2694⟩,⟨⟨Z852,Z3871,Z852,Z852⟩,Z1587,Z2269,Z2844⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2906 u128 128),Z35,Z35⟩,⟨Z905,Z3908,Z905,Z905⟩,(R Z1635 u128 128),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2434⟩,⟨⟨Z532,Z3501,Z532,Z532⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4054,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u70 Z1947 70),Z2626⟩,⟨⟨(R u7 Z704 7),Z3749,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1506 u62 62),Z4139,(R Z1506 u62 62),(R Z1506 u62 62)⟩,Z2156,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3036 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3926,Z963,Z963⟩,(R u65 Z1684 65),Z2362⟩,⟨⟨(R u65 Z411 65),Z3352,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z3999,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1824 u44 44),Z2470⟩,⟨⟨Z567,Z3570,Z567,Z567⟩,⟨Z1387,Z4085,Z1387,Z1387⟩,(R u71 Z1993 71),Z2651⟩,⟨⟨Z749,Z3786,Z749,Z749⟩,⟨(R u126 Z1526 126),(R Z4158 u56 56),(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2203,(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3101 u122 122) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z3945,Z999,Z999⟩,Z1722,Z2387⟩,⟨⟨Z453,Z3410,Z453,Z453⟩,⟨Z1202,Z4018,Z1202,Z1202⟩,Z1847,(R Z2537 u81 81)⟩,⟨⟨Z613,Z3619,Z613,Z613⟩,⟨Z1419,Z4103,Z1419,Z1419⟩,Z2042,Z2682⟩,⟨⟨Z787,Z3858,Z787,Z787⟩,Z1562,Z2257,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3963,Z1057,Z1057⟩,Z1752,Z2414⟩,⟨⟨(R u27 Z484 27),Z3441,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4036,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1466,Z4120,Z1466,Z1466⟩,(R u121 Z2102 121),Z2698⟩,⟨⟨Z860,Z3883,Z860,Z860⟩,Z1601,Z2274,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2910 u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z916 27),Z3914,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1639 u128 128),Z2334⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z3987,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1797,Z2444⟩,⟨⟨(R Z553 u44 44),Z3512,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1375,Z4058,Z1375,Z1375⟩,Z1952,Z2632⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u126 Z1511 126),(R Z4143 u56 56),(R u126 Z1511 126),(R u126 Z1511 126)⟩,(R Z2166 u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z162,Z3052,Z162,Z162⟩,⟨Z977,Z3930,Z977,Z977⟩,Z1695,(R u126 Z2367 126)⟩,⟨⟨Z424,Z3373,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4003,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1828,(R Z2482 u128 128)⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨Z1391,Z4090,Z1391,Z1391⟩,(R u71 Z2000 71),Z2661⟩,⟨⟨Z758,Z3792,Z758,Z758⟩,⟨Z1536,(R Z4164 u56 56),Z1536,Z1536⟩,Z2218,Z2792⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z3951,Z1003,Z1003⟩,Z1730,Z2392⟩,⟨⟨Z460,Z3417,Z460,Z460⟩,⟨Z1212,Z4022,Z1212,Z1212⟩,Z1851,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,⟨(R Z1423 u91 91),Z4107,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2049,Z2686⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1570,Z2261,Z2835⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u61 Z3227 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2419⟩,⟨⟨(R u27 Z493 27),Z3449,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1300,Z4040,Z1300,Z1300⟩,(R u6 Z1918 6),Z2594⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1478 u125 125),Z4125,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2109 121),(R u61 Z2714 61)⟩,⟨⟨Z882,Z3896,Z882,Z882⟩,(R Z1612 u64 64),Z2303,Z2855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172568 ok2172568)
