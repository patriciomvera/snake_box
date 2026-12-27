import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2457882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 58830516477995) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3424579) (lf 2885984291) (lf 2885984291)) (node (lf 12685058205) (lf 136351925076026) (lf 12685058205) (lf 12685058205)) (lf 972894631594852500)) (node (node (lf 385041) (lf 140203773452463) (lf 385041) (lf 385041)) (node (lf 828755251310133384) (lf 3228009) (lf 828755251310133384) (lf 828755251310133384)) (lf 15235326147) (lf 121510733373595)) (node (node (lf 99516339658901) (lf 1720444884832075838) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369121227842879504) (lf 14228168788) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 114912455614601) (lf 123710025195727)) (node (node (lf 120409073901723) (lf 3195157) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 14362484822) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 15369789603))) (node (node (node (lf 1597587) (lf 68726792478821) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 125358553464916) (lf 1564847) (lf 1564847)) (lf 119311441649815)) (node (node (lf 1695903) (lf 140753327751344) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 53332555767885)) (node (node (lf 10671562903) (lf 17249067261) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 16912523388) (lf 1482931) (lf 1482931)) (lf 12175328513094859710530) (lf 8265145767599913156766)) (node (node (lf 85837127663781805736280084) (lf 3440925) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 17046839422) (lf 16711622837) (lf 16711622837)) (lf 14027448521) (lf 6778560549))) (node (node (node (lf 1122439) (lf 139104127639725) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 3424599) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819308705) (lf 126458467762266) (lf 12819308705) (lf 12819308705)) (lf 119311441666201)) (node (node (lf 5570207763) (lf 17181909176) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 3391869) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 121510733455517)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286629) (lf 14227767303) (lf 33538930286629) (lf 33538930286629)) (lf 5167996997) (lf 141302345490653)) (node (node (lf 6375612447) (lf 3309863) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550600218) (lf 102265856147496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6107586579) (lf 61029808365639))) (node (node (node (lf 237573) (lf 13503516619794991923246) (lf 237573) (lf 237573)) (node (lf 11745419427) (lf 3514795) (lf 11745419427) (lf 11745419427)) (node (lf 1153025970560958624) (lf 128658296356966) (lf 1153025970560958624) (lf 1153025970560958624)) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 68726792364093) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 1106053) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 1826911)) (node (node (lf 7969822190145161576584) (lf 3211529) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846776247694688404) (lf 16912539772) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 9445746397715736690848)) (node (node (lf 14966841503) (lf 3178809) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860085) (lf 119858847760436) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293) (lf 6912811049)))) (node (node (node (node (lf 548871) (lf 109412288176133265261412394) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 3342661) (lf 6644129827) (lf 6644129827)) (node (lf 139100905971885) (lf 117661166649416) (lf 139100905971885) (lf 139100905971885)) (lf 52232641470535)) (node (node (lf 647175) (lf 16040960177) (lf 647175) (lf 647175)) (node (lf 58827026571307) (lf 3391851) (lf 58827026571307) (lf 58827026571307)) (lf 14161633475) (lf 990912328639266970)) (node (node (lf 6641530511650192507012) (lf 141304358887647) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 14630821978) (lf 11879702697) (lf 11879702697)) (lf 972891882211819716) (lf 140202833862871)) (node (node (lf 981886983952629915) (lf 3211543) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515701) (lf 15033573472) (lf 1515701) (lf 1515701)) (lf 14966972619) (lf 15772442819))) (node (node (node (lf 73733) (lf 68726792478765) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3162451) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 138552693194836) (lf 17114325151) (lf 17114325151)) (lf 999917878962176150)) (node (node (lf 139273) (lf 811091) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 3539315) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 68725987057693)) (node (node (lf 14429642899) (lf 2105599) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 1187847) (lf 1532083) (lf 1532083)) (lf 120410282221763) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3277089) (lf 14832345243) (lf 14832345243)) (node (lf 16711622825) (lf 109961363914776) (lf 16711622825) (lf 16711622825)) (lf 15101206733) (lf 130307497681061))) (node (node (node (lf 1122313) (lf 16980484301) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855876) (lf 3391835) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248542881) (lf 139652607492186) (lf 17248542881) (lf 17248542881)) (lf 123709622493337)) (node (node (lf 3422773267) (lf 8523849851) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 3506557) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 139103322218709)) (node (node (lf 119307280507017) (lf 3260675) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782372) (lf 14630469639) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 123710025113761)) (node (node (lf 4228112407) (lf 3195179) (lf 4228112407) (lf 4228112407)) (node (lf 103916399648923) (lf 119858042454056) (lf 103916399648923) (lf 103916399648923)) (lf 14295916739) (lf 127008828350631))) (node (node (node (lf 630829) (lf 16040943791) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 3375461) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033730115) (lf 136355146301546) (lf 5033730115) (lf 5033730115)) (lf 51133398278219)) (node (node (lf 29139004497941) (lf 14020088513050138345532) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 1187973) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 53332690001999)) (node (node (lf 50031738740763) (lf 3195149) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 10201735192) (lf 12416508055) (lf 12416508055)) (lf 1695823) (lf 7181475939)) (node (node (lf 53328528777241) (lf 3359035) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 128654940913716) (lf 68723570810909) (lf 68723570810909)) (lf 12544200348022960848916) (lf 8120770601)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411962059) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3342663) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 126457259802696) (lf 69823216705583) (lf 69823216705583)) (lf 1540282755446358038)) (node (node (lf 9961593105864873607174) (lf 17248919761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 3342701) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 53332555817037)) (node (node (lf 7822230220957885309060) (lf 140754603065566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450157) (lf 15301910628) (lf 1450157) (lf 1450157)) (lf 972891882211819656) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3408153) (lf 4093878299) (lf 4093878299)) (node (lf 1515689) (lf 15436226662) (lf 1515689) (lf 1515689)) (lf 16040845519) (lf 7315693667))) (node (node (node (lf 1122437) (lf 15906726117) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3375445) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866543) (lf 125358687682646) (lf 140200551866543) (lf 140200551866543)) (lf 123709622509781)) (node (node (lf 1187977) (lf 1859795) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 3424633) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 17249050849) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 11274616839) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 1585320401457348688)) (node (node (lf 12684861589) (lf 3457315) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399027) (lf 123155503644696) (lf 34638710399027) (lf 34638710399027)) (lf 5839167571) (lf 129757741858980))) (node (node (node (lf 79791760605864921497911300) (lf 9298226494919463764140) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10846892702916925472774) (lf 3195229) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12685025441) (lf 136354475212896) (lf 12685025441) (lf 12685025441)) (lf 136904298930377)) (node (node (lf 12013707411) (lf 8523833451) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 3408255) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 139103053717709)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608667668) (lf 15301640199) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 123709890961569)) (node (node (lf 10805829783) (lf 3522861) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221098) (lf 128654135607336) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430134419) (lf 127008761233574))) (node (node (node (lf 1679505) (lf 17114718415) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3506533) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5570617411) (lf 139654620758136) (lf 5570617411) (lf 5570617411)) (lf 104576584825608357357961242)) (node (node (lf 83417800140907063963435012) (lf 140754468831452) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 11275378728) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 69825498701855)) (node (node (lf 87421711769747) (lf 3326221) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819161239) (lf 12080783412) (lf 12819161239) (lf 12819161239)) (lf 7449747535) (lf 6913024067)) (node (node (lf 10805829785) (lf 3277117) (lf 10805829785) (lf 10805829785)) (node (lf 12685107357) (lf 109963645616186) (lf 12685107357) (lf 12685107357)) (lf 121510330785989) (lf 1925227)))) (node (node (node (node (lf 1204359) (lf 1071986469458493610) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 3195211) (lf 15235080355) (lf 15235080355)) (node (lf 1564859) (lf 139651399532616) (lf 1564859) (lf 1564859)) (lf 119311441748167)) (node (node (lf 1302663) (lf 140753462198448) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 3309935) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 10256524826167014998022) (lf 140203706269886) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187619) (lf 15704563818) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3162395) (lf 6241394717) (lf 6241394717)) (node (lf 16711622825) (lf 16644186232) (lf 16711622825) (lf 16711622825)) (lf 53331750395977) (lf 59930162520101))) (node (node (node (lf 73735) (lf 139104127639781) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 3490133) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819341489) (lf 138552827412566) (lf 12819341489) (lf 12819341489)) (lf 123709622509769)) (node (node (lf 1204243) (lf 2039929) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 3539321) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 139103322218715)) (node (node (lf 10330320810210796666888) (lf 2105593) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339638579221) (lf 12482723847) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3195173) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 136349643374616) (lf 34638576115755) (lf 34638576115755)) (lf 6107619411) (lf 1892455))) (node (node (node (lf 7379454313395251101828) (lf 69826438324303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 3375457) (lf 127004935774371) (lf 127004935774371)) (node (lf 855787295642878112) (lf 128658162139236) (lf 855787295642878112) (lf 855787295642878112)) (lf 9150593986187843240136)) (node (node (lf 14161207443) (lf 8255266875) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 3539327) (lf 7449485359) (lf 7449485359)) (lf 127007083520195) (lf 9298167940976811344028)) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 15704342535) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 9445746397716005191888)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 855786745484361882) (lf 102266661453876) (lf 855786745484361882) (lf 855786745484361882)) (lf 1744981) (lf 6913040457))) (node (node (node (lf 1679517) (lf 131407411994799) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 3424615) (lf 97318121808009) (lf 97318121808009)) (lf 97322144410151951708749891) (lf 122610379350227)) (node (node (lf 117108257235091) (lf 1153060608667254972) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 12483338298) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 69825364451359)) (node (node (lf 120407060603027) (lf 3260687) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954029718) (lf 13422960712) (lf 104465954029718) (lf 104465954029718)) (lf 6375989319) (lf 106993846205060452603936802)) (node (node (lf 15100813469) (lf 3277119) (lf 15100813469) (lf 15100813469)) (node (lf 139100906021045) (lf 123157785346106) (lf 139100906021045) (lf 139100906021045)) (lf 119311307415701) (lf 59930565173323))))) (node (node (node (node (node (lf 286725) (lf 109412288176133265261609034) (lf 286725) (lf 286725)) (node (lf 6644080675) (lf 3178821) (lf 6644080675) (lf 6644080675)) (node (lf 16980091061) (lf 138550948364346) (lf 16980091061) (lf 16980091061)) (lf 990909030104334484)) (node (node (lf 647185) (lf 9372022478413690945710) (lf 647185) (lf 647185)) (node (lf 828759099802173576) (lf 3260777) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624729795) (lf 999920078253867210)) (node (node (lf 117108525703317) (lf 1720444884831944766) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 14362001413) (lf 11879702701) (lf 11879702701)) (lf 119310502125705) (lf 140202833862875)) (node (node (lf 120409073868947) (lf 3227925) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119897) (lf 14630469649) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 15772475619))) (node (node (node (lf 1597603) (lf 59930565189709) (lf 1597603) (lf 1597603)) (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564831) (lf 126458065109076) (lf 1564831) (lf 1564831)) (lf 122609976631447)) (node (node (lf 1695919) (lf 1007715) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 17249067257) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 17046683653) (lf 12550840499) (lf 12550840499)) (lf 113813212455107) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3178785) (lf 10805813403) (lf 10805813403)) (node (lf 101716973658265) (lf 92369177608216) (lf 101716973658265) (lf 101716973658265)) (lf 15101206735) (lf 59930162274341))) (node (node (node (lf 1237127) (lf 16980484325) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3473751) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248542905) (lf 128657491050586) (lf 17248542905) (lf 17248542905)) (lf 136903762043033)) (node (node (lf 1812127763) (lf 140754200232120) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 3416479) (lf 11611234469) (lf 11611234469)) (lf 43435608825923) (lf 139103053766861)) (node (node (lf 88520954929301) (lf 3195139) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 14228185172) (lf 33538930286613) (lf 33538930286613)) (lf 6241755211) (lf 123710025212065)) (node (node (lf 2080595991) (lf 3424553) (lf 2080595991) (lf 2080595991)) (node (lf 94905178115550791936065562) (lf 109962437656616) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 102157552558725185994768402) (lf 13208364209366475784230))) (node (node (node (lf 368645) (lf 16040943847) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 3228003) (lf 127005338427555) (lf 127005338427555)) (node (lf 1153024871049330848) (lf 136354877866086) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 1794139)) (node (node (lf 29138736029715) (lf 1711436586065690716) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 139269) (lf 7449468967) (lf 7449468967)) (lf 127007486173379) (lf 53332690034775)) (node (node (lf 7969822190145161560200) (lf 3227913) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163456660) (lf 17046683655) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 9445746396616225063072)) (node (node (lf 8191210140627843104918) (lf 3211577) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 123157382692916) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545771588) (lf 8121000009)))) (node (node (node (node (lf 286739) (lf 109412288167125515646877738) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3162439) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100905971869) (lf 119860189937736) (lf 139100905971869) (lf 139100905971869)) (lf 47834326425623)) (node (node (lf 385055) (lf 17248936145) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 3441003) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 999919527894007962)) (node (node (lf 7822122132367603810436) (lf 141304358887615) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450159) (lf 15033171973) (lf 1450159) (lf 1450159)) (lf 7969930299079227113608) (lf 123710025162911)) (node (node (lf 1286173) (lf 3227927) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 15301640209) (lf 12416622761) (lf 12416622761)) (lf 16040714443) (lf 15772442787))) (node (node (node (lf 172037) (lf 68726792429645) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3227987) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 139652204838996) (lf 12819325103) (lf 12819325103)) (lf 972895731106496662)) (node (node (lf 270353) (lf 811059) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 3252619) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 68725718556749)) (node (node (lf 14429708439) (lf 17249067233) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 1187975) (lf 1466531) (lf 1466531)) (lf 129206375243971) (lf 1843297)) (node (node (lf 10805813397) (lf 3293473) (lf 10805813397) (lf 10805813397)) (node (lf 16711622809) (lf 116558433779736) (lf 16711622809) (lf 16711622809)) (lf 15101206729) (lf 125909316706469))) (node (node (node (lf 40134926082057) (lf 16980484269) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (node (lf 12685090993) (lf 125359358771296) (lf 12685090993) (lf 12685090993)) (lf 136903762026697)) (node (node (lf 5570256915) (lf 8389615723) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 3539325) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 123709890928797)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782356) (lf 14630838362) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 141302345490593)) (node (node (lf 6375596055) (lf 3244331) (lf 6375596055) (lf 6375596055)) (node (lf 103916399583387) (lf 123156577386536) (lf 103916399583387) (lf 103916399583387)) (lf 14295916691) (lf 131407143297191))) (node (node (node (lf 9887797121271134814212) (lf 17114718439) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3391845) (lf 1384489) (lf 1384489)) (node (lf 5570601027) (lf 138554169589866) (lf 5570601027) (lf 5570601027)) (lf 51133398278171)) (node (node (lf 46731190542357) (lf 1711436585126035516) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 10200743941) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 69825498701911)) (node (node (lf 50031738707987) (lf 3244301) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819259559) (lf 11274616849) (lf 12819259559) (lf 12819259559)) (lf 5436465227) (lf 6778806339)) (node (node (lf 10625473221738958618640) (lf 3391803) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11658617006051033448476) (lf 136351522422836) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1531274456545656852) (lf 1621361843396968520)))) (node (node (node (node (lf 1204357) (lf 131407411765419) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3424585) (lf 15235063971) (lf 15235063971)) (node (lf 69823216705567) (lf 128656283091016) (lf 69823216705567) (lf 69823216705567)) (lf 1540278906820018198)) (node (node (lf 1302673) (lf 17248919729) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 3162479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 68725987057755)) (node (node (lf 1237015) (lf 140754603065534) (lf 1237015) (lf 1237015)) (node (lf 1450153) (lf 15435874309) (lf 1450153) (lf 1450153)) (lf 972891882211803272) (lf 140202699612375)) (node (node (lf 6241361947) (lf 3424537) (lf 6241361947) (lf 6241361947)) (node (lf 1515673) (lf 15704342545) (lf 1515673) (lf 1515673)) (lf 8781650092566125297862) (lf 6778806341))) (node (node (node (lf 1220741) (lf 16980484331) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3391829) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200551866527) (lf 126458199326806) (lf 140200551866527) (lf 140200551866527)) (lf 119311441764553)) (node (node (lf 1319057) (lf 1859763) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 3449251) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 105181121517887267174711324)) (node (node (lf 31337759301653) (lf 2105597) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 11275395112) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 12986944728738600452128)) (node (node (lf 14832345237) (lf 3506467) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399019) (lf 125354526933016) (lf 34638710399019) (lf 34638710399019)) (lf 6107603027) (lf 125909249589412))) (node (node (node (lf 110512261243017) (lf 1957999) (lf 110512261243017) (lf 110512261243017)) (node (lf 10847144907794660253702) (lf 3277149) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17248526513) (lf 138553498501216) (lf 17248526513) (lf 17248526513)) (lf 123709622395033)) (node (node (lf 14161191059) (lf 8523833435) (lf 14161191059) (lf 14161191059)) (node (lf 15906349229) (lf 3441023) (lf 15906349229) (lf 15906349229)) (lf 98531217821735768159698950) (lf 139103053717661)) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996995749) (lf 15301927012) (lf 103915996995749) (lf 103915996995749)) (lf 14027432139) (lf 123709890896033)) (node (node (lf 12819112095) (lf 3178801) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221082) (lf 136350717116456) (lf 855787295844221082) (lf 855787295844221082)) (lf 14698569923) (lf 130857387475110))) (node (node (node (lf 1286277) (lf 17114718383) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 3539301) (lf 97318121824421) (lf 97318121824421)) (node (lf 6644359235) (lf 139654889193596) (lf 6644359235) (lf 6644359235)) (lf 104576584825608357357895706)) (node (node (lf 83418980732527781374738436) (lf 140754468831420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 12080021509) (lf 16040452267) (lf 16040452267)) (lf 4899528773) (lf 69825364451415)) (node (node (lf 102815008792731) (lf 3162383) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954128038) (lf 12482723857) (lf 104465954128038) (lf 104465954128038)) (lf 5302214727) (lf 6913024035)) (node (node (lf 123705863954585) (lf 3162431) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980091067) (lf 116560715481146) (lf 16980091067) (lf 16980091067)) (lf 121510330785941) (lf 61030211084387)))) (node (node (node (node (lf 1335431) (lf 1062978719843958954) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 3244363) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 117661971955796) (lf 12819325103) (lf 12819325103)) (lf 119311441748119)) (node (node (lf 1433735) (lf 130857723101360) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 3342703) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 10256777031044682629126) (lf 141304359002361) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 16643981317) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3195163) (lf 4093878293) (lf 4093878293)) (node (lf 16711622809) (lf 16912449553) (lf 16711622809) (lf 16711622809)) (lf 12396576851988690042896) (lf 55531981545509))) (node (node (node (lf 188423) (lf 130307900350669) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 3539285) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341473) (lf 139652339056726) (lf 12819341473) (lf 12819341473)) (lf 136904298930391)) (node (node (lf 1543675923) (lf 25233924152) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 3187075) (lf 7315234853) (lf 7315234853)) (lf 8412670170696942895236) (lf 123709890977949)) (node (node (lf 10330428900450345598996) (lf 17249018081) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834789) (lf 12483354682) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 1585320401323032608)) (node (node (lf 2214846491) (lf 3227941) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 138548666662936) (lf 34638576115739) (lf 34638576115739)) (lf 5839151171) (lf 7449927779))) (node (node (node (lf 237585) (lf 69826438324271) (lf 237585) (lf 237585)) (node (lf 11745435815) (lf 3408225) (lf 11745435815) (lf 11745435815)) (node (lf 1153025970829459632) (lf 136354743648356) (lf 1153025970829459632) (lf 1153025970829459632)) (lf 9150593986187843240088)) (node (node (lf 12013756563) (lf 8255135803) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 57349) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 9298167940976811278492)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163571364) (lf 16643981319) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (lf 51132995625029) (lf 6913040425))) (node (node (node (lf 1679533) (lf 140203773485263) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3457383) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 122610379350219)) (node (node (lf 99516339626131) (lf 2089087) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 13422362629) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614661) (lf 69825364418639)) (node (node (lf 120409073885339) (lf 3293455) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465551376534) (lf 14227767313) (lf 104465551376534) (lf 104465551376534)) (lf 7449731143) (lf 15504023779)) (node (node (lf 15100813465) (lf 3309887) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021037) (lf 125356808634426) (lf 139100906021037) (lf 139100906021037)) (lf 121510330671253) (lf 59930565173291))))) (node (node (node (node (node (lf 155655) (lf 109412288176133265261609002) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 3195205) (lf 2886000675) (lf 2886000675)) (node (lf 16980091053) (lf 139650460008506) (lf 16980091053) (lf 16980091053)) (lf 990910679573102740)) (node (node (lf 253959) (lf 17248936173) (lf 253959) (lf 253959)) (node (lf 828759099802157192) (lf 3309929) (lf 828759099802157192) (lf 828759099802157192)) (lf 14161600707) (lf 999920078253867162)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 14362386518) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 14630920282) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 15504007363))) (node (node (node (lf 873787397950718084) (lf 59930565189677) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3244369) (lf 55528894275619) (lf 55528894275619)) (node (lf 2089151) (lf 128657088397396) (lf 2089151) (lf 2089151)) (lf 122609976533143)) (node (node (lf 927837191354318982) (lf 1007699) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 14429659287) (lf 17249067257) (lf 14429659287) (lf 14429659287)) (node (lf 12148170915) (lf 17046741118) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3211553) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280873) (lf 98966247473176) (lf 136901614280873) (lf 136901614280873)) (lf 123709085556937) (lf 13134568224772871192612))) (node (node (node (lf 1368199) (lf 15906676941) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 3490135) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819243169) (lf 136354072559706) (lf 12819243169) (lf 12819243169)) (lf 123709622493385)) (node (node (lf 3422740499) (lf 16711876792) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 3441021) (lf 12684992683) (lf 12684992683)) (lf 47833655337027) (lf 139103053766813)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638464533) (lf 14362001415) (lf 31339638464533) (lf 31339638464533)) (lf 7315497035) (lf 141302345490649)) (node (node (lf 4228112411) (lf 3457321) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124557991190806554) (lf 116559507521576) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14430150867) (lf 131407143526599))) (node (node (node (lf 368669) (lf 17114718443) (lf 368669) (lf 368669)) (node (lf 15503515811) (lf 3260771) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 138553901154406) (lf 1597507) (lf 1597507)) (lf 52233044189259)) (node (node (lf 46730922074131) (lf 1711436586065690684) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 1187845) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 69825498701915)) (node (node (lf 1269787) (lf 3326217) (lf 1269787) (lf 1269787)) (node (lf 12416606375) (lf 17046757502) (lf 12416606375) (lf 12416606375)) (lf 15906611405) (lf 1859683)) (node (node (lf 1318945) (lf 3227961) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 125356405981236) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456545771540) (lf 8120999977)))) (node (node (node (node (lf 548883) (lf 109412288176132714901618730) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 123158724870216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232641372183)) (node (node (lf 647199) (lf 17248936113) (lf 647199) (lf 647199)) (node (lf 58827026554915) (lf 3457387) (lf 58827026554915) (lf 58827026554915)) (lf 8338874188302428700867) (lf 1810525)) (node (node (lf 7822230218758660702340) (lf 141304358756543) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686313) (lf 15033475168) (lf 11879686313) (lf 11879686313)) (lf 936859236700815496) (lf 140202833862863)) (node (node (lf 2214830107) (lf 3277079) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 15302008932) (lf 12416622745) (lf 12416622745)) (lf 14966972615) (lf 8634112179769926238370))) (node (node (node (lf 303109) (lf 68726792429613) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3277139) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 119861129461846) (lf 12819325087) (lf 12819325087)) (lf 999917878962077846)) (node (node (lf 401425) (lf 679987) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 3375481) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 68725718556701)) (node (node (lf 7895918115861830975622) (lf 17249050873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 10200743943) (lf 1466515) (lf 1466515)) (lf 129207314784459) (lf 53332690051105)) (node (node (lf 12684894365) (lf 3359011) (lf 12684894365) (lf 12684894365)) (node (lf 136901614182553) (lf 117657945423896) (lf 136901614182553) (lf 136901614182553)) (lf 8265082710607389065360) (lf 130307497435301))) (node (node (node (lf 79790579942186610048679940) (lf 139104127590605) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 3490139) (lf 56627600613411) (lf 56627600613411)) (node (lf 12685090977) (lf 126458870415456) (lf 12685090977) (lf 12685090977)) (lf 119311307448473)) (node (node (lf 10134659219) (lf 8389615707) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 3359103) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 139103322218701)) (node (node (lf 101715631349909) (lf 3293443) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 15033171975) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 123709890961617)) (node (node (lf 6375858207) (lf 3260715) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 125355600674856) (lf 105015911211163) (lf 105015911211163)) (lf 14698602707) (lf 130857387704518))) (node (node (node (lf 1286289) (lf 16040911055) (lf 1286289) (lf 1286289)) (node (lf 2751782949) (lf 3424613) (lf 2751782949) (lf 2751782949)) (node (lf 6644342851) (lf 139653681234026) (lf 6644342851) (lf 6644342851)) (lf 52232909905995)) (node (node (lf 46732801155093) (lf 141304224653533) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 10201636888) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 53332690001951)) (node (node (lf 10404224882845128286226) (lf 3260685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819259543) (lf 11275477032) (lf 12819259543) (lf 12819259543)) (lf 5436465223) (lf 6778806307)) (node (node (lf 10625756950164884652048) (lf 3440955) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12685107381) (lf 138550545711156) (lf 12685107381) (lf 12685107381)) (lf 119311307530437) (lf 1621351947657871400)))) (node (node (node (node (lf 1335429) (lf 1071986469458690250) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3457353) (lf 11476983971) (lf 11476983971)) (node (lf 1432179320012783646) (lf 136352864600136) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1540282755446259734)) (node (node (lf 1433745) (lf 15906513073) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 3211631) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 53332555816989)) (node (node (lf 47830433718291) (lf 140754602934462) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 15436128358) (lf 1466419) (lf 1466419)) (lf 1663051) (lf 122610245099679)) (node (node (lf 2214830101) (lf 3490073) (lf 2214830101) (lf 2214830101)) (node (lf 2039993) (lf 15704662122) (lf 2039993) (lf 2039993)) (lf 1712209) (lf 6778806309))) (node (node (node (lf 1351813) (lf 15906726093) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3424597) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 128657222615126) (lf 17114325167) (lf 17114325167)) (lf 136903762043093)) (node (node (lf 1450129) (lf 1728691) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 3473785) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 123709890978005)) (node (node (lf 31338296188951) (lf 17249050849) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538930286643) (lf 12080021511) (lf 33538930286643) (lf 33538930286643)) (lf 129207314768067) (lf 1585320401457348640)) (node (node (lf 14832607389) (lf 3522851) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399003) (lf 126454038577176) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 1062975421309026468))) (node (node (node (lf 6198790635083801870468) (lf 69826438324327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 3342685) (lf 96218610196643) (lf 96218610196643)) (node (lf 12416589985) (lf 139653010145376) (lf 12416589985) (lf 12416589985)) (lf 136904298930329)) (node (node (lf 10403111059) (lf 8523833403) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 3473791) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 9298167940976811344076)) (node (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447589) (lf 15435874311) (lf 103916265447589) (lf 103916265447589)) (lf 13758980293) (lf 123709622460577)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844155546) (lf 138549740404776) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698569875) (lf 1071983720075411622))) (node (node (node (lf 1679493) (lf 140203773485287) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 3359079) (lf 92919941079177) (lf 92919941079177)) (lf 5570650179) (lf 104576584816600607743361050)) (node (node (lf 86321931657363) (lf 140754468700348) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 12080685108) (lf 12819226791) (lf 12819226791)) (lf 5436416071) (lf 52232909938719)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954128022) (lf 12483436602) (lf 104465954128022) (lf 104465954128022)) (lf 6375989323) (lf 7181459523)) (node (node (lf 15100813471) (lf 3211583) (lf 15100813471) (lf 15100813471)) (node (lf 103916399665325) (lf 117660227125306) (lf 103916399665325) (lf 103916399665325)) (lf 121510599237829) (lf 61030211084363)))) (node (node (node (node (lf 1597575) (lf 1071985919098699946) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 3260747) (lf 15235113123) (lf 15235113123)) (node (lf 12819325087) (lf 119860995244116) (lf 12819325087) (lf 12819325087)) (lf 122610110881991)) (node (node (lf 1695879) (lf 1153052362329948336) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 68725718605901)) (node (node (lf 10268893331) (lf 17249067261) (lf 10268893331) (lf 10268893331)) (node (lf 3959840803) (lf 16644087928) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3244315) (lf 6241361941) (lf 6241361941)) (node (lf 12416622761) (lf 16912621692) (lf 12416622761) (lf 12416622761)) (lf 114912858317001) (lf 7315693637))) (node (node (node (lf 319495) (lf 130307900350637) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 3359063) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248542909) (lf 123159932829786) (lf 17248542909) (lf 17248542909)) (lf 123709622509721)) (node (node (lf 1812111379) (lf 141303956054201) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 3219847) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 121510733455565)) (node (node (lf 10330428896601853558792) (lf 2105569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834773) (lf 13422362631) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 123710025212121)) (node (node (lf 2214846487) (lf 3309861) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665770) (lf 139648178307096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151123) (lf 6913024071))) (node (node (node (lf 368657) (lf 69826438291535) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 3440993) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153025970829459616) (lf 138553766936676) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 9150562459341049888920)) (node (node (lf 14161240211) (lf 2072701) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 1105925) (lf 4228243499) (lf 4228243499)) (lf 127007486189767) (lf 9298154428528259072156)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163571348) (lf 16644104312) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 9445746397716005191840)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (node (lf 33539064504365) (lf 116560312827956) (lf 33539064504365) (lf 33539064504365)) (lf 51132995624981) (lf 8121016393))) (node (node (node (lf 918828892453732484) (lf 140203773485231) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 828759099802173604) (lf 3178857) (lf 828759099802173604) (lf 828759099802173604)) (lf 13624713411) (lf 122610379350171)) (node (node (lf 117108525670547) (lf 69826438225983) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 13422862408) (lf 1450033) (lf 1450033)) (lf 119310502125765) (lf 69825364418591)) (node (node (lf 102815008776339) (lf 3326223) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 14228267092) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 15772459235)) (node (node (lf 8264866511433774596240) (lf 3350935) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021021) (lf 126456320278586) (lf 139100906021021) (lf 139100906021021)) (lf 990910679573217476) (lf 61030076801099))))) (node (node (node (node (node (lf 286727) (lf 109411845445267746617638954) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3227973) (lf 6644097059) (lf 6644097059)) (node (lf 16980091037) (lf 116561655005256) (lf 16980091037) (lf 16980091037)) (lf 1761367)) (node (node (lf 385031) (lf 16040960209) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 3359083) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 14093884496544365527102) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 14630469637) (lf 11879702697) (lf 11879702697)) (lf 114912455598217) (lf 123710025162959)) (node (node (lf 981871590655615122) (lf 3162391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1405189058262794264) (lf 15033171985) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 13893198023) (lf 15504007331))) (node (node (node (lf 1089541) (lf 68726792478797) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3342673) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 136353669906516) (lf 17114325167) (lf 17114325167)) (lf 999917878962176198)) (node (node (lf 1187857) (lf 1007667) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 3506547) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 68725987057741)) (node (node (lf 10671546515) (lf 17249067233) (lf 10671546515) (lf 10671546515)) (node (lf 12148170899) (lf 139271) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3244321) (lf 12684861595) (lf 12684861595)) (node (lf 12416524441) (lf 102264782405656) (lf 12416524441) (lf 12416524441)) (lf 14027432137) (lf 130307497681093))) (node (node (node (lf 1630343) (lf 15906676909) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 3359067) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248542897) (lf 138553095848026) (lf 17248542897) (lf 17248542897)) (lf 136904298930389)) (node (node (lf 5570224147) (lf 140754200232120) (lf 5570224147) (lf 5570224147)) (node (lf 15906218155) (lf 3473789) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 123709890928845)) (node (node (lf 119307817394327) (lf 3227907) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661720085) (lf 14362402902) (lf 33538661720085) (lf 33538661720085)) (lf 5436448837) (lf 123710025179297)) (node (node (lf 6375596059) (lf 3162411) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559979) (lf 117659019165736) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 131407143526567))) (node (node (node (lf 630813) (lf 16040943823) (lf 630813) (lf 630813)) (node (lf 15503581351) (lf 3309923) (lf 15503581351) (lf 15503581351)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (lf 52233044189211)) (node (node (lf 46732801122323) (lf 1711436586065559612) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 1089553) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 53332690034719)) (node (node (lf 50031738724379) (lf 3178765) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308711) (lf 10200743953) (lf 12819308711) (lf 12819308711)) (lf 8707854109071898132676) (lf 6913040483)) (node (node (lf 53328528793625) (lf 3277113) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 126455917625396) (lf 68723570810925) (lf 68723570810925)) (lf 1531270608053633044) (lf 6778593321)))) (node (node (node (node (lf 548899) (lf 131407546245323) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (lf 1540282755446358086)) (node (node (lf 647215) (lf 16040730801) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 3309933) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 53332555817045)) (node (node (lf 7822230220957683957892) (lf 140203773386943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686313) (lf 15301640197) (lf 11879686313) (lf 11879686313)) (lf 972888033719779464) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3293463) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 15435874321) (lf 16711622837) (lf 16711622837)) (lf 16040714439) (lf 1876069))) (node (node (node (lf 565253) (lf 13429720636300764741676) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 3342675) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325179) (lf 123159664394326) (lf 17114325179) (lf 17114325179)) (lf 999917328870719638)) (node (node (lf 663569) (lf 1666398938913718322) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 3408249) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 117111747322053) (lf 105180088500219139439820828)) (node (node (lf 1253401) (lf 17249050873) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 10201653272) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 53332689952801)) (node (node (lf 14832378013) (lf 3391779) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 119856968712216) (lf 1531963) (lf 1531963)) (lf 1728595) (lf 129757741859012))) (node (node (node (lf 79791760533807327459983364) (lf 139104127590573) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 3178845) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248526521) (lf 128657893703776) (lf 17248526521) (lf 17248526521)) (lf 136903762026649)) (node (node (lf 10403094675) (lf 8389615675) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 3383707) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 139103322218653)) (node (node (lf 119307817394325) (lf 3326211) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 15033491552) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 141302345474265)) (node (node (lf 10805829787) (lf 3309867) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 126455112319016) (lf 102816351084699) (lf 102816351084699)) (lf 14430134467) (lf 130857387704486))) (node (node (node (lf 1417361) (lf 16040911023) (lf 1417361) (lf 1417361)) (node (lf 3825541157) (lf 3457381) (lf 3825541157) (lf 3825541157)) (node (lf 5033746499) (lf 138555109113976) (lf 5033746499) (lf 5033746499)) (lf 104576584825608357357961290)) (node (node (lf 46732801187861) (lf 139104127525053) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 11274616837) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 69825498701903)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12013854871) (lf 12080021521) (lf 12013854871) (lf 12013854871)) (lf 6376005711) (lf 7181492323)) (node (node (lf 10805829789) (lf 3522875) (lf 10805829789) (lf 10805829789)) (node (lf 12685107373) (lf 139650057355316) (lf 12685107373) (lf 12685107373)) (lf 119311307530389) (lf 1621361843262521384)))) (node (node (node (node (lf 1597573) (lf 1071986469458690218) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (node (lf 1432213954964602910) (lf 138551887888456) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 12617996332616565440534)) (node (node (lf 1695889) (lf 140753462198480) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 3285391) (lf 96218878664867) (lf 96218878664867)) (lf 46734412161093) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 1153061708313116862) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 15704342533) (lf 3959857203) (lf 3959857203)) (lf 58829040083011) (lf 140202699612367)) (node (node (lf 4093911069) (lf 3522841) (lf 4093911069) (lf 4093911069)) (node (lf 12416524441) (lf 16643981329) (lf 12416524441) (lf 12416524441)) (lf 53331750412361) (lf 59930162520133))) (node (node (node (lf 1613957) (lf 15906726061) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 3473749) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 136353804124246) (lf 17114325151) (lf 17114325151)) (lf 119311441764505)) (node (node (lf 1712273) (lf 15168323762) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 3506553) (lf 7315234859) (lf 7315234859)) (lf 7822338331541218279556) (lf 123709890977997)) (node (node (lf 31338296188949) (lf 17249018081) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638579237) (lf 12080701492) (lf 31339638579237) (lf 31339638579237)) (lf 981897982156300482) (lf 12986944728738600452128)) (node (node (lf 8117414157133615939732) (lf 3178789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064487963) (lf 128653061865496) (lf 33539064487963) (lf 33539064487963)) (lf 5704933395) (lf 129757741613220))) (node (node (node (lf 7379382255801213173892) (lf 61030076833839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766243) (lf 3318163) (lf 11342766243) (lf 11342766243)) (node (lf 17248493745) (lf 126459138850916) (lf 17248493745) (lf 17248493745)) (lf 136903761928345)) (node (node (lf 12013723795) (lf 8255266907) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 3506559) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 8265136760400524181660)) (node (node (lf 119309428072601) (lf 3482023) (lf 119309428072601) (lf 119309428072601)) (node (lf 103916265447573) (lf 15436144742) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 141302345441441)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 846779546229620890) (lf 139649252048936) (lf 846779546229620890) (lf 846779546229620890)) (lf 8043744303020015894674) (lf 8121016421))) (node (node (node (lf 1417373) (lf 131407411994831) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 3408231) (lf 101716705222823) (lf 101716705222823)) (lf 6644392003) (lf 104576584825607806998102042)) (node (node (lf 99516071190675) (lf 139104060407996) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 12482723845) (lf 16040452263) (lf 16040452263)) (lf 5436416069) (lf 69825364451407)) (node (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (node (lf 101167016493206) (lf 13422362641) (lf 101167016493206) (lf 101167016493206)) (lf 7449731147) (lf 7181459491)) (node (node (lf 10805813401) (lf 3244351) (lf 10805813401) (lf 10805813401)) (node (lf 103916399665309) (lf 119859250413626) (lf 103916399665309) (lf 103916399665309)) (lf 121510599237781) (lf 61030211084331)))) (node (node (node (node (lf 1335443) (lf 1941613) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 3342667) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 123159530176596) (lf 17114325179) (lf 17114325179)) (lf 122610110881943)) (node (node (lf 1433759) (lf 140753461969072) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 3359091) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 68725718605853)) (node (node (lf 118207768879251) (lf 141304359002337) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 16912449541) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 9371954918371161194702)) (node (node (lf 6241624093) (lf 3277083) (lf 6241624093) (lf 6241624093)) (node (lf 12416622745) (lf 17046683665) (lf 12416622745) (lf 12416622745)) (lf 123709085573321) (lf 7315693605))) (node (node (node (lf 581639) (lf 139104127639757) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 3408215) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819308721) (lf 125358956118106) (lf 12819308721) (lf 12819308721)) (lf 136903762043081)) (node (node (lf 3422724115) (lf 17181909208) (lf 3422724115) (lf 3422724115)) (node (lf 90673421238059478307651620) (lf 3375485) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670172896167501956) (lf 139103053766869)) (node (node (lf 10330428900450345598984) (lf 3162371) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 29140480991253) (lf 13422878792) (lf 29140480991253) (lf 29140480991253)) (lf 5436448843) (lf 123710025212113)) (node (node (lf 4228128799) (lf 3227943) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550665754) (lf 98967321215016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586627) (lf 7449927751))) (node (node (node (lf 630801) (lf 69826438291503) (lf 630801) (lf 630801)) (node (lf 15503532199) (lf 3490145) (lf 15503532199) (lf 15503532199)) (node (lf 1153025970829394080) (lf 139653278580836) (lf 1153025970829394080) (lf 1153025970829394080)) (lf 9150593986187843141784)) (node (node (lf 7748434236364146507923) (lf 68727731888189) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1089543) (lf 7449468971) (lf 7449468971)) (lf 127008023060679) (lf 9298167940976408625308)) (node (node (lf 7969822186296669536392) (lf 3178761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 828761849185206420) (lf 16912449543) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 9445746397716005126304)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504349) (lf 117659824472116) (lf 33539064504349) (lf 33539064504349)) (lf 46734814781461) (lf 8121016361))) (node (node (node (lf 253969) (lf 140203773452495) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 3211625) (lf 792726454291169416) (lf 792726454291169416)) (lf 14161584323) (lf 121510733439131)) (node (node (lf 117110136283283) (lf 1720444884832075870) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941189365801) (lf 14227767301) (lf 26941189365801) (lf 26941189365801)) (lf 119311039013063) (lf 123710025195735)) (node (node (lf 120407194820755) (lf 3178773) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 14362001425) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 15369789635)) (node (node (lf 1335331) (lf 3547567) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 128655343566906) (lf 12685058221) (lf 12685058221)) (lf 990910679573217428) (lf 61030076801067))))))
set_option maxRecDepth 524288 in
private def p2457882 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2abc4a989d7069a36c268ac8a7114a00bc016802b11a62c1c45d85cd155e254c4eb8a33069a179c5798aff15ba009c46a88d311a22bdc5838b17064622dc64980ff0306037a397c1131b6a2c6c581872f07063544017802d0056275c5198d1b069a2bdc4568da90bce0e4457f8d1515dd1cbe6da8b1b02262bcc6b88ae515ba108c21080a506420e241bb872f070a2bbc12f8b131a663822715c77d1c5320c43d84d33887a34ca397cdb51636044c5798b031ae21094591840f00c22b8c015802900022b6c45d8aad155e2ad455b895d12a6255c4ac8acd146628544ca89030282072c397811b03da37564c38abb134534563ef87e91a2935be2b78dd493bf0c844ef840f06ea0e2c6b74e27873a36126b4c39d1ad138962ca84f89a2b34545894d8f805e00ac6c74def86460fb41ad497d873a0c4c22c472f805e00ac01486e10e5e1cb437285eb160e2bfc2e686290c5e18cc2608dee92a302444a8897c9c470f841df4e218b721b8c3384e1f9166205a6e8c5cd1ba138765198ac314b5386e45685e69c3311ec27547c98f9222da70bc85d11fd3856422807c9c27100c47a4e119062226a4e1cab31385383e4218e0d89661eba705c8491141382657280270fba1f5c6998afb161e0ffc20084390b4201f4703c8451141381620c83d29c0707e4700c8491b9937fe2128d709bfb35c46a5843d04be34cc5894c81990227626fdcc81146937e61be88c09b5310646d44df784be1f3a6fac329085e0f4a6f9c6eb120537c62c7889e9bdf13e457d4ded89be1f32699c7dd0fae34ca6f5c141132a256455b88ba9bd323fc6f3cd3514b13796016802b005205041a88de39ba626426adc9131ab624526f0c2f50149377e4aa8a5c9bbb28e447389591591376e34987349bb30e3c4614dd78dde1ce46eac57111fd374e56189d69ba31bfc3144dcf958629aa6e6c84b00f9372e55b8dc994c226526e3c4b30f65371642a87c29b8712bc2fe4dc192aa2ac24cccabb133136fe481857d120136f638489149b770c8c1e94db9812205bc4ba8db7957a266a6dac3951a0d36ce22783d29b6335c45794d55805a00ac6aa4daf8c1e15ec47f4dad872236126d5c27115dd36a619483749b4f00bc0158d9e9b4b0e3c4604da38e1a33126d0c4b500f9367e2d885e69b3b255c4e24d9b915e27545678a9e9b331c44299868a99332b9456e841f084e10a457b80a5119e236438d8b1f162e248464c89109b2f0fcc6cac32907a5364e25485fc9b23213c03e4d8f8d4617aa6c6c3a9118134ce57d8d33161d362e43589129b1313943174d878da223c26c2c31308c1360e5618ac09b03254c56088e69aff34d44ea4d7d8c6a230a67ec02f005633f26bdc937118535e649288c09aef17143154d758c7e22fa6b9c6e5120535c6190838906e935be3ef8aee9adb1c5431749df95c62b6c45d8aad12ba2b3448189010afa277a6b5c23f06b535a618984629ac3171c6b04d679aa60d226b2c5350d15358e49788c09ac31ad434249df90be02424adc95b13bd357e18982829abb21ac4884d5b8e3a21cc0524d59908622826abcaf31aab0d346a9c9d71aa3254c6a7caaf11753536202807c9a970c841c583769a93256451c4d478bce35165378a9d146d350e1a68d41947234fe53089dc9a7b2b0c5194d3b91aa2c8a69cc931108623ca69bcaad1a6b2b3c5664d3395ba009c11f835b11660c9c19287b3094e0092698c69311cd34be2d1875e9a5b2404695cacd12ba34a655688ba9a4f2b740138d25865a0cac01249bf955626fa691c92f1a430e544604d1f877a27a64ae89e89a3b21ac3e94d1b862e3466016802b0699345e1ca88c29a2b2bec689c4df19f5344625985129a1f20e44794d0d8c9622fa685ca4115662b4a684c3a11a0f24e44604d0589be1f42681c977141f2aac5074d018ede22ba67fc38919ed33f62d985e699f71714319862a99f321ac44f4cc19982275a67bc40308c533d6190838f06ed33ce49b88be939b2a5c4e64cf1862e0f841a44a75959e29d2677c0ff0bfd33b61ff807c99d7235c2d988ae999b155c6664ce98b8a18d43144ce788d2150428f849f19cb285c55d8a0299c71ecc3d88563108e01f2670c7b30f62158c25b4cd58b1e335266fc8810b1e029266ec2a91039336e431881c99b31da4410880299af2b3c5434cd585f20292669c923122133463c38024999f1da44064ccd8ab223c21e4c8b507921a12665c43308620292664c91d1229331e3c088b6998b2474661c871122133065618aae997f2ec40768be294f72a7453d4c85990a004265ec0e10bc932ee219871d123132e648e8912996f0f4c0f08684996b060c3424cb3883a0f4a658c95714dd32be24c85e2995b18442f28ca5994a28f2655c565102932a64198814994f1e0c45b4ca592ba28c2420c01104562102651c6c300f9328619783310049327e40b881d05a6156403e4c9d923a23ca64dc91d11e1326643e887b0149325e4ba894580d625144b44c95927e0042649c7890f160092648c011108301ac49f8abb12cd20fe420883f00f9323e29987170d05323619183ed07a5322e4598c78991316343128726990f137c3134c858122250c55e8974990725d40484c8192aa2b1263fc5cf0ba2009263ec2590fa131ee092862a98f3097c3e84c77820a180263ac033019e06940c2809300f9) (ReplayFast.packedGroup 6 0x1c40368ae91e2e2e0431a8eed16fa042c01080d3019e14e479087a514de255c51b85e70bd616cc3468ef89e432e5478dc0b7016a207c4108f1f17393c5e1ed80b7016a3c5c78d881f1e3f24b44504f1d8f1a22da78dc0e11e222e543b48f1b1e2a2e2278dc12f07b63c5c78d8b95012e01c40368ae911b2235c5ba8b8507f2044408485f70bde008406785390d113c6e1ed8f17025e24b47888f1b159a25744ea8f1d11813c6e0368ae91e362de4325811106ae230278ec3db01c20df41ab835116e13c6e3c780b7016a1f645c88f1b113d3c5e0708f11172a1da43c780b7016a01c40378b9d10a2232c4108f1517123c5c5be864b16f23c1455f895d159a1f645c8889b1e373b944298ba11e331bac47f4f178b621a8c78985e49e2b19443238b7916fa16c424c8d479a8e1e92789cdfb11d10e3e1c78b7087330e645b64f119e222e6478983a907422db41148b709e273c446838b989e233b644a98aaf044202d405887e516da0a14787c37d11753c362dd89409e17100c5b84ef98d122e1277bc93111e13b6676c8b6d04523be477b4f09926223e2783c93311f13c164658f039042239277cc38916e13bde76c8b6d04522dc45608221172a3be45ce88cb104223941ed8ef69e03190477fc7e316f13bf62da85b719213bee09281589df33b645b6822916e208842018ef786420d6a77ac325064e0092779c06d15d20d6c1b1832702153bc605b80b51d693bbe7728b909ddb18fc31a8b7909322df2775c8530f993ba6207837a92872af44a14ee7816e02c4770c4df0a19325e64b80909db3088476c8b91016a02c47704ee5816e02d4038806f10d63b5c771c85111353b8612f827e9db328cc76c4edf901a20142a2851e9dbb0e941424edb81d20d2a76cc221016a02c43eb87d90f420a145cc8b79074a192c31f865716e22df45c08b691b3f03b46cf4ed7816e02d448e8cf89dab259c0354ed3816e02d44504ed18dc21d7a767c7a10bcd3b0637086e51d813b3605a80b306fa3b2e20c84589d930e0c45d4ec7883e117a762c5b11d8703b42f24ec18d062e1275fc60f0bce3af62608c95891e14324a0c94119293aee20783db08bd3ae6264860e9d6f0df41ed84629d673acc55b4eb5903e2282759cd490bc93ac65628eaf92aa2ac445d4ead884a1182755c0ed06953aa62868b789b3317346cc4ea7812221844bd8a5715313a96065816e9d470a2c14886710cde059c0b5851d0a323242750cabb142d3a7e23e855509793a76106836906bd3a6e2e386849b0f24cc74c8d4d1092361a74cc8f511e61b4c7004e978ece1da4631886318d1381e2d48e069d2b0e44749c25f050535362038d4c9d23157c2ad87ae9d1f17342e286dc9d1b21bc13187ce9d170e441b94e859d0a3a26366884d11e13a166c88e849d0f07e4367875c9d0b23c447986cf1a993a0e66685369c6b139c71a4e818aca01f436788509cff158425b4e7d8b9e13943e6862f10de21b409580a49cf7158425e4e7990de227a73bc0b3016e2e045c4863b0ec139d64358b909ce7010c023862f168d39c60378071016e21444504e699cca21344278e689cdf00d401b8afd0fc21f9c58a8b111cdb1dec3d94e6b9cca212c4248e69994601f4733c40711e9399647888f3080a328a731c37f00960502730ce6118221f9c5e74e618fb21f6c5e14e5f8dca311227fc62909fe18ba72ec1d103ba117a651c6c51945396e2c5857f113d19b64748abf12ba2a1c54f88030cda22ba72cc8710b42227a72bc425122939561d381fb02c1394e32987609ca3100c1ae4e4f89ba1f326bbc6371aed393643588969c971c1c3ac4dcd835e15946e64e498626116a723c4a70f6539162d585109c87103c1ba4e41860e0a0a71fc8a105da225a71ec25706ed38ee45a8374942b2a7450a4e3986420d7a71bc70709b618b271ac86d0f9938ce40f87ae9c6312cc3024e2f90d61f3a716cb1710422c3a704cd3d155d35466a88a329bfb0b3c03e4a7194721e944ac8a709b630e6c4614dab92ba28f43074d7f91c6355e69a8abe9a972c6c6a5806115d60e6c4604d4b92722c6a69dcd7f11fd34ce685860e95bb2acc52049c5994a183a397cacf147901860898db5163601841c2838315de2bcc1be8ae515ba352c6b8825b04be108c0528b131bfa3822030c72f1b6a2c6c0898061117634cc4e28b229a67229c451802d0056235446488d311a22bdc58f8b07162e355c017802d07f222ec5578953146629ac6d38aff0d7e23dc40f88390f4a2c3a4efc091082a25e454b89f893af08fc3d840618e5e36d458d81170226018459188bb138b10946b88af3005a00ac0148aaf156a2adc4a9895712b2275c4e28995069a0d440a0831507b607941ba837b0722092c577827105fa24a422f4061805a00ac014802711762abc55b895312b2275c51989951b4e050457f806115e60d3468d831515ee36a420c839106f62bbc3ef87e50fd22c4c5878afb04ca1dec25987b30f5e0b44121406191762ad44ab89c5155a2574566806115c600b40148adb064235c41c4840f06ee240c4808df304961bec0f689a3128225cc4ef809116260b6412f8daa9a2b212c20488f299331df445b472f9b6a2c6c0898b030e5e34541be838315e636a46b88af7193234ea68acdb5163622ec581872f022636d458d8d1516463264453802d0056)) (q (ReplayFast.packedGroup 6 0x2ab4557895d12a62b3456088ff1206239c4718853081e0f6c40f889d0e821c9422c867d07122dc41f08d949e8302dc05887e31e813dde1cd8f758c6a3dce1ca8f719272230a7b7c73511ce3db66c18a5a9ed70e6c04b80930d7e1b243924f5786520f4279ec1251aed29a6038871300da1c2436d891d1ea21c4c03680710e121b6c48e80b7016a02cc79e439b80e201b41cd8a690e121c4c36b4a699eae0e6c3708a691ed320cc78dc0b7016a3d8a6cacd9516e929a65ca8ba111a229a4780c8ff10a623b605b80b5113e23b444d4ed9816e02d4496889e94d302dc05a8acd15a225744a98a69155a3c045cc892d1eb61da43f88f1b117e3b6477687a49e0302d405888bb06fa3d947808b8c9ecf3a4c5b64f65816e02d44218f6392662282681cd0301213d8631f88c49ebf03b41a64a79956629e27aec83311053d6e6ac8b8c9eb304941c9816099ff02d40598cfe9eaf0e6c038806d0dbe1bfc36e4f5580de2ba410882429e7f0c845b8439b87363cfa7a9c01f00421e327a8c42512253d3e51f8ac315413d36076838e9e9716c426484990c1e32942f14955816e02c404b8b2b00e22ba427684bd0a190e9648d87db11822db479883ad074a25545b480ed16e133465958ae90f0a33421cdc73d07353d1e1908f338ef622da6efc89f114221ac4218cad9e8a2e421cdcddf16fa2e046568b9907361b843468f3316d23d0c05a80b111760df41c1838516e22db477c8285172208fc7a2c7d717193d0e05a80b3155e254c5198ac11dde03b45b8838908c2118c20c83db08062dd45ce88cf11cd3cfe6ef8097012601c403687271e7e1b7a756c0b501660df47564f3f816e02d4059889f1e7b228448788ef91de117a799c5b1016e02cc058816102b60e9c0708b6d1dde28c44ae8a3d0c1e13043f48f389bbf025c049807100da1d0439389210dbd37666ef8ab0995b025c049807100da345c3a0872712361b7a4acc34d13ba256451c8eee938b2714777439b96fa1b843468097012601c4036839b0e4e1b7c6568b991236345a656cb81022616c405b80b301623cf430880e1147a3ccc4ae8b71146203b42f18b69091e058c1d38f428737044c5be8b810b621b8434680b301621d046ec8b7107362e643088f3d147a0384076895d16d22ab4787816287372df434686e10e8237645b88113170216c41cd8b6901da32b21cdc0b3016201b4574811d0736043c0b14dd99e7e3ccc6ec8b989e67044c5c085b10c2228f44ae8a310bc6123c79983271e8a3d1c5bc8499171a0d7c11f8f498fd22db27a3c0b70162144a7a2c0b701620e2c7a1cb6d0fd23d062898b789e6702cc058809316563ccc0964f3f82262e040708f3d8b6232b279dc72f15593ce62888b789e6f2de479ac7e317193cce1c681629e6302dc05a886510662272794c85311353c561ed83489d7b1a343af49578b62178a4aac9550f1e248c77288c117221f6c1cc49559e2a19445c48ba10dd6192c5be85b11e222e543b480b701623c6c4aa8a31146e25744ab8a3d14de183c75e87a492ab192c5be8ba10ca22e243758955172a234405b80b51dde1a8c5ce892d1e4b227c75fc85311fd25562d880b701622b34569895d12aa28c45208ebe9e2f3af43074f1596f229c63ec87e717222db4535c3a9016a02c474945f79e222e543b480e10bee2da45358b9d14e22df478a86430cae2e045bc85b10932179c51b895714de1e944968ef09e2b2e642fb8b6902aa02d40588f018fca1f5c5b68e93172135161a883db11ed29ae3b488cb104229ac5be8a718c9e193477f8b9894d729ac5cc8a711712194c77f4a718d46238c5628955146a3bbc7808b8094d73c546a2865717122e045bc86a3093229c477745f79e221e3c05b80b500e201bc78b85f710a229ac5cc8f2392722282781c3a511813bbe2d885e49a8b3c545c486351dda2df43d286a31a892a1e0f3873894d72e74038806f0f1e21445ca8eef1742232c3b48ae5016e02d405387e50fae2db45c8889b10a63be445d8aad155e25744a98a87159a29ac5608cd9100a23fc3d28f0311c611a42a082b50cca15d40cf806b0a3e3a844b34ef9816a02c41be8e929ddf1e3c3eb8eee8bef3c8c48e878f025e3be4791806d15d223d42fb81110216007c01080d3064e22dc772878c9e472e547888f1712661da40978ef91e523c8c79288f49e5f09943ea4f2d84ca1f42795c0b701621f9c7544f2580e201b47924f23972a1da4788812f1df23c5c4998f2901c2025c049807100da2ba447a868d0bee2df4085802101a6033c29c868b0e4e3c8c5cc8eed0f4a35166a285ea9e533ca45c286b911e93ca605b80b3012e024c3318f290bee18c4394875e9e53198c5d080e11e2a2e643c780b7016602c404b809300e201b45748b7d021616cc01087e3097a2de431c8b810e521bcc3af868d0bca28c44ae8a3d1e4f183c260850c9e2b18ec78a8b809e4b17dc36b4f23816a02c47918a6b12a62abc3eb88bb17220e1474a8b6c9e4722e478b812f1e222e543b480b70162025c04980710f4a1f5c3f1848f17222de4773850d0cb61c9c26c85f70bde14e43414f17972a20845ce89331e2d3c8629c868a9e2f3be440f8b95104223cc5ce4ef99df22e641ed80e11e223c5c5b883831aa60d4278bc35906ae02d405887e5050a2db277cc12f01c23c445ca8769012e) (ReplayFast.packedGroup 6 0x3f0a772cee51bbf24746ef4ee59dca0e6c05b80b3124e1d84488863910d6266e4cd8b789dcb01b40388ee50dbd3f0e5748b2b004a34946634f21804203547904f3792522442772c0b7016a3f145c8886b11363b943c187cd1062137c79b4ee59dca1dec7e14fc58fae1f745c68b790c663e9a7e1c8ef0b9a22dc1cd886b12320dac3e74fc191a224027d6c09300da3eb27ddc39108c534965748b2b1a493ee6049806d06523eb619681849ecb2ba45958ef5116d3c7e1d384589daf2b0c7d448ef873602dc059806d00e223bc76b86d71e3e1b7276bcf65171a3ee45cc88ef07362ba40388fbb1dae2e0448d84e509be12e47a04f39923a357276bcfb917323eb43648b89170a1b8c2dc8fbb1eca2e3447780b7016223b476b88531742234c47f8ad31566290430784c10fc63ce27dfc0b701622cac04b85110a2612942764fbd9a6e23fa7ddcfb917322e447b28f449ebb02dc05a8095012e23b47ae88a09f733ee44778d169f7324b47d64fb782b62da27dac0b7016a207c410889b10c62e527d6c39b11de01b40388fac9f4f1f747d34fb3926e1d827d8c85312013ebe20783729ecb23bc7b2807100da0e6c7d6c0b701661b6c49e87609f571dec3e64fa99582238a7d3cfa316f13e9611f8b709f4702dc0588d109eff13043074f5b82c62da27a1ce090bc53c7e49887609e03210c05b80b51e3d2b36441891d1141246e2e2862691df0e6c036807111de1cac3a7891b170239dc318863917321b745bc87e3159a2e326d2c77b1ab308fc3d94d3f947234fc1a54cf7891e178a566c0b7016a356248dc8ef12362e643288b79159a29c65388b8c959b246c5cc88ef0c8e19445bc865516d22df45c285b90e9e1a3467b8ba111a61bcc5668da516e12b360768eef14622b3c51e8acd0c1e13042648b910ef639d675f87cc99ef246c7b58b98927f02d405983a119ed175e00f80230bad246e5c288ef0e9e01b4038893f0de62e8448d8ddf0db928ce1ed88f292ef25dc048491b970a24fc3798ba111de1d3c3228b79016e02d448d4a178992184a4cdc7dd172124fe4778b850b721d3c59480a70d1a24fc5d088d3142e22ec5578ab1155a2b0c5598acf146629245508ad3147a19bc33888ff1206183c30882e50af6072423780c3012225d455e899b143239d45be86c912ba2e7273aceef0bc6063c2a0816d0a420eec3fe88ae942f24fc5d088ef0e9e2e143468a170d922df467f8b690ca62de41be88d30b7202d40598e7515662b4c481840f08c139d651a8a410bc613cc3074cff870633fc5b84a1786fa23bc3a7868d1efe2e7249fc8ef0e9e3ab449f49678226056249fc8ef0e9e0e6c34688bb127e1b244b386531eb62de24b3cb7d1e862da249fcb850b722ab45678a3d0c22183c5578ac3154229245608b29014e2b943468b9d119a238c473866f0ce215141ed8191057a15cc2378165018601ac4b38df515762dd449f8a17076e00442908777115d246e44f87dd1ce923be5c2839b00da01c45c486d70db623bc3268b7912362e8448e8f5a923718dc5c0864d16f2234c34685b90dc6246c7804fa1812225e454b898d0231246e5698acd15662b3c5208a590c1e13d439848ef97120e6c4778b990c9618d45bc8b810b721b8c48d8ba111a63e845c884c90c1e29145308ad711da3afc5d04fa1925a02dc05a88a110862e345358f9d8fce2db248dc64b16f2246c7adc911016e02d44358b910fb23d6a7cbc8431939377e05b80b51bbd23be4778f97174123be5b485f517121a3437288d31f3a18cc5bc88ef15662ac47648b71016624cc2018d691e9123be05b80b501662b4c47f890310a6103c49988ee9f3b2e2437288b916d22e0432f85b909de3e845598a5d15a63e727d0c0b7016229047934f9d91a637cc37288ff05ca16e459480a70e6a1cc40f38d6f012225cc55d8a211f3a2abc5618a490cde14fc2cd4f9f812225e454b89a903d53e7605a80b31be63b242078b7108063e6e1c4845891df23bc44e4f99864222da7cbc39b1f213e5652e873a9f270e1477c8b6c9f23248472b4a5f94c2297a7c7c5c5190d3e1e7c38b909f1b142c5bc4f8b90ca24627c4c4ad0f5d3e1e3bd8b8c9f0b16bc45b4f83914a18427c0ca690e693df640f87b09ed7249405a80b3084a0e5423047418e822db26cac3db11cd27e646783e111cd1d0674a8b90873727e4494839b13f21a343a04d81885e244a534c72f14b11d065ce80b501661094230845f06fa0e541ed8b991226219445d8b95155e232c6c0439b8e820e6c04b80930d7e1b2439049f98e820e6c04b80930e4e1ad4394495d919202dc05a8f7c92a702dc05887e50a2612cc5c6494b820a058a3a0ca6917423dac5ce88c907361714370868d016e02d40598097012a2cac5748d9506fa3dfc3a08b891296239c47183db103e116444d841916ea0f845b8832106ba22dc07f8cd11926220a4a5cb9d11922ca405b80b50166029c595807100de01b45748abf158225744a98acd14b623fc48187310e6a214c172840f1ade06fc44d8459012225e44a589f9082a0ebc20683211ae222dc1b981290432324c012877f10a13dfe46480b501661184231840f07b6240c7bbcd5711cd36566ca8f7711762e627bec8a1113e207c4298f7b91c63de66ab88fe9b2b29a47b58b9d17422324370868d016e02d405980970126))) (q (q (ReplayFast.packedGroup 6 0x24f422e83f107de01f42d486b70ebd400e03e900189621eba64fc3d907a2069c64f4fff87da116270ac8471c29282e55d8a0a9ffb097c1b94ffb84ca0dea7fcc68305a6069c666807c9fef1dec26e87d09feb22ec79d86149f972b1452e86a91f96239a796c7871e593fce27485810b1e226a7f8c42d19a93fbe17982ac9acf229c6b34fed8da61b4403e4feb8d9a1b3c03e46e98dd21ce42b6860e9ce7113c21e83729ab70d7c1ad81b102153386211812106e9331667083f9806e1eca1c7c55f0b590d9e1b3838f0086011467a8b36871f33141c789231ab610d41fc4de3954222ba6f0c4f10e61332e24c8c0a87f30e3c66283f8947308cc3d84367998a248c1c7860706ce1c4c2e68915122239cc43983f9886e02921b3c9231aea0d9c1fc8b531086378c64e43f9998a0e3c4918d5b1bc20fe41b38cc5124635d41c78ccb1fb2378c31a864311ea3274346884318ae30fc62c8bfb18422ecc2d9876f062e03b451c85e49bc333141c7892310d63ce445f89130e3a18743e98ceb808a37821fcc83310ca0fe464e4a39947233ac5308aa69fd321cc218891286cf248c6c68366998b1c6c6624fe7861221cc44f43679fb2248c6ba8e6110d63ce4489861d11820d9c3e94fd390e63ed621a89129e6300cc01b86009ddb2fcc5f88bf70b6632ba6f1cde307f221cc438886b071e3e4438e80a516ae2cfc3f08b329bc7248c6c64a739bc60d2a1fcc923071e244c488871b0e3a0fe2537c5c50c6a17fa1fcc427080a101c21c80a515c2380403e88f10aba22721c7c9230c0e32847808f31193623d45c683db07f22dd440f8b950ed2248c46088bf06fa3bb478887a514de2a744ed895d071d0fe64918607194223d41ed8c9b103e3c045c68f31172a1da41fc8b711fa6230445f837d0c6a190c31f8eed1e222df45b48b790f4a03b47da8a7312b60d2a7e9c9231b013ed618b831510d621c44398fb51e023f4c5c84fb59f6a3f9c0218045079d3f9e0528ccb1fcd3ed659d8fb49fcf1c7448a4fe596ba02927f1c1dd0c5d3ed60528f698e3a3d7621b891489131a1434384890a713d3e3b3876918c125ce55d89729e2f11f429c4ef9915e3d3c3074ef1806600dc3014a41972229045d0839b152721ac79b4a41972223b45ce839917322e3434688c90fca2db47da88e3158a2acc5588ef9117528d655d8a9291db0e645cc8b8d194223bc1cd80b701621a3435c86bf17122df42d88ef117221f8c5bc8f3911da2e8442988630dd62e5446888ff15a62acc51a8a411e2e178a791cf39174124b6260892c9de30e647a28b9892bb0c5c1a4492d8226184a1e7c42f06f50e6647783990d7e2df41e78b9119423c045c6892d074a2572496c399125a0f3c7ae495d9de20e664778f690d6a2e2465083cf17221a34791864b16f22e741cc8ba1127225721ccc92307313c8e7918ba11fb3248c45f4f238d1a23bc65083cf1ed21ad45c48fd917222e7405b80b51e46232440f8831172a21546bf8f189fb3181c7ec8b8c9fc32e547efc8cb1042238a78cc8c91e313f7640f8fdb9192238a7eccb910fb23efc5bc4f8d816e02c426084c91f193ece190835c9ed30f3c1cd80b7016601b403886df126e1d843288b7917220e6646087e107313b96194837a879f3b947b483ce9deb2ba45958ef4879f3ecc772878311de0e6c03680710dbe171c45b8d250f0614d43458fad079e336a708c0b7016a218c7084fd18c963e8a7d9c39b016e02cc7e88b790ca23eca7e8cca107363b944778607012a01bc595809709de218c7e84fd79bf6178a7eacab314693f463c187cd09d2008c2e98535103a1a2c15583cf116d3ee643a89109dcb3b947b94f4d96ea3c8619488b69de324b445f4ee59272348c7724a6d956629b2772c8c1172a2e744658ca111de02dc05a868d1de2227c4358ba11dca2e2435a865516fa2da42d888e3158a2acc51a8f4d0bc93b966508b9d0d1a2576375895c9cef29145308ad711fd3286477839b17021734650862f1e4222dc1b78e770fa22e4273bcb811dca2e647dc8e771fa22e3273bce771dca3c045cc4fd18c7e3f0e3ec8b789e432e041cd8ee5173223bc2e68ca10c5e3ee431f8b791fa22e447e18f210efe3f4a7e1c39b11de2e042e68ca10c5e2ba4595812919253c862e6862f1fa22e4431f8b79012e01c47908fc31fa71f645c64fd1812e01c466887831e4132865c08ee517323ee431f8e771656025c7e8848719413f464778b810b9a0e6c7ba88b6994332842754fb99dca2e6468b8ee5173224b473b49939566264a7bacfb91a4a120c3454e779dca2e641cd8f750e5624dc73b4f7597023b945cc806d00e23dd436f4a139566284a772cb81073602d4058806d00e23b947e886df1f8a2e4474a8b6d0fd22de47c7c6331f1d3f461cd80b7016a02cc058893d0ec218e45bc8fcf8fba1fa43a04fcd9d62238a7e5c1970e693f1e07f835c994323bc2e6839b012a01bc5748b2b012e01c42728fcb116e32847d6868b0a7220cc431881704360aaa772c8ef170217341cd8fc70c5e3b942728d25116e3f2e3e288ec9dcb3b947e64fc797023b940948fc71f963f364998f5c9f9723bc2e68cd109ca3f2669288b69f8f2e0409488ef0b9a3f1c66887d106de22da7e3cb81024a22e447786b90d7e17341cd86270cc204a405b80b117221f5c2868b8d094e) (ReplayFast.packedGroup 6 0x26e04d8024813302640124047808e0092022c045004901060208024813b0274012404380860092035c9fd00d500464fe801092cb27f44b2409194ae02424a6ca57129926ae52b89aa931f295c4c74779952e1de24b6ca9712d9253e54b894e92932a5c4a44a51952e2a0a50eca97143926d655589b4935b2aac4d649479556251a526caab1501279655589e493772aac4dd498b9556262a4c1caab1305258e555896294932af45284a19957a28624e4cabd139126e655e89b893032af44c049b1957626c24f9cabb13e5271e55d89c6930f2aec4c34a29956628a223ccab308f1291e5618de292f72b0c4bd4a45958629224f5cac313d528065678a0092e32b3c4b849ff959e291a15fc9ff057d25e64ff897893df27fc4f7499793fe265a517ca61149928b65308a4493432a744d048af955222ba515caa7115d28a655188ae94032a7c45749d1954a22ba3bcca650ef126d653187789367299c3bc45c3945a170a4d8ca290b8526be51785c2935b28ac2e14479940211e215fc9d1057d082e4d9820a934326c4105497b935e082a4bcc9b5041525c64d6820a834326840d0409192f602424b6c979012101ae4b8806a92d725ac035494f92da01aa008c94f002125364a68010929325240084947928e004266ec78b19b919b6465866c9d4723647514e7d803a39f2831c8bb18a137360598dcc9fe7011c7f94e6b926639aa74ec32b1d3939c605a8e709b8b1dbc6e24ff1808e3fc27fdc32b1ff533861c98ce09d1b1e1c7464e87926a3a1a66fc04719bd0c06056830099b71e0c66d41eb815607aa0f6c0ab03d903ce01580f2845b00b4116411b8076046a08cc03b0231094601e825084a700f412944cf807e133a269c03f09a5134601f84d0893f00bc24f4ce7805e339a24ec02f0939128601784a0a0c31e1c63e404f8052013a026c0290099166e057859a80a300a402840f1805603c280cc8c9120133664658cd8927f0b0c80c492f925e24fa1c7c0b7071d38660238e189cff00dc73f4e7b806e39ea276c04709d913a602384e889d7011c27544bb806e12ea02cc04100b116b605b85ac821300cc084410d80660432085c0330215043e019810e80ab010402a40578082015a0fec0b303f933560238cd49913077c644412d808604b225bc037096d04460198110849300d41244269808a09a225ec037097912e601b84b8897f00dc25f4247806a091a122c0350489090e01a8242839f02cc0e7501b8066406a78bc5551e2d3a7e01b8e9ea0bf0ca47fe49958832265282ec05302c1416e27387d49a031d7c3ac81fb0cb92a865618aa11a01416641988f2a0af16442c1889ea0ab22642c288a0a0a714cc3c18877102941460298510951b2a745464ac1958222ea827c05302c5413611e8284a06f34ac78c49d995662762544cac3151125d60d1845c92d3232481d8859012225d455e8969206e20a4413806aa097129c246504989621eda560cac1155d411e0ed83d2a08b16e460d50438b521d7a820c0e3027537364798dcd11e940fe41a883700f925ce4b98090a07b0b1c156503b8d5240e61f488e6a06f239447183e907ce1a9c03550358de2240a819c0e907d20d2a818c19d069525be0358a5712dd40be379902d8b72183a815c6931839157e44c855f113d40a66c18a3ea04f07e422f5025919223924a1c9430021387e70f83d0940f2aac503502387b60f42810ca23140b2af4502501f87e623ca80ec4c10c29406e06781a5021d40661078246a02f014c0ac501583ca1162809c217042a0f42808c4c10f99403e466869311c54036029851295832b0c56088e4a0170bbc1ec500790aa23fa802c2a907a13ea61ed82210691396e25387ae9cb3092c1414c938e26246263fc5cd116d073e0e781a303f926561c889951a0e309a4cac39106520dcc12f8c231926265460d8b4316fa0e44194837304b636a409580a51602095c094802509c204945d58c7f04be308c3eb83130b423084804877f094e2f7424685091d92162c72d852f0c722abc44d89291266307460f8ac3103e30ac61488d30d263ea24cac39106520dcc12f8c23132a324e3ee8c06932b2654615839106520dcc12d8da916862df4494831308c239640e880a4956316e460e499587220ca41b9825f1846095c12d8da916862df4580900510a621546128313200e2f743ee8c07192626547648baa932b2c045be8b4306520e446d4837304b6095c802885304be308c42a8c250626401c5ee86071172044c6498bab147a307c32d8383132928f649e85ab113d265655b8a61132a2ab45678a3d15622acc52e8aaf15862b0437586110c2a2294260900b03ca04fc39c80490b2a1442805cb7d1602118422c893307b60fc41f78c2911ca01f440f85a71135324e19483911b520dcc12d82570626401c08e805319c200946498285014a135464f85a10a1a0a842538246a00f0fb4646845907a203540eb81a30542324c052900700fa20d440a500587220ca41b9825f1846095c12d8da902262d0c5be8b010fae1f741898c21180e40245ee90051f063b245d5811d00a6338401280a509aa129c2d0850ca00b2df458086eb200a307c0fc893d0b5638544504f83955a2b3c51e8ab115662b4c7c188fea0130e4419483ed1ad5401e293853100fa00941f8817707a540165be8b010dc21bac3798c1f183a)) (q (ReplayFast.packedGroup 6 0x23c447a8407107d43462b990cf893e280c50589410ee61342866c4112169432e2088fa0a18b0cac13450bb970e2c2c5a683171a7a374c523876b0eda37e418b834d12ba03bc07383db07ba251c47a896b0d1a42a26a5c5b3062e1a3c8628a3f14b6183c30887310e6a15b46a581bd21760dfc6ea867114963f548608a289bab06f40b3816b03d6375408c50bb815e15b401f82290b66432c3b5876d218228c451d89ff12b619c4337895d02ce05ac29f90baa1831db43b58767007e178c777849901ce4302865c0af045216cc18b8a29145622bc5258d4912b619c43378eef12ba059c29f80ed07ba43260f590c7929e26a2862c68f0b660c5c69e8a45148e33f42f18eef0ce219bc3b3876b0eda1da424c849b01de03b407381692186183c3978a590e621cd42b58a1d83d6148450e89a8a18700fc2b990c189a2004450850bf968a2dfc5818df921730c5c69e8dd3148e0d344ae876b0eda03bc07383dd12823b54855c6a12153126c2f14793922a1e4a850cbe10dc62f7a3c9d09b217a427c3c98c27163631445e98b5b18b631146008c6f186e2fac34785b3062e42845698ad115ae3f545148a4514be42e477750a198020c5c3478229172e2d6c5cc8b1d163642841be83931772256607689588f27429c85e909f21361e4c1be839311762abc5568ab71a7a374c522872f1a6a297c48188ff0826104485483171a3642ac5e58bcd178a2dac5988bc7179216e485750ab91fe374c69e90bf18422dec5a08c1d18362eac11485b90c1e0d34523857b01c61dac85550bfa17e03b41a68229189630c461f868f1ddd42fe5968b67176242d45d750bda10a31c285dc3dd19211e4e84f8793184e2c6c58e8b9918a22f4c5ad8b9718b631146008c6f186e2fac34785b3062e42845698ad115ae3f545148a4514be179485cc76b0eda19c439a80bd031e03b44a08169216f268c0f550a1862e16cc3478229120623fc209841121420dfc85a8a5d14b63f5456e8a29148a1794307876b0eda19c405e857b190942d62d9868f0e621cd46b7896d135207ac0c681950ce21794859cfd51495428648190b314ba296c4ec8a4521422572859c9030822104c18b87310e6a35bc0f28c8308ba28641ed8d4d12ba14f44ea89ff140219bc3b587690a411e4e84f8793214f2f043f28bfa8f27429c8568bcb17aa2f345e28bbf178e2f2418b85b90d1e42c43c98ad2a1631a3c5788b6d11fe214c8588a5d0f273f5451487930bc542c639887350b2a079444b845d080e3802857c68f155e2adc69e8a45148e297c2f286710cde1dac3b68731017a15ac64250ad87021f945f250a791762abc5568ab71a7a374c522872f1a6a297c48188ff0826104485483171a36429c5e58bcd178a2dac5988bc7179216e4307868f0cde1844523857b0bc6179423480bb21571db464250a997ba2f8c59a8b6f17c22f7c34785b30c1e179439a86710c2215ec0ca80bd0262320c4c080f0a14f22ec5568d351206104420988ff156e297c3978aaf148a0c5c3f28c2116a22e2c6258c31187e16e4307868f148e19bc2bd873108ee1ff429f8c8314321482852c5b90c21428e39a8dd70d42325a850c3b50ce1427e46a88d317ed426e84d909d187a1bcc617509d8dca1bac616509b98aa30ec3718c48a133180423d862aa12f31443498c44a12b1c6c38e801ca127160c2c68510a1230aa464f508f8fae30ca846c5051135422e083908988020d72843cc550d263122842cc5f0fca2f5a841c1d503f9420670a807d096a1ed283fc2f305ee087a83ec2630fa941ee62d8f0518d141e6154903f102d41de81f8814a0eb12b400b907307361b0470a87aea0e717fc30184a50cbd41c62c68589091941be02380430c5541b62c684eca0d723344658c42a0d3313c3498c42a0cf31b44108c5ea0cb076c0c24f758bee2e321fcc03507f13a1600b877d16562d72391c03500660d7a38fc72301421c7a73ec09d01321c9a6f1c8cf119230126cbc1df025931d63c287cc96cb0d741b1832504892d86058805896bb171c3be84ad0a6a180c40a8acf0d1220ec63a4b5798961a4c61f4b438d2630ba55ecb3f157a2d0c4714b53806e12b459d4b4f8c0206cc2fe4b4b8b9622da595c39b0d7a2caa5a3c12906e92d0e47283e117c61a4c5f04b3f919a233c5fb4b3b808601141bc4b37808e01143ea4ac3841e2b0a599c22919e12cbe2e386010bfe1584595c67b0d822b3c03e4ae986be0d741678244957b2af45fb88cd11c52b8629a848c959f2054163881c95870b0c1214abd97f21a4c5fb4abb8f0a39f2559c9351d092aae45a8f74804b2c140124aa796022a9a552cb2115492a8e5868aa2953f2c7454f4a9d964a2a7254bcafd152d2a0e57a8a8295032bb45404a67962a299a532cb1114c9298e5788a6294c32be45304a579612295a554c4191b2d029657480a493fb2ba44fe40418062010249fc035127d0166018805880ab00c402a40578062015a027c0a9009d0136054804c80a302a4028404f8072013a026c0390099014601c8050814b2b84052401d803a029200dc01b0149006600c80a4804b2d1c0124aa796860092552cb6100492a8e5a78024953f2d740124a9d96ca009254bcb3f00492a0e59b802495032cbc0124a6796ae0092532cb530049298e599802494c32cec0124a57969600924fecb2b0049) (ReplayFast.packedGroup 6 0x43a61068f2d0f9e438e2c784e89e2b2c545c88d868f271764013878f2136435c3c98c4718a62fb46378c3917aa31cc2dc8317070222ec5578aad1ba629145238d3513691e4e3c98ccb95ea2dc46c347938f2626825c2c8430f6126865d08b251b0d1e4e84d90d70f2630dc5e383811a562e0458288ff10a6332c61a885521c630ca3c9d09b21ae26843b288a9170a1e4c5698add0c1e13043de8bcf1e5a3c543e6479395e22db43b288ff10a6332c5e8876f179e210c3c94b85a13626845c28ad31b8243c4873cb99163a361a85dc5c9095a123278ac84310da1ec43d78243096612d418885ad11412e1686b90e7148a374c45487650f1e23fc4298f15070242ec5848b85199622ec6218aad0ede1cbc6209011a022183a85dc3811a36240c208841311fe22a42ec89b5169a2e1c5868b891996313c3ba87770ffa216433b897702d6251a4dac3811a36240c208841311fe22a445d8aad156e1cbc52f860f0c22437401f84730f8215ec8748977044642ec4da49a1862e435c4d08bc90b723be452384c115a223fc3df88531f562f3a4d0c31721ae439c52385b90b7616f45838b4917062c245c28c45070222ec55a8aad1a6a240c47f84130822214c6658c4310aa216462089770ef6251c3e782230522092c4d050e7955e2b448788f1591fe214c78a885518c6438e421877b0f271ebc44b87cd096612d42c085ac804f426c38f90d7075e1e4c0138c5d17ca317c61f90e31a42316a871cc310b720c5c6258b8b16a22c445e68b0f171a17648788aaf155a2adc6e98a45148e1cbc69a8a5f0c1e184448188ff0af611cc0e4841112ee43a4665822318b242ee4a387fd21cd009e38f83af0f26176484d90d71a42009c6238c5317da31bc58f8c3917aa31cc2dc90f10452438a013c027186e1f945e34027a176426c86b90fb004e43f45e491058fca3112881c4132203104464b50fd862e16e45008aad21fa31c48788bd6a1fb0c5c2dc8a4715a228ac5168a01155a240c47f840f10a643f45e987d711763be43088bcf06fa130408987cd21ff22cc1ba50fd862e16e45008aad0bb208a48788b1b062e16e45238ad1120628ac5178a2d1402275452c90fd1df143c61c088ba804f43ec84d90d70ed243940138b09170a332c62140278ed2009c5b68af121e1438e5578aad156e374c522872f1a6a297c307861121d2240a013c7691e2a0e0445d8d37004d3c5658e8b99199631a2013c903081e08a43b488a9062e176488090e31ba629140138ccb016602d45cc845f07023c52013c903004e2c741c088bb155a43fc55b50e39206104c47f87690ece22a451f8a5b0c1e43742bd90e2a203240c6348b17070222ec5578aad156e374c52290ff8e5e297c30790fda1d2184287dc31721ae2c345c48bcb187a31442dc83811176332c5578c4f0ed2291a87cc1310e6943de0898374a1eb05ac64850f395e2361a878cccb17a143be4a18989023143b63278db0a1d7260c4b550e98392437401f841111fe15ec4b68973130a26a487586710e6a059c87450eb862e1a543488ed507ba0d3c4ae80bb06fe03ca874c3b503d60dfc4ae50e7818619da872cb251742332c63650e3807e104475388fea1bf2a644304d03807e104447f857b1a06134286ec0af01561ce286dc83311e1332e86986d30da220fc6a688f28f271e4c2078425199543566258c310dc630fa868cb85003a006400d8a56a19f0e0418b85b10d1e22ec5578aad156e34f4523872f2183297c30790bd99fa1cc285dcbbf0fca2faa856cdd50ce13bb624f80111411352e4c3811899fb11cc2b685e50bc6039c2788547219d332e84d8d4b21ae332c85e890315a62b447ea8add1b823bb485d90d121aa16e4307861119fa2f148568c2699fb291467e868f0bca19bc2f180bb08de126486050d5986e42b45e350d198b642b45e650c1a1b643645df90bf862e291a85dcbc9188a42b685688ba9ddb2f2c62890ad20c5352e84d8bf917e6301457b8b3917f62f645fb8bf50d1e427c48190dd0b662b4c69e8a4515ba3bb44ab8eef0ce219bc277849501de039c86f4ccba136435c6658b7d18562c046108bc515fe307460d8bdd1852240c2dc831715a62b4456e8a29148a1d9c3b5876d0ed23094869868d0ce219bc0b590d50c1d332e86b909b199630c461d8bc7185a2f7c6178903045216cc85f8ad09997435c2d88d4b189230f461f8b0716922e0c5848bc9170a2f84623890304520c5c5698ad121723f54514837d06fe1da45d78c4321a6230c34686571996178a6a5c5b11a962c3c5a88c4b17ca317c347831712062b4c5688ad71faa2b745148a4514be178c777860f08e619bc398854109e2039c8684d4b8b62352c5f78bbf17c62bcc481868f15a62b447ea8add148a178c777860f0c2219bc24c84950176436a6a5c8b92176240c62a8d4b17ad42ee18b85b115a62b447ea8add1452291467e860f21761a3c3378573218142ee6298bcb045242ea3c9cd210f2543864ff8cd71d46201286fc60f0c2243640e18a4702da0c644a3899ca1bb2fcc5fc8bf70b66427c3478b73167228fc52d8ad10c1e18443988735120623fc2b681bd05ca25444b68a27133e43743388a4b1faa3bb42f184ef0936166a86ec1bd018606340b650dba1b2291c18e87db218543663b3876d2185435e46a88db189143563f390c2a1a7)))) (q (q (q (ReplayFast.packedGroup 6 0x44246218855223a3102888c9030822104c86e88ff148a34f418b85b30d1e350c85a8a470cde178c2f28735001202243fe854101de2872269c4f7070230a445d8aad1a6a23fc2698a378fca3082269c8532212309442a911118450afe86b82bf1852311c63786e5146e240c6a184d2946f1a3c2d98ad31faa3b0c269cf3117750afe18b860721ae0afc89e86e50de21bbc60e8b0716922e0c6229143187e4524641897712e628144c58a0f1e622ebc1bf80ed2296453456c8ec3044e28c451b8a3b140228544ad834b07be3b5445f863f1816012c24b859909f21f8423984d2a29b03b41bf83170e5a1a943508ed507ba089c1a889d513ba28046a48dc90bce398c236849ea2971bc437285b50b6e2d24583894304460c5c303837f01da0d3445f89dd0c7e3724605804b023604f28a4c4111202214c42d91091885451e11182271df9450e37283170452450c8a38ad92295451e8a186e50e5a452c1148b8316922c1c1bf80ed217226448a351438dca0c5c8a4914b04520dfc076834d13ba35242f584992285452639685dd2292452e7988baea29308a41bf834d13ba37248a3ce63228735d4605513da27a3484622513f9a8217aa89ed0d711fe214c48184110826103c18b8d21184e2c745ad8b970b661a3c6a18bb9024a0e4c1ba8379116a0cac19680452162190485a8c1514ba296c7ea8a29148a178c33784990ffa316c8848c68a16318ac31484e509c21c9404f82689a871a3c2d9831706fe03b47618a31147627fc4ad8671076a0d2a56cc37f05ff03b46a18ec2857f2b5c52f8ad1148a2b4c7ea8317075e34846138b1b16b62e5c62285b30d1e1b945148ec30ce219bc3b2816702d605a428a90b118b60afc6349109107223cc478881b036a0b1417986d70556158410787b4857f11dc5688a4515b23a8c3bb85190a361fe44a189411daa320c1ee822705fe0afa858c4770ed21db44a18011134a287c0f587370a7e15ac29050af8b6a16dc4a04caf8b661a3c65744f7862e2f545e28bc90b661a3c3728d2117a613dc47f8853215e2f348848bd121f644745e750af8dca240c2088413081e16cc5988aef16d642bc78790b089ef2b4c56b8fd51b82297c2f285e311763b24398873501c213dc1be8ba303ca2f0c3209121824a0572798c6431b6117062e08946934326840138f31179a2db47418bd30fc61f5c5e18bcf0c663e3c689912103be1e143c38725227a298a798c9a1004e3cc462e87e51d0631ba798d13f1d06316c3f38c150b8a18cc7989142a28b2e3c5aa8c96a2872e646c351418fca30fa89fd1350c661f943ef895318ae3e3c689912103be1e143c3872514ca44f6849811f00a944d63f290bd8fd2303a4d0c027217a268437091351796314489e8f8f224d44f662887e9181944ee2e2863722730494314513593421b8485e8027226a1b945e48c45226e3e3c3ef8c40a26f1fa4605513593421b8485e802718e22f5c8988f8f22671f7c633513197ae44be3f48c18a25b1dd4895c5bf148d332e0f5873a849f093c1268c849343332c4d08c72a24f1f7c6264ccba17a009c6658bd518de449c894c7df18c9449e3bd87e92242305a879cded1e2b1fa460b4ccb99963c548798bd317322c7489387e11829449e2e284b30c6617f43688fed1a9a449642788f2a2471a4488950f38fbe3f1487951138b321cc278acf1515a6370488f877b222644867c78d131bda16440ef8724a2271dec8898b990ef60fe44218e350f5e445425a88a11a9a0c447f688f8a2272d842e288bb1d920df41c08ba30c6e049431481611c6a444a88fcc6321e22f3a78ad0d711fe214c78a911d8ef637b43e684e7222a445a88dc7b30f5e44661688242a22f210c44b51159d2216b2889c1d50e4944360928374a19f0f741138348a19b282c50150bd804e3a0e31a88be8f2720e43c98fed11e11e4e427877d11e60b3c16287b5102e206c256858b1d05009e86b909b004e1e3c3c990bd1852311c6298bed16be2e6c58f8c3917aa31cc2d8868f062e4304481841308223484637838111762abc55b8d3d14be179407690b4a18316c45698ad71faa2b748608a28a17b1e3c84d90d71a4242f46388c5516462d8c5eb8c3b185631248678beea17b348484d90d7217a306c61b8bc716fe2d146168bdf185e16cc347838111762abc5568ab71a7a291469a8a5f0bca19c448180ed02d2433285ecd212136435c88590bd17ba2efc5f18beb17c22fa42d8868f221a2b4c5688ad715ba37045228a5f0c2222ec3388735070a3752886c8ff10a621548888be6a17b435c84d8d2122160c5c88985b9217a2f2c6288c4f070243ec831910d1899444e18b8c1d1792311462185b1070243ec45d8c41221b2ab43bd872f1a6a183c47f8eeb89823baa85ec3170f1e435c2dc90bd221a43ec5e887df18d142f62dc8ad315ae3f5456e8dc11452297c307803f222622ec1c08bc515de42f2889c03f184e2c6c85e510d862e435c47f8853222244326d5cdab155944463bd884311321f3c3d8831104ca090a886cc63221a2f3c1c0868f1086225c45d8595156e297c39850bd8d1e42f2884c77d1072205447888f3199a4422887c9ed14963a8c1de510d983a308c61285b921f5442e3be883911e223cc3d78561221306d436b510781da43f634785e48f2734843c950fb8ede21545238ad111fd) (ReplayFast.packedGroup 6 0x125c0274e6591762abc6e990cf21ca2adc52f8aad1a6a2354111916d22d6104c20888fd22c520fe2d88c39115222ec5578dd3219e439455b8a5f155a34d409788d5163e2e6c5af831705b2103c20984110766458c3778393024a45a41bc824b12e10c0677880270602235446c8c6d17422c948af883f1cc90c06180917aa2ff16c461d4d9b869a1da46cd517d9a7e3bba8bdcba1164a39aa359c32b065a2a72180c3010d6545d60929150a2e72f341c18ba30dc21bac5e385cd024a18a432087e317850c061808d21070245e28b7c5cd13a60994317871122a9454632084df0c55274e13284e722a90c0669083170cc61acc8b7917911762abc55a8aad156e374c5448d9d1a6a297c68c90e5219e25741a683db01ce03b43f2917322ea0b6420984110766458c37786eb11fa45a44b98c83001e257c4d189d31daa44740f591510e761664027830104e2092c127917d22f630c28becd0f163239a465088f4a2f7316462b8c0f0f0634128b1d16303d6428a16cc31711762abc6e9834d01da039c86790e51a322adc52f8aad1a6a2ad46ce89eb1202240c37886ef05b245a44b98c8312be268c4e98ed51b6e44740f5816f0e760f142cc8205009e0c0413842d985b20b7c1718271078a05bc3f4899d12c6013a8bccb99163a39aa8bbc2df192d45be18b8663005a08a4111822722de22ec5578aad156e34f46e98d3514be43948b9917522d645b447e84130822428c8b181eb01da45a46b78e1710b21cc4350914712de26ce52385e708da26ca8b4c8bb155e34f48b4517595be2ca47348b50a2db22ec5568d3512061bbc3788901155e374c87289eb1a7a088c016831722da27ac69e8227044608a401683170d4244748a3896f1906291c42d885f05be26cc23683bd068e179a8b9cae7014e39a45c5516da2ce45b42da85e322e311b4523516d9292251c4cf897702de45b28b7cb1d173239a462d516d85be0f128b5c8bb155e374c8728aad1a6a34f447f89010de21bbc208916992e625dc6418ed5223a124c4a391678b6e039c75944938b6a124c2f15165891e1ed28b1c9a3134a25cc88e91619ade1cc28afc6c51ccd45762da87751451456e3c5829f102d45662d88610a29b16c451450e5862e0f7c077834a8d672bc43594ef19de2235446c8c7321ca30aa778c0271a423bc48a68c72a2af075422f5155803a0064022514d98de2f54614914d0dc21bac832d0651871454e1a5818f077d45468a787750dcd453e4028545101945366148bd518de0e0445d8aad1a6a23fc429910118ba1f7c3f48c65182e1dec25987cf22331ecc3d7820d2231452e6db89c9052a0f0c05e816e9c531dec714514390a62c8442a914318ca03f43bd87cf0f6609942568044a2931df441e87b4a2872e74590885518ca44f670a91098ef61ec2880c7e518dd41963ef87e918ca3e3c60b4ef1a0ca440435f88f122121f9442185c70d7e3bc45c68e6aa213171c35f8ef1173239aa15fc4071a9a33342b18689057e180a880c6bf0b8e3bc4359cb6d1cd5152658f8b9b0e6a1ce42a4806b14aa1aca85cc2df1b713fe647a88f11ff21a12832cb0116fa39aa7d4c83f11e526862c48f16857f033c8324027804e0afc5df8bed1a422fac3f28be50fbe1fa45f38bdb0ef6137c4218f2d0f6223cc167824289ef28842cd42bf93420afc6298bcb1a4231441c08d5321ae307c5e58c3d070216cc62a84f721723ea4759ceb311753ea661e86f90dee307c5e587e518960e042d980e7170e2c2c5a6831711762abc5568d3d148e34d42f18765091e11b43738c4f1072343c7d487b48dcf1ddc4a186e7190542e686b8c1f187a2f2c27b911107022e1c5858b4d18aa0c5c85c834b07be332a85cd0d7183e30f45e584f722220e045c38b0b169a31540778ccb8b6622ec5578aad1a7a291469a85e30ce219bc48188ff02d215042bb910089ef2f2c8888b8716162d3462a868d0d2e1a6c4a290f1155a13dc69a86f70df2436c6418c4f0dcf104442d890089ef2e1c5a68c55155a34d448188ff21b6104c2088c4f10b2320a269c8630f990bfe42188f8857f0c5c4d0802721ae0afc5918b63173e2f5c6398c2b189216cc34782ff18e20e0445d8aaf156e34f46e98a45148e297c76185e50bc644443b280ef01ce11b426986e709ee317c85c895d07b6343c6368777129225044d48ccb1da942e6247822110861ed227bc2292171134e236866f0e6215042b58ed51d4225043bb852085ff30ac34785b317ae2e7c5b18b23062e134c62f8f31177a0dfc07682ff1d8613dc1108a3114761b8450089970eca22fc31f8c19009604f408987b3198a173c56cc47b0c5d13de34785b3062e0bfc7618223044e28c469e89ff1402296c338866f0e62059c0b584770a7e3242269c31704522b647988bbc857f268401390d709ee0afc1c084d30dca1bc43778c1d160e2d245c18c470fca30fc45d8aaf156a2ab455b8d3d1ba62a246ce8d3514be4524641897712e6268c4e991092222447476185e30bca03bc4a28ccb8a8e332a88ec6a50d422512888c381219f0c5c867510992c630745c18b49160e0e0418b88a90b6a16dc4a38223069a257407780ed0bba0f740f589450e7616542cc853f009e0c04138910b222e081462188531019134e27b838109a622ec5578aad156e34d452f88ff22221f9461f8c4710a6)) (q (ReplayFast.packedGroup 6 0xc5c1f0895d219e4694111894512de0f0c64189cf0dde0a544b488fe96a727e4353903b1aaa2d4c5dc8b2d15d6349e20884131a4d355618b86eb236646ac6aa8b1aa36700fc01d8ff516b546ae4fc86a707c2239481d8663235546c625985fca35f257486791ad844632428d5c6eb13da10442098317234245cc4a290cf056e27541e1872f02de3a162de80c30c212d4e4fc86a7207610442098b53186e2c0c5a28d2791762abc6e990cf128a320c377917296a727e4346840f0b9a349c7428b5b16821f941c98637024a2d441ba832b065a2d4c2fe4d2796362bfc3f286370726049458783751a4e3a9625685fc9d0b198c7528e84a35325bc5478791105d469618b90cf0696253c05e899f02dd3a162098411207646842e68ad313da0f84472881f13f21a9c2078663062e0ebc09291a511fe45cc4298969128a433c15b882d13aa256c1e18a01157205bc3b288bb0172309c58e8c6918b618dc89d8393102e3a14837821506f13a964fc86a707c2239481d8ea4a34f002c00785c29d4b27b42088413062e46848d29173128a0adc75283c2a2e72b4c52e89a522e6320a8d2c41108261b84377913b1906309c4a291a39aa644428d0cad314ba267c4cc896d13461bbc8b9cd6f03d61ce267ec663062e009c1f083af1bc645cc62a8b2316c62e7c5eb86a313f22b1455f8ac91faa2b744f48a5f23160e041bf8c71177a3cc461d85b112ae3bbc8cb8a2908da03bc67e83bf077a08244a3899d02de1bb40dd873499fb33f40e69193837e1cd267eceef01de255c23691970b620c5c8c982dd078605bc4ce89991316251c4d181190eda07ac3098cfd0e75464e20b89fb135602440f586e8a3171a8c4fc8ac51b8227647ea831707c20ebc6f188bb12ba0d2c5998c71044203b462f8bbd1e6230ec2d889571452123c3b287b2a2e7009c1d78de3231645cc8c9519d862e0f8442d885f05be313c62683bd0f0627b44f789d91596257459988e504423df462551939a4245a28c8c31707c225b44b9899f232227e447286ab0d5a3b5468fd0cf056e347c4ea5191862e2b1455f89d913d246741df516997960c5c1f08c5107021f946259063155e2ab46c189eb1a6a23941de8901103e1fdc143885322d2205c6275173862e0f8435189f9157e27a469a83bf077a240448182df136e1a8c4fc8abf1a6a240c37786f112020f8418b89e9077a0b7c1df8ac914be2b144ec8fd50cc6363c8cb917316d62cc44b68c83133e05bc077834f0bca080485151739faa465c48186ef0de21b8448082df1be62764331831722e60dfc8c88b67165a464a8cdc0ef069d46468cb866323220bf45bf919392da320c4cf919aa3233cc45a251739faa465c48186f10dc2240416f8df313b20c5c4ae90e5219e0d2c11180ed23220bf48c949b78dde1bc435189f9158a37044ec8fd50cc60c5c1f0916116d62cc45e98973190622ec4db8db7232e05bc8b9806501de1e3c1a7919f840208b28b0c66322c1467618b90e50696039c0b751618d4627e456289d91faa0c5c1f08d8f22c20e045ad8b97190636dc8cb919b82de03bc1a785e52333088c85151978b6e039c2f251618d4627e45628fd51b1e2b2452f8abf1a6a37044ec831707c222ec4ae90e5219e0d2c5ad8b970446039c8b0518b875e009c6f18d21231536be37d8daea32b15ec3074d338df634cc70b5193968a2dfc8b0519196ce2cb48b0518b8822104c20788dd075e462c5e58b6b16622f4c35189f9158a2afc5648dc11a6a297c45d8ec906fa2e8c2b8918f8dc21bac5e385cd024a0dd4317862906560cb43208a63178613943ee8bcea3171044209866323162d345858b8718a20e0445d918d87020c5c1f08aaf155a360c6e989eb13f22394888895d21ca0d2c2a8822301ce177476a896b128e28044cc89c70eea05bc14a83c2a3171044209840f11ba0ebc35189f9157e2b2469a8a5f23060df41c0837f16b62e5c5dc91890ae31cd447f873103ca15c422e846112e60b2c4d1840d031607aa8c4cb1d081e1b843758c370b9a049431483750c5e1904195832d1676305427291878fc2318a8c1c6a313f22b2452f8abf1a6a2b146e089d91faa1044209831707c2257487290cf1a320d2c11180e711762d6c5cb9161809e124e3779160809f25cc2498c82804f009c0279182857f1afc47888f50b8e0afc7fc5183a3062fb28c2c973190644748c290a31d65461607580e509273b542498942a3072dc457a8e6aa3030adc1e1516b8eda1dac4a142078dd64562027c027009e081c62951698ef61df46268ef190aa313a180c54d0bcd081e5c48b0d1cd5013e0138ef106022f54639804f040e2eea851c5b50b6e250a103d0a3040d457e061811aa1971df43d850a381da0dfc46a8b1f17362d7c18b8663075e3b245578aad156e374c3f28d3514be4394867834b069a31741ed822322da45ac20784130822214c47e91692146385c42c81e518ca31ac22f877b06220c2c41888170f9e20fe10a82aa8c87104c865404f97aa013c1c0820685fb17343219138809f198c5ea804f040f3484637404f91762abc6e9812f163e2e6c5af8e6512ba2c7c5cd88bb155e374c86788d516be04bc73282d90822104c5568d35156e297c87291630dde320c88e89731daa257c8b48393081e2ad46ce8d3d062e0f6c41f8a4708b6081c17e82710bc6) (ReplayFast.packedGroup 6 0x260c4c589cd01e6046c14a87ff145226b400491d7015602a409f51ab8cc60c5c1f089f911ca1a343538d1f2356478c4818ad315a22b5c4c989d913d6297c68c834b077e25144a780bd234a288c4c281bb811a070c0dd80f30e7204fc025859aa3c727e41f086e10dd61cb48f18de59bca2c0c89d8aeaa3c735dc8ea91e191762d6a8efcd2123a1477676a894f12d626644c291db9d0a03cc0b7834f0386088c30a861108e2251a8a9d03b158a2afc4ec89e922a5476681d8c812065475e37786f1062e0f848ea8ac5157e27644f48d3506960efc1de890101c642e28eac6ef0de20c5c1f089f911ca1a9c68f894512de320c54791d512022b4c56889d913d646941df51d5862e0f8442d82df077a20bc4f689d91665347e18b8d1ea3a743ac07951d196f62bfc3318c27070222ec6bbc31707c22abc5568d831ba627ac69a89f920760efc48186a70de24692374ccfd075e009c6f18d770dd247166908bd2a2272b2452f87349a971a9c88946e98cc637e41be8383178a2e8c82085c716622bc45b584110826103c46e83af01762b1455f8ac915ba34d452f88ff0ae21a3435386a9239e2f1c321c6431bae15ec0f586150c1e268c2de8d4a8c871044209896d12a226a451381eb0e72166c27a86150c1e031c32140bb978a2e8c82085c716622bc45778b6b062e0f844fc903b11ca1a3435391c511fe2b4c56b89d915ba297c8e78bc70dd226044a282bb01751ba64c489a5190607ac37451cf8c6e2d728e2c81f20762e8c8208b3115e22bbc5b68b6b10a625a45e891c5178e45cc4a2882d179a47363be881715861ec28b9c98922e6320c56e91c18af646ee30a860f018e0462820c6e10dd644ec5e34df996622bbc5b5841108260c5c1f08df911762abc5568ab71b06374c4f58d351b9227e481d88e512ba0d2c35382bb01c641044a78ed512de23fc4cf89c7151e25a40b7882f0786089414a4df996622bbc5b583e111762abc5568ab71b06374c69a8a5f13f240ec472895d0d4e0aec8dd4d7799fa0ebc0138de3238237e46bb40bb869e03cc05d85bd0c2146ee4a291bb19051ba639c86e90ada16f408c8614a3970c4445051c990aa318a8e3c8ff1c2e214c631878311321f3c40b82e9062209941554d77804e0ebc6f18cfd23820e04613837f1772470c5cb8b5b16360df42088413081e0c5c1f088dd2342276456e829f157e2b2469a8a5f0ae21a3435386a91aed0a7e1d78de306fa0e041bf8c2723422b744ec8bb923861044209831707c227e481d868d0d4e471c52d8a5913d634d414f88fea38f0dfc1c08bb9172e2d6c58d8c271aef09bc3268c151aee26044a291b3044e0d3a6bbc9a5190607ac2cbc5970e7109be1c091b701c209bc1a74b5d824a0dd46bb837906560cb42fe847b00890a7e1d78de307c2239440f89f90d4e1a3481d8c2723422b744ec8bb923862e5c5ad8b99163a2c6c2088413081e0c5c429896918d2471461b8b5d18b60a7c3be864d102e20545b08287158614cc1e187b502ca17e474d872703be07c40ac4b5d845220b41a78945129e320c4c2857b01e602ec30a429f984e171c5cc8b1d18b646dc3be8b5d020603e42fe8817153e12d414f807ca38b44ec09287150e220dd41bc88b30656205c1779154a3432ee48e185c7172e2d6c5cc8b1b0822104c2078663062e0f841d789ed158a2b4c7e5917313f2239447f91a10d1a1a9c40f885312d2251463482b7105a0f0c62d816502de1df45ae8e9b0d1202e440b8589153e085415283790242006a8e1c6e10dd644ec61b51c19a42145a8dfcd17237b18d43278baca3771bbc2498d6f0d4e432439c51b98ff60a528dac02b0052018409e515f8a5a16b2820c41108260c5c37786eb0e5a25b46418de5133e26344a282b7078605bc8af904096a72d048768b2c8a2f2d4c5628dc10a2e22ec5cb451796a62b144ec8ac914be2afc69a89e9158e2a346e08add1426145a542c4b30f6d145e1f08317069622ec28b86a9206606545dc87350fd70e4c8c445179176309c1f0895d04462ccc18b834b219e346433185170d1a1a9c8da451796b61044209831707c2124c048897719062a144a2914b104e145c39888ff0b3221543f5451796b61b8437588fd186e44ec5dc80e3128e1dd428b880296a727e481d868d0d4e46ac5a989d914262b746e091b4a36f309c2e385fea36b46ac18b8d19219e253c4c283e1069603844a28b330822104c45d8c2716b6316c2e38c830dde17fc301848f096630542cb91b301c6012c8d784c309f146ce61380f31772030405d86370c2230da8d5c31707c22e5c5bd87e50b8e2e2c45d8aaf1ba60d2c07086030966447e3f48b7696a70c5c5a9911f005600a40308d19235327746e4813ca23f2d4c56989ed13f21a9c1f088e5207610442098663062e447c01d800700722d6c45d8aaf156e374c6e490cf234a04fc4b783c30e5a273c47f87f70529447e3318d5512b62ae44ea8ad313da0f84472881f13f21a9c346903b0822104c1d788bb184e2c742e391ab11fe214c4b48c69223e0ac44168c5b0efa2d7445b881706560cb404d82aaa23f2b4c47f885313da207c20884130cc60c5c4a2894f1906267c70b911f0f06205c14383c302de46a40658a00a3571044209831707c21b843778c83128a0adc1e181651d35355656989ed13f21a9c81d84110826))) (q (q (ReplayFast.packedGroup 6 0x268c50e8777128106ee37483af004e378c46e81bb06fa33a45e58b6b16622f2434986e523c627e4207841308222b1455f8ac91faa2b7469a8a5f23222f148de8bd321da2e8c46186350e6a2f1c09a90a4a37b2f2c5e486e516622dac1be83830ae14646372837d0b663b0c2b84ce983761ba41d780271bc60e041bf8ce9232230f46288bb121da3cc460f89030d3246f28efcd8313f146461d78de323c631145d791911e6240ac8ef51bd9aae27e2674c1bb070246f40dd837d118233a28c8d0ed175d33a60dd837d07020dfc01386e9232233a42088413081e0ebc6f188dd212e2d6c5cb89f9157e2b2469a8a5f0ae142c62e2812506f20dd4195832d21622cea8c8c4110826103c1d78de311ba33f481589f9158a2afc56489ff1a6a297c8c886e511fe47a45bd8b410ae147a63728fd508260c5c2d98a290cde19c42bb87fd08ee059c50ec5e30e6a1cc42a38a1ca3232d245c18baf0ae23cc6798909aa0571a8c8154cfd8822104c18b8c27188a425c5ad8b970b661b944fc8ac5157e2b2451489ff1a6a297c337867111fe15dc3fe847702ce25444b68a1f135214840f5853f0e6d06ee3748317004e0f841d78de303762f2c5b58aef16622f2434986e523c627e42098411158a2afc56489d915ba37044ff8d3514be25741a588ff11762f4c1ca8cfd178a43b44618ba30c6a1cd45e38131214933f62d980e7145219bc1018cfc83771ba401381bb2321479e51491dd8eca1ec2333caaf155a27ac69a83bf0cce240a8c8cd211d5f30f41d78c510fca312c757919112b62b2c55e881f0fbe1fa46268c0d23af1dec706519187c231443f28c4b187a3abc4ae82210fbe1fa46268c0d216f12cc7364eaf983e1a644fc8ac51b82418a0ddc6e9075e009c6f18eaf23c62c1c5c18d77117631148f18b8316922c1c8a991910bb242dc5d791d712062b446c181baa16f478c85b8abf1a6a37cc7988c2ca16f478c2ec81ba9d5f34847574195a1ba124c39a8973032a42da757c4110826103c18b83e111ba0ebc6a9869313f22b1455f8ac913b237044ff8d3514be34644ae90cf0696088c45d8b5b172e3abc8ecd1d901c647728f2c5c50c01477637284930e62320c4a289430a7e16fc3374eaf972e2d6c3728bb91aab0e4c2b84d53988a3ac45c18b49160e354c7578d54a3230c5c1f091dd23c62c1c5a48b83183a1a8c4fc8abf13d234d41de8901120636fc16f86f12321478e34986e523bf27e46ab89029cbf1a8c4fc8ac5157e370469a88bb1cbe240a8eecd212389476e2908a1f00d62c9c00851d58a7e1cc28e2d183183a309c897c693233933f62bb847719091ba667e86e917ae30ac89791c387020dfc8e18c708187070c061816ea38743b45de519d9d6227e2897ccfd0dd2009c6158bd70b8e347c6dccd2118e1347e75889f90d1a354c1f08c2b0fca317c18b834b01c2180c259912e8dd333f433183af004e378c3748bcb183e470c8e281c7970e2c2c5a6831707c2347c5628abf13b227a469a834b077e24044818dbf031e02f48ce81c71b71347e18b83e113f223942a88d1f1afa064c0ce83bf069627644f651c3983e470c8e2c38106fe31448768bb0a387104c68b91bd9a4231426bec6af129e294a68bceb107c21f945c38b0b062e27e44728eaf13da1de40ce8a6f9aa60d2a3bcc551062e0f843578a4f14aa294c4cc806b219e0adc41489d5078605bc005800d01961f7c3bc8a008dd333f43318317004e0f841d78de30dd229bc5e28b6b15de345c6be890315a62b444ec8d8313d627e481d88e5077e0ef435382b712d6260c4dd91c521730e0c85c51778036298a85cc2b722ee03cc1a78201217145de00580bd069e42e63cf822c9afb0df43758bc7208235f45e95041870641045d14d1795de2dac18b83e122a6345c4818ad315a227646c189eb12ba0d2c4fc83bf077a0acc10080bd0d4e25ac4b7894f1376273c4cf822d02de3c1404582949a2f454c5988b6b062e0f8437886ef1a2e2b1455f89d913d234d41a583bf077a240405e90b89a2f1bac5e386ef0de2454c5988aef16d60f844fc88e50d4e2d4c45d8e8317a52d4e18b8aaf155a374c4f58d3512ba0ef448082bb22ed29be18b83e1075e378c8ef8a6f06fa0e041bf8ce912062b4c5688ad713b22b744f58a5f077e0ef46c18663062e0f841d78de313f240ec472868d0d4e0adc8df8b531a2e193c8de90dd15d647728dfc66316362d6c5cb8bb912d6253c4c1899f234a476c61b51a597322c742e3913b239e1c5438884211fc9379600d8a9e99d31bac8df8a73a3862ee2537d1df0cc60c5c1f09153235606ec5628abf13b227a469a8d1912ba433c1a583bf077a37cc4808903044602f416f86f102de26744cf8983139a03cc14a87ff145226b400491d71d062dfa0ddd153062e0f844fc88e50d4e347c537890315a62b4456b899313b227ac52f8d1906960efc05e90dd128a06ec4b54a6f93f21cb437586e10d1a0c5c1f08de5234a02a45bf913b14de33a45b380e1022629cc09f51a593f21cb437586f10dc20f844728d1f0d4e454c18b91d5129e001401d8039168a267c89d816f165a0efc09f899313d9454e18b83e122a506ee8d28a23130606ea8d5c663062e0f848d58ac5157e264c4ec89e91a6a34644ae90cf06960efc1de8df31202240c11180bd05be1bc40b7899d133e) (ReplayFast.packedGroup 6 0x18ba0d0c6eb0dc21a3485a81a116ce2dfc2e681250c52190488f50b5963a2e645dc8c370b9a049434186850c5218bc80d8f318c82120c2c38b6109d604941c9815908922aaa0d0c6eb0dde1b84346866307020f048788aaf1ba6346c88e81a1081e2cbc56f8b2d168a0e4c2e681250d060dd4317832b065a120c0234063804e018c7988d5505b23e5646a89030822104c7ca8068a007088c1a64f9586fe03b47ca88d51d92399455b8a5f09253cc66aa8f3105b13b6e18b83df1db53cc61bf866301da3e54043cf3100d203b41bf86ef0de2235418b8ec91cca2abc0438dd322da0d327cac0af015602a439d814113262972798c4110dde1bc40348e6581da0dfc18b8ec907822abc55b8d3d1ba6372468d834d0446461401d80390279018e01380631aab24cc5ea4a1d881e0e4c8c74063804e018c2ccc2d9143a2e5c2cc90dc943b28740344aab8b9a04941ba83791ff60cb41338b3b22de13946b64a1d91aa240c208841307020f040dd90f1155e2adc6e98a5f1a3615ae2b5916280c7009c03182d9926630a2031c02700c60b6405780ab172e1cec2cccdd921e1018e0318599015e02ac7ca47eb8b9a44e216cc66300d206861c090f1155e374c68d856b0702235473282d880c716640d080628b33370487887eb1771068637581bb1772068461b41bb870222ec66090e48343173407783df081e1b8409286290c822d841c985cd024a18bc0c5837506560cb4087815903ca06840b2868b090624cc552406394ba06ec1e08b5b17720e4c03143c18702468a031c063070201a64998c6e80c701a403188d51a4e46220ddc6eb037624cc61c41bb837600bc0158b1b0bd60e046a08d1a837706ec1c983c0837706ec2b5c93316bd06ee208840f0dde1bc43708b2f12e625144d181eb0e7616640dd83c192662eea0ddc5cd024a0dd4314862f0c822aac60b8afd1cd5009e1d780271bc606ec5f783c11a4215ac5ee8bbf075e2fac6aa8ad11b0628726aacbeb17c62f84372869311ba0ebc481841308223cc45628ac91b82297c66d8903081e2dbc59a8be31aaa2e92798cbeb075e287650e8abc9b730f8c47282b707792cbe2098411190515c639a873103d6152c86343c19a4206ec01383af1bc62fbc2b58bdd177e2fac1e08ad315a237046c185710d1a2cbc5d28cdb870a22ea597cbeb0b8e2efc3f287e9216915c67988bea878306ec5f58027075e378c5f7856b17ba2dbc59a8af317c62efc2b8838511762abc5568ab71b82360c3978a5f0782240c7e58413082218d434686a71b722fbc6f188ff10a6240c2078be311ba15a46eb8e170af621640f28be717d21e0c66d83db11ca207c40b82c5081a06c40d38e9b165e1c9c04f81df1ff60aaa597c78316e22bd438a8ce904ce1f5430e8b2e99b71e0c5b88af508be0c2c1888ce920062f7c30a81131ff60aac40b8cdb207e14d40ba809901fa06da801c5c70e2a04ac3418e9b1ff614d40bf80988c6b240c208841311ce238c398849307c6152c64b43c1977e0e1445d8aaf13d6360c3318b6f166a2bcc37086f10dde1bac5ef86350d4e1aa480189012322320c6db894507c6239415b83bd07820c7c0b7519190be2f9c3f48f8f17b5400e5b78b3515e610446dccc83128a0f8c50e88e48c6b2efc1c288bb155e360c6dc457197d615ac5ee85c716de2cd45f18bbf11ba0ebc5d290031592297c31a8903081e104c20883930ae21f943f4868d216b2f945ed864d2361400e5d2856b17ba171c5b78b3515e62bd45f190030d1a1a9c3548635120623fc20784130822214c1c991cf17be45cc4a283e311ca207c416882917ca47345f4500397d615ac5ee8f31977e36e64718a1d903e230e3f287df0fd22f945f391d717b518d637086eb22762f7a2b5cbe3177e18d45f08a1d0b661b943518b6f166a2bcc6dc88c315a62b4456b8fd51b06291452f88e70ce219bc1f2816b02d20edc2b58a289b7316cc37286a3070a22ec7598aaf01d6360c66583e311cd230e37289030822104c5b78b35174a42d41c98a5b1b0636e231aca1d0c6a0df45f186a316de2bcc5df8385174a400c8c88ad315a22b5c7ea8add1b06297c47388e30fbe1fa41f183e517ce2f6c7988bdf0dd616c44615191974a2f8c6f9890317be1b842e681250c5219048c5c7e917b5457e2a985aca0072e943518b6f166a23741d7840f082610446dc8abf159234d452f85710fbe1fa43758be717b62f7c798c5cd22e936e62078ba50d46239c47183db103e117422d81f716e22bd43f287df0fd22f945f38bdb0ef60c448014ce996e2006400e801b150518d65df8635143b34845f548c392ae184439a854f129e1ba64d481bd03d518d65f186a316de2cd457988bb155e2ab455b8d3d1b0634d452f88e711c6124c1ed83e307ca207c31a8df31202240c5ef88530de21ba442f885b17ce2fa43c18815112e38d46f6915e8dd3320c04889451532209c3ef88608c6b207c3518b6f166a2bcc1d7840f0826104464189451056209c2a5854f17ca2fa439d85e30efa0794851845f03fe0c4418582ab102e218c3ef8be68377009c37481bb17ae18d461591c3210e27e45628dc1117636e231ad08713f22b2452f8abf13fe2b147ea8c4916c62c8c62a8317075e378c8c585b307020dfc5148c71177a3cc4337867102ce05ac0b4856b88ee1cd439881eb0ad6)) (q (ReplayFast.packedGroup 6 0x124c1a785e523322cba0c6c06517a6018c0e3837f18a20f84539826f212e27e45628abf159227644f48d3503190a7e41887ae84df01945e98063038e31441bf8a730bb20df41f088d5062e09bc5698ad113b22b746c189eb13f240ec34686a7053e36e48df83be853f01940318bd3038e09bc5688d8318a2176414f426f80ca2f4c03181c718a20dfc53983e104de27e45628abf159227644f4818d94be23544818411082623fc5cb8b5b17322c7418b819509261cd41a78b2f12e608841118227045227244d18c5b03d6062c0c683c3052a215489e8c6284df01940318bd3038e0dfc5dc837d0d1a469461b8c510d521a9c46a8a731206104420988ff0bb22e5c5ad8b1b07c20c5c8d0917313b22b744c08945044e0d3c8d9826e838f31445e983e111aa0c5c0e38517184e397c35189f9157e27a469a83bf077a24043218902838f2e5c5ad8b1b18a22f4c1f088d5062e355462290970dca478c4fc841308222b1455f8ac913b227fc69a8a5f19e20d2c867822323b2065205dc943165d019603188d500ca2d345858b8717960e0475786630176307c8319169082610448c640bb8bb20e0446a8663038e104c68b406580c60f8446a831716a60e041c18b6b16622e8c05d8bc50d4627e45628abf159227644f48d3514be01943728bc9143a24041df83bd0c870b7c4db40bb96a60e0c1c08b3116d6018c1f0904101762f2434989f9158a2afc56489d913d234d44dc40bb8bb20e045778b6b07060df41f088d5062e190c5698ad113b2360c4f589f92076239435380bb1b720efc1de896b130626ec85c40bb8bb223542078413082202ea321c38120820e0c5988b6b06fa0f8432189f9158a2afc56489d913d226e652f806591aa240c2088413062e124c3988735032a2cbc4b9834f1372268c51081eb00ca019c0c6859b07861f8c8cf464391aa240c2088413081e23fc2e385d917462cc45788b6b0d1a1a9c35491cf178e02ec5628ac915ba297c3214b539a56018c6a18b53225e2f225a9cb3115de2dac46a86631bf2240c6df86f1117623548a983e1155e360c4fc88e50d4e2d4a6a1c0631aa623546a1851723c6474460e4d538d46467228bc8d5238a460c28b4d4380c623546a186e51aaa354c45d8b07170635da6aac5d911aa145c8a985d911aa145c8d54d438bb223544818517225e354a693c7b5170b2b0c40d4b2b8baa0cb445b4aab8ef62e12034c69500d126d6634876918b5018e0318ad31b820b645ea90f118dd26ce6e090f080c7018c16c8c528d230cac3c588b68a930cac663406982ce19c2031c02700d2350c03185d905b22d7c5cd8b1f17aa26cc5dd8393136a44ec61c86910a9126d65dd88d517aa2c84481840f1a4e2eec46a8b9d164223fc4298903081e176433185c70a9230e409291cf15560dd4360867b18ca22cc83b885518d515261c08b9b16be23544818411082623fc45d83c1155e2ab455b8dd30e5e297c6aa854903d6268c4c391c112e526ce16c8bd51a86018c2ec8b2b1366311c3f489b51cfa30e24d9c9b317aa0e047648aaf1ba63b6c2ec8ab714be0f043318549155a1cbc46a890311fe44a41c08dd3173a2c7c5908b9b16be214c46a83171f2a31ac42c87e5165e31743bd87cd0982185409890031c753e562e38783116e0cb41958b370a6a1a0c360907696570b645ea8d4316561c7c73ecc4722520e047648aaf1ba63b6c55b8a5f07822c7c5cd8b5f11aa23fc42989031cfa31ac42c87e5165e31744a2877b1bda448c60b4e7d91aa23fc429878321e52cae16c8bd511aa350c47f8b2b0e2a1c448948b9d1642214c3f28c5d0ef61f3c132826722a932262728c7496570b645ea8ec9155e374c09788d51a8623fc03183172252171c1c08b9d1642214c5958c6b1f2a1f9462e877b20ea1f3c3e6826504ce163473e8c8922aa0cb40ed80de9f2b03841a682210452450c62e4b2b8b8e2c843c18b2b116e0cb41958aa50a6a41cc6e586889a4f349c38f4f3183b61a22693c63721611a461c088d51206104420990f1155e2adc6e08dd314be355469386910e6a124c7cf4e65822604f271dc115128616ec52384730c1d340e1308372936b3b2455b8a5f21ba2ab43978aaf148a374c46a8903082623fc18b85b9148e183c4da876b0f82340a6e5c1a5019e04220d0c1a11175355646a89030822104c18b83df0ad606541a54d43804e01a437586e100c60b644d9d06517a91cb64c3811a8b3344ec5bf456b862e15aa031c02700c624cc62942d99266009a043c1251c7644e2031c02700c6021c6aa859905b223544818d431f2a311435286a10e59068655b8a5f21b9021e3728933188d018e0138063010e35540d082d90d4a1a84034872d81da0dfc46a89030822104c47f83171d920f045578ab71a7a374c52f8d1b069a437411482231cca25bc0448e1710b2451c4d941a183420b622b5c3df20610686352806911aa240c208841307020f048788aaf156e374c52f8d1b21ba15aa043c68d11aa0c5c37086f10dde1bac0438b6b15de2cc45e98bc5178e1734341868502ca406c3968ba307063b240768aaf1ba627ac1a583dd223a2cbc0d089008e5b1bac5e38af116da1b8479841a1878a0efc15a82df223a320a043c1a105b20dfc39680ed010e02a45cb81411b9643c2043c663010d06860d082d89e63173409286291e62) (q (ReplayFast.packedGroup 6 0x1f9420791b30ea21ae4477893108be0c447f58d391621470e1888fea9a77308461f863116bb1bcc6184301881e235418b802716ba0c0458e8b9918de24c46cd83db1a9a1b342d488490eb21d8c370845103f622745dc88531a76345a6cdc93122262ee4076837f17322c747358fa9188a31a42d98d3918b608a46cd4301881e0c5c1d7838106020f6c66091c3173a2eec49e805983f60e4c23082cb081a06d40d8876302c616ac02c51c3862e0e041ed8cc10fca47ac498839b16222ecc20291c303f63fac8f6c5a90ec547ae498839b062e0e041ed8cc123721b348e1cd4d006200cc57691bd83f60e4c0b151b990863bda180c381081e0c5c18087e5198247344988d39076b444c5d943018702104c20783170e560f7c1ee87e5076a2d7c58f8c5d239a03b48788aaf155a2adc69e8dd31a6a37241a6822316421a341804eaba2062cbc2a690a30bcd2c8607691671d8a3acc85191b88603103c8e680ed062e0d341118221127a2e7459088d513664424632830111fe1b843ac875d0b5607947318c1686032c7c5cd8b5f062e215442e8c6b22062cbc3be90a306023aaa8b6c7df0f621dec63249b3927a26cc70a43b58fca0ed24d9c1f923790ed6498839b076a0f741ef88d523861b8469c8b0f16a22c445c5916d1cd63a1c7008c3f11f216cc37b868d2206146433a89b3149547a6188845ea38743c449883b5081e23545578a4511ea1a3435c91d9187e210c8e151d98b6619c28e1cb0923852d765ae8b1d173231bc6c38c26a3a3033408450878b521d625aec40f004e1f945ae8c2916fa2c046108843210e470e49888f91fd64706188845f0ea622825aec40f004e0ebc8e19143164224f48e08bbb03f60e4c23082cb081a1b2c08187630eba2d748b7815d0b46048439451c18fca31745ce812f2381450e49891430736361a8e1c40f238643cc8e6cbbb238b24f488951c3825e1f948798b9d18ba470602a8d111e2946fe188889c9a2316ac6884e3b91aa16e4308860f1c7615ec59750f3926243ca8dec45f112a1d8a8dcc989134a046c0f6813aa36724c447a4cc181da3b24660834a856708041598294a357080c1164b5d8b8a2d728d2c5b12347184479d88baa34303b409e519f9afa1bdc881519d91aa27b456983bd0fee24028cdcaaf1b0627e446a83e111ca15446e983810ad627ac3f284130822440c37b918d0ef144860fd9120a3331044209838111aa0f0487881bb231a1a6466550658b62039c8325191957e27fc33749ef93de2b2a890c39322412a6e2638a9aa31f179c8c4cd49145546163b48a28a30707ec3ae51738b622f128b7c5c70d6a17fa8b6cb111f523162869c777128d3ea686986cf1f5145a6385870722a9459624780e10bcd458e0768e62a2c302cc05b8ca10ebd36464268d90a2a72eac889c1fb07261172858d0b118862c6473450b1a1621df441c8035006e1ed21cdc39b2225450e019803716021b24302439b816602dc1cd8762a27b1b24897c5c50bfd448e0fd863d1eb13ea68698fa9080a3faa889c0b3016e1d82879c6c911e9431e01f803b0c2542e60358a268cef19dc337816b02ce1a5c64850b5862e0f7c8cd50b19a1e421e2038ab2a0e70f6c22e50418ef637b2643c6450d6a171c8d845718c72321a013c027127215c280ac6a907ca239a681c32b1a0512862508a0712d53db656e8fd522b204c477748c3891e255a446cf6d11c515c682082d917de2f8c01385710dc21b943758be117be17348398bea8ae322345f588d5177e240c5698ad115ae37046c18a5f0fd22f6c5f58b6f15e62f8c5df87df17ce4054442886f10da230c6748bdd03721a8c45d88e711c60e141f183e50ae140565df8beb0fbe2f9c3f28be50ef62bd445d8385174a1f3c3e6826504ce136426e8045202a33a2446cbeb17c6223437086e50dd62f845ef85cd20e541d615d88e4a0e72dc45df87e90fbe2f6c5f384df15763cb43178129150522365f58bbf0fd222345ed5015865a338254dc411082623544a8910315360f8c430882911c922362078beb11aa2f8c5df907310a6221444688ff11862b4c5688ad717ba37046c18a5f0d4622ec473873506fa0f6c80a5073977e2fac3ef8be70fca2f943bd840f11aa2dbc59a8af315ea2f8c3e787cd04ca099c26c84dd166e33a4196812706ea0df445d8aaf155a2adc6e08d831a6a297c7e586350d462f74259911aa0cb0464308504185b2009c4998bec9a3f11f42aa84b885b3009c0318d1f05b140c67b687369f2b3db439d4d1f9a3e2f5a798d11313f1347e68f893918e1347e1c0919d18aa0e046a98c2b210e171c68f4eaf92c625aa755c34d0bd608848b24e7d8b66178a72fc775128d0b6603182d918e537e626289b8930f261c4a084c5237535de2598d558b8a18cc2fe4d438b8e1afc2ff4209841246e2640cc8113f1345e1bf8eaa99fb32041a54b538b8a171c84d4a1d896618024dcc5bb0c1d26de70c86008c8700ac016834e8a2f16c4307426f8cae23120e3c63f190d06564ff8a5880c7009c49c8062831b161c29c40659e621a0a031c8d500c601945e98c51038e0df41bf818d184e06546228cfd23c5065662886a313f22b2452f8abf1a6a27a456289d91faa0f8446a8317032a240c48083bf077a36fc37882df22c106565dc8b9716b62c6c62888d5062e104c2089189032a) (ReplayFast.packedGroup 6 0xafc712ceb1004e24f41cd85ab07c223544fc88e50d1a207c3b181fb00aa0eca6cdc2b90bb20afc1f0840f11aa0c5c013812f06fe33040768d17173227744ad8055127a372456589f911ca1a3434c881f188a0ecc60a8e631642079422f87630eba0c2c2d185a90e0a0074180c4b70f6d0ae615f802706020ae43ff4ae7977228563f28bb28fff28dc32286e68573103c49e82b922a6332c32486450ef31fa45d442b98f1e0f8420988d5062e1cac1bf82b9184e2dec5a08aff21e20f048cd8aaf155a2b9c6c18dd313d61cbc69a863913f2239476d8cf111fe306c3bc82231c750ae61bf893d07c2235439586450c62054460a8c3700961ffc4ed895b1b3a2b2c4728a15044e20a415c8c690fc209c43be8c6304962a3e43187ce942b256c56589f911aa0f844728551103e275469a8b9716b62c6c3c7840f062e1f846319109142a03a46be8a8f0b7228023ffc37f07c20c5c76d8cf10696088411180e101c6366c4fc8abf1a762e6458e8e150d961ffa6cdc31707c20d2c0708cf10446088446a872b0d1a130c4728abf0ffe34ee88491868fff34d44f48b9716b62e6458e8b1b127a103c46a88311c2a31a40fc845f036e22540b2875f07861b8447f88590ffe2cbc50085bb1285130e8678b9716b62c6c46a881f0aa244246be91af2206318c2dc84c31a6505461bf83e111aa0c5c87883c1155e2ab46c18dd31a6a27e447286431db633c440f8551044244243f488d516ee2cf46089103233e385a0a2c4b32362181445a8151028a0dd2180c027127a103c180860b076a1f94665460b804e0afc2078a370c161b9e89a91ef1829182e30586e70d1a348656289f8946f28dc61346e786fe27646e08b331176316a305c5ab127a0e6c1f088d50eb21d8c37081f903ea182c4ea895b1a6a2b2c47f88e510a6207c44b460b8dc21b9c1bf812f07c2235418b8b33069603848b786050bfe129445885af0b8a172c3948d9714ca16442c48ffb20ee315c87d8c588603009c49e840f0602454c30589b30fd2332e8898bb89367444c5d446e7806600dc302460b8b5624f41cd8d11006201544d981fb11421d8c18886cb0d8e01f2180c027127a0e6c097805506022c046888e6e86030dfc180895b1572182c45d8c268c17009c49e839b025e015415f830112b62b2c4fc868d11aa0f84472881f07662ae44ea837f062e182c50086e7199617142ff80e10eca23541f0895b1596239440f840f16421ec2547c55111aa25bc8cf8a8f11fe1fcc4174ccb91aa0f844ad8acb11ca27e44ad8ab921e230dc1bf89dd1b9246d44ea88d5062e28043b2881f0d1a1cbc49e840f0f621ebc2568b2101c2038c8b785ff188a172c3798a9f0c1e07fc10684c10fa22c22590c95b157243c48c38a15809627746e4837f1cc604f40f2811308be3fec18882428c170afc4ad8acb13f21a342d785ff0bfa123c07082bf12b62b2c4fc868d157227746e489db142a0dfc20980270e561b9c3058607018d1cb62d18e4a818f012c1bf8e63027a06640f680c70e5a268a305c04b06fe43c4731813d186e07943058e250ec51b9e45d8c14876724f41cd85ab0a221d8c45088970766163c0fa830b0622006c1214301804e24f41cd812f00aa0dfc15f83e1081e235418b8cf10c860d2c110822301c2038c1808ae70dce26cc59085ff0d1a27e48f38ac4964322c43d84b098de6183c01f84c9098a131c5c780ba936724f41cd8e150d9626ca573cc2715671fa460346e78b5e24f41cd85ff0d961b1c70a91c100f90c0649e839b0826103c46a85ab1a2214445bd8b410766207c4188e1513660c044728c250d7607e43468ac5157e30743b08a2913fe34d437087750cde23fc2bb86e68767442445088970f620c2c2c7877d11050c065a08b7b127a0e6c20788d5103e20c470a89b311ca309435d81f9157e30743b08d350b7e1b844a188ff10b22cba15fc027009e24dc690404f862e009c18083b307b6013c5af8b9b163e31bc1c090f1155e2ab46e9872f06920d2c11180e11e2a30a466080e71776194c31e81fb07262d8460b8c3902b216c408991590c261bec26280ba809f0f6c46a8317009e101c8738c27057e2acc62d4adf9a2e275456f85b10fce30dc31c8c1495bf280474b889695672e6458e89311cd63ea46228c690b661da450089d51a2e2ee44c3c6530fce305215fcb99163a2aca0ddc4b50f5d013e49883db08260c5c1c090f107821f945578aad1ba61cbc68c83490696088c15f81bb01da039c0278b5116222e2c5c68bb3080a3534329863d03f63fac29e85a9181e30c43af8ed50dc2261a027c2bf10860e0418b83db21e22abc6e9834b01ce06ec1a482231a3234f41e089310822104c46a840511e21a3435c88ef1fd62b7c5738b0919961bdc02742bf87b60e0418b90f1155e374c1a482231a322ab469a872f0fca24c446a83af164230845a88b1117162e343188649057e30c45d98c3f1a7638ec47f4b21a3721b2436686b911de2c046a643b38826103c46a83170e56366c5af8b9b163e31bc8e6838121e20f045578aad156e34f46e98a891a6a372476d8f15185203b466087e5069a0ecc62e822316423aac8d9822122d946ce40f883123d631aa78ac6451e29366e20788d5062e46cc8f88d9b184d47c649886450d92305447c884323df1f9c62d51eb90b223fc2ba8808a367)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5e4318dec8f2f34f452387970bc53a1e1a68e638f4617aa71dc59b03d21cea701c36d02b1368601880351b410fe600b8015002636d454f88b3006200d41fc8b110fca380a712c1e103b60f52701cda115e137f63b5876d1281368618982849b3746a41a64d7b8caa35ea45fc651117d350646a8af886d70dac3ea4d3b8b161a2a688c41f124a2452676c2e5192d332e24d849519212c865008abe9613079439a4ae78b121a2256fc033006207c40908158959718c4897483d907a20ec03e4ab3820a0d72551c07900ee214254dc4850b0213b2527c4cb099a3212524c409081601f251bc8f311e21ec40da8dfc936716cc88349a58b6203b469f85e6930f11ec276484187a60b141ec47ff85b60814149477991560d22373c42f07a1190e2a0849c8c172e2400d8019154514fe112884089a71e0c26944c587ce20b447244c38eda0c64523447987c21a641e0c34b1a8217921d9c39f1bdd0afe4958dbc82a3038c18d834a818f17fc30081b51b41030e8458cec817724f41bf88d5062e16ac05d80c301da031c114834d13aa27744ad8d351a922ae448186e10eb21a3487885e518de16cc35c8c44818f24f41cd8c5b18ba2c448788aad1a6a240c48086e110a61d647438feb1c0246fa061ca370b5624f41bf88d5018e0544061893d0736317458886c911f2380c3b1415187b62574114914318b9031e4ea895b1a6a2ae448190f10dc231bc3648758818743cc88040bb8b5624f41cd8d110a26123c01b84b1017631bc61480ed21e22abc5568d3d1a6a17ac481868d0dc21d6205dc93d1086353447c91c31141016615f8027018e24f402c80bb0186316c0a8898715cd05460618c5b07c2235418b837f0ffe2ccc4ad8adf0dcd030e39587e521e20f045878b511716466c8cc87fe81770ebc46e893d081e235418b8151163a2e6405d8bb90ca618f432481fb07262d84613846105960c2c20681b5036205640898121023a030c55f89f90d32311415c85a30e02340215cc01b003a010a061cc27186e16c460a893d0e5e280430886130eca1b8426084c91a02318c44787cc81772e5c58d83e10826235418b872b06fe02ec0768d1713aa27744ad89e91a92372456589f911ca1a6435586ad103e366c60a804b1cc604f40f689a3134a26644a280c3230102ee1bf8b9716b62c6c1f084110826235418b872b184e19143188c15186e012c15c8ac5157e27645098add13d234d467890cf06963b6c11180e101c626cc62285c70d6a180c24780bb09f235bc59791032296250c29f85bb0eea11e205dc4c5098e02ea15cc04b06fe2e5c5ad8b1b07c2104420988d5062e27e44728551057227544ee89e90e5e34d46e483b31cc604fc07480e3098616e44d986f31402183c3b98a9b11fd130e2a886af1afa293c15b899901860f0a1d9c19903da268c4d2897314921bec263902d0d5d0ae646a83e111ca27e41bf831719e20d2c76d822101c6130a0a8c3e10822104c46a831721e22abc6c18dd313f2190c0a882b916421a6432987e916ee2cf48c642b985720ecc3248ab287671de415cc6530c8a2eaa0a8c8d507c243c45578d8311ca207c18b8dd30c862ab469a83c107021cac66081510b56191444b8b7b1682214c8cd88fe80b30ae401383af057e2374063893d0736103c1d9805915cd0ece15c82bf004e38ec30542b9804e0ebc15f88dd018e24f41cd840f05720ecc02c8bb887670ae401383af057e2374063893d081e2c245b087e907662ea2584c3811c490ed60fd816287670e4c0fd846102c60b2c0d8840c8573009c15f893d07360f842088413062e1cac097837f00aa0ecc66080ed1a2e2d6c5cb89d513ba256c3978dc9159627e415c868d0d321ab460a8c451cc607940f6875d13461b8437f8973186e131c28b43b3804e0afc063893d073604bc02a837f07c20c5c1d98c271a2230541da8ac5157e276456e8cf10696088411180e101c62c2237bc6f71c2d2c268b78c45163a2c6c4d98c370b8a17fc3658e151a7526ce69a88d50b721bcc5008b0911fe183c3b28eea876b24f41cd812f00aa309c68888d5076a23541f088e5103e27e434683af11ba24f41cd812f00aa309c6888c15081e461c49e9109059e090c206801f1ff606b46cb875c8767009c15f872b076605421dac5c507c223741d789f911ca1a3440f85ff0bfa06c4084840d019a0b3c314862b22121c1c70c43b3804e24f41cd812f00aa0dfc75882b987c2235401389f911ca1a3440f83b2818f0afc1f088d5062e009c15c83b513660dfc6608d17018e316c4ad86e7127a2b7e56585ab11ca207c56f49b3881e332c2088413081e23548788b210ca626ca590caaf1b0627e434c831707c2374c3218b2d16ce4632063c5d907c2104c20788d5062e1cac097837f198203b468b89d513ba256c49e8d491b922b2c4fc88e50d56207c6cd865d182a181c59080c71cdf179c725c48f0f6d366e69a893d172e2d6c3c788d509de16ac31c8c37112e16c442985e7140223fc236849f0df6281459743b585720afc20780271b3638ec1da87e519950ed649e83b49c770f8446a8317075e0dfc6608d1716362d6c5cb8c5b13aa256c373893d1a6a2b2c2d589f911ca41ec34686ab0d5a207c416875922061b848e34d9b881e009c6cd8e3b199724f46654e3b881e009c71d89b38fd224f44d94e3b8702) (ReplayFast.packedGroup 6 0x1d8a83dc06b152220ba573c5c715ce3a6a83cc0d91b2d2a065b4801b003a00645404a9b916a0dcc9058376821b144c54d850e81a7034c086507786be034c6ad506f816a02c413f4035845600d24dcc4671371030e04a8093012e16bc2e3860f0dc64342009c013018529260098a48a07f004c8b442b980260ae26c8c0131b2120f6009883c946f004c51b40c78026031a7fcc0131ff13fb600991ce93a7004c4e94feb802645527d4c01321011e4e00987929ee3004c83c4ef78026424204dc01301353aae00990768133004c04c40438026010a59dc01316750276009809c808b004c0224e99802641ba023c013008d2cde0098b369b9b004c6e64e8180263fb270ac0131c2939ae0098fea993f004c64f4e69802640fa6adc0131ab538060098e989b43004c7404d87802638026b1c0131b0d35360098e689a83004c6a64ce3802639aa651c013194532960098ce280fb004c03e4c81836a06a41ea4b6591a61bcc47f4b258c9a042258ec5550a6d2c6600989fd1b0d2c463648ef6961b0b0c1554afd8356117a54fcafd07422a7c1ce8a631266100c47988430fca2992582c1af03f92c060d4818695fb27f4499840315fa0c4c18888f3002638044218b65036623d257ec0131266100c6e6846295db004c5764af98dd61cc229fc49b092a14fa57ac5ab0a192bb649a8fa895bf0e4420c905e9507089418c834c94af1094391c39106f10fe66408cf0876b1e0c43c8f14806b13141f38d668063075c096401783ae061a00ac8870ebd004e01a8b110062005c00a8013072a0e447558a9e81771324052c5b90dc6183a03ac4eb0c5d01ce309824b02260dea027c12b06f500de1f480e906a100ce37d8e1680630fe40188b25084a0dd41b98da11252244c48a81df21e500c66d08017002a004c5318afd002e0054009803104de2c6454f403180622bf401a8b11002e00540098a81006629846d4811320f6005c00a80130e463dc4541864b0ca218fc5808b0d160a1a8c1038ca51d8900ce0188afd15da005c00a801300662c743918f711506192c328863f062e0f845808b0d160a1a8c69f4033806200d45888aed11762abc6e98b330e462bd2018cafd15da00d45888031002e00540098aa522862a0c01b8b251ac62a7c45d8aaf155a374c69a872f00e62a040198af9062e368453180270452013c05d834d0c8a03b45804033802e00540098d63153e2bb401b8b2511762ab469a872f00e62adc6e48aaf083236a455483f303ae00cc0e7893308b900de1fc84251f22295c0ef83748067005c00980151502374c69e80351622450c5418afd15da00cc322863916022c1409685b101da36a42f38af9062e23548c3834c806724d400b8013002a2a048a18a8315fa2bb41fc8033006e01d41ba8113025a44f458080ed220e46e203ac935002a004c00b9143150600d4588841908422be4052831711aa167c3ac86c90d7201d201bc6e1006e103c20c8d41120500de1fc80370062004c1ba8373025a1894383850b014a1d24174846080e72bf456f8a57076a01ca52bc3f9084a3e44490837312260bdc8974073961a0054009801722860fe4592807306ea044c0928b05240e081c52b919b154d0afe21282bea40f16e4903520b884604b257ecafd1a0e2c7257ecafd006a1f8c588520990aa3f02903c6f30c2148162d18896a407079480b4e438226390a8fbc8d30de6240a16cc5b90dc61842039cb2508322be446a8b0d002a004c00b8a8300e60b62879c01521e647da897c59101492bc6351895695db0054009801706fa2bc458e8723150644bc531837f15da00d4588826f0fce2bf2897c37d1b411c8e1fc8722963300d43f28b1080e72b7c1fc8073002e0054009840f084a10642108b25030a02944818df312021b940128a57024a36641bb8b1904be21545334af186fa44bc6d08af0a40316c430943b58ca60ed20e0c6830b2220520dfc1bf0382240a8ffc0ed23cd47f61c991fb824a36a26e8c1250c7a37428fcc2f504d100d601a8db5163947de17b8268a3e7232c4734035802e005400991f3006a298a8fac9291ea144be1fc837d070244ba8f9c3911b4115be39d856f0b3532462488c90a3e31c3448851ef91962a828f5c699119a239a875d0eb01e1479e2d986990bc9479635189f8a39b18dc8f251c7854e0f62879c87f21e5470e15683d6a35b089c8d644c78df6131c30751c185e60f628dcc13b03ca1d7269fc0ed1a7e3b12137c3ab04dd46ce67e88e4962b21644b94035806e00d43ef8b14a35324cc4794f3b91763cec30948af945622bc6a4895b0bce1e841a640759602004c00b801514ae16cc076807300ea1b5c8838a31147628044ad919f8f2a0d328cdc03700661afc8ccc5c70c05464e37288d3120619c4207918d82ca0f4a8c3c79b148d39264998e48876b00cc01883b4a30311a428f516d8b6645b24f8c6ed23250fae4a789f107d52c567368b14a2db03b423c515394022ab28a5c3f307a1450e1fc8033006a44d62018360a25f1c8c57a511387da0f4281ac8d5082640d2883c017002a004c34686b914ae16cc2f25101833e066c77750f391020292873c3e11581433e12d842106f13c56153881687f322cc01b80351e2a005c00a80131b6a2a7c755839107f141ee3f28a9e8f2f360c3cb88e29e2b1ecc58845e18bc20d32755c7e514c5)) (q (ReplayFast.packedGroup 6 0xcd450052358e8a1ea45cc80b501623b9c0498095012e22c430e80710e8a1df43bf85390d06434403a8b810b721ea45cc877b17221e044fe806f055a2e5445988bb12aa2abc5be91ef2466180c06780ff19d20c5c5ba841907b148ce3d48b990ef62e442598f878fba2de203ac093012a025c458861d00e21d143be877f0a721a0c8688b9511961ea45cc877b0f0227f403782ad116601d45b48f87117625545578b7d1b0618c43198b8909d61a4c31788e7019a03541ed860307ae1eac5ba836113f233a27c3c7a9173202d40588ee786fa0e0c1c28b7116da32b611f828492ab16cc34c87a917321dec5c888b311763acc55780e101da360c5b891eb07b60d8411f87df16d91d1646e874480eb22c4320811f00e91f1e78c8ba08e8b2e343d48b99016e02d4058806f0fae1f945c88b6d0f0e41bc44d87c7050609fc1ce82468c3b1ea45cc88dd0126025c03889551f0e18745c68cad20de1f8c7698b790e8a1c9c3198fb71dcd32b63d48b9912aa1874656522f8fae2e42801c8b307220dd230ec7a9173202dc05a8095012e1dec3be8b9111061f745bc861d11353e1e3d48b9920062de43ee87e31f0d400e85c8955016e02d404a8097245e2e343bd861d200548be85c88dd00de01c43c7885124571ea45cc80b7016a02c43eb889b0a221f145c851618cde1fd447f50b98f062e443be906d971a40463d48f458fae2e624aac7a9173223744aa906f172240445bc8f450c3b02dc058877f0f4e1434289861d20d941be03780710f061dec42850118f521f745cc4f6ba172166a795ca230b353c0e04a8093012e1a8c34c8b890e06434276cc1370e69255605b80b51136242445047a9816e02c404b8f7312aa2e343bd877d0efe1ea45bc863f09da14343d38ed89dc71b843719224917b3dac5d047a992aa2e343bd877d1db21ea45c88f73016e02d40588ee3113e22f414287e116d93b8e4aa8b8d0ef61df404a80971ed6220a76cc0b7016a025404b889b1142248c44149558f1e3dcc03889550c962de476387d91db22e424aac78f1ee602dc05880711f6e3b645c887d916f218fc4aa4ed98f1e3dcc05a80b10f061e1c76c87c70f8a3cac5b68f03117a0a0a76cc0b7016a01bc0388ed91dc525564aa84870a19400e441889a9f6f120425e4ec191623b027b3c1830d113b1e24084b8874b02d40598ec686cf3d9c5c8836717023c041d28b8c9ecf21ac76c4f0380de3c0c123906e8c7718ec1cd4f5b97021c248b04e75816a02c412f8397050538ce18c90029a873d6c5bc922b1722350c3bd8f349a873d6c5bc8f351eb648ac5c88e3302263d9c45d8aad1a6a1cbc6a18b9d119239d491988ff10a63edc5be85b120213ede7db922d8b923a927dbc607012e13a43e64e759a862e74464922b172238cc0898f6711762ab469a8aaf1b0602dc05a868d11c6207c73a8f499e5223fa73acd43173a23249158b911c66044c7b388bb155a2abc6c1868d11c6207c477872f0dd618345c486b516fa48bc6a2c48f0f5d350e4218f5b24562e4471981131ece22ec5568d35155e374c69e8607012a024c04b87af0f62123c1108f4919d23edc5be84ad09d2350c07085fb1a89350e04a8093012e350c86888d30de639d27dbc0b3016216c42f380e101da3eda7a4cb7913ae3d227b3c0b3016248b2719cf5b16f248ac5c880b501623d9c91e923516fa16c49158b91012a024c04b8aaf1f0634f46c186f30dd648cc8688b890d1a290435c85e30ef62e7424788c91c6548f67ad8b79245648f45c85239891e38ce71988e2a46b02dc05a923f0d1a23bc35a86bf17122e7437588c924722abc7c18d8310a648d4471523f9eb62de49158b91246648e47c1923d90a61f8c3f48b8d16da48ee3bd8df6a4733d6c5bc922b172202d40588f6791761fa41be8f66a4630c8c45b4f5ba4563d6c5209233171a2e4405b80b100e2144428984c108f612f491888bb155a34d4397860f0c2a22940898903081e34941bd923784be1f945b65235903e226a919c0b701661b84375875b171148c605a80b301620254049809706fa3e4c5b4816102c6033408289fd04ca33a4141838116d93d6e9158b91016e02cc0588fa30a22144c5be84c1091e16c49178a3f145a34f455b85e7117603841be8f931eb548be2d8922b172202dc05980b10c1e184c37086eb02262e243ad868d0bc634f455788bb245b0df40b08f9316d148ae30392298f7202dc05880970fba261c5bc5227927a0e6a912c68321a1488e08285fe930f14444c385129f1b123c7c64fff816a02cc7ff483b907612ac40a858f0919488620c921f034a323290fc38906b948761898898a437239c5628fd51b8228a42f28339117548661bb91f906e9485e010810aa42b0aa440d520d86be0d6c0d8920ca4270c8c1ad921187ea0fdc03e520f864a1e041af835b0f621ecc0d88563241b0b4c03e51cf8dd623fc307857b09a146e65178ad6a3371e043da51878aca06d403e45c18b7e17028b5c1a3030d45a643687070b25063e52288d30cde47644818577038a02f40c782e512da25dc641899f128e45ac0b6831d148d45568aa86cf1cd6361c1fd88f2a2ab23d447883fd1b0d450e2d586450eb144f612e87ce93e70f841f3841513e63b52897c9211f6b22047da50e191ae4382883c93321e70c4c45050918d6a2b2a840c5ab127a) (ReplayFast.packedGroup 6 0x34f46948ba1127a029c2d88b69016e02cc30881130bee1d7c3468b708bef34f46948ba116d2029c2fb8b9d1e062dc67628dff16e134a649e85f7173a02dc05a80b3119234a43af86e11e4a029c05b80b3127a34a43af86e1073616c45698fd515ba3704308860f098236d42d88b690c0e176405b80b11732197445d8133192a179a694c5f7173a232449e80b501661a341cc8b991a522b4c5688dc11b0622ec75b88e69a5324f41cc85f7173a34a42ec893d0736029c303865d173217dc5ce88c9016a02cc45d837d08c228f42078fb09a531a3405b80b5155e360c75a8fda99ff08541ec4ced822e1bf43084cd187223ff22bec57d232932d63978d351b5d31fe2ea8cb48c7708e41b040a79702029c5cc89370c7529c65698ad11faa360c91c85e2879337ec8f340a796d20f245c680a70fae3e4c5c843c996d217641e487a9014f24f4053443d80ea1a1445b83231f59029e6508b810bee2e7459480b70166029c04a809315ca025c1cd875f1eb618e437086ff17422de486888c90d3216cc45d8eb3155e2ab40758d3d1b06291469a85e323d6238c8ec866f11fe240c24b82bd038a15dc67643c9879232845c085f7173a02dc05a80b3012a024c04b83db127a1d7c7ad86e10dfe2e8486888c923d62afc69a8f4887932da46508b810bee2e742ec8075012a024c04b881f14e20f6c63f843d19a2233446790d116ea1bfc2e683c9116d334640f85f715822e7221ecb6906fa0e0c1c28b7116da08fc21e8321168e356a63fc5f7173a02d40588f5b174223247738ac094e3207c6508b810bee2e742ec80b70166025404980970f5224f43af8f5b0dfe2e8486888c90d323f32477cc7f21a1036e06d8fad065e27f23d4cb6906fa0e0c1c28b7116da08fc77945f7926217da3a2c5350d0517de1cd87450f522e642fb8cff16d2194c5bc88431e6917de3d48b99073623bc5c685f7170218e477f45f78bee23d478587a917322e341cd8d2914e22df43228efe94e31ea45cc88bb0f522e642d880b7016617dc3af86e107361cbc30888f507b61f8c55b8dc9155e374c69e85b11652029c5728b790ca62da408a80ed1d8a179c1a88a83092a14fc114894303322584028814091df210c3a248ed88fe22da3d4c39b0ca22de47808a708e8b23c42fbc6b911dd01d62fb8745171a1ea45cc80711f6e3d0403880971f4e2e443c187850a7201d45ce874511da3b845c48cd10dc23b047914ee19f4e2e443a28b8d00e217dc7db87a9173201d45ce80b7016a02c43f18b790a1a1f14498889e99a33b845b487451f4e2e443c18f751fc233445c687a9173222c479391511dfd3c9e3d48b990e8a3e9c5c887831eea3b845b48fe111762ab439780710bee3edc5be80b701622e0432c85b11e4d33467d38b9119a217dc5be87a91732044c08f91a517013f867d38b91247e3342770cfa7172201c43a285f71f6e1ea405b80b1025e196c77086609f4f1d148364f8d86be03346ad4e1b870633040768e1a9e23079c39a4ec7890e13aa754c9331c252b3624384ec948303dc0ac45f7959a2e043a28b8d0f522e6403885f71d8e290405b80b10a22137c9174acd94821ea45cc8075173a350c5664a4180e21d142fb8ec7091e1ea45cc8b8d00ea2e743b286450c6619345c48b8116d242e45ca8f110fae2e447c988bb155e2ab46e78d350f4a207c5208acd9bbe2e82520c0b7016a1bac4688f488bef01d45ce874511da22c43018b8d0bfa17dc3d48b990f0648ba3a2c77b0efa01d45ce80b7016a025404b8843159a226a03ac7a9173202dc058809700ea1a34650860714822e447c68b7d0e8a1dfc2768fa7158a3f544ab848f0fba3aa27d3c74500ea01c43be8b95119601b446e8a411f1a1b7c34680b7016a238c40f893d114129063dc877b14813e363d48b9917223e1c03a8ca10c0e025c5c89011171a1dfc276861d816e02c4259850c80eb01d43d48b9911ba22c4038861d16fa17f47c68b8d1d8e1f5c5c8906f24553e363d48b990ef625567d38b908c3b255403a861d0f522e644588f8d0ef61dfc3c08b9113fa033431492289f1b01d42ec87a9173201c47f0495580ea1ea45cc88b3116201c42ff8f8d16d225541be8383070a2dc45b6835f047e3f865c68fb71e8125567c68b690c3a02cc05b80750eb62e2445885ff16fa1a8c3d48b99012a024c04b80711fc22e042d888bb155e34f42f190eb24361df44aa85392449486e03a848f0f522e647a08b8ca1d7123c05b80b10efe121c5c6850b09322de27f0c7a91732353c30e80751162189c24386291f1a2da405980b70eb62e242ff8b7d0d46025404980971a7a360c7f089fd01aa1a1486888cd0b66255447185e30f3a2e327c6c61d016602dc03a875b171222c42ff8b7d0d461ea45cc80b102c6056c1be8113023a33445c888bb155e360c7c68b810c4e121c4fe8fe18f021e2c7f08b8c9f1b1ea45cc88bb155e34f42d88f3b1f1a255a03ac61d11620254049809700e21d143be877f0f0214e44fe868321a201d45c0923516d243ac5be80f92466180a875cb690b721dfc3c089fd01721df45ca88cb0f522e643bd8b91014e2b9434c921b247e22ec7598aaf1a7a360c8f7895723d6238c2a79101067a20a4875523f816602c41be923d823a056290dc6990f522e643b280950126025c07080f723ce3acc6748a312436))) (q (q (ReplayFast.packedGroup 6 0x37ca496c321024a0e341bb48ef824a0e4c67c4109803e0422461c367171a207c42188c291d70c846ad8f8d003e4862461c06f17391ea601081848e83190428940db841a1eca061c6a31d623f6a037cdb51732029c5c480c316fa036c351806f174224a43a08b75119e238c5628dc116e101be0538b891b6a2e640618b7d00de2e0435180b701623f6c7a08d43158a130432c8fd5118614321d6ca711e3101be06d806f1a122e62037c0db00de030c5be80a717121a8c1b38b8d00ea02dc05883ad158a3f546e088bb11d603842f5848f1d6a2de428987b30c820d643d448eb86fa0d9c5c680b301620d7c11f8b6d070a3bec5b443ad80de029c5c48075012a024c04b900f11dd036e06d8db5075922f60898206875b0df404b8095012633a40618b7d014e2e2435180b7016602c45cc838316d234a41d68ac51faa2b7475a8b790c822e042d88eef12ae03842478159125a14321d6c0a71712030c5be86a313f223ac5ba83db1d99036e06d83a59b6a2e6206dc097012a024c67480db16ea0db646790e681b7030c5be80a717121a8c7e680a7171201bc0618b7d0d460d9c5c680950126025c46488cb119a22ec5d08b9521a22abc6c188eb07b6107c1e882a91e4a3262037c0db012e0254049836d17320c8467483a516d2030c46e806f00da0ebc467840d21ce02d405980b100da0df41968459021e380a1d2cf3f01862df40538b890d460e0c07688bb1d662abc4528ed686df233c1f091b286db0cb4190836f014e2e240618b7d0d460d9c5c68075012a024c04b8ce91eaa0db45b480ed0f66123c89f836f16da0db45b480c316fa025c04a809319d20c541d68d1686db030c46e806d021e02d405980b100de0eac0ac836d0652103422c436f81862df40538b890d4601b405a80b30162025404980970c9e33a408783a507520a14141822111c62b144ec836f062a03b41a783ad87c2036a1b7cb6906de05621d2c8cf01b70ca45ba40c386ce2e3406d8b9907320e9406183ad0c063c042ff43ad8b92172c4fe83a91e450e9606d8b9901860eb404b80950126030c06d8b990c9e33a40368109004234941d2464f86ce2e3405a80b10c9d0e9603a806d06662d2c08440db8126025404b80a717120e945b480db19d23b245578d83201e43442e38075117a0e945b48097012a024c06d8ce91d922abc6c180c311ca18741ed8ecb16e925563778e16874b030c1d38367171a0e940618955046627f407c80b3016248f24aac0c3072e030c05a80b10509231608283a306bd036e1b38b8d118a036c4aa495387160d6a462c3a500ea23142f68f64918b0d9c5c680c3047e01d43d943a581860d9c5c6807500da008425685c9074a181c65085fd0c0618dc6ac8108874b0d9c5c684ad018601d46ac8367171a12b42e483a50c0617f401080db172201b4084864d1f0d0e961b38b8d095a036c0618075118a1ecc7df864d16d23e941d2895315890e963468fdb13f223ac5d08b7507b624a41d248c59336036e06180db04be01d471740db81b6030c04b88c50b92172c2e289fd09d24182462cba11192030c04a8093012e3d244628ce91de62dd430e8a6b1cea2b145cc8b6912a7370476448c586ce2e3477a84ad1b49193e11f8edc8c3b0f8447243ad8c9e0eb446240db81860d9c5c68075012a024c04b8fd11f4612cc30e8b990c9a1ecc6d284d916d208841198ce91f2627f476485cb155e374c6788b75066222da061c367171a029c5c48075012a024c04b807116da3f3c5c88db517321fa45bc89530c3a137c708864d098213645c08b9516d214e44658cdb155e2ab46c1872f11c6030c346869321a21a2406d88b69f9f0d9c5c687df0fc22e647e88b789f8b24948764fc3841e09127bac64d0bfd3d3615488169e8b095c1b94e71803e043a45ec8cf1e991d061f683a486cf0d9c45e8b911f862e443a0864b1e891d067ba8ba117223f647df8fc517310d9e5be8741117a2e447a28f7517420d9c7ec47419eea2e843a089231eea2e843c780b7016a227c4328e709f6f007c7db4fc99242384a771cb810b6213040538b89012a024c04b8b8109da183c24284831dc53ede1068d5a9f3b17442e789fc917b22f45cc92371f3922f67ba8ba1124622f27d8c4251d153e7603a8f751c5e2e82783c3f31e0d3b2e05a80b307223b2a7bacf750e832e6405a80b10fca1f5c3a04ec187123b027bac9391eea2de46c68f9c9f5b00840844f759eea2df47b9c64b1ee53dd67ba8d2317393dd67ba80a717121a8c49c8395119202d4059846108c6103c1ed8fa79eee24027bac0b7016a214c49c889e9eb71a8c7ed4f4980ea22da7a0c6eb0b621a8c30790291fb53cd62a8854b0e75165e37785969e4f08341224f258baa174c4fe4f23816a02c4142820d05053c2e1428283041a091a781c48309d53c0603a85ed095a3f2277fc6e11a5623fa779c0751e413ade2dc86f31d71029e49e80a68737007c0c240a7814e2df41cd86470c8a3adc5cc4ee792063b860e486109d8310647ff40a7814e489c32a8b990ca63ade5bc8eb5816a02c47e74ead8d5a239a6d7c6ab092e178a694c0b3016201b40b18161019a043a67cc375218a0de245ec0b7016a33e2053cd29174224f405388bd17322dc675688ba917b34a445e40a7927a34a45d080a70dc2395a2fbc797093d029e556872f155e) (ReplayFast.packedGroup 6 0xb4c16883629fc31a8c7ef4a638f0a1e1c5314015910a00527ecc06d003a45da7e8c06d1492210c8004b9d80da0ddc3e88b9d0f9d3f3e0f090469f9301ec1234fbf80da1b1c365807c9f4b3e8c63988cd18913e8e46488d3188d3e7e40d881505e60aaa530c06d0036006400e8a609f3b01b44219001146d3e4e03684b323621ebc3d98b4f0aca0b4403e4f878b0e120c29b4f85804614c41564f7b80da14b403e86bb02ea1a127bcc12906f53dae119907e9ecb00840964f6391022462675c1d719d522463ae88910eb53d8627385a322d13d5634c8fda9e931f5c5f34f3f89b6189a792c85517d13c8e0fd87609e370c442314f0380da226444b83110b5239ac6a088f89e031a8c3758f4b0b6223245698ad115ae3f5456e8d8314be255c777860f1fb6239c57c849b033613344168f6a9df715fc8af4ef591923dea779c02717b13b8e036874903f239a444e4ed784b63a2a769cf6d0e693b3613387ce9d97291c56889069d83232c7bc8fde9c2316340534e09859e0f42701cd3513fe240c47f866f05ca15dc7534ddf872a0dca6dcc5570a71356637187309aa316c46a1cb2111c534a634586830352061267ac0770dbd33ae06a8184857301b400c82b8998340ac60f8699187932b62b086de9943096c1b9487d886a21f243dc71b10f6244243ec87d122532564388aa580da006c00e801915492e8628785110ab612f25cec1dd19a92e6602982849723014c1414b8d85ee025a5c4c12b0c51025e0368096970320844328c3496fb01b438e909500360064022804306f519de46d867680b30ccc02c44798b6611e25a3c3831981018e199806290771e2441d46d9865a2d1a36ac6d500f21b6233bc5b30ced27ce1f489f296f303b4832405984d60162333c8d50ccd14fe016853e949f00fc5274479862e11e25bac8cf1b712dc6016914696db233c8f1406391f6018a5b4c8d121f5093e01e824e9077148c41d4b29862e45b20a2c64d02892c360558f9e95cb172484c4a6b96264512533c8cf202906ee42281ba948317147f6406991b601a24fec46f218511de23b90d8932f235c896461d919e1872497c86f22791bde46986f691871e1c83e48c18f16485241fc391219d190e23486428dcf0ca43734209856e08223e3c77f217510f6177883e874b161c78143a1841e2c321ccc48f0a110d9e28785810a2502de036801b0032007453340b59c9e02ca018c0d5006102ce0368019003a006c59b40b197a6097c63140a780da33aa04bc01b1fd502566148c73040e30e203ac2430f6901c64cb8a3a80df0fcc47a406d874a01b45be88c3074101b603a8b6d1ab2029c5c486a300de2abc6c1806d00e1024e1108e4a80e3025c04a8093016633a44fc8b75016a02c41c88ecb050a0f6c1108a6a80db029c5c486a3012e025404980b319d201bc5578d8313f22dd4556872f1a7a01c403685d911ba1b7c6508b79016e02d4058837d07063b341418b6907b6097c69488e70c8222947718c950bc501be037881f014e2e2435185d906ce32845bc8097012a024c0598ce9165202dc05a8ae511760df41c18b691a5219045c085b11142226c494885317423c6446486eb15a643047ea83390bc901d61cc8b9d014e2e24037881f07422df435180b304d60d9c5c680750f621ebc7aa848f087a2abc69e8f850bc510f604b8095012602cc8788ce8874332845bc8367171a01d47064399816e02d44618f6281670d9c5c680b304721f1a059c0b319422de41b38b8d13fa129c5c840b387322e641d0843d16da0e145b4837d016602c408e8a408f8f0d9c7088b8c887b0e841be8367171a02d40588cac87330e841be8367171a32845bc807507323d845c0892f173a01bc769881f14621ec43978239087a0d9c5c68ca116f23f445be83a106fa3d845c085b1014e2e2403a88c1125e24947608b9d22b22e846f186a3022629c4327c9030c33103c6b843a186ce2e346508b79014e2e2403a86191fa224bc1d08b7d173a3d845c08ed30b6228c469a872f16e2183c32784c10f9a230442989250f8d193e1b38b8d19422de430c83a11ec22e044978b9d1da628c43978fd116fa2dc48ac811300ea01bc40f87b10472193c04a826919e92dc61b38b8d19422de430c8075125e2e74037881f0f6208e41d08f6117020e6421e48bd871210941b94619973232845bc8367171a029c30c8b8116e22e846a18b910966129c5be88bd0cb63bd42d889fd073e22ec11c8e091dad2dc65cc8367171a01d45b886191702377c7e48b9d1aa23b4a6efc367171a32845bc84b3014e01b40388ddf0dbd22f65cc8b7d1702029c5c480b30162350c45d865b155a0e7c07b872f117a056230cc367171a32845bc80750c32129c77a88b706ce2e3403a8f9d0472380a30ccca116f201d405b80b10c313b76070835c8c33144c286861909ae3d92769c06f103e32845bc8367171a01d43d78ed309662df276bc367171a01d43d9916506bd3b4e1b38b8d014e2e2403a806f0d46207c6a289569d6b007c11c8d5a9ceb0cbc45b4ca19186328449c8ed29c2301d4701c8c30f61369620191a89acf1b9434987309ab3230c78d8b9c9a4b34f44ab4ca19d6a2e625cac20d0fa12e461b38b8d00ea2dc646187ae887b029c5c480950126025c37086e321a23c9421e4b4b865210bc1b94a6b9ace239a4cdc6151a16)) (q (ReplayFast.packedGroup 6 0x34c215ac23106b50a963e790e30fa1009625a801784721ed2009c2b5155e360c2e282a51876358c61c801717ea22e42e585c9004a171c61688b511620f1c10a820d0026095c5e3805917be0e241ad908b07b60ffc8118fa91861004e2e285cb0b9200942e38c2d002e2fd46b18c39054a30ec15a8aad1a6a0f1c10688db116a35cc48183fd185e1b845ef893d07120d6c1af80130bde17cc84343c7856a2ab469a85c5054a30ec6b18c390b8e30b400b8bf511b622e42e585c9004a22d41e3840f0842108c6b98903003630bc37085a3127a0ff45ef83891536192479143fd955e360c1f083170cce27e21e3caaf1b0630ec1b98e8b07122f1c5ef83e1062e27e402c8666856b22ec2e288b511620df415a90eb1b8e2e7461942b58b8a0df42e585c9004a22d41b9837504ae2f1c1c0838517be2eb40828e9c854b171445890eb1b8e38bc61941a3854a006a00bc5c50b8e30b45bf8b45160622c486c8aaf155a360c5228d35056a30c400b8c3b11a6068c1ed83fd081e0f1c4808dbf1206380442986f918722394473881f0aa21a7c40b8c351052216c64b43fda1b22abc5228aad1a6a171415a8c31002e30ec0d183db0b8e30b44698d830b96172401288b5116217b41fe81a718723df41ec45ed8b8a0ad461885c70b96172401288b50bda0f640c381d7160208341bd4b01916232922f6c8b11601068e2e28c3b0b96172401285c7116a22c40d185ed07a22c06107829d1f5117b661688d3081e24044298b0107ae07640c341a38b8a171c6168c3b11a6172c2e48025116a22c403b85ed081e240448188530dc22d4c7df8b0107ae07640d18b43211f10ac00d4b438b4624f43af4b018552085461a920921f517b62e285c7185a234c2e585c9004a22d445883d107a6404c15182a9041e06a40b981a3186a006c5808c39168630bc2f68591211d2c064218b008bdb168c2f6508f8dc2163447f87d510aa30ca2f6c8b10eb617b43d94b43916a16bc3499192802f171415a8c3121b22abc52285cb0b9200942e38c2d116a16bc00b913d211e01f421783d107a60a8c1548165035205cc61a912d0036235c61c887112321b843868b430ce144f621783db0b8a0ad4618801721b22abc6c185cb0b9200942e38c2d116a22c489e83fd034e30e41ec88cd1efb23941078f7ca27b009470a807d21db08dc3d840178b8a172c2e480250b8e22d4458807900f63ea4106820f085e0dec00b83d8a11f01dc14e83d107ae10cc0c34b8187e20fbc03e4b0191621ed425a85f111ee0ff41fd807c9123146464b42b58b8a2e0461d85c7185a234c87690d9155a34d45578a891b062dfc5a28b030b9622d44588e011872408c1ed8b0107ae0f440ec840f030e45ac4808dbf1206062c42986e116a61be44488c350ed220847ef885b0d3a19944b9880b056a3b52448c5c51162205c44886450fc63022811c8d31e0a239461a881f102e218c8474e018b8a30ec2e38c2d11a6172c2e48025116a22c48588c2f213635cc47f840f10a60f441ec8ef707fa30d40c3885503ae3fec6194b818b8a2e0461c891d225a38041fd8e80970343b486c8aaf1b0617142e585c9004a171c61688cd116a44f443888731702006c4728433204544f661688b5116244f461a8817106a337440f85370b12403c4888927185d44f6782882107b6403c1eb83d1185e0764218892723e2006a876d0d9155e2a246c185c50b96172401285c7185a0a1c15182a9186a235c3b490ed187644f461c8821201e20146178853124e244c48884330e1a006a89ec5c521da30ec2e585c9004a0a74740912d923a01ba876c5c50b96172401282a9186a085486c8aad1a6a2abc54488b121da214c42a90fb8f9e30ca876c8fb0b8a172c2e48025055230d43b485c7185a235c143880511fe20845a98c39216324c48584dc78b8a43ac61985cb0b920094458820d04b22f1c3f287e91862371c60450d9a1b222ea875c5c50b96172401288b10fba1f7c3eb8c09178e30c4873c2331b8d43661be85c50b96172401288b521b22f7c1c08bc704ae439a86cc37d0b8a172c2e48025116a4364873c41906e543661be820d1bdd3a9e4808dbf1d4d34c63318b3f1a61433e8678bcd0fbe315a867c7d7218b1f945e750c398ba1f945ea406d80da461a85dc06d241942e60369212a16301b48aa509980da483a576c06d15d9004e0368012949301b4524503f80da40fa6c8c06d1b21425603690b0907b01b441e4a3780da28da063c06d018d3fe60368ff893a701b44e94fa980da3ea23c9c06d0f253dc60368f709def01b477b4eab80da3aaa00dc06d003500660368018803b01b400e507f80da4252740c06d1d0138560368e149fe301b47f84e6b80da39aa64fc06d193d39a60368e68957701b455d4e0180da38026d0c06d1b41361e0368d869ac701b46b14d4d80da35326a0c06d1a81338e0368ce2994701b46514cdf80da337a652c06d19490156036805480af01b402b4cd580da335203ec06d00f941f615e83ea96030f5c1e881d9160141be2d89153117541b643684dd0fa5419603680970032007400d80470fa5418603686c10d7a01f27f6c38d1fd9411e1678246a0570e5c886502985a20d826f2c06d003a37927f2c06d0e2e1c647f2501580da08fc4eb87b30ac64832808cd2b23ed3ffe03692109fdb01b40098ab29fd7) (ReplayFast.packedGroup 6 0x98c00d531d927a340298dc29d00f94c6615483d8a62f0c8c1f6927aa62b0d840aa835aa6271a8c612531183024c3e3828686a52b4a5400d530d8b8e4b4c2ff530b84ce0dca984d2e924313c5e2e392d324a63c5c0509286a60f4b9c6115305918630e2973d2e718c94c0e6f188e6a603420c72b52ff82420ae258ccb19116d4bf6190910d11d53ef63708fbc81ab035402152fb804e2fe26b6c5cd1ad94be66018bf90d462fca97bc1df25ed087e162821ea4df49bc63852f783ae1a1a8bfd17f1855070629981c0a5eb0c0c16a52f397f21bac5fa49538642254a978cb8d06f14bbe0e2816e852b0f0c1df82dd05294b6646792d8a5db34645794b3b87222cea4bac1a712e94bae6118c1b1d72301a57ec1b115f92cde86e8b86918730bc3518c1a816702cc4618b36a5d3033402152e78d463132972c81505e6206a971c25b05f54b8661c8c2917da367c5dd417f82fe0262926c32d24994b7e11d835aa5bb18745f152db83ea420296cc3e107854b5e1be83789d3318ac0668e98a5ab1e2c0d18816a5a305d40bf92d100f94b4e34192cb0d114b468ad8098a59f30e46328eb9182d4b361ba83730086098415c52cb83b64a1a75fcd351d7d4b26133837a8973347c25c85610d054b1e185889ca38710ac19491c2a58b0a8440d52b786464ada961cc0113f22faa0c2c5d3004214d40c252c18d7601f295fcc290b6230e295ec325064e3a62221c38b1c71110622084430ec14a0e1909282a5770e3471c52ab86424aaa95ccb0106b9486e17c921a830b0614345529986224a620c2c1a903b2061295bcfff06c14ad60ec80990baa1a127b3c5d51ecd27be18b89eea567155423e84b6a56346d457552af804e301268dcd1b15ed4ab631892a89e4b3c945f352ab87122ba2954c62912364a9e15c812909c2011a952c76917fd4a8e23d84e8a54331ac42a8c64a53f2b44481529d8642394294dc5d30baa027294cc93311394a5e94b88d511a22ffa94bcc0511b231b2943c0cf250d4a56151821ea51f49cc94752939bc62354601529185f20bc440b528fa4fa31ca946c93d11394a2e03190a6a5130cac9418107046a01f2943c1a50309388e18b8e22a50b0cac45b528396024a061c4835aa4ff2fd42d88bf2a4cf499c610527d91922344635527b873e2aca8e4d1c918d149e662c885518ad49de6398c390dd6314a934d269186149d662686eb18653d3e7a78c590ede315a938d271187549ce46488cb18d949c662a8af1185549be61b86eb18a149b618682d4a4d7095c10f52698dd6312a933c6a3189549961ad83610746042a931c55b096d498603e852d1d55497e0ee81d707b1497603c807b08193c8e49e8f228e8b174c3a2520f8036483a8f6c93d23d9496e2ad85610ec5496618392578842118292acca3080a1b1435c8aa90832060422d845f072607f2929c5c715ce3c5c3444a6f8c060384537525192ae178c2d98c2c9b8f01f45808dc6a49f15845804e538b56394a921c31f140148f643a8918a39b22cc1af516984760d8a20bc09113f6105a87dc105239943d63bd87cea0ff059c87a4f5189be1f4a6aec77b01692c66196832b16312df63bd8f92921b076c19483d91f9e0b14156490b9216013e38e871b1aba2434484804f16fa22cc059404f8e3a1c6c7a88267009e22cc195923d0fa9013e133837b009e18944614f51865a00641338f789abb21ac7a8490ba0fe242c6ae507f803e47c483f8435086e45aa83fd1f1065a24643e58f789217242c48c8f6321f63fec91e862f20fe22d4022837a921710d421b890b22d245ac832809d0f0a490c1b887d493df0f8430e89ef077d493619580989b7b049431e862d1b7a244421b8cd4993726640b64407993623d42038d90a49704941c98378997321cc65c52498c663cfa923c4d9191549061cb9240a48b0c1c13d5243803a138483f5241886e48fe0908378a47b139402350fb825643ea027c04f06f63de487d9147245e010a027c437009d056e1cb8b6102b53fc62738ff1085610b48325211a41a484291bcb8d0fa131e63bd8c78a46b1e1c3ea886d10de006a919c12b08460dea8d9c4e7084610848d9522f89ca1f52915c3911b7d48a612f83912449489e6898129228d48965ce8cd0a4370bac44e5215835607f2909c515091948460f0859105f2483e00c801d153948362c881e105f2006a8f8c1290ba218ba8f1c423014e0c841c4842105720dda8d9c01b22d521e643c887705714656436886f0571461e4dd896aa2ef21ac4948916a2db0c841c58ffca2d713942738019008d45a61328787003621fc82d516586420e2c6df515f84ce274c3175155880207f28a9c321071632828a8c07d096a17f28a3c7870f0a010a6adcd5b021601dc12251459b06403a89fc7cf04ce02d289ec58109d144b611c835ea1f721fc44082b8a1d72d840b0507fa0fe173c31750e3885e24627bdc7051ef54366184889a9bd337a439b50878b623be2811c819102a08741554b1590b62c527bec3931b5138067f4891310e20ae26e3c10106b936fe12f83769687194c190892d024a44346708e37014d19d634c8674960310041ff807c953716cc3478eb294af171c74d868302f614b403e46f991b2235c5fb46679536095c02245f384be109452b8e8b024222cc6458cdf1bed17be11987b28bdb1b2c73443c79b06)))) (q (q (q (ReplayFast.packedGroup 6 0x8da94ec54127114a4e1c4929ca25b0c948964f8581463e128c0c541230106ee3bd81baa42323ec949490f921e484283cc62320f12c7623e8b1c80db0b4c036543f862e1a8c4678b2113f12e661d38b988ddb16c476187310e761bb40f5543d9072432aa1dc6eb200d4d564189354a87302f414a54298f5e50a43d8514d8efa4532a1bc8a120aa16b2a1ac34b28674f044ea514da29a210c51b40d78b9a18a43be8831116e1ec406b8211267550c61488ede9e1b16f47865099847242621ccc4c1073150be2b087aea1df27e46fd8ec4970b43bc5c2542d899637125c2c77d10621ebc3d892b3170922fe49b88bea1df1df441887af0f624acc11e82331f3d072e26485b113b22b74514834f2656184c3b8877301ce072c877542b84723312a14d2b3284f4b941d0881a8cab24ec32a542589821654284542393aa3d7aa10c2cf00f9042e4298f18819f033c0d2810a997b0c544568cbd06b9507e2b2855d114150760138bfca83746242f14feb85a23faca0bd41706b550661038bc6a82f03440855415957e23a29fdd3fb17753ad61928eb494cb00645324db1924a395a4d2c37f1349195632a8db0a82728b45155411841a01128b9d173178d4b3619091e32599503e7928beea81b304c42a8c18a81749e462f5409984a21546154ff985920b3c22f46bf8b8e1afc7fc514d909a1b0c47842d5847a0b526a8c6a31aa1213e8a68c36846f213c11b87b4a80f162c29c5405847e110aa01c1a700f9500609582b8a7ff05d43434acf8a662b3a9f3d3e712294ff61ce823106c54ae61ce92b8995714b465549ef919e27ba9fdcc2918723b145f653f990e6109c48b4c7f8baa31fa9aac77d26a94fde230845d062210329f9c86510624fca9b6c8cf26d93fb61908feca7eb3a6c8cc81d9250d4fce3be9291102e0e843da53718a664fcc9b88c8e94af14cc52b53f39cd24d529f8c437086a330c6f253c191b24f029f7c9291cad4fb643991f4a7d70e045994a6580360074532534f8cfa4d3a9f4d31318d54f9e439843715494f960fc875ea7c70e9c23041c18f1214d40e0535f80ee4d7a9f0c86523e92b862e98ae0a7bf047c02153dda5a646624b2c96514114f6e5ec8383174d42fe46a90bea7b319342fe53d7915a17927bac5c71ee94f56081916ea57b17349ea4a57959e295a922c64121f6491425292bca48b43ec911924f24f5295612a92448d6301ac52a86b0a7ab174c2ea8666835706ac0d6835ca7a7092c08993d1872210641bc53cf818203ca9e6cd8326054f2e1f68e04a447193491153c998562d1c5de53c780fa08ec9415243a15e490c4a053c5865e0f5a9e1c5830acd455e0f0915685e30bc41e953c1862e2802771c30b10d23b8a9dfc41908bd49661c89258a77b372c8cc53bb9096101447c460b803a182a9dccb810836117a9dbc01f021509ee1ce823b04f5401e4689006a763103c9d84b3b87221b667a286d916754ed65fc831717c54ece05780ab0e754ec66a083911c913d161958f44a71f2e049c7433f867e179a9c8d3a727214ebe189839d127a2c0422d53ad86420dca9d5c6a710563f6a77ec5eb0bc603bc77e53a987ea08ec191835aa74f20b41f19024a74b027429c53a3898a3b529d0c78b26aa4b5600d886925a94e7e49e8d68a73b0e9c0fd8462a7371e2429a8acea73314b49cbc1b300f94956651831124a94e560c0884126c53bde3c5832f1ded31fe1988c7e950f01ac4a28a271906166c5434a57a0c2295a7ecc0191fb14e4e2d38566a723299c881538f87a60f440bd938a9c77288471d413b822604ea9c6c3890642136c26b91e30db24b32570c78915c14e2e150807c9d5b0fa47564fc385863f0a880c6ad2202239a9c4c5752301453e8a7846f099e147c304ca19141915e62bc860908e2133a9c3c93d270b07ec72953838b5618e43ac53818ffe20329bfc6b522854d6e194841926b54df68f18374a6f72ff442a8bfea6f303fc8cc53778482328c47b5375951a2b5263bc64d18ed4dce08e804298ef171c63b537183521a2a9b7c77d1f314d7e2e3810726bd4db61f0831707794dae1c0838517494da637e8906a6cf0fbc16383d0a6cb2e04702c3291c094d8e8308e9a99871c5c6615361982e132461c508f885a423a6bfcd7f12014d7e8308602a6bb174c342868302f614a403e4c7f830631fc42083d30d16418496081b50aae1b7a9adc28707a14d16561934504854d661cf8dc69bcb00646f24f1590d23c52960c6b725814d5e31e8f229c13382412153558a66219c40a53539b960f62997c41b265d4d462fe8603020a197a9a5d1f126954d3e420906092e3088c18c824d12e14d36297801c99eb01ec67a534ba68618ba6ddcdbb07ae0bc41565349a37e01f29a3ccb514d511062d18440a68b0b3c1ea53438efe1e0402153418ba600740c0868aa3d347a403e533f9256395a99ec75308bd4cee02380430c594ce61888b8105a90b16162881aa66f2e041ea53358cfa41841948840a6274c4c627533387a20b9c22d5331853201f2997c30b08bd4b8e18492e2a65b0c4c1c88458a5eb0fbc14c92f4a65716c475c53298b06164444e41c18ba601940e092e500394c9e13082faa00b0cbc80253258d120f2c40d5319865e4c62991cbcf10aa2f42990c5b116d14b1e4398929258d4b5e021804525ad4c7e3c18f2084c7) (ReplayFast.packedGroup 6 0x171c694843520c934a638980a309ce47c4694534d90fe4bc44358c930e26171c3418d1f27e921fe978871310fd201e4518806a5e321ac9788f369233028448c52f18e321c5c4359065291a13a4a4552dda5ba2fe243fcf6321c610bc194887f272a0f3a78fc1f11e3d4b266348c5b104231ba942c7e30fca2f0a7e2c25d21e93d7612e87d2923324640ec8db90d16120c63a4cd390d6334a6efc435259134a6694934d28f24e926d8c7170e320072688c019003a0102661c0f90c0124964928cc31a223f144598f5d124a00642138913171a377a688cf5d124a171c6d887171a2224442c58d289f8b3f142e392849f8b2cac7ae85c71b621c5c04e852f1a2234a26d8cfc51eba24946d88425072a1c4c4898d9725e13d7649287191eb9524e2749474a92351cc24194749ab7356c574548f90d64192a46c2670f0a1f3a7b1c4311ec5522e13387d2a6eb4dd44065489813e026419893f09d1b3a3400d4f7791923ddc47f44bf8ac212faa43c2c1055952162c685910f994fc69f883d8a9070bb417487cea9030bbc17987cea8ff0a8441b8816a8fb51d40538cd50f9d51ee02280470fa151e62c585871e5d48de05180a10ba64d3434140b3808e48dc0595477984230c462f92690a2d51d63e88b8d0f9951ce2c585870f9951c63e7858f0fa151be5c0845ca81b5034608546d8ede2012a35d0271c293e9e4648fa6a8d30b4412354678046446a78ac8310efa3c52181c303277151963be82a1107a206aa31c0310d095186a2f87af0ab201f26bfc8c91afd517e3d982d10f5d31fe8bc818118fe4c6404c5179813e02848bc545d84820d82a2dc42f122951663bf8f98a89703b41a7540986161084a254c97a812308a58bcb1716b22e4c64b5457961e2d445c58c9687530ea468354558612096c1414e758f0239d2178c2f107ad514e4108be8a7d3239c81293e91042499aa28ce150f5d36e63458db90d093286194842b1941513e39c8de7200d51363628ca31b2208f43d84e3d824a38f2a25c46108b606b40fe4cfd99fa239a8c4d1891d8551262bc8dc4a53714cc94d8688a88f190c3d249c58b622712655ccab00f940064229000a88b01dc1208ca4953b3d9c54e5049908a412285cc3231ffe42e41ae8241020201f21e7c09705720ca41e753f190820ab29bbc32906e525960288965093d4d060f487349ea73d4c59551798a6a4d0284ac90311fe103c4298ef69b2b233c46a8c7296f31efc30749c18d4634f46c1923915e1141e42187b11fa24dda14fc77d053d094669e8d83148e365465e41cb8a0e36d46138c631802072c38287011bca09443b3876f18b631a4136c93d061620c4434889884a31c0c63888d5062e30dc631884f15162b148bc870318e21c143808de50dc231bc1f085b1217e28fc9958c15062e235450089d515a229dc16b8b5b172e2c6c49e830b0b5628f4450885310d2207c4838c6911d2201420986ab0d5a0a2c148896f12d6440c4e0898b099a2de43e1834f04da094249dc93b1b19231e1d488c69c7f24dc5c2c5ab1c7d0e3e44f838f11312a9e6fd88e293bb006400e89dc952f006400e801b152d277600d8aa68ddb16ec2658ef88a0f36d463181cb0dda1d9c62d876f18d21d946138333127a20c428389dd1a922e1461b8bb91a8a367a283cc6918b620c449e8c010cc6425463783e1062e309c1998b85177203b468b834b069e2f4c1be822106261edc14288a10a0e015a376c1cb1b6a4fc462d8d391b6a1bb46375443861a08f45cc46ed9b6a309c6008317186e16c44678a0113aa28c41f093f118b6072c199893d0dda20c4a21809381da367c049834ea8872ee45c2d38517091bb66da8c2718020c5c61b85b1119e28a45698a01157e318c5ad8b97163631a43768c7107c2233c4728ead241200cc414882722051bb60e5893d1b6a1bb29f8c1cb1b6a30048bc93f0a8832a344e853f1862e318c63788cf07c2309c61b85b114022754518893d0fb230549c28bb901da367c3d0834ea667194c0f9875ca0a312c403e49a38ca616ac82846eda7e224520e5cdb5184e30046318c372666338c3b38c5b0ede31a44188c5116b62c6c63786a307c21dcc3b8876711460c5c2d888e721de2b145648fd514be2bc49fc9197091e25043db89a31406088437685470396127a999cdb5184e4ccc6004e0b8b4e382a9fcc0ef0d4a17929b8c0ef0bc94cce6288c370b6250fc8bc8c6e831f16cc0c7496990b625a2910c72b00c524360f0890c8ceb16cc33a4f79865a3de21fbc3f724413a264988d151cd6384a69cc9351a723a246a04635a1ba18d20c7c02b031d2a1e86e8a869c07234c701510f91ae443a02cc8fb00b134ce2668d32a59b0e2496652ad88364cca6ddc3231b754aa62e292a89dc71714956490d813e24323a5c74b1dc54ce638b9370a56b01ec99c4f178bf63c5a94ac1e12569442e19792949ae7234c6b94b43871a2d0a0adc15b02b919d646686749ab31a3c6ac4f03927a3c0a1b7c31706dd1e4e3c9910aa7ab19249ea52458b8a491213dc30d04f525c63b98970a69722c49a5529990964a6296cc31725b106160c287449c47233c7114f2f8f0e3cba924c5c52491448631e91209b7b1c246de4f6b8f023daa719c3811c6548861909220a12b24d484a49d384ce274a7b8c78b1ee14eee49993baa71324a49fc42378f02)) (q (ReplayFast.packedGroup 6 0x50c1d3805302be4cfc82e80f703e239549ec8a5526764ef49f193bd27b2050c82e81f100a60e9c0af81052402390400e8ba0a7c7261c287855b152e01f29dec14320ba014c1d3815f01ee4f640f88a55277a011a99dc62d09ae4cea9ecc14300a60e9c0af80f7074e014c18985a105062e64288820d09aa011272ac0532126014c1d3814320ba07c452a8e550e424ef49ec4a558462295400d53d980a60e9c0a1815f01ee011449647218e42034439353bd907e00729bcc5650dad4cfe1d38101261b07dc827427b84f601f2932c5b30b6230b20a3c231064a100c93241438242051c1d3805302864cfc9ca82b909aa04749864143828e0e9c02980f70202050c9de92e926f2143c26a945505714ef6011930ca6f34ba42518b0100fa0c349bc4e4184ba39029d2c4dd264f16742864147828e0e9c029831317324de45808231023a010c25180530b4e4c9c286537985060dc422c535f8146027c1838283014e116299fc3a700a6413c288850f03ee156c8b4cb0122d201f2993c3a700a60c4c141832119c2047412d82b909aa4c36021823104ae0a02969c77b0f5d16162c285910ec114fe29f85e6a59b30041b78bea89434bbc25052418526202a900c77b28e927764ee8c26a3070b34169845ea1b309043d850d382de0a52381c23d194903460688703267d42f6413882912d5420e0f893e2a0530a441de4fe5890613a27b3ca2d0c253d4e0c08db89e53211c44d4edd891e17aa763cc6513f22f9a70ccec71c321eba6efc16f04020f0a068c0d127dd36c61c483211db935164b5877521a534764a089471daa267414583dd1a2305bc1e14ce990d6438a671c1190c25337e62687d7189501ce03987c299871e1c5744cbb85860ab21d1c23f07460d6a552c321154931de63c825f2476490466f4aa582423ca2530c03f007648045a249dd982a126462d471997e21f8c5fd47178efa3512305cca5047a01f21e7c8d90ed23be2068cdb50e321c5c9f6801b1b62006430580d113ba3f946718aa5079e2984966842519d24b5c6a94b2580763e82492c6a30b622abc5568ab71b8234f43978a5f1f963bbc28b9159218e1cc439a856d12492bf60de8fa09503116c2308b8116020b4c0d6840c924b06f40988b0c8e27308c3eb8c20891731343ee8c0c886b21d48c14431a17a2f3217dd2a32235035e6268c1f181a4cac61740d181ae0344381892726fd03469f080d0827f04fc5b3414d88be053422d42c78592226a068c0d127dd0a5e2d0889a84ab1f5c5f241858fae3b245d94157855a1b9a068c1570e2e1c6400c80d1030a418418280d7096621cc21a8f5304ce1f4c17d84fb058e226a0c2c0d11342035c25787170e32055c00c887324a606140bc807d060a24a444f8505261903460ab80d104aa0c9c9bc80ff20c240a4218425582ae034438b8719003221cc12a86c120c2385418289291131095606b88730042007c2e38185233203f49698e150a721edc03d85a721b2090a068c7170e32055c00c887301ae171c06886c120c20c144948427113201b422f8cc3210503460ab87170e3200648cc80cd01a2377c7a941858042035c7b385390b4e156496341578e321c5c06b8925030a12cc25281571fca025c00d8a65008e1f5c68e80b682af035c0c284a502ae21cc04d825501ae129404d87130b8e488c540418582ae1c6438b80d726be0a5c6d880970036011c6888d1d0a1a169c03e8cbb030910c612087b6830b171c0c28f98852f055c9af871901ae31dc0fe829720c20c14494842707fe117a14bc1572332035c63b87131b2e171c14b92d31f320694245809a852f10c4191837506f60d5c17783d082af1c6438b80d7124a055c25993ed1fca29943eb948f016d09568308305052e2bf2117c30504aa08bc13e4afd886a4c9a540cd97034b10d4130832b06f5055e38c87170dc2035c49285c702ae3f946d8860b003633a40238d110a1e143432685950b4e2a0429c8ec9156e297c398868d0d122c940d2919882af21cc2e38afd0d8241841828929084e2264036845b08be420c0ab814d0c014e561cb805328a92bf606b8b25233224a4185842715f94d360298986a05301b48144cc38c9a330a99cc23d04f94bc63bd945ea0bb0e9c82e504d8b8e4f64826519b8472466a404c287100d12e625c8bfc900f201c4044ce58c8633948c052ef8a9a151c39852d198d61da462e51f180aa1432592c5c70bfa2c948cc42e785ce0e823a2c7450d061a1429681751cd24b428c1cc1122931f8c62b50ed84824522826c5c7277a1a12376c7710dd93d8e97783c29e530e341ba4d298c92460a65dc241108e1eda649c87121c5323e186904c952f0c3c11d82849233165479440d781ae4fba43fc78121d921d63eb87dd181d035e3818717124a1c6448c80d70e061c5c38c887f10e9295e3eb8c5c9233379443fc87312520c2c1c74875816e1f7454b478d861e0a14168889a89732f9c1f08c64830b1c6438b8db100361e3206bd2f10e2621fc91e8919030a12e452b93f30bea035a25cd2f110fe1e0c2e393390e2648f448c818510ea12e464786c11cd24a4421b9064991f4fd491e4a57a47a1e0c2e38c8f0d0a0764a3e491990ea1e0c3898f6314ae32ec832487fa5e21c4c2e3887f0ef621ac6498e35123251f243fd2f110d6324c21b92f110fe21ac649934d0d7a) (ReplayFast.packedGroup 6 0x1b9477a54fd87a64d9c0d4807c81fb03f404c54fb97020f4aa7cc11d06e90f261e48f54a9ef1dec73687b10ac642eaa7ac1ab03f932462d991e70bc636bc07580e5192135962e98d64a78b0aa49e254f390be104448051918d26464480753e5927a4f92895c7712255527e2148427293d53c62e585c9013222c487354ef89b253b62528508a9d71e1427294e98c4e1c1ca73c62b2752189a8a8cfbf22a153963d887af048212d403e54e3820e1b2c2ff54e185a20912a6fd48528e941de45a9076a9bb238c63954db981a1b9460c54d9967e2392789d1e70d323c4a905c41d07a1394620e8018813b31c461b8e771889011e1ce809d008e0c8412f80cd973a45b2023c8b30f0a1e1c0238e50813b0334201832122ca254c04d8129046202748a385cf116d03368b2916d2526033490545d58baa174c04c54d58c5e18a426f8660a9a7427c47f4fe383c23f8a80ac77b2029199e19092df0ac61594a6a839d29a6008c1188787118a22dc2e28666a9af0c4c13e54d581fe172c30154d386424b7c2b1855901321e142e4848d09c6026e8f1916c8133026404d52df873a422c58092de8137027404d8018a9a33ac480754cf82ea1a22a66c8350b52225aa65cb81083a117aa64c1fb0ca64172a63c25f151d34862ec88dd18aa51ec9388fd51a41531661386991889530e437886d003153063af875d0b561972a5fd03f0c5d4da65979369190552f63188626a97724d46a0845ca5174a2c9574a8f8f062a3aa5ccc6f1eee31c2a5bc71b0e3a137c7ae801889031204011807b0ac63e7aa5ac38d221945865568d35155e29148b054b3859e4422a58c5b31a85342e8fb8d0b240d488e8309222a3a708940058a830692066c8e9524d9286428c23385e699ab48ec7b5825f18f233540ee837709ca4932a57c7f90cdd4f7683093dca95b23fc17289029b0b0e9c6c254ab8efa20e47ecc8f10f5e37962b08a3694cb10dc00c48ed8ac617f205bc8ed0f5d02ce15284850fa1006e43591f4803336d46f280411fb21f94532949f016e1dec00d801d003202caa54c82907ce4092a53c6ab294b209c7ed54a3a5de178aa50c3f320b1527e6da8de500821f7c7ec4ee588323b92a4ecd71004d39163228e449543235c5504d2790721df4693549b89262c3439a4097862628f2020c313003a006c00c8041012e52661c882829cef481c3798e76a92f3f544d954958ca2391282cc93320b152362dd8775148d33be0ef812d20f233baa41c63909be18b2752c6491d4951ee61586a318e551e61909014823f048c08f8e8d00854ea631281df28e9063e469818f11fd46a602a85129ef322b41c1834a9ed731e4272825f0ef651c491d8f7928f60cac7fd8f6b28013b662d9868f11763b642f24fa18806210c8d44e558b1e144254ec0130bfd0b1603681b50f12158423e82c500f92a462e484ad0c0601b43da482f873a4ea233ac583246d17de0e08a9c893303449f08c4281e32e0c0688b9e817f360c69e88cd0b6647ac47185e3057a066c2a78ed5129e01ac4c28a091522126405f80f1067a39547d08a46817f003405f85f6893334f42d985e30a9e23345228499092220bc72a80f1017e02f452387f90ce9395669e85e30a9e465c72a8940a8ef419c06893e2a82301dc36d4d259a4a28fa15cd06d05714ff66178c390d2630b26adc4e318e92ba657480cd1ab54fd661785b1183d4fce3758df31a16145a9f6c6f30a2d45fe8bf80d115632ac49328c1aa0cf419c63953e3987e311c4108c42a7b3479c2f38c1709323172558d26515614ef6a418e7880e3479c03881409f63096c7d8534191a2234c62152dfa5be01f299fc72f01754c9e120807c9a0b097c682531584420d4234ac695268141466608c4718a61a3c61443fb91e623c41fd8e6a9f4337f43ba882e9cab130c18c882f0eee291a25bc4fd096e13a42fc8aca9c8351cc29c4a9f83be1c8254bc951142216c48ac860f1f4200342684a55a886414232bc28305020c3412343078ef637dc63c842319a9053e26c84a70a19050e1898e94808b050c8b28044828f22cc45a848c808b01142018e5514aa19340a183a700a6053c186830700fa195c07b8147153e2e84190931504e6108c1bc46578806050c1d380531ca2405c9fe832703e22e8454f414f808a4a4c72a8b99047601f41d38053050601142018a5501ee053ca08935f1c822e82023c0f7153d01161d3804701c201141938a9706b901161d3804701c2014c32b8231008a357a5d0c4a3264e0072022c143074e011c070901703e239548b48053008a128c5d080a7264f13549934ba1828635c254bc04701c2050c1d39017087635c232bc143074e405c1b184511731011e52a86410c9a194c32b8143152e130402394051bfe2e8461b930798661f5c6184ba19742309c6378c5124de1a8c4e24ba197421c4a900c7d718452e8666f85b1174228fc69e85e5260e1a8c52b4ba1a8ee145c3eb86eb18cd011e52a8a97074e014c07b814f174248041188359008e135400e8e411abd4cee211845c9c8309cc720520186262e6254bd20101ee39541d3805306260a0c5cc820d152d48060a183a7202e35c4190843b06b939560a183a7020207dc80b4e4188463c7a5d0c14300a60e9c0ac830726be0d645cc4a97874e014c54b807d074e014c18985a717221434251804494ab))) (q (q (ReplayFast.packedGroup 6 0x2efc1c18ba306fa12a45e485311782009c49484250cea2f1c7e9890b11dd19d62128bcb0c0e19d45ea8f9119724d0a33ac5b90dc6236c3498f3113f22b1455f8add13fe42b416c453189522f241658bcb177e0e0c5d1837d065210648868bc70dc616e4298914b17aa1a4c33a8a3f21ee0b6233ac8cd1b062914473867107b605941ea453188320df45df838317460ca4a7c8531261633841b98019298609946ad92d68a630df45df838317460ca420c94f9221a2f1c2548bc9179e1c9c29882a9042a19d2298c41909520b2c5df838317460df429892d68e4f0bbc153867586f22d2c5e8811317ae235c42a8e768a632f3c5e48329221a2f1c13483791696044c0908bd70e3e1f7400c88d31786168426a8e7710a621542c9853117a112a61658bbf07062e8c1be80d1004e2f04194841929f20b2c0688027178210641be83291e3612a470283d102f606045618a631a162bf4985872706220a7400c94c325ae19d444d4afd979e0ca486787dd0f6e2f0c253837320260262531c41906524d9c7348e15179a1c9c3eb8bce8e4f4c2c1b98265055912a678d82cb179603445eb8bbf004e2f0420c837d07062e8c194910d178e1bac1ed83f117020fcc5ea8afd0b8e12a43939025157e2b2469a8a5f1e321ce442985952422156470a868300ca433c3908a630b1a1f32908c89b08a6225a393c81f0e4e14b42aa852917a202644108bcd21d71e043d74727903e171c06886830d12019439385830b220f2c2b38819096a26ae5e88821179912a65df838305962f2c0688bd7004e2f0420c837d17460ca48868bc707b60fcc5ea8afd0b8e23245c0853d07de3c6c3758aef16d62cc44d58ad315a22b746c190252076207c8758ed5129e26a40f581b9037a184478681ff25ae14a49ae84a927861c9a875c3db01a22f5c812881f119252a42628bd1179a14b43be9324935723243758f191be652b40df841513f6263c4d5809103d615ec7e58add23752bf64648bc70dd62dac5988bc522e61a8c4738ac5157e2bf45644f1b85962f2c0688bd7177e009c5e0841906fa0e0c5d18329221a2f1c3758b6b16621a3478d8bd5119243ac1ed8b8111ce1af45628abf15922f148b98afd9faa2b7469a8cb514be465c8ac94ad15fa1cd2875c2cb01a2009c5e08329083243ac70283d10cfe2b0c90885610f6e433c5318f20a4230b2c5df80d1004e2f0420c832907a22b0c702817b21d63c6c5ea868d17962f5c1be8383174644345e386eb0dbe01f49c78311053a2f4422c92d703ca1cd452d8a591b0634d47ef943b179a2f3c3bd9185895a1ed2875c56500da53f278dc93324a9342e80281c125ad324e4908f9119c21c367b3891285972efc1c1837d127a2e8c0fd92570e1a0b2c3248fbf0622118c230806d084600642d193290ec10b2e5d181fb0e1a10145ea868d24ae2f1478d80190b460b2c0898125178e324c03d807706221b74231846101a20f6c036840f17ae43ac8df4c93880a2f549608bc91a1611741ed81b523d610345628add240e45645eb86e11925342e20784251a162f5a202c4051cd50b2e5d181fb24ae3c6c00c85a30e1a1a345df8bd505961174231840f084a10641888bd71782484496089f917922afc69a91f712062f1c370935685972f545d181fb24ae3c6c00c85a30e1a1a341ed806d0596103c212843917ae4a34875c8531f4d0b2e0da8ba303f60b2c2304f1b97461c340fd8423024250ac22e8461036a0b2e16591848e1b07ec92b8bbf1e361c3400c84230242117423082cb21d6194c5b08159036246167be840ca1d707ec84090ea8e1b2f540fd8aef16d6168c7b487630ebe2f0c31e86490dc21c043868bc722e62f145e48bd71f4a1a648c28a4b158a2b4c338866f11ce3f6c8fb94ad0a8a07144f951859faa2b742f184f327d93c6e0fd9257285600642d187630ebe18f432487010e1a16448b98bc917ae234c78d94bb10923c0a78dc6e1081e1064a2789031782210c4198ad3062e2f348c28bd0880b101478d544f91f210e4994542b83f6108ca5d86cd109223c292bc30b24ad4de63598e56a68747d44358871153e33e27b4c1fb0ca61d8a47ac6c91e1121f647a937911e521ee43d887d1ed2006276ecedd0a1942865ef90a10dd603445f751b9a37219c208ec0230f0250aa05bc11d268602dc04c4327864a0c9c04c526382020e341ae40fb81f602628cac4fb24c51ace38686b2a28f033c1ae4f678b221c826f8c6e5289d349e993835a999b33342b08d268d671c3c00c433186620262274c4e9227a37c2066c0cd0d66535c1c882468f1b3d9c515424784be3ff46df81dd173a46548a387870fa604a408e9513227a015c3c682470501544e12f87d320da0064184945504fa1404a34889aa9af0334359825f071645948b681dd173a46548a387d3023a357c04d84dd00ad033612f878529ae0e2c19080cca9af097c3c287d109b21f3ca61802329ad48fe1cb923ea9af097c18983910cae108ca6b805728e3411c78f42a580461e1c15242e7912e22642d18b1d05ce2062a33d4710fa20a949519466aa23219c43480189ef73dec032550f8ba23ccaa86c1d303a20deaa85c7d718c954263eb8c66aa0f22c4a82c8170b16206a82dc87720b517462e885cf0131540e1c88da8a38f10ac8e35501991636fa8e1d1c307a51c7638e8018a9ff) (ReplayFast.packedGroup 6 0x1340f581b92986226c2ca84f909824d9a0f5c829129e26a40358a1f1daa37e44648b1503d61ce42cb84f52aca183c4548f0d051a3b7a374c0571d25082eab78d072ada23241058ad315a22b5c56e8d8314be1f8c4738b371a961cc439a84f5161e0af4a158615129e04d4374420b91ba55bc14b8d072ada232440f88ff10a6082c398859504a70c4c44d420b919255b468388ff2ae2240c20794ad11ba55bc14b837d09de297452d8a5f15ba360c3f188e710ea31645a88b0f1716315c3fb87f30416299c82f8bfa8417209c15e88dd052e09ac4649565217a3b5488183eb1dce26fc7868341066a094c105556f9a0e55b446488bb155a2adc6e08d3514be3f2c6a59573092655baab6d56d189555ce68388bb0aa223245568d3511fe1aa4ab7957190b21f8c62c556f919222ec5568d35295a240c55b8a5f0e5e55940df81c90e7213d430a5565a3c631644168b16a3c720a441094569a0f181c3759572852f0df4aae8d07064255bc67094c3052e35c498583730032356e1328d5b26e50a5eab7955d2aca26ac6da92c91a0e0c8467094c3103e478c14b95552ae155ceab69268852f55946da92c91a0e55bc8f1955d06423384a61881f088e0a5c4d595718fd2559aab7cdb5219e4b22ab6c821189d55ae32990809dcf1bf47735569986a20846184d07aaca26ac1be94530702341c9644c25984a208461055679826208460755659b6a430c96455638842108c00c537d86424df2ab0d1e30b955576aae955b13560e14aafcdb52591514ea298be4aabb2f545dd838525920dfc6848becaab72edc4108bb2aab324f4580845d08b607e4aabc31100f9245e3598916aaab168444b5553925221ac6c05551aaa2075c00f555181aa075c0c348db83ea236aaa7cb9d06e555360df81ec8347068c094554b8626487444d893d1df5460e0fd893d1b091e6e1889183114117863cd85e0aa93103c7b55547a9e23e4a348c7830d2155160ee812caa8708341214cf3825204ac74646478c8e33caaa0d479280a426494bc77f01313e0634986e31f0202ea532c1fb0726118248fc91f14c91be694b86f8a2ab097c196837aa043127c810859a9c4f0c4c49484251bfe54fc71381d122a954fe212953d8722116aa9dc3130b56025c45088331086212c6c38da127ca07e42c8915708be0be402055399c0e210c6a0910911f208f473554838e16048ca4155378d5a03ac759553584ca010aa99c8bb155e360c35583310a9e3f6aa98c1bf03d554be37881bf0e693c463788f10aa5b0c1c66840bf9a7a02fc8f3529781a24a5aa95c31b01ce0d32a94c6b31229549e3c2878725d154963198f92aa47454443f80f8aa43010c0b880deaa3f18f489c54f389e2178a68ec10f116d236646c8d1c8c6b232431a516191a245829f4d27d27d1266e375899a8bef03442fb54bf8ba252faa75c8b900b152d646a94f29c7b0cac71e548982fa522274cc5d11d31498e1909262a48f173ca7552238b8e488a8e3c329238d172e19094b4865b491c07f410f8b920cb207fc32b021d026607f809882ef05dc04c417182e202620bec17d013104a6094809881eb03d404c40f981f2026207bc0f70131060e0c1809881bb037404c432d8b960262087c32d0131036606c8098817302e404c40218042043a0c3c021030d007e00f8186825b007c096551d97562ebc8f58bbaaa372f2434c8bc4aa3308cc13e4e3182061b2c7185517988e314c3718c38aa2b03848f35513825633e29eed47b18a92cae9ee869196561a4404c54ff860e3daaa7ec6a31d853dee9608f7a82f305e404c54f9a13203ec1ae4d959b2a378c60153dd8b8e14d425693dc9b5716c46d588baa9cf06bc22f520da632483466e54df865e3262847c533211d51762d88cb49e8717eca2e9060866316c47a188ba865f0cbc19854d783f6194c3ad4877803221dc05a4e378c7238daa0bc07700f60e7411d941722d152ee2b2845d08b606bc166807ca8fb22cc1bb82192431513e05b9218924b2ab44928d352959193e46a864ea857065c0cf8734a577041495d54098d2653fa9f6c08b011a21829e1c6eb0d462bc45188d3d1faa34d452d8ac5120652b46a588e713e227ca9ddd1b308461f44a6f837122bd4d760f0947c9de331347788c549f8f22cc7e3935ca713530c3e941c7838e37b29bcc46308b6074c582536784be1f4a9aec7850f0e02629a1c77f1e414d069a080d11a464a3a9a0cd23258d4c962198018a58f41ac9638c6aa5af4d0463688d718914b1e46b8c46a4ab0384a0250f78dca401a448c51b112142ce18b8a2aa15b42cc3374d9786ea0dcc6cb801f04d11d463a884049e371b346a04de59b9a118a6d1c0190242108c67c4d0b9066205a677c07b00ee1b5c9dd4c818142027c4414a659b4632047e98a6499732f0418b8bbe81bf037c04c4c8199721acc6644b5d9226078448848db8852117a10dc1a919020f4c10d82ac824f301418b8bee8087049c02146f98df22ffc46d8c4295fb2d7461f4a638896507a485cde511e1071e31f84df038e1644a73472783f624f42314675813e5022298c321084a0dcc29886b3122e45dc4388b8d04d207d41068461250623ac44786c70ebd14c62128dff06420c2c9c492571a06116c38487490e8e06b43a192c719de3854a708f8c89533f4c9bc44278616109c23042cb8596)) (q (ReplayFast.packedGroup 6 0x36d446e886b20ce181ca61886f10da214c0ec92c90fc609ba0ecc81f2ace140431f956909f20764050886d2aaa393c2d0889b0c8e352c46e92c9052e55b445d8aad1a6a115c494906688af23246f9840f08ae43fa323c1d910da559c40f89392aa90766ab381d91b6a237426c8c7510d6419c429878528ea18fcab48501052e4b24323955b206e55b446e84d90c7e55a428082970b56194c28494ef091e3094198868d25b5191e46e84d918ea21ac83392c90c7e55a442984f90a020a5c09788bb00aa2abc5568d3d1a6a3c6480c956d081e2bd4722848f184a367c6b8945283b3559c32381d92986522c00c41d98a021d6c02a955b0c7e23744d581d928a62bf46da92c91a5a391461287e519e62fea696c63f11ba140414b89ab1d922abc6e98d2d10422ccc5ff4d2daada55a446e90d51c992bf67968aa5885a522221bc8bb1a6e2d920ecc38911ba34249648f2d01fe13e431f95690a020a5c1ba840f03c210dc0ec906720224f8c2ea8db88f97530c05387d28c8f559c323875b872603fc27c956306e9191e26095670c7e55a446e8501052e26acaad86472ada36d496488bb155a2adc6e08d350e5e297c05293e301a2419c68387e52409191e280805501fe207c46e85ab0eb61f2c9648e3f0ca224dc32380190a26075492d84bc8f971b842d584c109f218fcab488dd0a020a5c40f87cb112e249c45d906724e62ab469a872f1206183c20785b906f64f8c133870500311d6e2d5850100aa03fc46e881f0eb64b243e58a13927a225a3e5c4f911ba140414b885310d61f2c833927306f6103c696475b8b56194449b86470a2639ec3ac44f98eb6136426e84c1022618fcab488dd0a020a5c40f956309f24b245098d4b0b5624f40fa81df112e1d7c450917710a60c448339273258239dc9f14a13822655a446e8a9f22ee419c6838ff489f3558c07f8939072a13e4a9a83728eb718fc46e8501052e3cb43ad81210086015463a885310d649cc46e9067022655a450994951c8a2bd49648c251d3e123c1988e770d1a4bdc9f14a1391ba419c6838f831176557a3adcf2d0a02207c46e94c30f9a1f4c63a88b32a4e099c1b4837101aa330c00c93f128a6555449e8db523ea4a2c964463f89be3cb431f812b142518fe46e881f0eb6140426f8f2d0ba245d402a955b052e344c317862b184a1b8431c863f2ada4b2435188bb155e2adc69e8a5f1ae21cc4a29859501da3b723adc4df1e5a17447f194c30fa6029caaa85a1088e226a280c81f0722122612f906d065a3ff46df81dd0032530c17594551eba140444d426f91ba13bc13788bb052e097c2448719884648fa244c8dd052e0df427f426f917255a44648aaf155a360c69a890111fe103c3708afd24d21bec244826f127a07d45e68d850722097c27fc0571abd1226194818110824fc46b092c11ff64c44244812103a2154c32e875a84df103c62c882710522e2c5878b51117223ec5fd893d03ea440c1f280592606514c346838926fa2a94a6081d71d3506ae21285cb1c4d013696f92b903661b7a019c83f07220c4c06888dd103e0ea496483ab113624f413792bd00660bf427f862f00ae160427582850b5a4df40118fc8806755b4aad859511ba419c41f83912ad2013468395670b4e1684ab18019037200cc764945306422c0496f897d282e06ac03e403391ba419c9398aad156e370469a872f14be3f2ca568731240a1544410956500663182137c81f0626034441f83a9075624f444d88dd25920e44137804d2ace2e645c885a104ae558c00c804528e10136ab4956d11ba419c0268f190fc649e2137cda904de0bf638a8711003109be6e8956d0b9a237440f87eb05fa44ec317864111364b2461285810e325584a298f4f11ba09bc96483e1062e207c3518b47287e27e4867955b0b5e16c42d98ac92ad24f8c52f8313024a20fc491889b0b2a1cc437084ff19a7559c43a914892470344441858f0e2218ba1d5c89920aa220a137c93911ba0ea414b89ab06661cac1d5955b1ee6034449193e304de55a47418cd28757009c1d58d78a67f315c4108c609ee70ea4199872b004d334e5948c2484df55b4349945307c20c5c669956704de3dccaad8d3f1849334e18b8cd310422ccc630933f13a9334e2dc8c5918ae02ec5508a3e9247207c01389231f6a21ac6698d8b112e10dc2c1948ea1e743cc867519d8fea19ba726cb8b18b2209c587882911ba22ec6e088cb2ada3f2c76a8ab714be2ab43978d35103e4814ab7919d20ce16544948e4ca1ab1bac86a80d120cd481662c88271052232c5c58b0f11ba3f2c0358ed5144e46742cd856d1ade0294a3b519d97162d4462c88dd0e621ce434981e727c603448338b151e31417e1888fbe9a9724f4a61920509f133ce4d588dd052e55a42d88c59104e20a44658b8b161e2d4459483e1062e4f8c68b8d3f01a227544ec86ad20ce251465a8b2f23391f2627291b301fe1f241bd4c7d885245da59bcf2d0ba1284ea6189bf991204a22cbc93d0e0e1c2c27cd4c300320c2c44c44a189ca139c67941eb872e07aa105c8b118fa174208fc4e509ce047a0f5c1252a0236fc27280fe809b55b456987e3161e082c3548d0715ae297c59b8c59217a258c4148add1bf21a8c25084ef11ba21d462b8b5115a22a2450986930aa255bc14b826b06fa207c18986e9025e) (q (ReplayFast.packedGroup 6 0x2c8c33180f1104e3b54075881f1a7a465c3958b631a8a45fc85781ff19660bc420d817b03060f443bf829900fa12ac3d74cb383fe32cc17e801908320f4c1e88183055a33d491b4cb3830232ca6a2cd3d0bc6291c2a78d44a40b3f3c63f50fb86424a02285c10f0c6643ec6aa8601169e015404c807d09ae142a8a7cd3d1b063ab445293f8a2931dfc07b50f9863a2802879c25f04f943562ea81b50362533c29a80dea0eb4c2c97f8374a0e703e43004fb59f6a301259bc2cf036201f2280c391107e0dd417e95630a0218ba0e3c1c709be2cda6abcd571ea940e62d290298962144a7fec957091e1cc4a12851690731df4a1e8839284e1ebc58e84b1094e028c1d08f589feb175445b4fc9865e22da285c55d0a153ed64fc8bee9f07207c4744f7383ea532a7acc8171036162c29b4f1d87a23b76216842b00313a6e08b811519093a66502849e8c97192c87a4d259a4a145a325c64b16fa12cc087820d1cd93a0e3bd89d69cef22cc3c387850132330a131c8b10ba21f343e784e704c53956a5b8f8e9c9b13048174e45825218aa71fd5632616006271dc863102d38b63c790850fae531c6334cb7996e0bc434286890b12006265bc181196d1de61f390750ef137c645a85fc9b7304940fe913b107e1c1c00c440992563ed4a9440c788120904063860106ba12b4193440986be10241b14d2d81e6002ca1c4a91865e3cca204c8b315220c9a11bce81081208da369c781252d08de3698e811b22090411b83611166461419342379d0209043698d910bf61ed411b9296909b1b8c87c82d880eb01ec4268074922b1acc48a4d078f661edc3c0877f1c2a211c1f881772385334e7d681091d31326e34f896a992301f47df87590ab617f263ec8730d65309606e8f1c97131a646484a23975e03b460e49ab8f0a04a24b2c41926ed245699289149247395444146f58b721bd408b8610817f1a6405f488ba702371238ec0f726e6057a38dc4d729d918fe383924883fb1c2c5c441d98b1e220a075c8dd2abe00ce696887519a655b469681d91e9e2374277871b20ce49cc01987d718b22d445c5940b01d62abc55a8aad156e2a2453d8d3514be255480392090dca1bc40fe955b0c7e0b8416e8dc5229e2032304cedf0c12133a31fc63f2aca25cc3548e3a83fb0764867803304de55a20f4c0f902bd03ae0ec90cf006655a46968391117609bc0c2945301d6558c9be9153280103aea29955b1a5a1f5c62c88291716076486783130fbe00ccab4871b24e6237483384ef19a655b4716863f103e028405185690b42226c2c8858b2492309493381fd0e3a07a4075888b1faa264c8f393d70bca17ac9f1915d0b5e259449181130271222e69688dd158a2b4c9f4920907b6103c4be471d99a634b43eb9267184a31644148b8b16a21c6c93988dd20ce13bcab68e2d0c7e42f476a8a07111604dc0f3897313562b14569871c93573f549eb85eb22ba127a445c4ef0c7e38b469687d718b220a45c589451446166c76a8cd324ce1c6c0ec940b16a249cc46e90672ada37a439d86f114b629644b98d831a6a1c769f494b520f907f60f281cf160a07f4343818b27c625147958df084df0e4432080531c7a4e547ac85d103e244e484980188067334c46e871b20ce341cab684ef1a5a0764716863f219e1f5c1898c591716502c4149007206e2b5c1be8a5f00660f6c470942b15f21cd44a281e5144611642cd85692ac500ce46e81d919a6433c69687d70e36419cab68d0718b2401c5688d830626181c939881f11ce4fa4346869327c6171c019889b19023d9c13788830b161a0a137d39528c620fa019ce2d1a5a1f5c62c88290c7e2e2c669956d0e3649cc46e90671a0e401c5688d8311ce1aa44a28ed50d264f8c0ec90cf281640dc5698ad714be27ac56e837d16a2207c2ca85a10b4e1ce40f2871d111600ccab1932d02262e04308861504de22b478684cd165e40a238ec313243a0eac17c8460837b1b8c34981bc8e3724a40ec881f21e61c6c4948d2d0b42527c48a471b99a655b446e80d127c61a4c96389291a5a207c38d85950b06527c38e956913560eda38ec6e10c0e1c8439881d514ba296c6e08d831176239c1be90728e3724a463e41bd955e2ab455b8d830e5e297c47382bd03790ede38d871c837b29142dc861128561cd49d98a470ce206f40628ed5076e326a254c93d095135e649e831319e716ac4504cd383b233cc2d58cd29ac31a7c81c4d2d83b24cfa679c93d18fb076440f90f295fb168cab149ab861626aa4dfcfbf1a5126ae43988988fab249c3e4cfe90d6624423adc1f5127a223c2d494ca88af1c3c63e42979136168400c426f97fe20845fd41d991ba207c0ec84ef04de0a5c32389ab1b6a115a323cdf706264d9c3c28ff28c7f20ac4138c588a0316342c3868289431a644e242978a020a5c27280ff0c7e274c250837a8c7f0a5c280812b1ff617443e44501a3660a5a27ccf2f02520dc43c287d4872b0bac00c436b8e0e1c2c00c429784de3cbc4df826f1e5e17440ec881f11ba18bc14b95630b060dac91589ab0fd24b2449c889686d722cc1b5429784de23740ec829724560dd44d5839508af1fa4964429791661f32137c8dd1b6a4b24137956903b20a5c07f84e50fd21f8c6458bcc852f076446e8db52592530c1379569025648ac3f489aa84df) (ReplayFast.packedGroup 6 0x207c34688b900c634843018a17096633c45bb822119661ec250bc5c70c0612b4041808100fe017c02d805d07062d9c7ba8b7701fe54b450b4d2181c20d3c11087b10f6e1df478b48b99b06233c1f089cd11ce1a3430e881f0caa2dec5c185c711720e0c5b386491d4a4f54a91916e917319545bd89cd1706321c5bb8d830c3a207c041808100fe017c02d805d117232ce3bd8a178fba29aa4e6cd8307c20ebc6988b87139a16e45bf865516f6374c6c183e1062e285c0708ca395961a344fc4a178c6216bc1a58f7907022d9c6dc8b6a93df207c30e49cd9b0618744678317148e1d9440f91df0d262e1c45c838107062dac5b38313127a299449dd0552ac522e66e98cf104421ec232acd8313f2374c3518b8711722e5c49d80ed0caa2d9a49dc3e1062e0d2c1be893b1af62d9a49dc37f12762daa45cc69917061a8c5c383e1062e2d1c5b388b90b6237445bf48b991720c5c1f086991b06187440f868d1ba634f44678a47139a039c1a782210f3239bc5c549cd919e0c5c5238d830c3a2e0c040807f00b627ac4e6899d139605bc10492d8939b233c18b8a4716d6207c5938ae3139a251c3bb877309862e4c5c78b8b038203fca9649cd88ca1dac3b880ff171654b45c749678f3246aa45ccd830d3203c430e88b9010201fc02d89eb1ba6233c1f08317070201641a5936d1c46039c2ee816f148e267c4e682088e2f12cc32286010c0a22c43468f830f691c0e1bf83e1062e33c41108d1702a22ccc76d91af16822d443f487df167a42dc5aa44d181a22d22235c46b22e111de185893d03f61c9c230806d243511b6236866f0a2e150423b8573093e433426845fb8ba245d22bfc321125a47e4886444989de285c5b0896684a70c8490f415b894a3eb430041119b6a056c12992c1047a211c3db848f01a21ad46158c711b7631cc088868d11762abc69e85eb24aa17ea129c15b1b76034463881110d1a3154129844920c215fc11e877b0f6e319c25986798fba3062224c0d118e622ec5578d8308923ed4981823f07b6254a224cd831a7a03446158c730652112447383db0e0511260688c73114a49cc38b85e282b736ec0688c7118e6044434689ef11762abc69e815b114a378c93983290efa3c549aa920f085a060463f93190dc219e433d933505fa2a7c6158c3b24e23acc6d5848f01c2130424680de82b703440888dbb18e631c44f78c5511762abc6c1868d11ce0f6c0ad8c2b08920ca4381ccb31e2a4d54907842d240911269578321071242641ae80e108921dec3bf930882b703446dd8c7313de1a340888c7104a622ec5578d8311ce0f6c830815b255e0c84381415b84a6418443f86bd02b64d943bf818284a736ec0688c7118e604443468eb104a527be0688c7113de03446dd85fb18e527be35b92c104824a0a487c18307ad1c0e1208f430f6d17ee088868d01a24b0435b893d0622211c44c88a120aa1d4c45d8aaf1b063ed43ad93b9003115fe83086c10e05094e0688252889331cc63888bb1d662abc4528d3d1b0648e42f5435380ae323a129c81f10624a3c471415ba0c21b04a2f884707de3294256887f0586060c19783d68223094c1a9815b036615fc1be85fb1ce2406c088890f1a76558a129c15b03660d4c1be85fb1ce20444ab183530bf60df40ad81b31ce204442bf8253089117ee068835317de2b640ad81b320c217ec11e8e150f6d0446088802126e603fc1ba457f8b8e39c42ea425381a20d4c5f78ad902b606cc2c18e1504a511260ad80a108324a1c068835317de2b640d9868b0aae15fc03e830d1e51056e06890670892207c068835317de0df41c18bbd02b622c4459877f0f024dcc06f83751efa05940bc840f180a36444f78c7282b703441a98bef07062ef456c883118da1594036837d289a056c96090611945056e068835317de2b64a26815b28bd328e6158c7318aa1b7c18981af08b210641838c0518ce1f743b78c19287e09bc8bf444981a20d4c5f78ad908921ec411e8ca31b6a31c40ad87ae8893034483387810efe22cc45880d106a62fbc1be8383177a02dc06f837506ee05e422487b71b76056a224c0d106a62fbc56c837d047a09cc13a807d02b21124a0f4ad99b6a2f5c1c08c7086a70df40688fb3225a452411f8db517ae31c41c28ad91a422ef403683530ac21ebc3bd944ea29347341b1806d0f613ece0688fb320cf36d46384fb3836603447d98239048208fc03e8bd70aca15841c28bbd22921eba7d9c1b306fa3ecc1ad88b319493ece036924f0f6d34865808ad986fa3eca2fac5fb0bea031a0adc56106fa03441c18381177a2f5c56c8c2b0966418425685fb0bea1b0435a823d061a03fc13e8847194a0864a1b937306ea11240ad4ad981a22b64960823d28860c3413e8c1904be1f746334ad98bb2158424780d118e61b7c18981b5035e1164ab18419180a34842e6812504de1c4456c8e7e9b7703448bd4cb381a24a3c6598bef18e651ec63683af1646198c0788d3d1b06238c473881f20ce209c83e80d11856066c2f5848f0f6e1ebc11c82410efe060c6dd4cb381a231cc6da8c71185648dc557914f196548de8788ec917ae2ef420c8adf06260f4463387d70fba317c60c93951732510c11982ac99670344639947b185634f46c188e71966351619e93d6996703446158c7318da51ec6c188e31052))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c0ce861d12ba34846da89eb056e2dd41e181c5017a082434c944b02de26744f282e7129231c2173cdd3062e0f841a78d83119e239c0ce89eb0c3a0adc1e180bd16ea0714104869902de36dca2586a30bb220a415880c1013a207c4ae837d1a42195446e833307020b2c1738bb1176e54749aa92bd04da3dec00c42e7881e460c35185d9081e1a3446788dd18aa41446278b4d0382531c59780ff25ce40ac69988c28413374c18b83e1069e233c4f58d830c3a0adc1e180bd02ca2dd40e2840f1052030404e88e7033a207c070895d06fa237419983af04120e041c18a47059603cc3b2897f133205bc3318d3105ce2eac8c19050929b24f453242e7875e285c3d887af046612b407f80df26e6010c5d88bb72a2224f417342099ba60c5c1f0834f119e27ac6c1861d056e0f0c05e8b7511ce06744ae8d211b6a31c4613820901e626044f1894980b20e1a104cd830c3a207c04e8db5105231a43be8e0d062e27ac5ba8d2118e210446e983e1069e233c15b83c3017a05940e280c101c225741be8655025e0dfc02b8bd3164e531c50b82330f5e515463184ad148e1dcc3b880ff190a037c2b4820580860062060c09d1ba60c5c1f0834f1b06233c473819d0c3a25746908db50caa27ac1d785af0bba030410282b110520adc5ba83c3038a19ac0b7899d130603cc1c18c69184e31143be8b2a840b03042ee85af0f1e06743468551103e0384015837d129e41ec4c287f101e604bc1c1837f184e2f4c18986030bfe12b425a84b301fe015ca969455050a0eac11e8233127a01f484b865f02f204a406f409d9ba60c5c1f0834f1b06233c473819d0d1a18742a8881f01c200ac4ae8d211b6a19544f580eb0fe208242ee80c1129203cc1c1813306fe2d6c6388c5b184e2f4c26294c712de318c4e78041077e4b6414a9103001e081442e894d0cc6425c565809c929b217476a88a91afa26c44aa84cd15a629e43e14041929e267c61385af0d1a05943358d7d02de311439581b903821a1457393a10e420104094883e9293360c46783e111ce18742a88d210caa27ac18b897f130a26644a784c5056e2dd462f83c3082619ac0b742099ba60c5c1f0834f1b06233c473819d0c3a1544015895d1b6a195452382090706038c5ad8c5b1bfa4e8a104c8cf062e291c6c1861d01d61fc46e983e1069e239c0ce8551005625746908db50caa27ac19989ef18b62d4462f907b07020adc5ba82cb298e0f0c62b80bd0ee61dc44a4894d133e26144e782091a5b47ac07949ef9b06233c1f088e7033a18742a8802b0caa27ac18b84c50986253c4b7899f130a273c69682950d3227ba50bc8b1116a043c1198a1724d534463958d7c93df360c4678ead07c2239c30e89eb062e17740738a4702de07144f742098822104c1048d1093df4db471189ef041133de6c188cf07c2239c34f861d0aa219544f5831719ee36e2159c2b326d936e64b38a46996719546c188cf07c21874473869f196642f268cce5f148d1c0e6c1861d0bb220a41f08f05119e239c34685510e5619546e983171a3233c41a5856b1afa038485e89970bfe26ec3248cb3000e2cb4381822c9967154432a89eb119e0f8418b8cb319ee291a659c8cf0eee20a46594d7b88b649745404d3b98c631dc6348a4710621d9c62d4d21895221ea63bcc77188932165ad8b1b1909115e22b8d4a994712cca78860298ef30dc6518c6296af47bc6314b27862629be1c8828490f721ec0688db50caa374c6c188cf07c2237418b861d11ce207c2a8868d20a22d5c84b8929164e2c1c61e903b18ee42f4414898313763b546908cf1069608848848c4123de03842ec85af14de030425985ff01e6302c097865f0c0e26c400787e104593486068833307020e0c1658baf0626109490e9055210621cc8684c7789322c9e49480d11b6a360c46783e111ce425c43d8b5711ba4144346861d103e27ac18b8333075e34c4690837d07020e0c1658bb118ee10945208c4d27fa16e48f7906910ca2c9a690c3e1075e360c6988b0b169a233c473869f0c3a154440f865513d6374c18b8cf104420aec4b58cf723ba291a659c9eb132e1fec6594cf78cd6170410092d890f724a43c78d830c3a03ac432881f13d621ea659d07f078521ee43d8b26994716e48f749678576461c4b34b279222244c20781e126da1c84143858910312b8ea42935c942f0a1c10a8faf077927be045816e939733dc3d748b98f0638ea32ac6550d2336d45cb46559ba60f8418b869101c20d2c1c18b6700be016c040808300ba01fc45c9457069e0894110837d27d62dac32a8b7b164e2b8c4f58d83119e18744738f05103e03ac3cc868d148e0c4c4f78b830cd617044e5829493df070407c825704f91a466c189ef1ba6017c02d80810106017403f88b928ae4fac5b58d83119e0f8418b83af0d222e0c6988b87142e0e0c5b3912116fe16e452387670ed22e3ca638b92942f0ebc1f08d830d222e0c6988b871ba6017c02d80810106017403f88b928ae19545bd88cf062e33c450b8a470b72328c5bf4a178f321872348c05f00b60204041805d00fe22e4a2b865516f6360c46783e10c3a239c075868d0382171c041808100fe017c02d805d0d2227363eb8a6a917319545bd8083010201fc02f805b00ba374c6c188cf07c20c5c1d789cd170603c42e3861d11ce) (ReplayFast.packedGroup 6 0x42020c9cd21008236d463889eb1ba6360c46783e1062e239c53381930ad631541df8383081e460c5de419d9b06233c1f088e7013a27ac9b68e23040219ac04540cb89fe558a020cdb5010a2d6c020809d005a19544f58d83119e0f8430e88e705761544065819d26da08040e5826b045241ec3fd809d005a360c30e88cf07c2239c2a882bb0caa3b546908317066632cc5238027215e34420e5cd830c3a233c1f088e70aa2027415d802d0caa25ac6da8b5b062e259c67b808b148d067604e802d1b06187446783e111ce154415d865500820214065894f13ce26146da812f1ba60c5c02c8967070e0d2c52385dd279d032e6da89eb1ba6233c1f088dd062e0ccc1d7818b0d52064c2b58c51077e0df449e81fb081e4fda042c041013a08844f58dd31b06233c1f083170666239c04286a9032615ac10483bf0596103c189894d1732089c24540859b06187446783e111ce154404e82bb005a19544f58317129e25ac4b7899f1376273c0ce806304d6259c523808506e2022c0058201077a0f0c209816e811702746c1861d0576233c1f088e70aa21954016896f139e25ac4dd894f133e27ac18b822d1e0a0a54065816f011607141594085919e0ebc0028085000e2d341168d311e0a434a0cec09d005a360c30e88cf07c2239c2a882bb0caa253c4cf8ed5008227ac18b83330e5624f40fd820912ce0b9c52382cb1b0a103c9b68e230402032c3358d7d02de021485740419b060f841d7819d0082018c13583fd039634c45a683708397360c46783e111ba239c82885d900c609ac30e8551013a0aec016865513d6374c18b8baf187a0e0c81981511d92253c4b581cb155a267c4dd8f050e050ff60ce804100c6360c46783e111ce187440f809d044234f433183fd0f1e1edc2478501096e2a1402b8b26896f018c1358d830c3a233c1f088e70aa2027415d802d0caa27ac6e98317183e2eac25b903b0706054476490bd129e2ab44dd899f0e0734d411690351bbd0ff633180411b06233c1f0819d11ce187404e8d3d01d61fc41fe92670f4612dc280c6a31c362ec225bcdd307c22eac1c1815103950ff62e385d91b06067430e881f119e0f84473868d01d607043f8804100c6198c1898551013a0aec01682210caa0c5c1c880ff04fa095c05c81cb165a2ec45d9903b044a1e644b58947148e16ec5d681290a01072e6c1861d119e0f844738551013a0aec016865513d6374c18b83832066253c4b78d7d20f6267c4e78ec9044a0a54556816f1a6a40d2020cd831b6a23740ce861d119e0f8447385510d1a027415d881f005a0884690865513d60c5c84b8c5123ca40ec613896f139e072c5e989670626291c1c8828504fa015c12b8a8518b64b241128f0503820a5405c8040844f0e4487941cb866609ac013419d813a36d432a88cf07c20c5c0e583fd033a2ee46c182210452316c6e98d17184e0dfc1a580e10e2e30540a890331512089c29e870311d21a3434e8543159631148db9199095a12dc7158c690a7225fc70a87a70fc2318c7968179261e524a4bfc7b122121d94631885510051c0e40f88270e05089e613822918b6089c5ad872b005a08846c191ad12fe31146be909111d230dca46907a92ff44ac4cb8c631c5231a20cecdb507fa072c46e8333075e2f4c49e839103391c0e8658c6887fb072c3958dd31b06233c1f088dd075e239c10483fd0ad60b9a1fec93d06660df40ce82ca85cf233c18b8655013a00b46c183e111ce18742a88967148e16bc15d896f139e1cac4f58dd3069617746be83710cd6001c5a087030529082604e8d830c3a0aec46783e111ce1544016865513d6374c18b93eb29d60e04711834b0ad641ec17385dd04110dc604e8d830c3a0aec46783e111ce1544016865519ee326a0e5c5a3014224f4395809d044236d46c188cf07c20ebc0e5861d11ce207c3469055112e0c4c18888670b22162c2c780eb27ca25fc3db807d095612c468083710d0e17341cd80d50c5d0dc604e8d830c3a0aec46783e111ce154401686551ba6237418b951d2a360e0c5a38ec929d640cc1fe8d7c8397168c49e809d044236d46e98d83119e0f8446e831706660ebc5dc8981184e03b468b834b17a60df4189828504fa228402b825f103e35ec4748371298a38dc0e549819b6a027446783170b4624f4110898117a608a462d897f0e0216443838c45112e30dc2dc8a471a761d94a42497f8b4624f44bf90550f6e0c4425a8fbf27ca01f24c0c5a3127a0c4c1c8828520ae09f444f805704be219c31f937f18ee31a24bfc8471c2a3efc9f2495d80561aac2ee8d1912d525260ac815d0ca62d8227fc1fb017a1c9a104c66b1af90676189956308c235ec0fa8d790032030602b9454817b168c82a889f20ae01b400a409d9ba60c5c1f0834f0056257432a89eb1b06233c30e88e70aa2067404e878f018208244a7907b133e261427f8383148e1fec1de83c3038a02f4696816e89ff0c5c6da80c10caa360c46783e111ce18742a88dd3069e00ac04e878f033a082483d8b570f72207c4ae837d12922ee4076837f184e2f4c05891d709fd25260978d211b6a31c46c188cf07c2239c30e85511ba60c5c1a7802b033a1954104894513c602743c7907b018225741c382e79b0618746da89eb119e0c5c52380590ff64db2104cdd3062e0f841a78d83119e)) (q (ReplayFast.packedGroup 6 0x2dac065c313127a032a2a9c8c50462043a298c7e316ed141e07f84a51be10d7e1908403250109261c485310492395a056cdb5172e01fc040805d0106016c02f80ad0fbe29aa124c6b303f6495a09fc113027d084619088bc815b0174041805f0102016c03f8db5172e15bc1248db5172e02b4459826b0fd22ddc1af8211075b446c25380fe86bf09245b780ad0d5e39b45cd84a7065e2dcc8788655155d0b1e25285fc84930c84056c05d00be01fc040808300b602b4a2b82490fca2e5a124c2492682017402f807f0102020c02d80ad28ae2c5c3f38b77117e348c5c38b9b23c624e4686866b16f5071e5c186e5173d02b6348911f04920d7c16381c7172e1dec02e808300be020402d807f162e1f343e88853298621ac437820d173e23441d68b7f0aa60b1c124835f038e1dec3e887cd10a6530c437820d10d62e7c02e808300be020402d807f162e23441d68b7f049621b40568b9684e33fe412140ad96f6088405686f31fea2e0a056c0ad015223fc56989c315ba3704138915921e20df4089937d16dd0eb605580af025635b42e894bf0bf633eca6a8b83170e2dec370868f1bd1071e3bd9341117e348c3258fab170e2e6c5bd83ad038e2dfa163c4df16fe13641af877b049209ac2838b97268222fc6918d09170e2e6c3258b7b075a1f3c88c820d0f5a46541638242875b1a8c2d8877b10a621ac1d68b9e8c973434325888523ad141e28391d71c2a1dec25984df16fe1364260835f04d6154c5cf80f11c5e16e4106911b01f6043c301874503523cec08980de8aa7154c322864d170e2d9c37590dd070a376445d455396fa171c0878b83047208345b790f50702214c21b45078492136426e877b06be400429c84df16fe13041358b7b0e062e6c42187af091e46542838b6f07021c5c03e82c9059e228464e8931173e154c6d5471789be2dfc26e84c100ee090c746820d1c5e2e7c6d583310dc21bcc34693ff1705141e4219001048208e47e8850700fa03ec64e8b830e8a2e7c3798daa8e07137c5bf85b10ef60d7c80084d90982088405680a90e062dbc120823900fa03ec3a288bb156a2ab46ce8d350e5e09c4309824b02261c5a3a2c37d21111c5e26f8b7f09b21dec87a8e2f10a6530c5cf817116ca037c2ea8b828e07137c5bf85b109821dec1af8221015a02a41c090f1156a2ab46ce8d350e5e09c4309824b022643d47178853173e3ba480c435f9b6a2e5c3f28b8b00ba020c02f808100b601fc1248b171b6a2e5c1af8b6f07021c0c5cd88cb0ef632948848e6d103e1fa45bb84b316f622ec5578d830caa2dcc47288e307b61a3434c86a317062e1c0bd85ab27ca0f4c380935c8e0736d45cb86af80ba020c02f808100b601fc555856e8cd71a8c44693b286bf0d7c6848b9686bf017402f807f0102020c02d835f0adf1f94a2b435f86be038405480ab0ef653dc1be88bb156e3724652814102022d9a1afc35f226a2e6a1afc35f16ce0e14124805d0106017c040805b00fe2c5c465836107b62b0440f910901d50d7e1cf835e8aa71bac5c342498492154c5cb424984921e0c3f287e917162ddc418832120024b4c884856f160201f4253823901f6487a2a9cd0904930924041808100fe017c02d805d1c52515c3f2869084931e0c1358ac30aa609241688e3a8bef20c445c455384d62b0c14f87ad11710f0e499878310c620cc40a88970aa6350482c4371894a180214dcb4916ca2d1204ecdb518e202743be82b2813b0a6c1b88db518e2027451c82b2813b02741b88db518e238b48658c5e813b0dc404e94270a5a17dc14d8db518e20f0c11e82b28787175404e8c0517de022c55783e1024e0dc41e181c100fa05e433586af177a03fc9b980de8d5f36d47648c708cd736d463880fd01ea4f222fbc29b06e236d463894c713ae0a5214dc3711b6a31c42fb878310c6205c14d8ac30f62421214dc5f70f060dc443188150a5a205c82983c303822c04335831122b60a6c2ea8019252a1d140ea8f9a8cd717dc3c1837110c6205c1e181c11b6a31c4930866b01f6421410787b08cd7218c3c188150a5a2c040e08327243d17de5eb8db5226631c22b7c77d21b115ae5808252878704441e145018f063a5a27fc56f0e6912de0fa87532a224a321fec39f0e4d0f0e62f8db51c5a31c21dfc2a107ad02766da8c7106e20acc08893551e2a070404e920f065e14b420e938e86e336d46388831056738b462f419d873a37ba0c9c07d1f7e370a04ec8c10bed022e46783e1062e0ccc6c18dd31b6a348404e8221008231c40458bd715b2009c9f5834b18be03840c98edb21ca2ef461586490e2e2d848de41939b6a0ccc690804118e2022c013872b1ba60f8418b8ad9069602745eb822322224fac5b1802d0caa360c467861d11ce15444a7907b14a632cc35780e712b9022e159819304d63484020809d005a19544f58d83119e0f8418b83af18aa34c430e88e7057615444a78967133e291c0ce808b001608047b142b39a4201041898db518e224f4159837d0706032c5de42b39a42010449e831305662ef4173c3a70197032c8c142b3862e233c6da8d21013a01046e983e10696360c1108c7105660826189812f04110ace07083131af2025c40f8b9911d22ef434680ed18561c5c3228c5f25b6530ca844295aa12317a104c05714dd072e6bc806d0c8a) (ReplayFast.packedGroup 6 0x214c4889117122622645ae85830729001e542823d1d0100163fd8b490b7200f401d803f0de6185c51f8a431a7a360c53d8dc516b200145ad87dd0fbe1f5c59e8b3116a21df441889d71c1a2cd45a0800716be24cc35f400791a616e401d803f0d323cec8f3834311cd001601f803d0ff62d242dc803b0de6185c5218a7b1b8a28fc5228d8311a602240048007000a2b6c14d8b4d1a462d7c349866f0ce2194480788e7105a20ac0c891da8ca31fec5a485b9007600fc3798617148629ec14d8b4d1a462d7c01e8dc5147e29146c18adb0a890a6e01f87fb169216e401d86f30c2e2b745698607053600fc01e87fb169216e401d86f30c2e290c53d8dc516b2214c49b888d16a21f643ed8b3d16621944463488d926e1df4418829f112e168c58e88148a8b016c4668693201e239c3378671057a15140c8907a8ff736d45ad87fb169a03445b1803f00761bac30a8a2d156e1f5c5a8803d148629ec6e28b5910621df49aa87dd0fbe2cf459889d7166a22ec764837d165a014c1899563164e4e5400c81f102423c7c80b9001166d1fee6da8b5b01a22d8c303803d007e1f7459e87fb168229843ef87d714862cc45a88a7b1b8a2d644188d788ff736d45ad8c870fd71f5c5a847d18f021dfc83947b39cf20bac6c547938642097c8b6838b22ca2e74a93835c8e2f42845f1470385520a840be81730a5601f21e1c83312661e4c1e187170e0623ca3c9c9331a4652ac62d47179a46305469187d918c51c0e6a089331066348c2d386bf18b60f0c63187db220e2f4a35fc77d1f391a464fc83e1158a2764a2546558de612821d4c7b308f63312056c6ab215100a602d80291d5e014202dc0ad16d6016c1d48b968b3f2abc5568d831a6a409475d9018802b214c77f80148a63210c6a088f4857f18cc25994f1169d06ae45885d1034308343d8413f8b46415c3ac40f18d8e47b2059c8b1016502be2d58fe70d66025c6bc831310e200640fa88db00da1d7a055c9270faa3fa44388914815353c48d8405f8626017a042c23f06b622cc72383268107022c6a740819af254ec03fc8491a81017e1d38b9080bb05dc03e405b810a2dfc02d8b8701e206ac0d0405b80fe020402e808300b6017c0568b6b0d2202a4055866b14d60e4435f8b9b062624f47038d790e2e2a02055c0ad16d60e445bb80570fba2e3c12f8d5e81531a440568b6b01522ddc3ee8b8f060e460a054c1fb0722194ca648053209e510c090903900fa06c40d9935f0032167c84994d6810b02b45b583910a622dbc0d580a9015602145cd82bf11762dcc55b8da923f6372409f4085810a2e1c0d580af11750afe0d586551a9d021603f808100ba020c02d805f0d2202b45b5839119aa29ac2988b6f03561c0c5cd87170f260ca415f8b73173e02146a74793815a2dac7a285d106ea0dcc094812b04b640fc00c84e10c4e18e43ee8b768e2f1a442988b6f015a2dac2078419084a558c5b98b9f010a2b449048313127a41544188b928e0734e434846bf8d2202b45b587dd16ee210c6bc46918106020403f805f00b60174a2b8691015a2dac3f187d716ee0cb45c7469180ba017c03f80810106016ca2b80ad16d61f5c3f18b8f16ee097c668906d2ac502be0578ab6838f1634ab140af94be02ac0578933038e2d9c3818738838f297c6e4853116de06ac05480ab015e050439c80ed0dc22dec7c886bf038d14c60568b6b0d2202b45b581ab015202ac5b387930a62020c040807f00be016c02e89cd015a2dac12f916d22ca0774836871681e31b8c37580f08f33136c7c68627046217423c9cb8b280a03846f547458716550238bc0ad16d60064ab191528b332344481456f876e3d9a0d5c56f03562dbc1c18b670b322e6c49980ad16d60c4c1be8083010201fc02f805b00ba1c5c5bb8053272a3a4c53587d717161d1442188a10756169c6a0953e8e8b45343c94717926602b45b5831309de1f8c3ee8b8b171e210c883877b1d2250da381c083010201fc02f805b00ba1b847c88b9f0dd61b945bf8b830fd63534320853128ad16660d58b6f07062d9c2b78b8706fa1c0c5cf88c90e8a1bac2cc8b7f16f647ec3518b7307c21c5a3a2c56f170e06ac5b78703173e02ac057873911920e0c5b3837d015a2dac041808100fe017c02d805d14ba296c52c8add010a34d45b9890311fe2b7c8fd841514d62dfc4fd898f0f7e46ea2ccc6e10dd6166238bc0ab015e3e544734703815a2dac18980ab015e23ec4948e572a7e03c437083db0d26233481888e683571c0c47d80f1125203442b78b87015a2dac041808100fe017c02d805d03560c8471384251bfe3384649916d1c022e6c5358b3f0d261d12381c0ad16d60c4c1be87030e2e2e3c12f809b1d2641b402b4717973e02b45b5837d0ade1c0c38b8b9b11920c845c38083010201fc02f805b00ba1d143518b7b2a821f5ca2b47458ade2e1c1be80ad16d64ecc52d8d830fae239c5c583db1ad51c5e1899293080624cc724846308464852381c0ad16d61a460228b770e0601e43484703815a2dac0228b771602498c348c0ad16d61f8c3ee8b8b171e3854741456f8ade2d9c1c18b6f015a2dac041808100fe017c02d805d062624f434886af14d61f5c5c5823f1c0e4a0a357c86d01351a460568b6b0626025c5bb80570fba3a545c7466b865a54b22b7c37d015a))) (q (q (ReplayFast.packedGroup 6 0x474a56cc05b000a4da254bc05b000a46b2543c00500b62e220c7c00500b6063a537c00500b62a5a534c00500b6332a29fc05b000a14fa46cc05b000a2362530c05b2179294e02d8b24949f00147864a1d800a3bb250bc005248527ce02d800527211ac602d86b087d7016c1f549ef800a2a1a20bc05b000a105a4f2c05b000a3bf24f1c05b000a3a9a4e6c00500b641fa4e1c00500b62c524ddc05b1e0126ae02d907c933b001402d8e02932f001402d90e08b8300142e0498f80b627ca33bc00500b619da4c1c05b149d260600290a292ff0014857497780b644724b9c00500b62cba4b7c00500b62dc24b6c05b000a440a4b5c05b1af925a60028b0c8c6b001431a4011800a00424a1c0051285259e02d8005221d251e0028946928300144a0495d800a016c6414953800a016c4bb495180b600144b9494f800a016c4a84945800a016c4b64091800a016c048493980b6253a49bc05b12dd01ae02d806a9257016c4b5492580b6251248ac05b1da9236e00290c0849f016c12748bf80b600144b448b9800a016c751488daa223aaa3fdcee714d227c232bc4c9138918161f6920a88634a14218447797a6316c3ed8c62884f194c8f8440986ee55141b943c7a42e4ba2019c1fb0c8200cc84043719252109a0e5c32701ee0d7209ecb3f11cd00fe00294ad1f96526a01cc64d007249ea01dc8c9124900e619388b5020a0dc2019c5ab1e4611dc1b5400983f655aa002c039006600241be84091b6a2d6c0028b5500762cb41c28b310cce122201dc033064200e4204888d16be00ec01f92450c9a041498b92bb24f62d141ed82cf1602488c2578b490c0a16e43638613169a0f1c51f403380120df42048db516b600145aa8b3507020e0c5988b2d00a60cb4335825f19a204f432b40098012072c20488bf168a22345af8db516b600145aa85010065072e01c800516aa10240048b451f1e1b8445f8b5109be36d45ad888d16be072c5a687fb155a34d45578d83201e2d2406882fd16c6232447f88531eba1f94598400983962d343fd80091559072e3fd8aad0e5e102401c800516aa00ec01f8645039622fc5be85af0c25072e0e588b91661072e20480390c8a00145aa8313127a16ac04b94c303ea072c467d1570ec11fee6da91e0881310245988313000a2d543fd800516aa36d45ad8b3d0fc62d4420483ad166110262048b3c80131cbc00448c7864e53e2462d43711f20c4474048bf9b6a2d6c01c8013168a00145aa877b2a4922f62078fc091732d446da87e516b522366b18038881336d43f48b5a827b1e1c5ce404789be0e4468295011e5a26aa01ccdb516b604f45968039166200145aa888d16a2011c76487e3166a2cf4105c25f20da026a023c00516aa00e4598888d04162d345a88b41155e2ab46c1872f0812298459e84df0a022d647f08b5f0626089c1c884891e5a011ca34488d80722cc45a0800516aa2234556872f29fe2982446c00516aa1dec6da8b5b027a2cb401c8b311d9222ec59a837d28f1082e6da8b5b027a2cb401c8b31000a2d545a8820b1d922cd43f18b3d0d5e025a105c03916622d040028b55155a1cbc2048a61167a082c04b870b29851fee02b8e948c2f0c4ca9c44099b6a1f8c5ad413d80722cc46da8b5b027a2cf43f18b51000a2d541d6c77b04be37dc183923f298504f60028b5500722cc40298142807336d45ad87e9167a1f945a8861716820eb459688bb000a2d543bd9001007200ec55b8dc9027a1024070856b16690eb60028b5504d636d45ad87e9167a1f945a884d10ef61fac19583ac8fd7338435fd4c3227d13463bd84d08c2f00145aa877b1b6a2d6c1c28381165a2cd4268c321200251149ac4409807200ec8d0420b89be082c2b84249884a102201ec92b0491002601d803f0c2a0b6437584d116c500160028b45007a00246ba8b3d0fc23634598403d96b600240028b45007a2d8c1cace5705373f4c1db403d872a00145a2803d0c2e174414d8651872e38f230bc03d000a2d143208c7b09ae136c07f87df1662558c815403d807a0a6e3ef8b30807b2cb414d8b35070600f401c803b007e1f5c7648b51156a2adc53d8dc91b8a04f45ac80ed0efa20c45a08e0d072b1f7459e429b8fd608fe11f8953010b0e7411f8313050a42645808401108a32943db877f239a12c407b80568013002459a893916b61f743ef87d7167a2cc45a8823f073a02148248b00808318cc50e4009801224a45b1400992722d6c0028b4500120e0c1c08b2d16621f741378b3c801324e45ad8005168a00f401f87d716a224f44998b4d16be232414d8aaf156a2ab40208a7b1a6a2ce46e2832916b2002464c429b92724782044c4ad01fd00262e885cd212a1b945a440059b6a1fec5a485b9218e2d6c3eb8b510ff62d240028b630fbe2cc4494800910622d643b788450b7228fc5168aa1156e0c54044829b166902265ad823f1e1e42ea004c00916be1f5c5a887df16621f7459e800516c61fec5a48089168238345428765047e2cd414d85b9218d0a6e0048b5f000a2d8c01e803f147e290c0458a7b16721f0c4298d808113181c5308699147e34f44ab848f0f6e08fc59a8ec501162cb459c921d0626107c02f887121062e32004c7d716a21f7c59887dd167a00145b18607007a00fc48e884311e23e743b28007168229845218a7b0f86) (ReplayFast.packedGroup 6 0x426c830904c9c471dec2598e231c5f0c84195911a9c471dec32588b6957b530c87a464ba9e212cc9788e6d1c46550c87a8ff71586171c08788b504421dec706881f1c76210c43181bb0c9638bc7468885110e2224963950d157a144c1c98054957b0df432280272ac6532c6018abd212e2fac1fc8c00957b22ec5608aaf07b6360c1e88abc9c771decaa784b325e239b412f82652a86043c7a34e2d8ef6137c2e8812b0252129ca48848c9c4712cc0878e1b847239b2708c78121cd2dee0878b7a9c1f2adc52f8dd90926277a01fcdc11bb200fa6b4c6d30f69074e189845b1ad248740e994c29c132abc5228d8311ae1a4c80794af0379366e40f8e0c99ef0c6c08a80e31b3518d64648a5d158a2b4c7e5873111c6239c31a854b13552e4e3268cf68e1b1c3472b496791ae259a550ce15237d259e514896691bf21c47b38a9f03b60ca44868cff06f5003661385b315410006006800117251f263e4869d0d322bfc49247c9960e307435589248a7f23747d2906b124e21943e44209862624f460e84190722460c22d8baf14460f6c5c0815106a214fc7038c3e840703b41c18dd31a7a179410486ab0bce0cec52385e10406127c3f4822c8413229c46f834a84032a246e98c1d1b6a311407687e3187e0e0c45288a9115a16d42db8f7920660d341f382011a7a0822100c221160e123c24b87b7125601ac40f8831128e287c6218201100a202c2bb91808413374c6da8c45070630740768b070bce17ac45685b50b6e1aac356834d152e2f246e980ed1b6a31141c1834d044213bc104427b8b4616a449e93af160235a40e981f9014e09ea701ce692a22225a6fec6391bf938060fd838d07da106449e845c9bfb137c79692470ba239126f8c9270616222448b4deb9af2460c32e4b7f8622532a487c78111662b0c121890f16fd378e25986450b5602a4289823d00a902a625986450b563efc05491a883d307a49ca80188d2f146434b866e9bbf19442e84dd9956e297c5568d352a5d37461c485a90b46558caac4dc3a53239aa6ddc3132739224e22c889308b936e65258a451faa370452d8ed89b6f24f4189946b243936765e7900717a136464aa885918c1363611e8a849b0b1a9ca524d7da95a277a6bdcae926f935dea398fe49aeb1e1c3c280f7198535be0d9876283e707cc09081609adb00642d1870726ad008601093de9ad727fc8ec4b939726127a27cc4f90c5d357e3728d3513fe240ca5689550ce207144ef4d4d81da001269dcd3513fe464a698c3e512d9063e51f8add1a7a2b4c4ab85e5092a063a596cad3165a2b5a696c17d07a513de6b784f69a47501490c463b841a09a2219c09f08664fc22e7c77f0b9e48c223ec77f08fa1eba192c3250c753486422942e939327244ae4d19834e5542688c0e701de2caa686cefb103134268e38018885310a48414d05a1ae427c60244dd82061372680c391065a097c9124cf7896638343e8c8b10fa116762d3851289bb0e9c98644a589ba16842884281824241720f4c053072e167403e8367094a0a0412b937303d10a0614082c905051676257859d0a2533565e48ccb9b6a44123e4c7c91f4932ce94685a30b523dcc00c4b2d9faa2b745964c9b8982266a5c1c7810ef62e0a649cac31c111e9e3bf8781116238543d380fd02ee180c03683d2828f051c1974c878646444a642c0a3013e1c82205c1b308160d72298c77b1c1e14c2641c77b21d21ec234aca45147d065603481950d2931de6a08f0898e3350493648c59bda3e3c689886d275114c642189330376350429888c4973f0a3c145889097373d9404c4b97841a10225c9c06b14112e460f08e1088130cac2044b8f87b20bbc9f84acd81fe04a490c450f8966143c2898581159a04347c94b7196e214825c5cea11229001e6bb82bf1b22001a5c4c10f0c052e1e2e28f9897071dfc9b9947c89ef254427b4b7f80f650425bec32124f52dee04c85fe96ef028c04f949296eb180c25a8b008aa722d42a94b739b0e23e4740831126f12dc650c895c96df043c2e280b384ca02ca152c4e50f8d0966087825905492dae07f836901bd2d9e03b8f29059232925b1c5c5020a0e3431b80c696bf314c3318c392a2e4b3c052886b09823eaa5aed3272505005e4588017021d2d6e71a94c31d9a00625acc4b50acd2d5e3c5881a96ab1dfc3c080f6969b0ca45a6801896a308c40ce496b833e25aa084cb510212171c8bc85350f12019483082a1258a0b4c7124b518212008c0c0809f06522d3621693f096933ac41ab453985424cda1abc0eb11c504260c0810926c60cbc21688408213042419785c703c2077c9a78b4100c904262e3832f01423d4c0f0934f00ca14e403c818107b2522410a8fcf0b8e0604929860303be0784084835706f104262e3818124a617f430181df03c204240aa8378968b31bc7828c5a968306041e988410a5a4c6486a807c967b39d4a6f9488921f1dfc3c0890e967317540c18688966f236c4814b359052209c48a4b3198a230dc93786e301a23112597c06911210ece11c83b2965b297c7fe403f94ba00fa368c6d11d0235048924b2b92822452592c95112292c765c0845a80b7016c6424b1780b641ea05fc05b21910016002805b017d2c56002805b1d35224602d80051121277e002805b13bd2c3602d93c295cf00149264adb80b6)) (q (ReplayFast.packedGroup 6 0x1c0c6238203041624f46da8c4504f62f84583881f1c2a062c0fc845f1be231243f487df1ad2302c6208c1d0ef637b49328c2d0a7e54cc5608aaf155a0f9c6c18a891a6a1cbca2e8915124a3f6c77389c312ba23fc48080cb85ba032a5c5cc3f1b6a31143f187e51816025c5e44a1384f62f843818c47142616a45c08bf701162abc2d58c0b00fe36d462287e91792460c7648bae94270f6c509881f0e06311c101820b1b6a2b0462247038e06201e69c8c3e8e0701fc381893d100e2e2c7818749112a117a5c5c807127a01fc6da8c451b8623e46c381f908be0c4c57ec7e51791201e6a085a910924842381c93d0e06350436685a910921d7c228889c8e0724f43818f031b0e22548134703927a370c47c93e51b0d017615382a10e0600642938f8500b9111e15382a1037200642938f8500ba4d92175ce3312fd032e40288070eea150c2ba8b8b0a3d01fe6da8c4504f62f8417580cb07020e0c6238bc9175e558c49a83130b464a3403f8dba85d709ec5f08db5188a111c62382eb0b463b743a8c08317ed0bae49e82eb113d111e175893515fa227a175c2eb1b6a311418985ab05ff44dc5e442eb88720bac223840f04f62f841898bc90ea21b843598c4908322fdc6828ccb187e0bfc623808b253d0bfe6e182fe8ea30c4c5e48445087e111c6da8c4504f62f843b0875f0ea2311c8788aaf011610645fb427b9ba20e2449e8db5188a09ec5e487e90fbe1f946058c41187e1dec80093bd1aba395e211955884f736d4622831304f61abc620823f1c8938e661f8db18fae31026b4cdb5188a1fa43ef87e5181631043258c3e98f70c4c1ce845a8abf20ac492427b927a36d4622889f0abe28f45808c0b07fa1fa402b827b17912e5e0678e04967f17446da8c4507123ad48a0452b9b6a311410588bb1b8223745838c3d20a218d209ecdb5188a2f2489b8db5188a082c26888bb155e360c5cb852b167e0f6c1f6813c972f16bc55895610c82136c63d4b3f9b6a311410584d1183a22ec5578d3d0a5636c42f2452b89a22374346800920a113462958baf09a22cfa295cdb5188a2f2489b8db5188a082c45d8aaf1b060e241908b9706b637bc71c928307b612bca6c813d103e1a346aa8e57013235a440f80eb0a564e4a72bc389025e102440f8db5188a099410c8c410f6a39125cbcdb5188a082c45d8aaf1b0604bc1c48e5704a60f6c58083ed027a12bc34686031aaa2e5c0874e5787120c848458b3f0da640045ae4e4987120c84ab1845929ea07449be4d939c722e5c671494b86424b7c3638dd1127a47b43ac894b08763d14671c10f1b262dea4a5c32125be0c4c22d835b2ac608c4994810f11d900e60fd864901e2252c580939f00722d8266dc23f179133065b0912292df1f8c605420b9b6a31141058bc912de450259fcbc91b6a4504622496f9b6a31141058bc9070a2ebc06584d1979236d42688c4491bf15fc09295610b9646cc2e890710c5d082e065820b047e30fa105c0cb1b6a31143f187d71816082c62044dd944e13fa085c1cf2659032e6da8c4517c20e041c18bc9175e042c06542819196237a085c10b03d3193426e82810c9a07a2140c1f10501042e6da8c4518161f240858c408f9336d462285f38fba302a085c7e3075a30fa065cdb5188a0e0c5d783811792032c6da8c4503d631043ee826f1815032e60e8db5188a0e0c5d78381179230b455880cb187a1f246208adf17ee022ca1f8ad10eca17cc6fb810b1891032e6da8c4507062ebc1c08bc906fa032a4b0c3130e4d1f265588c2d183a36d462283811792237461e90510f92310c963876f0bba2b1456988e728760f6c6248313125254fa3e4c8dd0fe21f2446fc4991f491f266da8c3d188a30b43e48fd515e21f5c247829f187d1f263f88ac515a6239c1a183351dde28c450087bb09323c6462445dd9faa28a419c8eee8a7f36d46228bc919b62ebc723838117c213463f487df1816134462042ed9b6a3114450889705da21ac62087df06262f22176c8a1112e0bb42c8801903aa0784370885318923ddc1ed8db5188a3c3c22e43eb83360faa235c77d2a8d112668c83d086c710bc46f42bb88a211541b142038a7e2cfa100caaf01162fdc46e8fa51b063ab42ec83db06760d1c20c82bb19821aac3e48961040247145d74201960e23747d28db5188a2abc6c18ead1256281c49b89bd068e0cec55b8dc91a7a08042f3846b040508060458bf70bb225bc1008bc900a23994a8142bb955e022c5fb88dd1f4a36d46228c491b063ab46e98d3d0bb22c1c7ed9167089217942f58e870b6a153c8fe892b175e281c100849e84130824557808b17ee374c69e85d92a560aec470844923fa288c9eb834c889323747d28db5188a31245578d831d5a34f45568b07185a499492895331dde24ac19e8a0108d61dcc4a342bb955e374ca95820911ba3e946248d831d5a2ab43978d350bb22c1c47383510692330435587c901c217740768a23063226248908d11185a132c7738ce284132abc0458bf711ba3e946248d831d5a2ab43978dd31a7a17641f3902511ce0aec3468cc106a203842ee8a232242082400481fb072630b42248c0a9c8f36d445d8c449c8b1f5c61f4b2591762ab44648cb52a662c920acc3a701ea0562711c4df0ba218ba325c77b1c46192c19688b69abb530c6ae4e3b8dc2) (ReplayFast.packedGroup 6 0xe44023825f213e240c1a3840f1632015c0a4808680df080462080150dc23ce484d806f06c70804620813d17c236d4622837d07020e0c5e48baf04be049471e924b0ba246cc31743478402050c620406f9ac604f41008c410dc2005479c909b068e0d8c3688c3f1ed6009c0378bf68da336d4622820118821f945e4804712dd0d8e96b8db5188a04f41008c4111762ab469a8c49002a103c48088532ac6139c20c9367004e2fda1a3c6e10402310400a83470da2426a1a3c6e10402310409e8be1002a1b44624834717ee0d8c03146d192423ee21b1c78304be416cab18cd10e4603fc0958879245d0d1e1008c41002a30f484e83f308320ca480285d1194d08061b184190402311c1a38363002a01be677893307e621f403790591b9a4cbc10d45f392660fcc20f8cc912263d9c8ab8889203d0d8e6da8c451c8a1f241b18201188e24846da8c450fbe2f244218313193a382c6a04363868e0804623813d17ee1ee400a802706c6302c41c893310860c4c677921d0756382c17c8d4100fa539c47c440792421b4410443639b6a1f74622434784022d4a104c921080d080609e8be104022fdc0458aaf18f908066da8c451c8a08246da8201183a0d1c63e8aad1a6a31141b185f28a570b844ef407f86561df4418829f095a12d4197807f02ee53ea268c7b111360c4c1214499902a3bec44d436398920054259829f1aaa310c84d9006868f31f41008c1d1b6a311400a82090d1a0d1c46e8fa5155e360c47383db21361b8420c913b0fbe2f24996950303a22c121a3c8dd04123e9462483af002a30f463e8aad1a6a240c140d4ad1c1d08261ca8929002a12648fa945b0fe20d8a100c8dd05020d1c6da8c45002a30f409e8be1041622ec5578d3d0d46360c26885d9160e238c47383e70a562ac41ca820104110d1e6da8c450416005461e88bb156e297c5578d831a7a1a8c46e813d17c22cfc47188e70a9e17ac9288347072a08266da8c45041622ec09e820917c12cfe4528fa5258e178c20f8f8b0dc24bba295cd3d148e17943b987711a2113464538d4511cd0d861f6832306c20d741ce8244827b332c0278c491ad2311c6828c43066600546da94c71792134409e852b0dc2426c2808cdb167e198468586269a0b34146b4cccb080636d4622879317921f947d08c3e9a0b332c6da8c45002a341461687f1066630f462392c7041622ec5568d35009e312484d8df30a56103c8b684d09abb20a41f18ac0872b24a41ca4d199ac63072682ccdb1a0a332c685c38909ce1394132826722d6010c9be4d059996336c6da8c451e5a097c13385d117921fa43f28c0b187e35747168fe31ae1336e1908b9d2466558c66584e72711332e6da8c4518821f5c3ef8cdb187d2e761c493ac9633103c6da8c4506f61c8c6b8832917922f84a758bf6907b1744154950681970b94065432b8656109441e432b907a103c1958c410f1636d46228c4916320aa45ce8c4718fa2ab469a901910a6205c4188e4498fb082c7234b9d96320aa441e878b085a54446854b19865631045fb8b19187e36d43eb8c44907b36d4622883d187e0cac6d8483d8f16008c58c8bf7200a4c640d3883d00fe12d414f4b1996322d4e6b18c46963336d4622820b1a9e1e2c0458be1047220c43da84b5250524160d3801e8657013c00a8db5188a312463e840f0656311c7d2820b11762ab469a90191206214c84d91b31e5d0cae63e840f1b6a311400a8c490f160cac45d8aad1a6a1cbc0118b190b5e004c5a9860f120a13044298f2e86570df41958265173931f63c5802306563fec132811306e60df46828c4719962fdc77b82a918f934166da8c45002a2c642d7801316a6468a665c37d1b6a311445d8aaf01160e245f0443383b610ca027c04f10f7554c5fb404f9b6a311400a8ccb188e082c45d8aaf10f62f841908db51996311c1058a93009e30b43708c45084a35c4668811309a2469460e4ccb884a24746c54c7da4be21e25c5c1c9039a45625bdcddf2a3d288e1d09108942704ac31742c7821e0b1c5bd488786523c74367cd1907b1165e544880c85db36d462287d70fc631047a88c0a84f736d462287e50fae2f249b38c4084070e4c194907480ff4e2c7ac401580fe24f413d88870d9e311c2cb868d002a0bb43af401580fe005463e8c48802b01fc13d86cf188e165c3468203041636d462282ed00291b3e4438889127a21246c38d410d9e07e422f875f100f0be430bc1e10b2200622cbc203041609ec40f8db51f9a3112176c27b00fe36d462281f903ea3854a618e3884f724f413d8be11b6a311430b8c0b1af22f241c08a130d1a1f7c6b48c41183a165c176938514463aca176cdb5188a201c623807f0c2e302c6bc8bc90fbe31044358c4914261a3410185ab127a214c37088ff1a6e0bb22cbc5af1562165c2b84a138c2e302c2d5893d1ed22ebc4038c47040635e45e4807f10a609ec5f08db5188a1f7c620886b298631240fa875f1f7a3b22403cdb5188a185c6058d7917921f9440346179b6a311430b87e3187d1d4649e904318ed185e49e807f1b6a311413d8be10fd21f745e48c410626185ca6188a1188e1d6c10587508a7f0c4c703407f971614fc621883100fd14fe29f807e8e0716ac44b407f80fe284c5c58db7179224f46da8c45112e16ac89b453f80fe284c5c58db71792)))) (q (q (q (ReplayFast.packedGroup 6 0xf4c64682c5028e123451684c1156e01946d54a2781a204224fdc0d113c736d46148c6f187203847778d3d155e36544528eb3279601966da8c6f17da43c403282ca8cf717540688d950d1214b429a832f170232da0a9c32f01bd051e2ea86e10cf6183c2608ae1028e037a084cdb51f4a31cc93e8c6f26aa430c639927d00cb36d44518d951f4a0194a8889e3003231bca638c6526aa295a032cdb5298e31941948c6f013e10b4084818118fe30a41e9931910821b8438281df05fa17545a090d518720194734807d0ac215740a98dab0a2e0df4521837921fe29ec125881510a61f0a0a9cdb50baa13049b08ae10a12143406f81530cb5278e153842b25c521ce439801882d736d458d8c0118d205ac0b384d08a1f19342874839811a05ba08bc5b9107228a408b8a8b131d27260688014931f20145cf880292df22cc6ba49218ef63472130c26106d523b63c48f9e9103083c65d487d93920a4a43dd14515a121e62b288ec907316e4a0986109067155430147c98b8e3b7494d85330d7a41843458b810542201c1eb88b3159d055e9f8955100ee069c0ab471f842a1b3c80946d18ef63c8228ccdb51801134628e85191655111e19083771f6e48621b1c9251e550d1e3c58f4c84f70ca47908ca70f0e1e14a44812922be0dea0aac125065244e431784e51fe244341bd8ffb02aa2dac0be89d284170e341908a4924c6349a100c7810ef62d549b9838d1a45052674c895c827b00444d7407fa5de1272037c77f2309013e18d8946802b0804620806f002a2a4c6244015809e311c03f906b188604f45f08db5002a31141058201188201bc45d8aaf01162fdc5568d3511f6052442d94ad2032426c2078adf17921f9461f877b16b62aec0958ffb2911052600a8c3d1b6a013c6238c450416080462088bb155e360c09e8be100fe41ac81d8b0718863614a54806b144e24940458bf7156e297c5568d35010e023437881bf0e722b7c2cd87e91791021e17686ef12b901fe09e8be1009e311c6da8015188a082c1008c4100de22ec557808b17ee2ab469a8d83187a2c1c3f8807f18923e9481d808706c640941f3893715320cac0a4898f13c505261008c4100de04f45f0804f188e36d400a8c45041622ec557808b17ee01fc13d8831029230fa195c6f127da23fa13dc0151b6a013c6238c4504160804620806f11762abc6c1813d17c2022c5fb807f18920d8c81283db068e414419588630f06205413d881686c70054027834720a20cac09e8be1188e36d4622820b0402310403788bb155e022c5fb807f10c61e0ca3f8fa51b06207c40a8363098a30fc3258efb09a10d8e09e8be1009e311c6da8015188a082c1008c4100de22ec557808b17ee01fc7d28c490f06218c40f8815155a34d41a390510656205c2238c3d010e360c81d87f1160e24dc58b89fb06c6107e20a89e286c704f45f0804f188e36d400a8c4504160804620806f11762abc0458bf700fe05267d28c49155a34d4a56814921350d1e1008c4100de04f45f0804f188e36d4622820b11762abc0458bf700fe218c6c18fa50f06238c473881f07b60bfe40a8817055209ee02e8e04810f0804620806f027a2f840278c471b6a0054622820b11762abc0458bf700fe218c7d287831b0630f429e86a711c6207c40a8f870f9901fe20f923c80df36d40278c4704160804620813d17c2311403f806f189101fe13d808703c200541008c41027a2f8447d871f00fe2fdc7b5806280ff005447d871f009e3e8c04381b90dc2311c09e8be1187a2c1c03f8c4318fa0bb65578aad1b0634d445f88fe80ff09ec1008c410ef6021c0f081db027a20c498c807f10c6140440a92b32a964d143db427b987e021c0ef81e11b6a08046208c450fca1f8c5e491551815021e00a82011882021c176872509ce164417f827b187d0bfe00a82ed0e4a164404382011882139c7d542ed840231040438db5188a0edc44082ed1f8a410417f42ed8402310404383b7110236d46228c3f0fca2f2412e82ec810f36d400a804f188e082c1008c41188a04f45f0871f00df22ec557808b10f5013e1008c4100de013c616834706c607847b5806f068e0d8c1008c41009e30b4043813d002a009c5fb83f31c4a2b0c555436384023104037804f185a021c00a872509ce16447d5434784023104037804f185a021c6da8c45002a30fc49983470e4a2bf41899056868f24cc03781e103aa36b466a41498a0225ba043d12f076d013e00a8201188201bc303804f0e3d01be0378201188236d4622813d17c2005461e8f391892021c616814907022f2456f825f213e0d1c1b183072ac630fc836896e86c7097c66887231916044c64d4347868e2b4c56e82011882097c2078b1919a2044c80e8c8a868f08046208adf213e005461e94d31be6214c2078cd1116637da0a4c087185a08046208f39189201bc6da8c45027a2f8400a8c3d11762ab469a872f0292229c45683171be652b47738cb513bd052668c8db5188a080462088bb155a34d40438c2d1e7231240378dab0982052462192d720de23fc3b488531f5630fa0a4c20118823ce409e80150f06531c43188331952009c797881717ee017455440879b6a311409e820118823ce4624806f002a021c5e4802717ee1064194914b15862aac8a040879b6a31141008c4106c622ec5568d3515be) (ReplayFast.packedGroup 6 0x26d2332cdb5298119866da94b88cbf36d4966465d9b6a277232dcdb5109d19666da93508c4b36d498e46239b6a4b0a058cdb5016101666da80588c2f36d453945d39b6a19622e7cdb517a516b66da8c508b4b36d458d456f9b6a196a2adcdb518d114e66da8c6e89fb36d460a44fb9b6a197a23bcdb5186d113e6da865c889336d433044339b6a418a217cdb5184d0f2e6da8bea876f36d45dc43559b6a318a17ecdb518b50bbe12d827e85d320fc210949c858b52b452942c1961e1f5c58942b397da1a4c5f142a3905645148c88a5b23a909de85285b9018a3a145158a2f0ce108666bb87cc834b18dc0818ae483433214811415786c61cc2088c0530ca6261a068cdb5182a1f6462d406580ca314a064cdb501a2005461b85b91662007463790970cdd027604e842f06520344064809f02220dec0d282ef04ce0f441ec8c25034e061a088c0c901a2028c217888705e647d2064c15701923604a2d81df0d6615ba064c32901a210bc0ab81110e3e2d2c6d9832901a210bc0ab81110e3e2d2c064821d116e083c0eb910b10e2438c1c9907882234fc4088844882af540c194842f06f6055c45b82192aa609a20abcdb5013a055c867847682af0ca421780d11ff64fc406e81a1055a0f440d381568383169428641a1885e3fec19480d100ee055e0c3843319d1027604e8329085e0dec0d090130dce0bbc81e82ad00f601dc1608329085e0dec0ab860b11621dfc59e801910e2438c2c1889a83430ca4217809d06f6068410a82ef07964fc20d0c329085e0f640d3809d06f6034470a9503034207040ab83b700463fec10682770f6e02840d5862f0c5213f427541c1813a540c0d38e1501560ca4217837506f6028c0d282f705d21744151889b0f6e156c0e085ad09f618aa151c355192507062ad908d0b5906860558329085e0dec0d0815705ee321487141a1865210bc1bd87810341055e134886b1f56438c2c6890d20c90276217832901a2027436783d0813b0274217832901a2044417990e30faa32140948623268504469f882ad00ee554204ec42f0652034406482a30139032692f8276813b0a1c055811121c6027409588710031027604e811121c60ca4068842f0e3e2d2c1be81ff0226007406488bb155e2ab46c18a890e5e07049fe81568383214c08980d1002a429416c8c4f02ae1994406876f10d631320abc8e707b637d443881d7003103266da80d1002a2c6c6348c37212e2cc462885b9214a28fc56e8a45228a19c433788290ff2291c7e580c909a1044619480d1085e1c7c5a581df076e052a04ec42f0652034404e81c121c6044413b82a3042a0edc1bd8b4b02970e4c0964111885e0ca40a5837b171e0ca4217814b06f60dd40e08d8102220bbc22783d082230ca4217814b0382438c04e80190b1a160c0ab83d1034e3eac70a811082af0704871809d0032160c2c68329085e052c81e8fab0221052e217832901a2055c6da81130382438c370809d18de10bc19480d10146221c177829916960df415991c301aa554403c81a90a760b1461c8f65234a052c9168c28858b36d463780d1002a1c242e78625024a314c5f687c7177630a40768a9a85670ca40e08d8101a210bc051888705de39ca0e0c09d085e0ca40e082b3058a47049f842c581a2554403b81a71fde1b9a159c42f06520dec4388b8c83830274217832901a2070413bc3d1120a0f620e0c09d05e632520a9c31b09a1027621780d10142027c04e81df03ae221c87193e7169a220410e88850f610276217832906f60274871890d03b633fa04ecdb5065210bc1bd8c6f013a522412b8ffb22522f5204ec0a10652008c219892927cd007600e92c701a24a3a00ec01d1f4a219404e4147865e34b202ec81700ba2052088c37506f609a413b889a821303d406f409d803a47d47d2406585b230e200ec0d11b2a0074032832f03060aa43c5809d103a423c64f409d81a2365400e81812a2101960688d95003a06040bd85350ba6019434195110f124e6c655406581a2365400e817b0cfa39a40e0401d81a2007403288c920ce174c29a868902220aca00ec0d11b2a0cbc0a3801d07a60f5c9e282a10baa32dc0a9809d0211054e2ea81e103ba1a2c9cc80de803b034404e814701a236545c0852d19ba00720a3c0d11b2a0cbc0a385331022204c40783d9252239420a3c0d11b2a051c34586870baa0aa45ab806d2789051e0688d95065e051c2c8920d0baa2ce434692c120c2201c1ec82a705fa2a7c06f89e3013b232404e4147854221041eb82f905a6206c45886170d1504260688d9500ca0cbc0848f7103060072084cd95036a06a41788109003101960688d950f1214d40328023003901960bd8181111900760688d9500ca051c0a9801c828f175494d86891dba14b429a832f271d007661480d11b2a00740a381091db9051e6da80d11b2a0cbc4538c6f191a0f4c5f683db168e4dcc5dd401d81a236543c485351aca289c0ef8edd058a0072032c0d11b2a19ec0a98065028d054e83087c90d7a14e2032cdb501c21a340688d95114a31bc61489fb0bca3acc6cc8d3d1dba2abc6468064828f17540688d9502a603446ca8329028d0b1615392e50aca4cda0a3c0d11b2a289c76e8d65028e0f6415382fc828f36d433d85d5187230a40688d95114a31bc06f87890a6a35943708a271dba)) (q (ReplayFast.packedGroup 6 0x1fdc1e7885910b61a9423b85b1145242cc4f68d49145a4fe48ac892512da25740e183c48d4b216c42c8853104a208c2d2881f0d4a20e44998a330b9e08a485a892512ba06e43f384fd13c637b4ab18267003120e63b494328d4b16cc5a943cf8fee419c468882510461da42d283cf11222cbc5a085b70b6a1a94483822515a62b444ec89eb151242d41e2806b1272287c4cf88391dbd2d0683388d10ed23b2a597c7690b5a1694597489191a220942d685a5103e10442098b530b661a3c5a283b7168226cc44890ac96831a3c2d98b41149601a25a9c93316952d361be837f221a0eda1e7d06711a21da42d685a508ee16c41e78a2921663b2c5458d49199e4fe42b9896c8fef419c41287690b5a169440f87f712662cbc5a5c8f311e21b0c6a04b4583d6173c3f385fb09f92d060778fd513b217a43d190b48d4b16b42d28ecb120e25fc56989151faa276435290b50f462792519c93324390ef63c7955f0b4a156c2d68769104a05ac8338b1b103e2cf438f8b2f06aa23446d283cb077a3b2c51985f2967f0dfc1db43bd8b4a16b43b48825165e2344411881f0b6a0ef4539897f122a1a943ed85cf1466241c5698fd513b2398c85a43bd8be60a4449988d11466241c56889eb077928ce49993b10d8623c21deca3307792cbe46885b30d1e28a47658a4b0822104c597866e9673044c0928b38967b0c5c6d283ca9673081c23b4b1b8f1e2c6caaf4b318d064b2c00a4b2b865216b42ad847728760d5479087870f0a060c590d3f1190a1a120b5c78f2abe05ac58dcd63085d05ae3c7955f02d60a6c23b45f38fb6173a0b5c78f0b5a272434785b90ab6235caaf88250ed2181c373879d12ae506c51889ff0cde47642f98519063a05aa58ac8d7148a2c5428e866e9633132c24a8d24962b291452391d9063a2732586c0e5005d2a7e0708a9c922f249c48b496f89c63eaa48ec7870f0a0c841c693731b7e25ba426cc390a7236ac61445fb89be3cb42fd48478ef6137c5ca950e8537247414d8f908c9b211c3268e151725211e6f180a9108e2a1210bc4a90796085c1ca88bb153e4fba10bc9c909524f845f4821717da0e545f18af317be1c5c5834217956e297c556872f155e34f42548be31392358c7c8839517ba2f7c10b868f1dde0e4c4268ba4953f0df410bc929190a109440e8721153e07541bc837508c2085c1898d8b04d12076212892910392c1e2dc8aaf1c12209c8a2487190e23cda582c333070624140458bba95fb16cc59091ea957b0e9c23181b102b9029e0538abc95cb0c5ca1a496f8ef625ba570c78704ca553a3ccc63906d61e6400c42f5925a0bd42e54adb86d62dea0c7c6f3031d237e01188de80070c64001403b8dd600ea2f0c8ab0bc12a5e2d993d8843701dc10d4a5780ee2a5a02ec34700b91a5e46b86968e5322cc52b42018efe08022f9c3950be51c9603b94648cc7198c39446db8cc61b6a36ec6630e491b5e33186dc8dab198c36b401f8cc6007a0c3c663030d1a2633186d48baf198c2eb453b8cc614ea29bc6630a6d06263318188802b1a2400a46858d0a00520bfc17f0029060e0c1801482f305e400a452f8a5e005235ec6bd00291b0636080148d8b1b1400a46818d0200520bac175002905ee0bd80148303060400a467f8cfe0052294c52900291b0e36180148e2b1c5400a47058e0a0052380c70100291bfe37f80148d771aec00a46b98d72005235bc6b700291ad635a80148a6714cc00a47118e220052292c525002914d629a80148a5b14b400a45d58baa00522e6c5cd0029171e2e3801491bb237400e903a91b3237400e88e6919b0c5c46c42a38d4e0a8a0c7c5b9031d06f646681bc931f235c4c748df871a237a464c8c91619000e0018ada95b31deca3341d3873a074a567c0231905228e14f8d068ef3228c3bc4ab1919a46424f9d3ab13e5252e1f18d309197232c6ae470d884a1c323d3c39d12951a4645987a68b930c5c348415b8b92056a555c3931b45086e0da821a91ab235456c424781fe091a54cc01d29b92a5e1698fea8213174408442c1858216920c9c6450325151e2a390208d2f16cc34b4a9380f631c2539c02b1a2129a607f95208aff0e342bf4427884e1422030c061162921de3c18876926b12a4713402d805a2a5a202c935080900be0178a6894af1dec6614a1d805e2872524c36b1dc517d62108ed684030c9c10045f3a16217ca101d563040500e61cf803884b3171412c45f18be217d2302c3230c0902be49480ae94871714a924a2786523c7238dc6330e3527ee1c4937c93c721b4aaa49dd8ef639da4dac06d297519363268e30810324d4040455590da393a240c5550901244e1ce91688bdf1e042f7430380f60c0a020c5c50081243643590f48917122c2d64905a7b61462452d0c30a7122368429066910f11ec8ca42cb8596173a15cc0530ca607cc15c4865a986121a15cc25f00a60ae2427d3e101391a0e34180148d0f1a1c00a481d90e2244a15cc32d1b7e515415c468b8d160052409c7dd17b5121e12f936721ea37dc24388b3048d1f265c984b30c9a53c45a78e1484cf22cc3c382670f0a1f22408c77f0f0204a2403c8d512051f56185889a8f9304a41bd4109a7be042238fcdb523911c266da8dea801b36d400646e79b6a2cc2367cdb5168919f66da94d480b736d402d467b9b6a) (ReplayFast.packedGroup 6 0x482453b8a890ede0ebc1e7831508ea20321e7c5c70ede0ebc46885a514ee29ec6c18a8915aa23fc90489550dc21bc418a880d1dbe145450f868300d6157446e83ca862b0b7443e420b86aa14e417e85ad103e1a4c87b8ad11b0647cc8f783db0b5e16e423b83150b9e082c1dec7e109f9082e2598e0d150a18cc105890f0bf90c56349835521ee2b446c191f307b60c521afc77f1f110c5656b8a5f0d261b9439a81e508324cb217ac5d51e8d0b16a8786e684a31b141e742378a320c5c3a283ca8417171431984b31aaa466c5a782370a1601ec36d41cb83060f620e1c5cd1e65046604e8518816f152c2a8854f15f238744ab4025915a22ac453816b05fa16b42ad85a5004a04bc276842f016e146418f83170796046429c8829104e1a8c0e181cb08ee1b9c58a8a3f14b62b4416c81131bfe17c483341cb8b5a14e4351831707960e4c1ca85cb20ce103c3728823100d070e29c842f1392419c2d686a3062e0f2c1c9831f025e22b44558315114e09444118a3f14b640d459c84930386172c17a85cd0d4a24b4670840f22be48241aa41c3915a229c23b86e7058a184208cc519062e0f2c1008393063a0c7c217812f062a16b42d2840325260d7c10583a301c208e40e584650956250c46f898908ee1b9c08c85d50a521b0c5984119915a229c3478eef14621cbc4ff91590ce2070c08c40b789da10bc012816b05fa16b42ad881f0d12272483383bd0a721a8c8fe847708320e4c18a882328760d54101877b0aaa0dd456780b6904722b445588a715a62b447ea8d8304a217948f9833d07951a2640f83bd0b5a13b4217868f004a47f43738477025e22b445588a70b4a14e404e9067000a28fc52d8ad104ee45642f8d4ad09263b9c52944ed804a22b4453816b05fa16b42ad85a5103e13b42f88823262e0f2c18c831b23fa11dc373882511ee14e404e88290d261a22412c16b05fa0094276882323fa1b9c2f885ad07b60fcc5c08539013a1a4c83381bb0e3e1982411c3150a320c5c1c983cb15660414580912d096a2e222f8c4ed02d60bf401283150b8e17c428c831707260f2c559810516e917c64e490670b8e13b4012812f0b5a207c98b83cb06320c6c30b91fd08322cac5698ad115ba360c2f886959e0e14e22f8c47702d60bf42d6855b0b4a207c46e8b93166a13f46fc894089db009418a816b05fa207c27686bd058614647f68317079513b6012816b05fa207c2768519062e0e4c1e585f10402005c7cc44ed8d1a009445688a702d60bf42ad85a5103e4c5c1e58319063647f423b86e709da2aa429c809d10521a265c9883909fa2cd426889410cde1a546fc44ed9ac606a40b2868d02d60bf42d6809d0db6419c0dd84ec8abb1af4360807d04824ad414e92b700de0262276c71f104504363728634804b22b44558315114e05ac17e855b103e209429c88910712009434680fb0d1210bc75a810d13923d1c8338355047e09445aa8ad10dce401a07dc3890e8a422c2f88b5d0aba06ec00b919b16aa3e64063c0170e8a01541c4877f0da6094c063921109f614342c784ec804b0e2429c8315103e2c6c07d88b1021a422c087802516b9043645883330a720edc45385ad0b4a10bc75a85d108ee1b9c2b7810d0036419c4e0863514b63b4a086ceb50ba2207c45889d700aa173c1aa84470fc2036427e84a7021903ee40f831516360e2445588a70b4a3d1c1aa823f0b9e01544f6842f1d6a2d545a08b5d1602062c1fb8253197a2cd428c80fb14620c742328a1696ab3d1ca2c8acc968315bc3f084fd167b169c81449ed871227b258dc3890b5a1a4c351842f0b8e27b68458b5d096a180c2fe86d31c1a2e1c27d4891904a14e44558315114e05ac17e85ad0ab60f2c18b8519013a106483389ed11221a4c351842f0b8e2cbc9b2801507b21a140dd8515050e1b841aa871f26ea401a448c9ed104a0f2c18b8519013a419c20c8539076e22b40b582fd0b5a156c4488b1b1d8610bc2e38b2f1c0a4d9434283db03761b8438f8f76965f171c6e58603095a39d40c14b1b862e14644558315114e16b42d28a311a7a3f5469a8cd714b62b1478891f3117e0f6c47f83d10dc21b9c14385cd101a145434149ed904a0f2c18b8519013a419c20c8539076e22b418a88a702d60bf42d6855b0b4a207c34689ed085e53f45188d3d1faa34d452d8ac509263c448f98ead07b62cd470283d112a206a416b86df110215843db49ed8d1a0f2c18b8519076e0c542d6881f11220b0e20c86bd0d822e049b2807d07a20b0c14e806f03052246833831b06320c5c29c8829115a229c2d286e5107213443378a4514b62b4478884931afa240a41cc539115a229c6b083e9157e19844ff919c904b207c1de8b3d0a31208e45688a70dca46e447f467f830619fc3bf88b68fef35ac518461988320f444b292ad08b6404ca4343cf8d8601f20b5c78f2abe05ac40f8519077b24cc80f42678b5a1b942d98b6883a746348ec41558b9a0554352842b10de099c766416b8f1e05acaaf881f03a616b483386e516a5074e40f855b0f1e557c0b58b1b167a17643b483bd079e0f2c0e986188d4b1c54388801883a724cc201835f25262d2c0e988f903661b5403d82451e4e24b49db4619a0ce234423b85b1145628b48ac81130c3223445148ad3100d0f3e83388d1104a208c3b485ad0b4a))) (q (q (ReplayFast.packedGroup 6 0x1dfc3c083950e1a3f4c13481548177003c83380bb072a1b9a05dc00f20ce272405d81578b720e5423b40bb801e419c0b582fd080e14e42ad88271052009405b8395139216b429c869306aa1dbc46b85a508ee28045158abf14b228b451791f30176032433881910a36055a1c6c5ad085e1a3c2d9835508ee1b9c32d941b0dda297477c8d59099213342a34223871a42642bf415580860dea05bc00f0023006c833400f82d60bf440f8011016e0f2c0aa800f047244220aac0b706420f2a007c16b004a156c007842f002202dc1e58155103e0bf43bd87af091e088a162d475025627ea111c2c52a1e11dc2d8895704ba28c20aac2fd0b5a207c347910904720bd205bc01102d60bf43bd855b004a003c1118519016e10bc0aa85af0b66093c7e443078d161a142ab8e40851b0cbc00c8e8d2902072a133c6e10e2a1a9439894c30b2a1f52127cabb0e2a2d6a0aac2fd0ef602dc2d681550dc21b9455d85cd1f91055605b842f11a216b412e8a3104ce2b4c5688a29148a1fe41278155085d099e12e8a31085e234447f87f30fea28ac517824f02ab3b0c3378155076d02de21788d10b5a169423b86e70b6202dc12e8a3114b2093c4ab826711b61cc44f888ff295a13dc27887f31df1093e40f824e84bb234469a8a010fe623fa111c22300c505660fb8158844705ac17e8011001e10bc012855b0446552423b86e70b620bf440f8e8307961dec46885ad0b4a1ebc247828d0a721a8c46d825d28350a363bd87af1466441c499885310da44542828b4b11fe1a3c596425d8fe63c62111c81f05fa088c74183cb0ef610bc46885ad04ba1a8c1338e3500320c1c12f812b0e45099e2d685a508ee1b9c59b425d85fa1dec29c89331fb1088e3bd886f04ba0c243e9889b110e1eba07dc8a10756226417c82f307aa0f440bd88b31d22182a008c81f02d60bf4012800f002203ec111855b06aa1dbc38f842f11a209342e6826707e623dc36286c300fa08f497a8a930d4a0a1c14e828d081e0f34904868b15a214542cb428d8f6222cc33f83d284cf05ac17e8025001e004407d855b085e0d5412685cd04460ca420c839106ea32847a28811025604a435293f1003214bc0bd84e10d0632b424642238a3205ac17e8025001e004407d855b06aa1dbc38f842f11a216b411185390d4608fc1e58623287e0f8456385b70b6a3ddc7d38a8d0de21bbc20881fe8447207c5a941ff929e016c50f943081f7156c1aa8267085d004607d85190b9e156c1aa876f0e3e003c21788d1004a05ac17e85ad08320ca4126860723fa0edc14685b30b6a00448038ad315a229e454484ed1b8a1f84111808f03fe1822276c5af05fa092c1bd82b7902222da111c55b06aa401c56b8a5f15a22a245698a790ede1c7c2d2881f1b8a088c2b68731049f1a343518694844723442678a0d142228644a78edf1e220adc4bb4011885e16d42db85190b5a169437886ef049e00444ef89532412283c5698a791b8a1f842bc4011885e16dc2d285ad0dde16d4378824f049a47f41db832908320b5c0ff87e1002107fe14382dd22960f4429c83db0d463e9a008c4fd0dc216cc2da85b70b5e1dbc46885a50446371453b8a89101a3b7c28a8a1f0d1600440c081ff0032060c26d877f2095088e37085b50b6e16bc19485a5098215e49a58a0d2462250c1e58971169a088ca11428d8ede23445b48a290dc21b9437886ef15162b4c2e6920913be0b743f0880d0a2a339c341868d2835093623b86e7264103ee2ad8025001e10bc0b582fd11f6009c1c4835506421dbc46885ad049a2b4c87b90070dce173407d424d8642196c51485af01f7331c5aa400f82d60bf42ad881f1ac614e44148827001e1464126828d06aa14e407d823f0796022c568900724121b9c2078811200503ee47d8027116622c410080fb13d90a361af88fb0a7216b43d784b5051a009c19394e50712422a146c35511a2169411f860b0796062c045892515a248244aa897284b30d54a1d8ad10fc2022c2e7823f079509363bd864b03760d7c12682590626182c1e780fd051a3fcc63c428d879e1dec71a892f14d20062126d1090a3223ec1268239004d09361af81bb0a3223ec01380990ad5003e0b582fd103e003c3bd81bb22122e041af820b041f38d476e820f049a2d6a107d10910fe083c746807d02e60f52126c09f02fa22041ea420b8c9606ec1af8b8122121dec20c8b77159e22041ea817d02ee530ca49807d1f5616045b3400f9ac614e40b582fd004a16b42ad881f06aa1c7c10585c7001e11dc373824d262e157419189ec849b50ec5688d8315a629e456e88271052234417e85a5103e0f2c46e948d16d22cd45308a4f149a09342e787ef099237149e98614849b16f4a1d8ad714be2b4c53c8ad10ede16943f0802d049a13f44bd8dc517260a3426689ef076d003e1aa8539103e181c00785cf0fc213f45c984b31c1a2a14319804100aa0d9c45987810da611c676e8c92801f0d543b783af0bb223442d2881f047e0f2c1af832f001e0f3c05c818309da2b4c5688471145113b62e388d111fe4824370840f0d0a0f4c35e8b8088e31dbc413882911a2360c54488dd166a24e44e385c308ea11c444543cf8f0228e2007c3cb104e20a42ec85a5103e29dc6c191ef11ba0f3c59a800b001e26c21e7c8d114f62b5447f86f112aa) (ReplayFast.packedGroup 6 0x109e2e88b5486030d542138300889b1adc35d807c884f168c3a99563265a0bca180c355127a228418982f2836b0d540c4800f127a156c40f85ab0e06228418580a908ee06d42548882836b4e1c1db8853103e35e42d5876f0a72209c414801d0d1a16942b488710b1e419c2138505091e062c35d8957166a24943798a31133234d439789ff120e1bd413b91d912e605b206ac5110b1e261a054c93d0b5622841858d79270e015438184a90c72248a049c189001e24f440f809306023c6caaf80a901aa16ac31c88a108a21d8206ac1b501aa10e65bd83911af2012c1cdc057191e01f2054c00f1e36557c40f877b01510c0604985d90312003c49e881f073610e46fe877b16b6108c0fa812b1ed61d7c6b88ffb157616a413883008873024c0c4800f127a207c2548439089a2dec1c883130a7f35e402b9455075510e6210843907551136049800f127a207c22688971132168c185844b2a260062226c81f001e173c2548355127a3204226830b114216ac1de444d8736024c0c4800f103e0064477801f0899142e49e83cb0712374497e8b9d08aa18ea226c519076e156c1aa876f0b9e0f6c49e80a30b464f943af8759087611342288cf9251a33ac408861b0b161a1c2d983d91f320f2a1ecc0ed06fe2b921cdc189001e24f440f955f1a821d442d4839a81270624007881f0126168c1ec881f001e024c0da847b06aa14162d1893d20aa225c18983110b1e173c03e8561084e0ef223dc00f0b4624f440f886d112d024e2ec8189001e156c40f9563010a1d9433d876f06aa024c054c1b522123484a104093927a0f646a581f50eba19943848a6519c2223c07f8e2f08f63eaa042c477010a16c40494085801e10bc282840300722c041ff955f015202140dd80d589fa03542e74505885e141428c881f001e11dc25490672ac60f2c28586c91f7e557ca59827e8a170f2c21785050a32207c007818908ee12a48339563127a450c2858c772abe09fc9699109159e4a8c1678c790485142e588925c8a0b0624007893d17020fbc36389bf003d09fe1aa800f0ab6557c29c864d011613f453b84c90fc237142e7824b07220c4c8c180570505024e00784a90312003c40f80930796100c6e88b012abe09fc1ecc93d0ebe0e6e22888a084ff24f42b092d31c0e225c1858882812711dc1ed8189001e207c049851917020fccaaf804b0b9e09fc1db801f01da0dfc34685611d8a28ec4ad93150f6d09fe49e820303f6394c1de835481270ccc23b83db2ac60624007893d0ab6207c1d78317278228c44ea827f2abe024c1db81fb0726299492b831100321034090897503c509fe2ec83db127a35042d486cd0ebe1d640fd8709076e345c2e74189801e24f440f81892abe09fc49e88f91cd61d0c39f8dc3062216441b4d56308bd09fe6a086cd11e1062640f800f127a0a740c4835504fe006418588a10b561d2427e925905e71f842e7429d8b46164444b427f86aa24f43878c81243a1c0c1de85ce831324f43bd8d4b15c607d40ef8d711ff6062413887b08313097c3914071927a01c4ab185a30ebe111482a407180e206220ebc93d0b46162c9f29348831324f40c480190b464f9403e831120a9062649e81f508be4cb422e875f03c6173c2d5888f06d213f487a80d58fc20d52038c519127a01c40c481f501aa117c3af9067111e245a0c4c0190312168c9f240d5927a23e429c81f508be11743af875d06220df41c485ab00fa0f2c27e8b29011610bc51f863106be11dc89e81711d6e3cb41aa4071927a01c40fa817523d101c649e80190b464f9403e839b0f5246fc2ea94070d05007e007893d103e0ca420c8f072abe007c038827f1c0a0f440bd80d500fa0c4414c829d196600642ea85910b161a0a06ac419065201c41e88e0504fe24f403d85a9030e0ab400c90130e0214941bd87590d06186c018407188320ca449e8b810b5203541ec818100e200c437f85cd05e61a0c22a8525003101c649e83750896381a025c93d0a7d007e40f8f072abe003c00f8f07013a0ca449e804b2a5a0c4c2fa83aa80972e042d48f070a0a0f2c29c893d076e173c1bf81d705e611541b5875f0eb2079431c863109fa10bc02580ed00e1115618582f711390bce5c085a908320ca449e896506f611348f6861f0ebd075e5c0893d03ae0c2c70341d7970216a449e81d70ebe07d4228850a83af2e0420c8329127a381c2258da91b2e077c6a540d5970216a41f78419065224f40c382ad01aa0854204837b089a04b40ef875e830f0c2c179889c81ab0fbc156836b042a1d7c2268964803f003c40f8419065224f470283d1003e0c4418582ad202618641bd845503ae00c400c836b1a5d007e20c893d08be07e40fa801f083224f422f81f503f2142c44c80a306522e34179837b07aa061c06a450b927a415400c4505883224f41c483ed1bde116c120823906160ab464344ed8d6e1aecaab893d20aa228476e933c890724f40c0870503ea1a142e68664871b168c380875e84ff060438283d3116a1a1205bc775016d0636997801882fb05f40f1417380fa05cc1e9416b927a0c4c0fa8e07299502ee241818c816f1ddc5394025927a36ec189921d00ae0eac17b827e801f156c05b83550ede003c83389c911ae00940b580bb072a0e321e6d001288a371a0c8c68f0b6646220aac9291166)) (q (ReplayFast.packedGroup 6 0x2f923b2c77b12164b4a3aac1810e0a1a1205acecd0f9a02d426c8aa48ea3173437f86268a5716c44808ee70a5515c62e685708e931c1400c474582f21a123a0c2a9028d09fe2ea827e809f0c64027470f97f61c363eb8bfc8deb024486f442d9a3e2cc213dcf210f0e09ea215cc4b0fc6303213dcf2104f61e14215842d025245ac31746cd8a5a005430dc61b03025442361c17b0d86180c2fe810309f51b265ed87dd17cd069e2e381b1034e1b0c30146c596ca23fc3728c2e8d8700544d086848d731cc434ac6e30dca30ea344cd7323ee30ba2f7cce300f9154e2e2810f0aa6102612b84088b3b14a404c40b18fb202c229dc7d906a911ae0fd864901e10fee004905f14c90eee0e68ee084f3099420440078c6617148d884b30082001c23582bf0bde1a340078a430a7238543bf8a851b1a4ba403e86290b4e16743708279283e226c42989091dea419a1b9c8ad077619c2187c42f0b66235c3f8800f0b4a27445148ecb151a292c2098805131e1a6c45c40858fb213f2040c7f107f619ec1b9851901020d5435c86c9085e16cc735884b0d9a1a34498800f0b4a1a542d585a30d12197429d85cf010a0c3c23b88990de6214c4cb8a310bc51a56735884b1262472a344c5ab0d010fee04083551cd6212c36689310ef628da1b9ce6b109624c41fd40818f720d540408d3901a102061aa80810b9e34e43ed82fc838f44ec52081c71e79052e29986828047008c197841904ca0dcc0a5837a8d0313f43f382fc8147008c051883b055911f63bf946108fa01e4407853a8cff1a645538a968c8301f49ac835d089e35ba28fc6b7089a2c041888837096e118a193c80b100a216428f42b5864e0ad404c463b8a5a206a315c6992961187e02e8c8c8c3705ec3048f710305182629a878910290086a2187c900fa07dc01044e585424b1476e8681266d0c362998edc85ab0c341f782a105a90ed62998725118213921a3c3b50f060d1c40a85330a6a14b476e80190be32e040a345cb8dc21a0a2e1c81528fe14b403e459791fe246439843458d463d6c5628a6d1faa178c2f588a9068a1e922c8c699071915fe0298f0b05a20a121a0cd511b9e360c52384c511ca4eac46e85bb00d60d04504849d0f4915b670a81f707e2224a010c64100a615b42bf8163003200840d8935e8aff048c2b6c64120b915ae0f88f1f02460b4ca0181e28abb014c3a0455192520c4c90e905510e5142e29286828a0b1dec71a44e5889a175425fc53308f71c04341445787de0fc48a8445387b6114c75e88e6807f2ab469a86e50d2600fa21dc68d0d05008673880208873014c253815914a90f66199838105950da600e8d83160a238c5f64305813a300a180cedd07a5059e34d81670fee178a167d30b059d0986315837b0c5a09842e842cfa8020dd213fc1830d0908e675b8476843f42c428c41b58de64caa0c4d0f9142d024e03d80770dad0216735893105fa37f425f808501fe0624049801929860c1444c4189916217444798265059e087a049cdfd09fa07f43a687e70b9e0c3c450408580461e1427285d1091901c631d87b4803f1dec5ad400f801e207c0c48093085e007c3648fbf2abe0c44038894d036a02140e9c64d0d961b1c5ae86c91d1e18c431480a903fa47446a589b6810b06d40078093085e007c7df83110d92557c365881f03a60b3c0428765194906d60078093085e007c7df8311127a207c82a40a98d8e1b2c3648e8f297901c6049842f001e007c7df8311127a207c49d401f812610bc0c4800f127a207c69483b7003e02a40da84212ac610ec22285a311ea4a34aaf858b16b201c20dac00f012610bc40f8b11001e02a40fa893d012610bc0c49143103e557c6a581b50c62246c3ac922d0b4613aa0dac1b5103e003c05481f51a96024c2178189127a34a400f851908ee08e400c84a90616419c22d827f07120f2a11cc477036a207c007955f015207d46a58093085e062449e8d29003e1464051887120ce09fc1e5838921f631ec129863b04722e6c1bc41b5903e003c054893d08a222842ad881f001e557c05481f51a960d543b7893d012610bc0c491430b461d54042922d09d6246a054c093085e0624007893d1a52007c8a1855b103e1d7c3ae87511ba2168c318955f2ac602a4042876f06aa4b4c8848acf254631e413840a9927a1d7c2d195630b5234a41db845f061601c2049c189001e24f440f85d9012606d447c853901521d7c6e885a90b460f2cab1845f08ba0c44185837d072601f400c83b7003e199428c812b165205d40f140a98126207c007893d036a23e4aaf818903ea07ec00f85191a9602a42128421088a0eaa054c1fb03f2176449e80a907960e241908dd118f60d6c5ae823904a6142c90b862525d243fc80040a98ab60d543b781fb076e07e40f2893d11f214e42ec808b07c22644180875906d2173c8b184fd015211dc2d883d886d310e4384430183f60edc0fc81e5127a16ac2d484fd00fa458c188953d0b9d06d6049800f103e06d4735831103a724f445090550ea60da20dac68d012617640c4800f127a207c00e955f0a7206d423d84571a96558c83381f5265a117c22e831106fa0e4c1c4844d076e0f2c18084770de63b145948a310a3227fc19481d2860307d449e8dfd02562aec7fd8e7f04e21eda0dac093001e207c0da830109f9) (q (ReplayFast.packedGroup 6 0x13f42d58251113e225c188830b1b4221441408563038214649d284c10652106400c8655036d094649e87b910a6530c21181f504a21c14332879b08990946076837f0fce08a437991e70d3228c44ac89c519ae0c6418d89fd19b106de0c0848310821132069c251298e10c4a63880100aa218c3c1893d0b5615543e68a8f299a3b3444f88972ac613641328877103e39a407f84bd02e2010c0fa851303c60dd439e8705089606dc07080d3263e0a6c202840308f20f246024405805a430a14dc02d17da2fbc1e48bdc84a3094402b81430861094610f8251210a0a6c201cc2107e71f945e2429b843e200414d8c590fca2f4214dc02d003a087c277829b07e62c3c62e8bcd176630c4a9990f101da16c4560953706da2abc55683c907b60f9c5fd8d3d15121cbc65a8915065210641e88d9f19da339c4e1880887e700b400e87690fca2f548b988bb15822abc1f3833f1746059e00e816706f754dc18c831b005d0a6e01680eb1149094603a8be4843f24f4189825f1a020e4404b88f70f8a4e2203ac7e5177d007600e802d80ea34e403a8e891ac601d4576802c810312dc22f402d805a0bf433d82510ab610bc1e588490b9e01d414d90670102087c1bf83b700120c3e3f384fc8537247c03a421f8ab616cc42485cf00ea020410f828184520c5c9e089d50fce3d7c27e8009076d00b61288075109200b414087e517ae09248674281805a01d448f8c5e82cf03b445741159dba00640fa845c805b01d4424802d03f60e4c2028009086100b64698075109220040168bcd17a22efc5e28ba30ed216cc07688af216232e2016c02d0fca3162016ca1500ea42c4424880100aa234c3f28b0f17ca30845fd85b301da0c5c86784311bfa30c4379851b147e40bc85284c1022a2bd424785e702ce28c451d89ff2782256c34b8775005a0d3210ec7db0fce0d5446284fc841308242ad42158dca234c45d8aad1a6a52b46b9868f1c1d01d603a83210712085449987f51d52369420585650da90856201893324f6422c5b940759ac6085449988430eca01d42d6821504a210bc347821d08ee16e41e589331086407c28c831711be156c37c884906aa1dbc0c8941b076e123c1c98b830f5d08766b180750b5a0854128829b20ce1b941e589331086407c28c831711be156c10e820986aa1c7c3b7830e80eb08544998843203e212403a82171de501d610a82811266210c80f884900ea101c29883f280eb08541bd893310861d9414089331086407c128884907e610941048f9702aa35042b080750bae15221bdc933042a210c80f884905363bcc1bd8215053624cc421901f109208741f948df9266212468790db199a35021f9c3f311a344cc5eb43f3a4420f0e5e087df17f90dee10a828190922f2c893821d908624cc3b24215926621241e18215050223441f9841915520ca446f91fd039e24fc997845f06220ab410e90132466442c71a90ce85035284468421592660a0446883f308322aa419488df11f20e4c01881cf06f64cbc22f8215290d23461e18933109223442128d8b219d23464248027214d1fde3f28bc085030f0c6b193e104a25284424888d10924bec424802717b22fd45f983d905010f0e49988490b9e0f0c1e582fd0cf61fdc83384251b16243a3fbc3c30ab616b446882510dca242c48b8519155247f46b18165076e10bc4d9868f0fed245e1e1855b11a221242e78317121e358c2178191168a0eda487c7db06a9242e12883c30ab623442d6893308ee242c28c8aa90652358c0b2842f11f21a3c1c98e21076e525c525490b84a211dc2dc85ad0dca0f0c2ad88d1062e42fc9e090b3147e28c45178d63085e0c3c485868f0322081c42d885901ce38840b48a52921711dc2dc85ad21fa10ba140c6f311a61a3c45d90111a560a02478c6eb1b5622ec2608aad1d7e1f32424c391062624cc4858d411092507c478490b92663792484c53b09f923e61f9861891af235c5f448f783ea108c230484b862607da128c9331696212c6c382511ccd1ba676e845e83ef0e440f586e88003000450e4101873e07dc0808162919b1ddc46648f589261cc439a84f700ce25a20ccc19912d123ce1c191a08e4b558c16744e58efa139429987248d8b234c36248efaac641d246fc4192295235e1c18bb691832eac1c18bdc91631b8437285cd0c4d229e0dc89de82971734352814a912316cc3478d3a8297052c34281810031222e62c87e3182520069b582ca8d371bcc9038e43120d146e18b86f31a7a374c4f58a45217e523434d91110d2e1ddc33b8925139a146c4008973078921fe5ee85b117bd21f62d9904490e75104402487194e6467a437d32b1372287242bc7df179520ee190838b202920e634788298dca16cc4698aaf155a2adc6ec8d3d148a34d44ce8a5f0d42178c33794ad0dee11a45b8482590c643d2350c6a12945208e5e287df1845070e2e681c3003e03fc38a812b1b11206e6e98d3d1ebe03b4767428f8996260c4a3828f10ae286c76f480f989e401c62647f99a6a52b43978d3d0b623b9c1038517148e42ac4ae89df063e0c743f18a5315ce13dc09887388feb384c68a8250892f369c581433f9b9e34f4523833f0f49124624b8491031224523eacc33176a1f4e9ca8ada8f5330c4a058b648d3716cc34d937089d31e14274478790a61c0ca0647819e92) (ReplayFast.packedGroup 6 0xd543b3842f0a721694456831706320c6c19b8339066a1f6c0a0882d1a8e1254027894113ee286c4af89e104a2014401682b1089a173c28c837d0a7224f420c809706260024241838708c254440f281390ab5094600e8f128273214c12889930272044ca814251803a20b45458ad319b251b48c0929d0512023420a8906828300b41aa87db0b9e1d9c29c8141103e35e20a0c01d02822b1447486ad005e351a0a0ca6d1faa1e9412885e480cf00b400e80ab00020bf41aa8767085e0f2c29c8067028220b41f3822b0692276c4ea89d91962280456287a50bb623a20a0c067000202ac0a082fc86130c4c1d3857e82830d543ed85cf20ce1d9c21783cb02820c242d9802d003a1bfc29c893d1af2025c9c39383103e214c1db868d089a03b47ed8d7f106e0dbc5628ac70ab627645468ec119b251b454181cd0aea0c52184c02d085e14e400e893d1af2207c3158d430dfe1a349c14141805a007429c846720ce13bc1aa87670b4a11dc32d85b11a662b4c5238a01132228fc53b8a311dce02b4492802912ba217ca5689010dc20b849c387c3076e18348d04067805a007400080ab06aa0bf421787db0b9e16ac3b383cb0a72019c41683e7045613145628a6d13b21e941a8848f01da0edc329900c80cf00041e580ab06aa0bf43ed802d0b4a14e417e842f0282007418c88ad00ce3ab435680ef06120f020a0c2fd06aa1d9c217802d003a0c6418d802f062e146445685cf09de24f46bc831308320e4440f8a651502118419f83b70a7a07944c880ed00520502233c01d07d21ab40778cfc861300741f486ad061217921e0cdfb13c90e5e1f486ad01de0f02184ca3b1faa256c56283510f4623a2177c125107e2b6a000c001184202ac9004263903e0f6c0b8c61b1c0901265ee826311810006016801d015600044e4821727c216cc7a7804918ba1a64075818514522b1447483e102e106160168217062e05c604e8bfa800302ac000843481ab05ec734861a8003000431c80ab02e2012462f90cf0b56315c06a80531346144c26b8e7b00110356016801d18ba2ecc0c280ed155e34f46c191e705de1a340698356800302ac0b8804918be433c2d584ef18ae000432980d4800300b461885b118ba2ecc0c283832a6e2abc55695331a7a360c6e9872f1b3e0c243b8877300010c26016801d18ba022c5fd8bb3186234f46cf83830b6203b475986990d1a54cc52383190636287423284671372184c370811304fe095c9e842ef8dfe24f49c140018ef20002024c0ab086a02ac02482ef0fae1f94303812f0faa2f3a177c0490ca616ac05580d5219d098e1ec93871346017c5c8918281ab014c06a8096809305c405582630c7207bc86787d7176a03b47648aaf156e34f40458dc923ce2ff42e687510aca07f479084d709b6044c094801911e6084c184804905dd0dee31c85ab27061d8c3a5836a84c700740f787d7176a30cc1c188bb0b622abc69e8d831036367c262837a83df00b4a85417181561e02069c93d1af20c4c04b881f1cd2214ca8881ef0b3d02ae016801d01a605c429c83cb085e098c4e493e10156178434c85b3001e146432e83e11fae23a2131c0d3072e098c0f58cc0872f05c417e83970cfe12f427e45918d1a164233fc02d072e05c423b9067085e0bf42438538873300742d890870732506a243c3750ae21a640c74397803a05c421784770b62419c1e582fd01a6003c2ad867b072e00b400e8539001219fc346851907c24f04a0a43978cba0cfc56886810b9e0e5c12f8865090e48fc42988bc8cff24f40048393040610644da89e28cab007404592a5148d1786493886b27c2194c2d587b3113e225c35982cd1b421d6215cc01d11762ab43978d351dce2c920b8c5e102e20ae22f0c2b901a6218c3c187cd09b203fc3f5457190c61e0c1ba8e4d0f99158637f85cd2a3d0dd643187830f9a2a3c26c826501fe175465342b986ea158415c45658dfe173431442b98572159414084308acb034c00e88bb155e360c13d835685730ae4069456185020f6215cc02d18ba14c42058397057114c601688a484c7520c8ba94c304c50dd6069837517ca22ec3f287e306fa2efc15c8bda86eb00b400e8bed155e360c1ba835717b609ee346800881a709240694167805a007462e92d11776300c1c180ed062e22ba069c0d302ce09ec280851b89fa0bf425ed4c7096f1f9c2e7427b82ce003c13d44a1803a463a13dc167076e10bc1e580d304f60dfc14085ce84f737f41e580ed003a00b429c867f04f6197a203c6ff0ae1059e0698dfd080e059c61084798fc6301a0b3cdfd02ce05c6a63843082cf00740168dfd02e2059c62e8bb301d60e0c076836d0cfe2fec13dc6ff0b9a09ea0b3c44b02ce1f8c5d44167803a03ac1c18ec915822abc55b83e707d2360c6e4888b294e0d5c95881671229112e016840b8fc6305a203c0d31bfa2f94201c7e317b50dd63f18be485370fc4374416791762abc6e98d3d01da2a0c4bf85e70bc2059a128c6ad005d05c6066908481a700b449e80d30a720bf41e5842f076e419c23b80ed0502173c12887e70f06218c27e85550f9a16acab184c109b22a3c766889704ca21dc734804302e207d40f186e109421c12140c93d06260e4447b886484a300b433d855b085e11dc2d883b701da0bf429c85a5127a01542e7837f0fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27249f0884f0b66003c2ad867b0a320f844748abf13d227fc1ca86e7019222e44cb86710aee4db40b482e5082d00be01a82fd012a0d540428095006a0d540009067031e16b421783cb05fa0c24017826f051100be016801d0c0e13bc17e83550ece419c1be85390d460f2c1db837f0b9e0c4c0178191231217341968247005a00742da85b7076e1d9c29c86a30b4a022c2e48a5b14ee2b4411082251e22124c13e898100b6092c506885f066f133c3e1432d805a007417e83550ece419c29c86a3001e156c1ab871f068a2b1c7608d7f151a1bc437788050f420b742e489de861300b400e87670a7216b435185a50dce11dc2d889bb1a6650fc48194ad0ff6277a04ac03505fa0c24016801d031e000401a906706fa14e421785ad0d460f2c17e80bf0b9e0dfc1db809500c60d5c28c8ac51b522b7459c418f806a063c27e82fd0a7600d40c782fd061313f425b8141872205020c7c035085e00040c74289a3fa018c28c418f805a14e42d686a307960bf40c783550ece0a24016801d27c204640078539109e14641f088e9158a0e5432d4289805a007429c82fd079616b40c7835520ce1f6c2e787670d4600bc14483b704de11dc2d88d510f3a506a144c02d003a14e42d686a3025e03b467e83db07c2146420c826382163812017c02d07220c4c29c86a307960bf4456831706320c6c28c826329fa178c9fc83b7005e014c1588f0a84c700745188fd51abe2b141ab88e704c6238a123c5191e4210643c486d8831f00b400e85390b5a1a8c1e582fd031e4f84aa9800f0a320f844748ac5017e276459985ce831f0f2c0c785cf017f0e4405f418f85fa08a4016801d20ce13bc29c85ad0d460bf42d28095001e19ec1ab8ac5157e2b245368fd513b234d452f87a5092a126c00e86a3031e0d342ef8d42831f0074456804f1d864fe44d38a252a6213fa04ac50106ea11dc0c78570806b0254610803508f1025601a809506fa0a241238be4851302541be80350806091e1ec8141086905c65d891fd17f105060a1805704be1c644324095805a0074000809518ba499c6258be51176354c5578bfb1b060d5c47388e30fe24f841ed881f18be20a40b84095800200d404a8431086a21ac4948313071e227c2c18910812b00d421a801d000200d445d8aaf1b06100c04a808b08561f8c3518fe118322fc41ab88e310520dba04ac02d081600d601a837d012a2f7461083d9017e480204ac02d006a00041be809518ba499c6258be502ce0f641c18313017e2ecc62b826f0612050462f8929085215420a0c01d1862312c587926911b623fc3df87bb210d0256000803506fa02541ec8383062602fc0a08929084a54fc7a290471732081a0a0c001006a0df404a83d9017e07bca84803506fa000404a83d9017e0e0c0a0826f040f1f5c5da4141806a000404a83d907060df405f814102ce1f5c00e86a306262ed46199275061216c43cb8a5b15a2165a0b3c01d0d460ce419a8ddd27ad05063eb8c4c817f34043c28246812b1e0410b8bef017e0254194832d1de502fe2fd8047100102560168be317da1a8c579871717be18d456e87e5040e2efc089922a806b00d4610802d18522f7445d8aaf01162fcc4ca83f2806b00b400e8001028200d45878c5d24ce312c6a988bb17f62abc55b8d83229e297c473835711c60f6c1f387f127c2207c58b854b18be359c0b84035800205042778095003a00d44e493e11e9e07bc075862b005a27249f0884f051100d6016801d11762abc5568ab71a7a360c6e98d3514be07bc01a8ead02ce4bb43eb8c4d25ce319c06193ab1bb2124c743836301da02fc39d4167803a00b445d8aaf1b063ab401a8d3d115a0c6418d802f0fae4b9c2f140958002050404a89c927c221ac49495530b660a240b386551a9d059e01681670fca2f54184921c851300b400e8317276a300c54d80eb067a2b0204ac001028222ec5578d3d1b06374c19b8289012a022c01a833f008e0f0219fc8a90eda0cfa1e0c02d003a360c8378a47260a30ec5fa85b31fb60d5c1b7c81f06a3218c1a34095866e0a2400087b9028213bc023802d003a314c63988bb155a1cbc69a8aaf24ee4afc61c8095109a52b42618a4728ba3b9c239806114dd0a260008288867f1dac0568870866f007400088bb155e360c69e8141115622b418b831906360a2419b80351d5a00bc2f1833f0bce1a8c0758cbf0bf600b4938848726090cde0168adf18050a2601682890a02421445287e501d6030c5e54289805a22ec45287e5111a2f2c01d8bc6828300b410b8bed17c62fbc06188bb005a2fb410b8bef01d600ec5ef85010f0104e649e81fb2246495c56d8b6081570c4c04b893d072223dc13e825b04ae2e341b585d11e7d019e49e84191af2025c18983911d1626d447b813f1719000600082fd01560d54042802d003a000417e80ab06aa1d9c21783cb0a72019c4e493e1124e1a640078119013a14641f0825111d203b456283b71b7a196a08cc02d062e0462033c0ab00020d5421783cb05fa019c1be8139028216bc2d885b308ee18e40fe87510aca135c26d812900321084681414186fa10bc1e5802d003a1d9c50089d50a721f6c2e7814109421e841a783db07c224f4189845b02bf106428c4141803a038407683b70ca6014c4d187d302be130423b81130f1904e6016906709de) (ReplayFast.packedGroup 6 0xc3419580cb28163d3c62c87a9067e2b42065c0cb000601d462b8001219e21d4144cd790bda0a22195c02d061a032c0018c5d18be01d462b8be5161e0004195940b1e9e316486788750b561c6c19f8ad124120d162078b3a867f00740758d83151235841ab94a910061a74495851d0cd2013c523432b819601d40018c570002433c166887482ff24f40bf430d819624f40018c5f00ea315c00086b5219e21d4144914318b21b8445d8d37200d0c262e380d505420c3400a40cb805a00740018c4b18ba317c03a8c5717ca2c3c00080cb24d230c445d9037155e2ab493c88551b0629140458d3517f6240c84a840f021e0a842dc854485430bc406a8b81266e0f4c150832f00fa14d43608014819700b40018c4b18ba317c03a90cf062622ec06580d38dca0c22065c00300ea312c00088bb17ca2abc2e280d3005a007462f8c5d18ae2ab469a8955155e360c46e8a89161e502c62c835701d623fc4808d8529521bc4065945681a700b40018c5d17ca0004045832717f5000e016801d00ea034c00189c90fae3194626869327c22d22001c7d700050c9e06a82f126c90c5600e85bf0d26148433942f18d7a20d436642d7803a1a4c6af42d38dc21a2a149c0d507a60bc476e86a503df14cc345400383de01d46338d4f1a56007400085d900ea034c5f382d3189a10d431990cf01162ff400194ad010f0e4420c88b109ae1b62001c01d0002176403a80d317ce0b4c3038d83098a2c4c62693ab11ba24e416b8dd31256433c1898003234e022c48a8ea1138e249454a8a8905260c54195808711750c5600e88a91042202c23a8326810f00745898925010d000e37285c100060c24764408793ea021c20f42d78002176403a80d317ce0b4c6268d4f003a10d431990cf0c0e2c4c6c18dd301164eac46e84c517fa24ac16b8a470f221e54471834d0d1a2a7a182c6e10d1614b49b242d79626013c232839108321b62169c01d1626313493a8c3311762abc5568ab71b82373c6c18dd31a6a297c7e593ab098a52b44958915140e0b4c45488ad0b76293c112800306921f8c4f7849d092623843d242d3803a1cbc69a8ee7268d034e06980750fae43140578434833f132c02740d38fae034a0bfd28d196616a41538b811c3d034e0f7807518ce067c0bf843501a622ea0cfc7d705a624f403a8001033e1ad437f91430869067e00e807518c2319c5f38b1300020b4c318817f062624f40f7819f15a210d451e8d7910a623fc48086e1081e450c1c889b4833f00747a7893d1b062a241ab84350d1a28f409f88531106336416b8669033d0b4e3eb801d02fe0c4c0f78075000217645898be718ce318461988bb155e2ab41828d350de652b41694305803a03ac3958d83151213141ab9025086a25ac51e854310a63362169cf4f0b72067c5688b65086a214c51e419f803a03ac6c18a890116130c52384c506ae358418d869d033d07be03a81ee859b24f41bd85ed1af10a26322809725b65442124c93d2a22225c44c85a302d1067e00e891509a2271c9204191a70e00241fd8fbf2ac620dc188932882ff01d486740cd8c8a16ac0bf82891f7e0b4c166889f298607d4467407580ea4f84016801d00ea27240668c5d0322312c3498b48819b033403a81911d6227249f080eb201e554c96e4191849201d2066c02d00ea085c4e4800110d64f849688c6b0a621f8c60b8e55187216e445d8aad27820c1203ac075019a223403ac0bf00e903ce112831480eb00b4000819100ea17640cf8c5d179a0cfc0138bfb065a10c43f480f30263489c46240f3805a00746258c5d161e30c4934903711762b045578aad156e0f9c1f48d831ba634d43978a5f1fb652b43538345122a24e452785bd130a38cc07989ef1bae15ec0988614868b00743978d351dce32d4a2b432d903e0d44075419f833e14c400088bb155e360c1968430833f0d14013819100ea1ee400085d90a620d1c3f1801d11762abc6c188e51fb6067c2628ab714be2ab43978d351b9e1f945778bc717960dbc9d5891514160cec3d288a90ed6473a19dc01d044a1e5419d8a4f148d0dbe0cf854d12d624ac3758a07137201fa1a3c81f01d6218c1a387f6868b0644000833f8d6a05fc218432d803a181c28088c50c66344c1ab95270d1a2a72184c01d156e297c5568d35155e360c8078693103e165a172c1470031064605f80010322317c172802d18ba10c418494d118950c260168c5d127a05fc144868d1f7e01b47ed8311157e28f469a885329862d9472e8d13186102563978d350b7202541dd91f685cb00b462e87b90002207c07587f108621404144802d003a30c437985b918ba312c34988bb1bb226745564191911a00040c885310fca10c417294d117950b9649e817f05121a347df806d1fb60c4455f8a3d1a6a214ca618b651cba344c5e34191800200b440f88a50fca10c43c880eb10562bbc2808289178e06445e54289927a05fc2d591cb1f7d091e2079026837b07e414d4191837a22ea0a5c2a70295025669a809513862d9203acbe500ea02fe05f8140831f24f41c981fb0c92495c1c681f3003105fe322800925b60154a6184a5147a05a61858018819305fc0f14095803a1cbc69a85b923ee2d9477384c705ca1bd201acd4d155d00be00e954c800300b400e80350a7210bc00085ad0d460f2c2d2802f11f6)) (q (ReplayFast.packedGroup 6 0xa43dc88050a32061409e855b0cf601845698ad114da360c54486cf098a4eac46e83db00d62454504833b0f4a0bf400085d9017e106419485cf07a21f9c143864308e901860018001082e16b483380370dce11dc1e580290f72201428c8185027a156c2cc8765090e214c42c8061158a2b1c55f8a6d151a27fc207867b0ab6146423b83cb05fa105c00085d9017e277c2e781b9038a08a43f380230f4a13f404386930ff5021e1948ce5016a11d43c282870395018683386e70002105c2d684770f72201428c83cb030a04f42ad8599081e0bf47ef900f0d1a171c595402988ee1b9c83385ad05fa105c2d285d906aa1d9c3ec8029001e156c38f943b1d822b4c56886a70d5229b46c18a890d9e131466c891500d60cec50494468053018428c87db0b9e1f6423b86e720ce16b420b85a501e620b4415879f010e2b4456b8d83148a297c46e80290b4a24544cc851909fa11dc37385ad082e07a406583b70d26023467b816d0ff5021e20f8671081e043c04382a111ba1aa42dc87a9157d01863ed85cf0fb213f423b86e720ce16b420b85a5062e022c51f8ad10f2a107c3b2848703d227cc3df83b7158a185436f89d900c20894678413d8fe204f455f8d35083e19c4207810f05421a4c2dc8808830b1ee417e84170b4a207c0078821065a1e0c43186930b72205428a8473149629145178add15a22b243b2848711ba02bc54a857d10c103ce1d7813d157e34d420f8671081e043c150869301e504f67ed900f0d1a0c22079c5b90f51032e2e38326810f20ac416891510420ebc3ca87650ce2254408781bf05423e040c2403780060bf4000803706aa021c2e787e7043a489c27e40878006000417e8037017e0d5201bd0670b5a0f2c20b85d90f721d9c3ec87db09fa173c31981e9006e003c2ad871f027a50241d78087158a2b1c55f8a6d151a34d436a8cd90f2a401c9048ce50de21e9411580f2810f0ebc27e8607082e169426293ab11ba24dc03589cf1422021c5698ad114f22a2436a8cd90ffe37142b9846f099d021e0439006806f0edc3ed85cf0fb213f41e58417006e04f406586e5228a2b4420f840f06c62cec2d0871a827b0edc3ed85cf06261f6427e87670796105c2d285190cbe0c5c045861d01c62b445628795206a276429c8cf1044208941c8827d04b604f437285bf0eca016a09ec6070bb204f4352846516764924ab14075882e022c5688345100d00de3f887db0b9e1f6420b85a50f3e01d428c80cb03ce2b1455f89d91a6a00dc0c241e7882e169403a8519105620b446e818515ae297c0f3856906c70ca4a8185f52801079e2d2841706c6359a046c08d03ce0d8c39b4185815e1b94349882b105a1e543b28363030a257452c880a901b297456987950eca0d8c4ae880b837e1cda03ac82b105a022c03a8ad1015e1e5481a896d12ba217c241480993fe26740e28478900b02fc013401d803a23c2401c01d11e91a6e00e869a8ff30074439428f803a0a3a315c01d0ff1124600e849086e700741b94597803a18aa0c4c01d03110d0600e8340812700742cb402d805a024a229c01d08a507fe00e81fe807f007401f47fb803a38821b4c02d06d114ae00e852a8fef00746b047f5803a2bf236dc02d0db51b5e01686d68fc700b458242b3805a0aca151c01d054509de00e8276813b00b404e4065805a019208bc01d022d0bb600e82ec8bbb00742ee44f7803a13da3eac01d1b211f1600e8dd88f67007470747a9803a357a367c02d0d9d1e8e00e8f6e8f4300b45af4357803a0d5a236c01d08d91e6e00e9100809b00b40264797805a55723cac01d12a91e3600e8ee68f1300b49ee4779803a4fca3b8c01d28b91db600e8eca8ed700b454c4661805a19823b2c01d29591d2e00e899a8e7b00b495f4719805a51ea25cc02d09711c5e0168a808df300b496846ed805a3b1a374c01d19f91b7e00e86ec8dab0074a3646cd803a506a33fc02d27f519ce00e89c08ce3007484a465b803a196a337c01d1dbd197600e8eac8cab00b467a461b805a49da309c02d2541183601693048bf700b497c45ed805a4b9a2f0c02d25c1177e00e90868bb700b492e45c1803a37a22ddc01d1a8516d600e906e8aff007465a457b803a29c20dfc01d037d131600e84c48aef00745604575803a47622b8c02d1545157e00e915c8aa300746994493803a124a2a2c01d11b514ee00e89d08a73007451444ff803a2802261c01d148d12f600e8fca894300746f9449d803a385a24dc02d163d121e00e88fe890700744804479803a19c223ac01d101511ce00e866e88cf00b4635442b803a241a20fc01d1205105e0168538882b00b45f6440d805a2eea205c02d1851100e0168c6487e700b462943c5805a31ca1e0c02d182d0eee0168c38871f00b436f437b805a10321bac01d07890dbe00e880c86a300b4428434d805a31721a4c01d11c50d1e00e8804867f0074401432b803a239218ac01d11d10c360168bd483df00b46014185803a1b9469a890313fe20ac416869300d602bc50f895d038a0c546af40cb8b8a0a8406a8edd0e2207ba057c82d0abd01d600e83e1062e1aa40748cfc800700b400e800318ba032c9f080eb00ea3d3c0c289c918ae0c3461885b914522b1419590cf015e21d2195c02d18ba403c625430d872a032e016800318ba317c5f28b0f00ea) (ReplayFast.packedGroup 6 0x46e695800b02a2265408d816d189e3bc458583f317c6203c80c81cd11762abc55b8d831b921974a5394a9127226a40f683af23fa540c0b88cbf027505b605180028297035498c8817102a170c30482a70a660fc417240a390620b543be841906c6024459d883d2a0a028c5c0411b8626000c45d8aad1a6a046c201814b08ce43dc904840f02af1734a81836301222cec4088b810a5e1384255848c82972adc52f8aad1a6a1fc43be88311072173406a8305090e024c429868d0296205a08dcaaf1b061a8c46c83db012310648fe82628043035434585350a660cbc180400b82a2008400588bb00a202445ee841501a700ec5ef409191762ab43978d35062e020c20183bb0c36102c28b84870f8216d2028cbf303de00ec5fa402197c60fcc0418bf880170544001878f0042002c5798bdd082a2f9c5ec8be911761a8c0618aaf155a370431a88cb104e360c69a86ef14ce25b4904400b80a2020c201840b11762abc5568ab71ba634d46e48795206a52d4048894512a61f744de898d12c6002c1e0405197e617ec0f78af717fa2ffc45d87c50ede2abc55a8aad05da34f46c18a7b1a6a1bbc0b693032412282c4a88d450fba0b84a2484c280430c4c00181510f1e1fc43be883100422bcc5ee841517ce2f6445d86a30186034c5578aad156e1f1469e8d8313d634d452f8a6726061e54a5a83db07c6251458b899f0a9e3cd42f181e5115a16dc996816f081e558c1ba82872a09008600188310efa1fc4189878f0042020c201840b11762abc5568ab71072374c69a8dc90b9a1e5481a94b5012225144a989bd131a258c005849910ce21a4a8886a502563864317400b84d613bc02883170c0e09ac137840d168e23cc7af83dd0236002c1164021800620c43be87f117e617ec45d829f0f620f3c41c8aaf091e08f469e85eb1f3e03b495985330a5a2e9c1d3802082a3055c00183cb02a2009c28c85cf06aa16b48338417046e003c38f940905060ef211bc5cf0efa20c470683bc80df20c43be848700de107a0a8c26b06aa16b483385a5082e1e3c0a883af046e11dc0e5855b001e1c7ca1d876f15a62b4453c8d83151223746c294a902da0d1c49289c714fe1ffc6e284c90fdd08de0c2815082db23746c2816c82a30c4c1aa85ad082e14640458ad102a211dc109d43b1e32156c42982a082a3146420b808b15a240d41aa879507c208dc2ec860702ee156c007876f200e43dc904861d081e10445628617129e276429c8b3b02a211944d741778b8a1df4418829f079e0d7c25a80750c161b8437286c10e89055e0ab88d102ee22ec5568d3502ae009c00183c304260fcc17882be8427055c013817704260cb400188bb07862ab469a82f111762ab4184830f98221fa45e743099a6a1f7c5e8943b178d0bc6418830f0b8e0c2417884e50d8201f2109c00302ae009c45d83c304260cb642b8c4c850712cc2e38e75223622cc3bf88a303062b0c12183ef07ad084e259832908320a0c451820d0426324a0bbc15702ee2342193c7df17ad05de0ab802702ee0b0e201827f8fbe0c320bbc003078605dc24583c30b8a000c20c88bb050609fc3488f2085072ab469a828284ff47f420c83290b8a3c842a482c30efe204413f8b2f1dca402c352430f8dca20c43be8d73090e01be338840f10a651fc02e824300de3ea419783f107a505de2e284b30c6601040bb8a43169e39d466988b309b611c445142bf8806186c8038466850735cc37286930eca1eca0abc0030626055c5f7841517c60a0c5ef903710a63c94150c77d1062383424c428382ae2f9c00182299026079e2e284b303d218cc15f804103ce334c26d956282af000c0ab83c5080608a430d88bb155a34d480384670efa20c4706822a8453055c1e28003080608a4259822b8fba0f02114c5c508060a7c0bb8467081a3b245568d352412103c3ee81e70c660f020bbc5c50c6e1f445a7945082db52a448a41578626000c1c8808302ae106419481850396037c0bb84b329e2384445d88a3156e08f46e48e3b256205b462a8c6d18762c1c10ec20d0efe32840c193f0841b38348008e1502f64d920bbc0df0396061420c83910626015c27d828328aa2c9c1068881021e079c3d584b5095a2e04305817707a9079e3008b4f1c2a474480187ae81bf0ca420c83910ada0f3c1af810f26e603e480180df0f5e05dc25a860a83971df4418829f079e0d7c25a860b02ee4d920c2c32908320e442e291fd0db232847a28c9906be40f470a83f1265a073c1ea416d955a34d4194841f0eca203c3d980d30d1a2cbc590415781060e445fe8bf9180a1f745f884b303d20a7c5d38bff26f63b2481b8aad17ea34d452192091022103c87f4029957e0c52001c003095200a2001c1570052000c17e8001017e24f42e780cd061d021e5c6808682af00a4000800305fa0d543ec84fd0c8a1f6c2e790670796055c28c80678652191403341578b56105c0458ad1127a025c6bc839110a6121c24186e1081e26d43ac413d8eaa035425f8d08816b10640fd846b072651ba046c3d51b962b2a043c3130722558c532827d06f2116c47b812d208d020620c8f5680c324f47df831107de0202014c0030b5a105c01489c90d260f2c9f0800f0cf604640ab85ba806f13149d588dd124900a6001803708ee1b9c83385ad07960bf420b85a50002))) (q (q (ReplayFast.packedGroup 6 0x1064194893d1c2a07b42d484b5030e4d4c30141ed970201f414c8a26839b1ad42e385a30e024f943418e150a4a075a0e2c1c5117507260058035000503ee189804b127a2e0407d8e1503f20e3414d41c5955e022c0b6cbfd00b71f745f8405186da4dec2cf40358626012c35a864d0722008c0fd81f90735008e49e838d2ac6118200ec8310491002e011801d00a210bc2d985ad20ce1b9420b86930796002c001803503da156c007816d1eb650248a28ab106320c6c55f885910b62b4428e805b13fe107c0e28574806b007401185ad00162b7c01a416d8b661b9420b855b001e50242cb80d38ffa2ac201ac4170d2600d2028c01d0046000c00585ad20ce1b9420b86930042009c0f6855b001e50248a2885910b6296c568841f00a211dc4f889de80a3229c00f4023803a105c2d68023085e1a8c83383cb0006002c3bd8051004e14640f6820f001e11dc3738f5b0b623d045628abf15923f5456e8d3514be2bc4762878d0eca37844014051882e16b421786a315be00d618983cb082e14641fc8221044d008e001801d0016014401381ed04c6146200ec00b000600745f183f3161631540118035004e2fe40f68c4f01a6307c0b68433185e06ae0b78aae82db22ec60f85b307e61a645578d831eaa207c8b086e10652007c8fe9233025606ac33e40d3803a000c0058c55004600d401381ed189e2c2c1f98be30ef61ee43258c0d11762abc5568d830fee52a40a88095185e034c71a82a5191212b423e4151966a245434e834881a717143bd8fc917f100d658583f317c6014460f86990b6622ec01a8eb2804700741f98be30006002c3bd802311762abc0458bf901a607b4107821a81a70fcc45d8aaf01162b7c5fc4023803a002c0018051004e07b41318bf8803b002c0018023078a105400e80d308162a6c076840d042a0eb403140d38046000c005864b0782008405bc7e90619007601183c50006002c3bd80b7081622ec5568d350e5e007401381ef03da083c1dd861b0e7a1dc425087650f1a277a00ec3c50626102c3bd81cd003a0eea05bc0230016000c028802703da098c0f740518042000a011c00b0f72082c01188bb155e00fc69e8c2b164605b45f740238006002c0a8805103da082c3bd88bb155e360c107802318561c645f78c6d22fe3acc46c8349104e0cf415e80b70985008e45d802301a62f72011c00311762ab43978d35155e360c3bd83290832072446c83db1c0a0f440c094812986008c00c8fab09c6060a0e4c6a32626183457f90370dd6128442988bf1f56072480e421b88320ca43bd86d10baa09945708ffb15b20e4c018900126c9083e71a824f1dba0a3404f8715043501461058151004e000c005877b0f724abc5f985fb1176030c55b8051007e207c52f824f0b9a099c00f80ff0256338433e420b82a2000c005877b037622ec5578d8303da08b45c08263201e207c105835f041e442201fc693156e297c6e48aad1a6a3704372803f090e1d943e28493236a1bd4176863484c7192c2e382630416385436086c284c71dec1278a90845b000c0058151004e192c5e087e917e107b62fb8ac31c510546005815111762abc6c181ed0e322fbc4fc8adf180907b6001831315be07b210dce350b9a3b7400c81810d161a1410d8557071d07b645d81ed17ba00ec0e68bde83db2abc0458051039b19ac0fb41518006002c010c64b0281002e00181510016009c0e683cb20ce10bc2d684170d460d540f685ad082e1a8c28c85a50f1e08b45698ad115ae3f546c1914f14be3d6c46c83db07ce0082116c5190b5a105c351835502e31e540b885b30dca1ea420f876514b2277c0df8734839b002c468800b065a002c16181510016208c45d8003018607341168be7046f1f7c5df422d955e360c35188d907b60af401d8d3d1b1e2adc52f8dd30f1e2374010822d186631845e791fd166a2ed407682eb29f908b65578d830d4623641ed8d3d01022b0c11685e30bd607fc8fe87df22e508b640f8e4a83ff03b43ef8ba2839b009c5e087df283902463ef8bc4801705440059067085e16b420b86a306aa0f2c0018091075e07340f6c55b001e1c7c3b78f5b1afe2b1c55f8a8d1a6a0d1c3ca900705ba1bc44ef41cd82760d520b6c9b3000904ee418877d062616b420b86a30b4a1e3c05184770dce16c408d8ad315ae15147ea8add14be0c6418d8af10d4221ba08dc3af0276024c16b8a58812316b420b86a306aa0f2c00185190c460c5c1f0808b07f22b1456386e915a2088454680e7206a1e54715855b0e3e1dbc87b92090abe10440ff400b82a2000c3c7800b18ce30ac1e28c5516461c645f78d53117630145578ab71a7a360c8a78a5f0ed6236415e83db1a8a008463691ef012245fa010c7f1162e152c2a787310bc61b842d785b30041013e205808b17e5002e0a8800300160ebc4ca811b11762abc55a8aad1a7a360c53d8d350e5e125c0b68c4d17c60fcc61793f50cba54cc3b8816f02e23bc462794a923de14ac495942d009d05c63be8831027505be69e86991d8a001209dc419027505b60a8800b132a046c45d8aaf1a7a125c55b8a5f155a34d46c18003083205b415f86a3018600ec46c82bd17be30cc61a83db07d23614996806b0fba079426e416d88322ab469a87f10efa20c441c813b8296035442993652632121c29685d505a5) (ReplayFast.packedGroup 6 0xd4053802f0796105c00180350016146418b83e102ea06e407d84fd00d61a3435a86bb085e3854039847722fa16c407380ef082e14641f083170b4a0144007855b062a2b1455f8fd50abe14e44f48daf119901ce226814b0e9e1d348e5406b801605d4382803500e603240c68035005e0f2c00581750192000c07d80b30e0a1dec49e805100d607d42118ad90eba099488d8271095a17e45348ca4829717340fe4073805e000c0058035079605d407d80030ef601cc0a540fb882e14641f08317080e192c23b842f036e1a3469f80fb076d06de32584070e0a03ec0c6c93d03ea19920bac003006a002c0ba818d0d7638546a5418d806a530c001877b00163b3400c80030ef6168c71a87010f9e48ec10c87cd04ca1a1c271817916ce090c6524175a9861dec89f402f806a002c01780a7000502ce05985d4814f05d4053818d083a0ca40db418d927a530c0c681f903d9029e49e80a70ef607ec116818d04361adc5bf844c8437060438286250d0e1d6c10c418d927a530c0c681ed9c2a225c44c85a92aad063649e86bb07e20e340c641a7927a012c5c08dba82eb171c36840a78ef61bfc2e68e35049e029c0c08755060e1aec43188310b85029e3bd80a7051900be01781ed0789047e3558827062900be01a800b005e03245ec800300a22fa445d8aaf155a34f46c18281177e047c325918a823f1cbc69a841511962f7c5798bdd10fe54cc3b8879b0f1a2c944b6885b203100be005802f006901ce2e6863d00e500be0178003023e023a0a5c1fb127a0e341c992570e920e4c0fd893d071a008c3af956320ea223c45a82190d05047e49e877b0b5615549de801903ea1c143af86bb089a38548e540fb8b5624f49c380090e0a1aec22694c31541023e1e087e902820c32035c6b5127a06ec3bd860b03f20e3418985c7034e1a14341845f02ea02ec3e5402f9a9e03ec064800300a21cac3c78d3d1b062a24045804f092e19745ff927f17ea529ca5488bb00d624e415c8aad156e28244d4808f10b634d46e4802f2032121c20782dd0dc20a045e0811f174e367c8b18266823f0a0449e938703f60e4c5328ad908ba0c44aa18453112a442207dcd4f0006022c3258bf105021fa45e040c980061dec71a86ff003e558c12781f502563fec0644073a9d2047c2b240518bee20c41368a22806b00d410d835520ce0f2c028800b0006052c38f80fb0b9e0ef421785cf046e11dc2d8814b0ab61dbc00784170f1e13bc2d5822d076e01541248a3f14ee05ec28684c100e505ee25884a717024d94040817b2636060a039c419065201ca124c5b10ede34f454491ef1b3e3b1419f8319063615342348a1c846f07241de421b80a2002c001821b18ce052c07d832684370144005800304362f9c0a580fb046d04462d581108437014401a800b00061e3c0a580fb04362c4c2018c61179e308c1318c330b6254cc45d8aaf155a34f46c18a891a6a1cbc3b8865d29521e3448a806b164a270c504901905ba0924277822d176a367c133cce7093e1dd41b74263839209263f48c108437000c0058051029603ec0c380510006002c0a580fb04fe000c0058051029603ec1168035043613bc1d780910f1e353c69e8a8903fe1f7c45d8aad1a6a02446ce9323178e45cc5e886fd0df640642f3876f13be339c16e836e845b24f49c381fb00121c04382844d060600620a5c77d106203541da8edd02964c64a8885d50eaa1adc272844c8437014400580030392086c0c380fb809603ec5c086bb1c2a13b210dc5cd0dfe03549b286b70d09014602883c520ce07b65f7805981063012028c0350016000c02884170b4a0f2c1aa842f0a320c5c0458a3f14ee2b4410d84fd03da11dc2d884c9098e0e5c02c855b001e1c7c3b78dc50ff213fc16d828b146223546d78924844f24f4189822680b3000c418877d079610bc10d893d082e022c56880590906214c90e8817102a2b0c95987b480b324f402c85cf06260e44113c8f7003907b621785cd0dfe000c1e585190436105c1f083172a3e0edc076865f0dd2207c0f6800e8437105c1f0831706aa072410a84770ab6003c2d8876f0cb62b9456280ed062a09ec1db405180a2063c0e286c880a3014401a800b0e56000c10d849b082a100c205873d03de0c5c10a861308ce1dbc9e0853b1462275454690e50fbe0c346bc881f1c2a0d1c19f86bb0516002433f85430d61086e49e80030b56353c69e8d8304362bcc5ee8be717b22f7c43f88bb0f362ab469a872f0f1a52d459282b1119611345f4801d03ea1c143af421b811624f445d8aad1a6a08549bd820f2032012c1898d790722103c38b4215927a16ac3be8831003a1ec40fa870508463fe4226875e83db1a3410540518016000c0e486c90006002c0e4818f0006002c0e481ed00a222ec107caaf01160f0a028c00b127a000c189820f103e38540fc80511175083e189800b127a48741d582f905ee460c02b9498839324f437f938303921aec70a420b8b9a1bfc25f8683074a14d4317812b25aa04a20f6c0350006002c41881c9039b20c43be9428839324f437f938319e60c4422641878fbe1f745e140358016000c326818706aa13f401a82f2830f000c005864d030e063e1158402830f002c001864d0392061c364864d0389061e3268b61127a073435a85c70eaa006418581bd031e)) (q (ReplayFast.packedGroup 6 0x94427f833f07ce0fa418c815280bb000c005802f00b200d449e81490c62171422b80a7127a2b2c39685fd00323b7425a830b029a06f4998808c805703c4557401380b2002c001801318ce24f43ef8bd700960c4c5c084192a79004e02c802f0016000c009841517ce1f745ed80910165004e02c802f00160324009818f005622ec5578aad0e5e01740a380611d6e2bec0b78c0680c32c0c0788c1a80bb063c001816b11762abc6c187f7156e37245568d3502464ac404a841d02d607d449e877d106201bc030805d1da100ae01780c90026063c02c811111762abc01581479626308c0b78c328057063c0158186822300bc0648013031e01640058003004a000c09188bb155e2ab455b8d831a6a37243fb92b1022202560c38c331822318404a94a902a104463be88312a2201bc088947f102a1b847df852703ad009649e804b03960c4c5c080250d9607e49dc8146804b012c70a807d047a00920a3c313009624f400c81ab0b46415c9f24123927a02d2009c0c900b200bc0058013083a029c054818f000605ac45d8aaf156e3724958882301e334f46a691e680bb16a43ad805d26c902a638581f5127a18f409193570eba078c2d481a90dad029e38581f5127a18c4078875d20be532a009c0c9031e032402c802f0016000c00980a911762abc69e80a7176a47fc61140a78056029a093c77d2a220444418881500ba149c9b24111aa2224f400c8edd061606f470a817e814f22ec5578d3d014e07fc8f340a9927a07ec6b6830b1c0e4ee2015c9950d3216cc45d8eb3155e00ac6a640138c0e002c49e8003002618c422b81110d963efc70a8311024e4efc3a18753251a074c2c780a8824f24f40fd8727265e117c00c836b0881044630380130c62115c49e872d245a2a7400c8edd065e13ac185814d037a474413040c9801601640648003080609fc49e804b1af20c4c5c0814b1c2900d607d80348193002c001864d00b200bc08880fb01920246005841d000605ac0fa893d012222ec5578d8323d63d541ed881f08be1c0c1888c81200a051c12184a70f6d024632680908223193401a80b301932c4c611818d186502ce01a801d0c9a13bc49e80a70d3202cc45d8aaf155a360c69a8f55103e1e1c5b287df178d02ce49e804b1af20c4c04b8b81103e385442982471afd00d649e80350166044402a80330192298c5c04111806a18e432685ab127a144481c84db0dae006418581bc819324f49c381fb265e0daa059c0350c72193449e804b0626025c36b81f90b0a06f2053c995012101660538519082e0f2c0458a3f06aa419c02c802f0016032427e823903ea24f438580b302ea18f49ab812319821d742d48313157a1b5a064c1f5127a146420b83cb07c20c5c05080030c9a03ec21784770d3234fc1db8009270e044401681df03c20e4c4a4845d03660dea059c5c50165029e02c802f0016000c0538c67078a2fbc602812707c219e41e28c67014216ac32680fb185630ec34c8d3f177a1f7c329934d17ad029e02c802f0016029c579841517ce2f640648bdd036e2f7c40980fb83ea24f42d580fa836f16cc34c9533117640442a88aaf12964f32064cbe70006193440940b38c6207f2053c059001600bc00180b30106100c11581b70106100c0fa893d0b5603ec053868d019220c46bc827e814f24f40fa85ab01f6100c00490810ebe029c0f088310e1209fa0dbc64d0106063a0d5ce150c161df41d540b383ea24f40f78af7016605b45f985ab01f62fd40c6c1ab117503ee38586390ec102ce001864d02d9016602c85190006002c01783cb082e0f8418b835520ce02cc07d4175885e105c59483b68167000c005802f079605d427e8417011628fc1aa90670472002c49e8003005e0f2c0ba9067029218c42e2841707c20c5c1aa8acb0bfa48b439680e1096a14dc1a580b313b627544ec855b001e1c7c5468ac50ede4f0419f8669062905d620b83e1062e0d54833864d01f710bc34c801d0ab6003c38f82090ede19b202cc05901f6063a0a4cfbf06221b2c70a835f1142415439f84eb015103ee02c86c900b20712039c6cb19490166039868d005e002c00185ab0c9a03ec02c8415003a03260f78317078a0eec379840b0806029c23386530ede0e6202cc02f0016000c32680fb10fa13bc039868d0f1e01645f78be717b22f7c5ee86f32a6640441988dab0822104c2a884cb0291016602c800b00e61a3406488ba81f7002c001864d00e61a3401780fb18ce0f145f78c05024e30ac1f083f90fea08843b78e2b18d903ee005800300e61a3401780fb082a07bc326840b0b660c5c20185ab003a119c3b793c114621f7c36685e5061a123c076855d081903ee00580730d1a00bc07d8be70006193449e87df177e012c1898d790dae01b40a5c1f91f7503ee0418bfd01923b243ef8ba70fa62f02064caaf041e360c7ee8d7880e701cc06486c881cf19e463340c980e6063c03981c4816700643be883125c9016602c83c480e701cc00580030c9a00bc00e8009014e2fbc5ef940f086d029e05383c5180a2ef45948c2a814f21f405383170106126c20183bb081a102c30984670de603b43b785df15ca14e43b684cd07be0f74525869712d9029e5fa937b086d01ce0058035000501ae800807c806b18e42d5893d21021d640fc836b1c2a2e12017c00b0006) (q (ReplayFast.packedGroup 6 0x13f202cd13b0d4a00ae09291fd05d21462009c00300b21e3c0158801002601ac5798bef082a2f8c5f38ba505661b9431a87dd1faa2f6c0f388c11b7216cc8f384730bc604dc072854108d2287439a849f0ee62964501818905ad01ae0098003005601641c18bbd176210345da8aeb0dca1a4c03988c101e21f7452d8ad10e6a1d94035401380060df402c802b10020c4c05285cd011a2f9c048801300ae1124a2a86a50c4e18a409592a68027000c400808f0b9a0df418980a50106004c408812b012a04a4253802f0a5e558c00c867504b64ce43d782af110a4b8a052c2572a3102560958811106254440448609102e16840d140138b9a004c352862e8123000c1148800811b000c02c802b1002023c1c18bbd17622ed4039808d1181023e20c8156811b000c1c1840d0d46059c57585cd10020c4c48287e323ca2b445628ac70fba1e54a5a90351faa2a345d4895312ba01bc8cb8a190dc2020c31788b1025602345db88312a2242343db8609046604a2046c8550ede157c3378291128d022641895111135020e26b84db2ac62cea039c003070620040f3805b8fba2ea2015d1fd00562f9c779826f102500ae00191fd024a004c015812f00b20df41ec826f00d2122c0c7869300b6319c5fe84b918461bb45b686e51eee0c5c2d987f5157e202412e80d280b71a4c02d808b15a21f7460c94b529b601be0458ad114b63cc4035c1bf100501a632885d106260494352862f00d2558c2c784e10b0203fc44d8e1502f20422034c26f0ca2174409286a50c5e0e941898b3b21fe138434180191c3234842b5406582561b7202cc781000200ac00180518706013e1038bb28057000c1be8125227647f40e38f3d0b1a558c88680ff034a004c3528aab00321b6c18985db1e3d004e41f82e907b22f62002c693183d000e002821727c2272404e8013009e21f400184170b4a11dc08c855b001e1464217808b07c21a6451f8a5b1a7e0c541db8ac5157e4fbc0288fd50a7227fc37085ad12ae1dbc23c90a5205a465c23684f11baa1cca001c005084a24a46c580051392004c027887d084a4f8404e8929042e000c015840303de119c18b876f09861f7c51f830d06260e44254845b08c201942ed81ad022643fc305402b895200aa028d3ef072607ec1b886b2809f0e54002402f89ae412a009c00527c2027410b89c9072a013c009841706aa11dc08c855b001e14642dc876f07c213fc55f83150d2612a42d640138006001410b8395009e4f8404e802f03de0c5c25489c9077616e420193e108ce1dbc29c8a4b098628fc04e81ef0936109449483f30f421f7c37180a505b201a4009830d0f7e044c2068391022e43fc6cd404f80060014212886b0ef624348bb864b24763eaca42826505f500be00284a9000a085c1ca802ba7c202744e488bb155e374c0458d1b17f22ffc5fa80218dc62c1a009c3931726143c4da81448017013c5ee40058056008400280030016004c49e8025006a108c0fa82810ef62b6413282712236442466283a908fe31d445b888906ca23da015c0030016004c0028021127a009401a81f5050201542d5814f01fe00ac211877b2002532c5c0831102e500ae00585ab0006004c140802500aa053c07f8005004224f401a842303ea00bc028806b031616ac0018055029e1dec45b85d701b2037405c911b03c6123c370806f0056016428c406f90fa126c20a81ef0776102c233830d081a178418b89a5146213fc1ee89ff0eea1ddc2688676805700ac5ee8bdf0d320cc2035c0030016004c49e877b1c2a33cc188806a80b30f2c1db8b29085d00d63bd94c3227e3b347d5844f0032138c2c6913d0eb21d8444b81af1c290096140893d03f60e4c92b80250142108c09088f708ba252418881b104060dea012c77b298600643e78fab0b460994271889726e6385407a89488043008400180130c961dec5b78549116e022488d40218006008400940058006004c282802f0016009401a81f50e160164002842f076e105c1e58b2900e61462002c00b005e004c001803501f600943c7806f15e610545ed8bdd0d3216cc45d8eb301062abc556819b1a7a360c00285e31b5e0d244d582bd09222a1c3bb8b1680df000c01a870b03ea141403780739dba2aec03940839d622362039c12b1ff605f2037c003006a03ec012808f0057020c45d8af700562fca02cc5052ac602a201ac025127a14143bd801928ea3a349de892f110e446a012c01f0c62171449e877b03ea1c2c3ae86291f7e01cc0ee8ff88027004c1aa90670796105c02c802f0016000c01a84770de600942178699001a13f432b80ed076e069c179400d882e10bc34c906708ee1bcc49e83cb001a0edc0768ec500c228c4418801d13fe35e40fa857502ca0232006c5ab127a0f2c004938703f6069c006841d03b60234640806f112d023620e8831263209c43db84b1094e17c2006d3870012194c2d584770b72419c379893d06aa0074331855b001e1c7c14e858d0a12123c0068ad10856103c037c3931369003620b842f0d3234f46c1800d0bd20cf418a405d9aae121a012c01306aa016400580030c9a13f4037864d09fa0d5401282f2806b002c009835520ce0f2c02c802f000600d427e805d085e47f41db80ed00c2049c037c16b05e5018620b91e71462335c2d983550b4a156c007871f0ede) (ReplayFast.packedGroup 6 0x166001880109660a7c46b943b15a22a245698a79120a01642dc805b0d821af470a8d8d00f9016e3b794f100060df418980a52362328c6e5805f00b613042818e590f85017e3bf8b310d0a4ba42c495632005016e2598e0d103e385419f921301f90166a1d8ad714be2b445448ad315ba1dbc2a88b690c22183c67680c5063a04d46ed828e80a72f7c5f190a1082a2bcc43f856f11821a8c31a8b2d15ba2de478c403390262fbc3eb8be517c6000c1be80330f9212cc5c1911b1de6036c4b2403389de2f7c850841515e6000c1be887f17ba154435186350fbe3f5456e8bbf15e23bbc308860f1372151c07081130f7e480c2e0400b800e000c1c1803300162eb45d88bbd176a016c375800306fa0f6418980a507062bac206805311ae50ec5698ad113b22b746c187e311ba52a46c289391256261402c85b900be16c4460405f915a0ca42ec84b3114608849e7820d069e1dfc1ed81831c0901665b4819f0c1d014e27786eb00060e0c575840d07b21e3c189877d1062383446085b102ce1a8c2a28765023601bc482400b80661e3c00183d90706001c032800b00a6039c1ec838300c22654245818f02ce1a8c02c8b131866304493a8c61119215142798f191e821fcc2ef405980be2b4402c405f8d4634f46c188d906863bbc3ee8c0880a7000c1be83d90066002c003838300ca174c02988310efa0c4c20c84992a2204840f8923f02c209d43d840538066002c001800707060f6403281cc8017000c003838307b200cc032806900160f146338c5518561e248bf8c6d02ce1dbc29c84ff158a28c446c83430bc9002e0018007006601a41ec805f049613bc1c180650f1e002c30d83bb07e6100c20582bf0c26119c39e8ad315ae1dbc5b48fd514f2297c3e1831906720c6c35084cb143a179a005c00307b24e5402f82570066510c0038069055a092c02984ef07060194189837d00160ca420c89950ada01ac0448a5b15a201cc77886c480d70f449f88b8103022e840c1400b80661e3c0018383000e002c5898c4d1866308c93a8bfd0bda059c2a2876500dd002e0018383001629dc568806b161630bc5fc8c4f27ea307c2a883e10ede48249e08abf0cba52a408f896c80d71e5403594b5206a254c507808d0dd650ec989806e811b30d460d876f1b8a401c2bc943e80d72fd4a1d8bfe8017002c0458bf925e62ffc93f816716d101a61ec805f04ae0c4c5cc805328860e0c032877d106201a41e28c6718aa30ac3c48c3b22fe01ac03a80890d2a28fc52d91590a2e1ae408984c10b2a10e4286406b98760f1412b843d180a01ac045943f0d2a28fc3de851680d320c43be83d906262e64029805f28860e0c032878f00d2126c30d83bb07e6100c205873d011a0ebc03a868f02e22b4c2a288ab0bb90236205849b04ae0c4c21e81ef00d60c5c347854516ca024c3dd90bf14b501a641887f109de0e0c1ec80650f1e0c4c1c08069162631346198c2324ea059c35185450fda3c64049876514fa296451a877110c101a61ec8069075e265403a8699011228fc56881710dee1b143448c2f10be2e2c4ef40899a7a125c078407582f60a7a034c8310efa0f6402f825706262e640299443087a01a418b808b14b62b4403586c500e61a243dd87bf185e307c47e85de80e71a54349809280d718eca13807d0a6a4dcc0ac406990621df43c78af717ea2fe49798bf30bf6059c2a2867314b6024a032c0df0f9201440738061831e122c0b6808b147e296c568903500b230cc608927518c23c643b2885912a6262c8dd84f515f2066439c40598fba3024a1d8c1280a31f2406f83130efa20c414f835f0f620f3c25a937301f208f4087860b107e0aac53495111a1a0222019c00307b20e0c000843503d2013a003c0070066419c1e5800306fa24f400983b706fe173c18988f700ca089c02580a500b2014402b842f28aa323c076836b003201f403085a3089a4f92032c35505fa000c1be801307960edc1bf85cf000201940424033800e000c1be8013100200cc5f3825500b2204a032c6310b560b346bc8083015614242b182d106a100ce001837d000e004c4008383176a00cc02d80598b5618e46bc808301561eb428440518c9a030452440338006001c1be801300a100ae3eb8bb2802700cc09c40078006004c1e5906706aa016401583b706fe173c0038065030a265405180ed00c1019600990670b5a0d5402c802b000e1b9420b86930796000c1db837f0b9e241431183e1158a19847ea871f136605dc217400780060df41e583b706fe173c18980a50ba216b420b808f120a001c21786a30b92088413e828504b6015c35280830c5e4d2c0958129003214bc0174007882e022c56890350f2a0f8418b83b70c0e17640bb80070ab6003c02b876f24120cac593840f08222b141108b3b12a6276429c834f08ca038c4d6402b80b2004c1aa90670796000c015812f0b5a105c8fe851900c62db4045826b0822104c56883870f2a25444f0402b86fa419c8fe802b0a3201a40314059802616b41aa90670796000c00082fd00b20edc1bf85cf00d61b940398085010618cc38d8cfb123616840324073967601d40af406b8796000c1db837f0b9e0214041863312361a942fa80ff0a0e1b040ad405986fa049489d86371e7a163402c86dd013e07540f0816106f233e4029826b0162))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab46e08e691a6a12f431a80030d1a1a9ca2b82b100fa14b40d08682804f00041c480250e1a1f5c5898c671866009c61188bb2a6600ec2d88aaf155a31346c18d350afe4e9c02f896d0572404420f848310b61b84630893d1ba2147c3af93e503ea380a013c00107120c848458061219e10d496f855300f6064c01388ba80c300041c48321211630cc2e390cf086a0c4c96f85a700f614f40c988bb189a49d45578aad1b8240dc25e8d831a6a214c9d380030eca226c53588350fa9017e35683e511b1014600691eb07d6479a015c00100a60e2402840258056009402dc00107120c848678435002617d431c808301f61e641b5862c80b300046e8893d071223dc40f80eb2a222272029c0010b9a18e40fe938d0ea1014628f820a805700cc8678001064217d421a83130106011414a88bb156e37249588aaf1b06370421a802500a6312c61092670056030c1ab85cd0d4a207c317812b00a1014e45d8ab714be2ab469a8aaf1b0634f455c87d717fa313461193a701861a8c533903509264eac49289150f3a1e7c3c8895d13e6178c24188ad12fe0b7c171897880a3544414b404b8a66164a024c93d0002171431894e303fa0124ab184210e0e1cb49548c910d8e08d49414049800237441c485c50c62538c5ce955900f621e4648845506d5009601290ce806f000411d82311f7e17ba012c0010b8a009431894e303fa0e2c21a81930b5618fc11d871b0032110c11780988067100c016c7d70699009601290ce8057003462f8c4b00531a4c0864027807e3132012c435000218cc19092df010600742578cfb123604ac36e85830a1100760008633064217d404186a51235003619980008017103c6bf4009a01e0d2434c8c1e800f363c57f40038dfa104c40340018012001c0018281059600049b58b3f07950006001800700120a0449e837d004a07ec0009257019a19242358b6102c607cc08194c3003201f42d18311237e1d8c03687268013001c00d800b0006001c00482cb07960dfc1db837d001a007428c832904063df4570886d12de4dca00ec00b000e00241e5806320cd00360058003000e002416583cb06fe0edc1be88050a32080c4b28f7d10da356a005c007000600241ec82170006001c00483d910020df40138bd90652080c4b28f7d10da09949b9878509c61fac7d584308013050433580be800f002425480068013000c00393e1013a085c4e4800907b2105c08c83550b5a156c00785190d261dbc1f08395062a11dc0058ac48013000c1be8929084a4f8404e8008801716e429c4009862654fc23085db035a1c5c980831312520e549f7842926521c82003c00306fa002c01583cb00120edc1bf85cf062624f40038227009614fc49e8e150e2e07e4ab180bd08c5001e005802b0012001c1aa906705fa1d9c04280010796000c1db893d06fe173c18984770b4a105c1be8289012e35e432280670ab6241418b83e1001a04fc34686b5136a16e4379840f12cd0036001837d127a0c4c47b8086801300ac001800b006600241aa83bd05950026001837d001600cc01b8b83000e00ac23b83550796105c3268009085e1a342d8800d0a320f8400e855b001e1dbc9e08028803b194c004864d03f6007410a8121005a05748009396801b002c01b864d0056001c006822c806f002c49e802b20ce0f2c20b800105fa02d428c808b15a2242449e83fb270e014420786e10e3e10aa015c00b00060df40158bef17ce014c4008313127a0164113804b11ae00dc0249209081e118422d871703f20dec6bc83528093000c1be8801062624f40258037082a2b443ee8bdb0c9a35e4024881f1c2a1c5c1b481f90b22558a02cc02b0f01014e0158be70016000c01987df0595014649e81908057002c001838307b200cc5da8bbd00060e0c1ec8033127a0c4c1be802b044e012c46b80370fc62b443ee92091752103c38b8d78806f106458e402b80060e0c1ec802b006724f418982e68017001c001800b082e0f2c83383550b5a11dc3738037076e0dfc2e7803300a210bc07686a31dde43bc51885191a6a04eca1d855a80a30c4c1aa9067082e01446c18a89011614640e5855b001e1c7c19586d507b64d6a028c4770b5a419c20b8ad1042500ce1e5800306aa000417e87d905fa1d9c2ec85a5082e014428c80330ab6003ca1d8ad11b060d0419a86ce80a31d9c18b808b07c21b7c52d8ad1083e12744b989f3140a2b1403f8a6d13b214e42de8943044a1e941a780e9015d00de01b800700161b9c23b835520ce0f2c001805309fa01443f082ca80a30d5426485ad082e01442ad800f1e82096421780df0a310146264812f0b5a105c028842f0b621a8c32b813b0ef215441a180ef0a32104c20889690f45014e01b800700161b9c2d6835520ce0f2c20b800306fa014c0138519083215b45c9842f0d4601642ad871f049a0cd47bb40598d4601d40b8808915a1014e277878f025e09ac1c389e714a21fba01bc00b06aa0bf404282fd0002000c0f487db059500ce3b380cb01e61a4c2dc82d7105620b455f88dd006e236440683350a71002e0058be71026000c1be800700162f9c0198bef0fae2f944008313014a2e945ef8be321421054579805309660a7c46b940f28762b4c56b8add14be0164194841900b60b6410e405b800610645f18113026a400c39a82b30419) (ReplayFast.packedGroup 6 0x2adc52f8d3507e60d341e2849b01621be406283bb0c3612843b8862a818b0004190838915c2175406e8047018a549c394403f80120d3401f844a818f24544b680c6818b0ba435280d281870c4c0fb80c8807f0004001803f0cce0e240538131013b027413c810e815724f4055409d80020e24037403f800600041c480a7026212244ee8279007d01be4ee803a807f043c01d40098186002400180db018a006c01f9131019601bc40f88bb155e360c7aa8c070fd22f12037c0010006002406180c5023a033401fc0030186031400d877b0f7222ec5578d3d01ca001404e803f103e01ba065c0bf089a032a066c93d015f352c0fa8001071202bc99d40cb81960332072c0c50006002406180e38002047417a40df83be27ea057c0010ef61ebc5808e910956484443680af298503760008389064238d49dd82ce811b00041c4832101b62d843bd808d11de38d42e940db90760002062c0010006030c0dd8b01017e031403e402f8d3e00ba06bcae901a700041c4832106ee35c4317842313a5030e00480c30861033600083210712374431287050e0238fa065c0010dfe24f42e68321071237443af81f52986032c16795590a4a3d82065d1b309f1031e4e184828187000c06180eb018e15da064c0010d5e191a063c3db016500fe615803f183d001634c8004818b041c12940c3801210c4a638002818300042ea823120ed02fe000877b288902f6a618d4b147a15c4185831100fa00642b193a4817324f40fa87050cc902ae00080cd0cce35e2004c009000602ac01ac001127a087c06680a7071237f43bd80352002395a055c93d043e033405880eb0aee0f6c000832107122b840538ae906b627eca7089e2813b027445d4009800602ac000832111762abc6c18009016a54b403640b5800202c405380090ade0c841c48ae101d60cac1ed80b300aa12946bd40b38f260002058c00106420e24570878309a6155435f84d9015f010c4fd400980020c841c48ae1014e137c2808047015e03ac0048ae91c461c444fd40af80021dec28282c48157000c000864b01520f6c58085770b4e207c0758863242102a600080a706420e24570864b0f263f1c87d8555048a0b2472440a780020c8448e87ea80df16cc4e5403380020e7c84c810f00dd00861088dff0002041474e92aa8007000c25480210806000c11580330147000411f8395013f027c036408f926a0002010c0030952000c9f089c9011e1f7c5898c61189a22ec01083951865023e000808f047e000c9f089c917962bbc5e888bb00420e545e3408f8002000c867808f086902765578d830011023e0228934805f0f9418a4003800600bc0008403047e09fa033c5cd0efa00ea017c001005e000c11f88d080bf023c033805e805f00bc001809d0002028c11f80a5010d01e6000807900ee07e42008640814b00046e88389047e01a402a80a500f210044639559094e558c26a850c814b000411f806900aa374449e8e1516ba1c0c67984b10616143414f81d8802f000449e8321071237448458e1516ba12d436380172336180c2b386d30132148c3da956306b2117422d81f502d1028e000823f11762abc5568dc11a7a34d439786890d8a23f4051809f010d028e000823f00da21f406b92eb1b1e00a204fc00106420e248458b5d096a38540348e0d0b4e031a04ec001000608fc0178087013a022e048808a813b0004001823f012b021c02f806c8123000449e838900f207e435d9559071a558a045c001047e01a402a808b1ba224f470a8b5d19e61c0c35b84b1061607042b385871105023e0008dd107120c842e3908b0d6a38545ae84b52336159c2ce8602811b00041c490990402040470a8b5d0f5e12ac38e406d80d215bc02a8b3d000201a402a838916022d74463877f094e144c1b3806d0f5d022e0008389213202262ea936e80d300041c4832104020f3202fc00107120c842e3908b1c2a2d7425a86bd0c0619643698e0c805f0004001823f010e0104017805f117500be0008003047e00bc04340418002290c3698040805f00040e4823f00d200ba043c187061d01fe0008b4305de330203ac001047e0c841c480131d6a111c2e882b680bf2abc6c18d3d000208fc41191eb07b6017a039c001047e1bfc1c485611ba2111c4758eb5159a090422693e516ba33ac294868680df080401d402f80020e2411f85cd0446426402a8447159a204425384d7005e40043d7850d0a5e2c04036c8951c9100a6006802880d7000411f85c506420e248458b5d1c2a12d48cd8b5480d300041908389211642645ae8acd24321af491685290c421f1a033c001004e17141908389211638545ae86bd13d901960008bfd0fbe08fc5e0405faa2a094a01dcf990001009e5b180008007000c0194025800219141634003800200941c4802718ae317c5fd8c31161e000c61088bb007606dc2d88aaf155a312c6c18d3500be52d415c82b107c6232c226832b18b2374440f805906160194aac807d2ac61c049f24065927a113429690230ace544424084bb0e0a07d4999866480070004012802718be315c00187dd181e019432287a7219d01960068c310de62c3c62586931176370431a400380020e24190908b004e171c00190cf00c710d4030c6450f4d000e0068b0f004a30c45fd8c5f18ae312c93490371176214c42e885f24f2)) (q (ReplayFast.packedGroup 6 0x6c00990ce803f008400040138002001449a800500020c847d88ce1103a0062003c00106422d7403b9358800b0004190800700060df4002893d1ba20024009801f0ef602fc01a807900fa385469088970c4a21b406f94c2803f001c001837d000a002404d801f04f20154218802d800202c405e80a1084627ecaac80430946136457a401f800e000c1be800500120252009c00700060df40028009013602ac00b84308013000419080130092011c06280a110da139c383801f1e5e174406b4005800e000c037809b000a016c0539130800b0004003806f0136000c1be80c300ca1dec036808d001200b4071800510fa1b947a380b3081e108c6b994c315a615ec7d58add1efe306a059c001213235c406c847f090a3d949698fab03a22214444846080cb001c037809b080a030c003806f0136000c059800900ca15bc02a84310002026c05a84a5158a27ec56e81130fca50645e240b3800e01bc04ac09501370004190825f24520c4c04d86af26ce02cc8368e7309d1030e0008321000e000c1be908b018606ec5ae40c3800e01bc001800b06fa027404a800b8002097c04d906d001501be003800306fa011c06280a1003e2234003800306fa0314050801f008e030c037802c818b0004190872480df001c02384310002000c003804706fa01bc061806509be140479687970ba203743f2872917822f1407083c90189030e0238095814e10c2023c047109501be000837d02621714005806e805b0c341c2840c8017000433380c2800f000400180070806002c2068385061a08fc0164093aa2239a444e402380020c8496f86c70f4e154c0248313127a23dc0118747012620fc2858018812704b40188f6525d220cc343406180c20002005c007080608ac0348001008a433a003c00b010e002c00380a5219d01965e683851765018e000805d01220c8449e830b0622013c226807d0cca02e422880190a4a451c343402580021ad42e38645004a17f42ff84af251101760008dd1127a07ec92b804f0ebe1adc2268b0106220ff2027c7010e91002e000823f009e001c0058295000208fc189805900c610d451e885300ca1f5c610805d186101966118c3300bb1bcc02e4063800208fc031400b8002001c005823f0529002e000800306fa08fc1898059012610d449e80971af2214c032868d001626d2032c001012e214c6bc8065018224f40268559012a31ec23d9562812b019406083db204a2afc69a85cb090d0136048804c81270004001837d047e012c21a406580020c4c0fd896100461adc580404f809e001c0248075219d016e5eb83851779013e000823f000e012402d404da78e000200ec0010f3238da003c007003a433c04f8086803b000411f829500020034003804d047e00740018cdf0d2a1a4c03282c10c6a4c1c0278fd515ba481c09991e70e250196000832125be000c1be908b000e013411f86950d264c1c21a85b90b4e01947a780eb06ae16eca049145157e4dec56889ff06e61a22032c0010d260c4c73480652ac6226c42986c51eee2b5c1ed8a5f161225f2026c04d000e0254049408981120002049d0cf009b000411f8cdf000208fc14a8001047e10d40008007047e0074001837d018e15bc0269307019214b404940c98dd6036c5628abf15923f5456e8d3514be3c6464b86a31ff9024e03d8313106a019404940bb887a09f2049c40911da0332026c001000e08fc00e800306fa031c387856f06262c0402680db157e2b2469a8a5f012602ec74f85090b2a1684ab180c908b1024e06380c10626034c3468655071e06a41a8868b0dc2024a06dc0eb06ae3d6c900926681a7030400080150d0600c4370864e809b000411f80c7009a14d429980cd80020c842fa8409040a27ea026c001160203040268b3104a501360008321009903260f287390e761bac46140c780020c842a992df0d7a012c27d8659085a364a025c00106424b7c35e8553062612bc30180c706b209f412b804b0131031e000855306424b7c35e84af0c060ad4025c5291661007600080450869001e000800306fa001c867806b003a3ad4213401d80d2021a004cbcb070a2ec2003c0010012000c11f843500020c842fa80b7047e0c4c1be8083000e00740028cdf00963d3c0758357157e34d44ff82951ae6502437283730b2e325a025c065103e21ec02540b7800250044fd40658b42219c44d404b8002207c734900f08022b2452f82951ae61b94207873503ca224a00ec0010c664b7c2d384af0a11001e000826f010613bc11f83210bea0df42e6801d0d4a18bc09580190ad2168401f806510a6162c0038abf08760d5a003ccdf1a6a3d3c0258ac51faa0a54003800119ae29d469a8607206a4064207841112e61b645ce8953143211941258a0f099e1f0c6308c230cde0ee4148898109fd0196000803f0626226c2c985710ab214bc48993b725d1012e0758a6706ae0cac38c86a326261a9c1f1903515fe031a01fc86700950026032870e8007000c00d803f0192000400483c1000620ec05b40cb89be173438a8a12819300fc001800101b60c84325877b200200d4941884700d900fe004834d0896002401f840b069a0f140f780030192032c10f87e50619032e2d9834d07e61b9434788bb1a5620a45578d730ed229141b984c28193032410f85308193102c45d8aaf155a) (ReplayFast.packedGroup 6 0x419c1aa8013002e000c002801d08ee1bcc2dc84fd0b5a00a475c401380d60052003c0030046004c8338355004a001c2ad800f00061dbc02d8019004216b2012c0030026005483388530e3e1df4418809f0b85004e001802306aa001c2ad90670e3e003c28c802f0b5a000c00a80ef0b9e0d5404583bc800f000c0038853004600543be801320ce0094002800308ee10bc2d885ad0d4615ec78c400780460054418877d102a14b403e8089000e02f2009c0030046005407785cf20ce0d54015805b0026156c007871f0ede006411b85ac8033000c0028069085e1a8c7ad8d7f158e103c546801907a100ae0018023002a419c1aa85190056156c007871f005e01cc2d6402f80060074002876f085e1a8c7ad8d7f158e2afc5468d35068e1e5414883b912e626042dd402b80ce0052011c05f002900661438346802b008c49e8015003200ac02d807d083203ec0408e0508b611747e180cf020d006602d893d012900560208003003a001400a802b085e16cc34c8519004624f41aa82fd0ece419c0218313003211dc3798f4b09fa016447b809710a6544458c855b0412265c18f831d14622afc4a380ad062a00bc1f1892a8033000c1898043127a0bf403688f700fe17d400c808480570104001802306aa0bf400180610109008e002801d0006005417e90670b5a008c1d7806900b600fc217889114622afc7ad93ab105a0142014cadd0051008e001800505fa00542d6869320ce1b9401887f106aa1464011803d0006007400290670b5a10bc02584fd00da16cc372869305fa1d9c022802905460edc7ea8539005606548f38e7d063e0c7424a8b0d128e17d44168a1b016e2ac42b485208097000c002801d05fa32bc01bcfd50051008e020800500060bf400a85ad0d26419c372803106aa000c28c806d0046036429e802a8063000c00290670ab61c7c760402b8006001400e90670b5a1b9434982fd0ece11dc2dc80290aa22b7429c902d04ee3ae418e84cb1282250c51089730b3612846f386b8804701b406c883500f6010c18985f5016e219c2938819074202ea010c02100b601a449e807d0c3100560018023006e0d5417e85f3000601f402e82fd018200ac3ec84fd1af2012c0268559009e20fc0188014809f01f402e80c1009e1a0a025cd7900fa0174066844c8057000c17e80530109009603e805d01fa024449e810f1cd200ac05c80630125008e01b800300720bf403e8023004a398201bc01d0006001417e906706aa16b401b804b085e1a8c0328ad11376360c23b801306ad0196001805b00ca0354009806f022211da032c003000a01a41aa855b001e1c7c1ab9209158e103c54683d1050e1b52025c037007f031c02d84191c0a042c075403780060d5417e85f3000600dc28c82fd06aa0214001801d000a16b421786a306aa0bf43b39067008a0edc01f84770dce16c44dd800d0a72201c7b683b10f4500fe001800509de01f403685ad06aa0bf43b390670c0e020c2fa86a5016e15a42d0803f0ab6003c38f83571d8235fc56286f1081e104453c86d91d16253c232824b14220cda01bc00306aa00dc020c00306aa00f62f982fc806f00dc00180d0806f01f4025401d80061692002c41700070014079800300d2007400281bb170200dc0788920800b00f40208003003a0014034807d1b522b840694041807a10c400e800300b602ac054403d820a007600e8064806f01dc0738e1501b9007601b8003011a021c32680410079006600e8018806f019421a90cf000601a406b80f901b2040c2d380990e3600da079c00300b6001403e809f01e602f41e38da880cb000c02d8005172e03ca010c02100ca01a406a83bf0041044620784a0820b2b7c00140f58f06016c17f40ed80fa0022074c05b01d210743a040eb80b602047e180ea8167106c15380f4812b10640824037800601a4021809501da016c00284191c0a00c4391827308b611640e78757006d009e06f8027016607ac132824482030404a8740018c820002087c51f0001043630f800082132474000410785760002082cc7b0001040e1b080008203386c00040ff973a0002006c00d0c6903f66e8800081f7380400040398072000207ccb51000103de876800081eb321c00040f384a60002078c325000103be11f800081db067400040eba1f60002074c6050001039e369800081cb2df400040e393ba000204cc0990001037e95d800081bb539400040db823a000206cd2df0001035e4178000808b011400040d395d20002066ca57000103263948000818f4c5c00040c3a556000205eceb5000102ce4968000814300344d5409f87ee000204ad08b00010236804800080fb0e240004077820e0002038c105000101be646800080db0c84000406986460002032c3f50001016e1f6800080930ffc0004043873a0002019c39f0001008622680210baa04f2010c00101aa0aa49e2878b1ffe20d431d4005800200141cf800321720c8c1f6835d076603dc25583a3108a01a49698086800b00142188005014e433a009c0010b9a0fb41918292800b0004001804515be10d2001c0050952000c019801306fa00140108001042224a433a80431d6a006c134404380020844212832121162d7470a81bb096a0554038403d80da192c04f40338002004c002803d004200cc034808d010d00ce0198021800a))) (q (q (ReplayFast.packedGroup 4 0x1f407185c50075002e0058000800f000c01c85ad006601c4000806d01ca037c00580c319c20124793801f004e48d407f837720ce11dc260840f02261d2a000c0010952000c000800701de173c1aa80a30779001e00182fd06aa17cc001800106aa0344022808e8003000c00a835501de173c1de80050006001c8338001001e1c7ca0485ad014a0052000c01900b6004c0348007002a1df441880b3004224f400b80012a22219c07481f50eb63f3c08a8e5b0ec200cc2274001927a02cc418877d00b601a440a947f021a32cc3818edd088a10fc2d18527000100860018005003a016c21786990b6601a41d790670b5a1b944488a31157e29643508f5b23d61cd40cb80a0803300140018007002a419c1aa80ef0b9e0064007871f281216b405283bc80330014001800720ce008423b86f3002a004c21786990b660d543be8831003213f40da84c9147e3494522848f08e603dc87585151f3d006600a800700260294001801920cd00860018005000e004c00a9067002e003c38f940900ea16b200bc015002601d400e80050006419c00a80070026005a00cc003000a007400bc5ad085e1a6414f848f006e39f2009c0050006005c003801520ce0d5407780130b9e003ca0485ad0c9a0ef200bc00320ce1c7c009c003002a1df44188e0d000e) (ReplayFast.packedGroup 3 0x1c2178001195e1f9c2d685cf0012026a00bc0050006001c217869906922afc69a8ac515ba01f4000806d0792038400b8477013640bc34d80c91dd5005e03e8001008e03140648554802b000c000800f0162146a009c003000201f4009800900ba026c13c85cf00aa00b4340401380060bf4000801309fa005402b8143096d0056001801309fa01b417e8001021248a425b4013800a000c003842f0b5a1a8c00080b5014e2b1456483b714be004c23b86e71da5004e03e806d00022b842ea80a7000e011c06280cb20da1c44069915e800f0004003877b0c962dbc01d400b81da0002003c00b000e000403e809d0002)) (q (ReplayFast.packedGroup 2 0x296c7ea87650f1a145c57c86a129e613da007c003000a419c003842f0b5a1a8c000800900da00440078f5b158a3f5473e848f0201003e0018001001202fc40f800f0bee218c41280f50879004600081c3001300140018015000e10bc009869900020d24562800909fa005c008400980063f5403e801305fa) (q (ReplayFast.packedGroup 1 0x1b401a807d01fa036c03c8e15015d001600580038002006c001801d000a001c21785ad0d460004004877b20ce003c23b86e70b6219cc006857b147e) (ReplayFast.packedGroup 0 0x5000624f40008009000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457882 : (runProg 6 (evenMask 217) (s2457882,get4 s2457882 0) p2457882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h64 h91 h96 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3625,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1519 96),Z4087,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 Z286 7),Z2850,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1001 u116 116),Z3795,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1676 65),Z2311⟩,⟨⟨Z459,(R (R Z3233 u59 59) u64 64),Z459,Z459⟩,⟨(R (R Z1187 u32 32) u56 56),Z3918,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1832,Z2410⟩,⟨⟨Z622,Z3413,Z622,Z622⟩,⟨Z1390,Z3996,Z1390,Z1390⟩,(R u71 Z1991 71),(R u121 Z2523 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3689,Z845,Z845⟩,⟨(R u96 (R u91 Z1565 91) 96),Z4116,(R u96 (R u91 Z1565 91) 96),(R u96 (R u91 Z1565 91) 96)⟩,Z2205⟩,⟨⟨(R u71 Z312 71),(R u120 (R Z2911 u116 116) 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,Z1718,Z2340⟩,⟨⟨(R u91 Z506 91),(R u96 Z3294 96),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3936,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R Z1875 u5 5),Z2430⟩,⟨⟨Z656,Z3454,Z656,Z656⟩,⟨(R u96 Z1414 96),Z4014,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u120 Z2043 120),(R u52 Z2557 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2788,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3719,Z889,Z889⟩,⟨(R u96 Z1619 96),Z4134,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2258⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z3874,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2362⟩,⟨⟨(R Z553 u44 44),Z3318,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1280,Z3957,Z1280,Z1280⟩,(R u6 Z1912 6),Z2464⟩,⟨⟨(R u7 Z695 7),Z3505,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1452,Z4034,Z1452,Z1452⟩,(R u57 Z2083 57),Z2606⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2829 u56 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z935 91),Z3763,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨(R u96 Z1638 96),Z4153,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2275⟩,⟨⟨Z421,Z3178,Z421,Z421⟩,⟨(R u7 Z1127 7),Z3898,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2382⟩,⟨⟨Z578,Z3352,Z578,Z578⟩,⟨(R Z1320 u122 122),Z3976,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),Z2486⟩,⟨⟨(R u71 Z732 71),Z3581,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1488,Z4054,Z1488,Z1488⟩,Z2135,(R u52 Z2657 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3641,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1525,Z4103,Z1525,Z1525⟩,Z2181⟩,⟨⟨(R u7 Z294 7),(R u120 Z2889 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1008,Z3803,Z1008,Z1008⟩,(R u65 Z1684 65),(R Z2327 u125 125)⟩,⟨⟨Z468,Z3245,Z468,Z468⟩,⟨(R u120 Z1196 120),Z3922,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1846 u116 116),Z2414⟩,⟨⟨(R Z630 u69 69),Z3424,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4000,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u71 Z1999 71),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2762,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3697,Z860,Z860⟩,⟨(R u96 Z1570 96),Z4121,(R u96 Z1570 96),(R u96 Z1570 96)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3841,Z1048,Z1048⟩,Z1724,Z2345⟩,⟨⟨(R u91 Z516 91),(R u120 (R u96 Z3299 96) 120),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3940,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1883,Z2434⟩,⟨⟨(R u70 Z668 70),Z3472,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u96 Z1419 96),Z4020,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u120 Z2051 120),Z2574⟩⟩,⟨⟨⟨Z141,(R u120 Z2793 120),Z141,Z141⟩,⟨Z897,Z3735,Z897,Z897⟩,⟨(R u96 Z1623 96),Z4139,(R u96 Z1623 96),(R u96 Z1623 96)⟩,Z2262⟩,⟨⟨(R u1 Z385 1),(R u57 Z3106 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z3878,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,Z2367⟩,⟨⟨Z562,Z3323,Z562,Z562⟩,⟨(R Z1291 u58 58),Z3961,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),Z2470⟩,⟨⟨(R u7 Z703 7),Z3519,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1460,Z4039,Z1460,Z1460⟩,(R u121 Z2098 121),Z2636⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2836 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z3775,Z947,Z947⟩,⟨(R u1 Z1647 1),Z4159,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2281⟩,⟨⟨Z433,(R Z3183 u58 58),Z433,Z433⟩,⟨(R u71 Z1142 71),Z3902,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2387⟩,⟨⟨Z596,Z3373,Z596,Z596⟩,⟨(R u91 Z1356 91),Z3980,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1958,(R u57 Z2493 57)⟩,⟨⟨Z752,Z3589,Z752,Z752⟩,⟨Z1500,Z4058,Z1500,Z1500⟩,(R Z2142 u58 58),(R u52 Z2667 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2738,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3651,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1549,Z4107,Z1549,Z1549⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2899 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3817,Z1022,Z1022⟩,Z1695,Z2331⟩,⟨⟨Z473,(R (R Z3258 u123 123) u125 125),Z473,Z473⟩,⟨(R u120 (R u96 Z1204 96) 120),Z3926,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R Z1850 u116 116),Z2419⟩,⟨⟨(R u6 Z641 6),Z3433,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4004,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,(R u71 Z2004 71),(R u52 Z2542 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2780 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3707,Z873,Z873⟩,⟨Z1575,Z4125,Z1575,Z1575⟩,Z2250⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3860,Z1057,Z1057⟩,Z1731,Z2353⟩,⟨⟨Z528,(R u120 Z3304 120),Z528,Z528⟩,⟨(R u121 Z1261 121),Z3945,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3483,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1429,Z4024,Z1429,Z1429⟩,(R u57 Z2067 57),(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨Z164,Z2804,Z164,Z164⟩,⟨(R Z919 u27 27),Z3743,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨(R u96 Z1627 96),Z4144,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2266⟩,⟨⟨(R u65 Z402 65),(R u57 Z3116 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z3882,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,Z2372⟩,⟨⟨Z567,Z3328,Z567,Z567⟩,⟨(R Z1295 u58 58),Z3965,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),Z2474⟩,⟨⟨(R u71 Z717 71),Z3534,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1476 u125 125),Z4043,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2106 121),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2840 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3782,Z972,Z972⟩,⟨(R u1 Z1655 1),Z4166,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2299⟩,⟨⟨Z442,(R (R Z3205 u122 122) u125 125),Z442,Z442⟩,⟨(R u71 Z1150 71),Z3906,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2392⟩,⟨⟨Z607,Z3380,Z607,Z607⟩,⟨(R u91 Z1365 91),Z3984,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1968 7),(R u57 Z2502 57)⟩,⟨⟨(R u96 Z771 96),Z3602,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1510 96),Z4078,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2148,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2750 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3663,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u96 (R u91 Z1561 91) 96),Z4112,(R u96 (R u91 Z1561 91) 96),(R u96 (R u91 Z1561 91) 96)⟩,Z2198⟩,⟨⟨(R u71 Z308 71),(R u120 (R Z2907 u116 116) 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3824,Z1032,Z1032⟩,Z1707,Z2335⟩,⟨⟨(R Z495 u27 27),(R (R Z3263 u123 123) u125 125),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u57 Z1225 57),Z3930,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,Z2424⟩,⟨⟨(R u6 Z648 6),Z3441,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1410 91),Z4010,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2022,Z2548⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3713,Z880,Z880⟩,⟨(R u96 Z1615 96),Z4130,(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2254⟩,⟨⟨Z368,Z3052,Z368,Z368⟩,⟨(R u6 Z1073 6),Z3864,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,Z2358⟩,⟨⟨(R Z549 u44 44),(R u120 (R u96 Z3308 96) 120),(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1272,Z3951,Z1272,Z1272⟩,(R Z1901 u69 69),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z686,Z3489,Z686,Z686⟩,⟨Z1439,Z4029,Z1439,Z1439⟩,(R u57 Z2076 57),Z2594⟩⟩,⟨⟨⟨Z190,Z2820,Z190,Z190⟩,⟨Z928,Z3758,Z928,Z928⟩,⟨(R u96 Z1634 96),Z4148,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2270⟩,⟨⟨(R u65 Z409 65),(R u57 Z3123 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z3886,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1775,Z2378⟩,⟨⟨Z574,Z3337,Z574,Z574⟩,⟨Z1312,Z3969,Z1312,Z1312⟩,(R u70 Z1941 70),Z2482⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1480 u125 125),Z4049,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2117,(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2845,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3787,Z989,Z989⟩,Z1661,Z2303⟩,⟨⟨Z451,(R Z3210 u122 122),Z451,Z451⟩,⟨(R u71 Z1156 71),Z3912,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1821 u44 44),Z2398⟩,⟨⟨Z613,Z3386,Z613,Z613⟩,⟨(R (R u91 Z1373 91) u123 123),Z3992,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1976 7),Z2511⟩,⟨⟨(R u96 Z781 96),Z3610,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1514,Z4082,Z1514,Z1514⟩,Z2158,Z2706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2721,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z802 1),Z3632,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1520 96),Z4088,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 Z287 7),Z2858,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1002 u116 116),Z3797,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1679 65),(R Z2323 u125 125)⟩,⟨⟨Z460,(R (R Z3234 u59 59) u64 64),Z460,Z460⟩,⟨(R u96 Z1191 96),Z3919,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1834,Z2411⟩,⟨⟨Z625,Z3415,Z625,Z625⟩,⟨Z1391,Z3997,Z1391,Z1391⟩,(R u71 Z1993 71),(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z847,Z3690,Z847,Z847⟩,⟨(R u96 (R u91 Z1566 91) 96),Z4117,(R u96 (R u91 Z1566 91) 96),(R u96 (R u91 Z1566 91) 96)⟩,Z2209⟩,⟨⟨(R u71 Z313 71),(R u57 Z2923 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,Z1720,Z2341⟩,⟨⟨Z507,(R u120 Z3295 120),Z507,Z507⟩,⟨(R u121 Z1249 121),Z3937,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1879,Z2431⟩,⟨⟨(R u70 Z661 70),Z3469,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1415,Z4015,Z1415,Z1415⟩,(R u120 Z2045 120),Z2560⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2790 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3721,Z892,Z892⟩,⟨(R u96 Z1620 96),Z4135,(R u96 Z1620 96),(R u96 Z1620 96)⟩,Z2259⟩,⟨⟨(R u1 Z379 1),(R (R Z3101 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z3875,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1747,Z2363⟩,⟨⟨Z554,Z3319,Z554,Z554⟩,⟨Z1281,Z3958,Z1281,Z1281⟩,(R u6 Z1914 6),Z2465⟩,⟨⟨(R u7 Z697 7),Z3510,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1453,Z4036,Z1453,Z1453⟩,Z2086,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2833 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3769,Z937,Z937⟩,⟨(R u96 Z1639 96),Z4155,(R u96 Z1639 96),(R u96 Z1639 96)⟩,Z2276⟩,⟨⟨Z424,(R (R Z3179 u58 58) u64 64),Z424,Z424⟩,⟨(R u7 Z1129 7),Z3899,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1784,Z2383⟩,⟨⟨Z579,Z3353,Z579,Z579⟩,⟨(R Z1321 u122 122),Z3977,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2487⟩,⟨⟨Z735,Z3582,Z735,Z735⟩,⟨Z1490,Z4055,Z1490,Z1490⟩,(R (R Z2138 u44 44) u58 58),(R u52 Z2661 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2725,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3642,Z814,Z814⟩,⟨Z1526,Z4104,Z1526,Z1526⟩,Z2185⟩,⟨⟨(R u7 Z295 7),(R u120 Z2893 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3805,Z1013,Z1013⟩,(R u65 Z1685 65),(R Z2328 u125 125)⟩,⟨⟨Z469,Z3246,Z469,Z469⟩,⟨(R u120 (R u96 Z1198 96) 120),Z3923,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1847,Z2415⟩,⟨⟨Z633,Z3425,Z633,Z633⟩,⟨(R u91 Z1403 91),Z4001,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2000 71),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2770,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3701,Z863,Z863⟩,⟨(R u91 Z1571 91),Z4122,(R u91 Z1571 91),(R u91 Z1571 91)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3854,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2346⟩,⟨⟨(R u91 Z519 91),(R u96 Z3300 96),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3942,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1884,Z2435⟩,⟨⟨(R u70 Z670 70),Z3473,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1420 96),Z4021,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u120 Z2054 120),Z2577⟩⟩,⟨⟨⟨Z161,(R u120 Z2794 120),Z161,Z161⟩,⟨Z898,Z3737,Z898,Z898⟩,⟨(R u96 Z1624 96),Z4140,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2263⟩,⟨⟨(R u1 Z386 1),(R u57 Z3110 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3879,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2368⟩,⟨⟨Z563,Z3324,Z563,Z563⟩,⟨(R Z1292 u58 58),Z3962,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),Z2471⟩,⟨⟨(R u7 Z704 7),Z3521,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1462,Z4040,Z1462,Z1462⟩,(R u121 Z2100 121),Z2639⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2837 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3776,Z951,Z951⟩,⟨(R u1 Z1649 1),Z4160,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2283⟩,⟨⟨Z434,(R (R Z3184 u58 58) u64 64),Z434,Z434⟩,⟨(R u71 Z1144 71),Z3903,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2388⟩,⟨⟨Z599,Z3375,Z599,Z599⟩,⟨(R u91 Z1359 91),Z3981,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u7 Z1962 7),(R u57 Z2496 57)⟩,⟨⟨(R Z760 u32 32),Z3591,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1502 u32 32),Z4060,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2143 u44 44) u58 58),(R (R u52 Z2668 52) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3654,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1550,Z4108,Z1550,Z1550⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z301 71),(R u120 Z2900 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3818,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2332⟩,⟨⟨Z474,(R (R Z3259 u123 123) u125 125),Z474,Z474⟩,⟨(R u120 (R u96 Z1207 96) 120),Z3927,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R Z1851 u116 116),Z2420⟩,⟨⟨(R u6 Z642 6),Z3434,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4005,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2005,(R u52 Z2544 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2781 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3708,Z875,Z875⟩,⟨Z1576,Z4126,Z1576,Z1576⟩,Z2251⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3861,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,Z2354⟩,⟨⟨Z530,(R u120 (R u96 Z3305 96) 120),Z530,Z530⟩,⟨Z1269,Z3946,Z1269,Z1269⟩,Z1892,(R Z2457 u44 44)⟩,⟨⟨(R u70 Z677 70),Z3485,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1430,Z4025,Z1430,Z1430⟩,(R u57 Z2070 57),(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨Z187,Z2806,Z187,Z187⟩,⟨(R Z923 u27 27),Z3746,(R Z923 u27 27),(R Z923 u27 27)⟩,⟨(R u96 Z1628 96),Z4145,(R u96 Z1628 96),(R u96 Z1628 96)⟩,Z2267⟩,⟨⟨(R u65 Z403 65),(R u57 Z3117 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1103 70),Z3883,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1772,Z2374⟩,⟨⟨Z568,Z3331,Z568,Z568⟩,⟨Z1300,Z3966,Z1300,Z1300⟩,(R u70 Z1935 70),Z2476⟩,⟨⟨(R u71 Z720 71),Z3545,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1477 u125 125),Z4045,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2107 121),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2841 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z3783,Z978,Z978⟩,⟨(R u1 Z1656 1),Z4167,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2300⟩,⟨⟨Z443,(R (R Z3206 u122 122) u125 125),Z443,Z443⟩,⟨(R u71 Z1152 71),Z3907,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u52 Z1802 52),Z2394⟩,⟨⟨Z609,Z3382,Z609,Z609⟩,⟨(R (R u91 Z1370 91) u123 123),Z3987,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1971 7),(R u57 Z2503 57)⟩,⟨⟨Z772,Z3606,Z772,Z772⟩,⟨(R u96 Z1511 96),Z4079,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2150,Z2701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2751 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3665,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u96 Z1562 96),Z4113,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2200⟩,⟨⟨(R u71 Z309 71),(R u120 (R Z2908 u116 116) 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3825,Z1034,Z1034⟩,Z1710,Z2336⟩,⟨⟨(R Z500 u27 27),Z3291,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1226 57),Z3933,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,Z2425⟩,⟨⟨(R u6 Z650 6),Z3443,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1411 91),Z4011,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R Z2034 u56 56),Z2551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2785,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3715,Z882,Z882⟩,⟨(R u96 Z1616 96),Z4131,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2255⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z3866,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1743,Z2359⟩,⟨⟨(R Z550 u44 44),(R u96 Z3309 96),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1274,Z3952,Z1274,Z1274⟩,(R Z1902 u69 69),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3491,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1440,Z4030,Z1440,Z1440⟩,(R u57 Z2078 57),(R u52 Z2595 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2821,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z929 91),Z3759,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨(R u96 Z1635 96),Z4150,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2272⟩,⟨⟨(R u65 Z411 65),(R u57 Z3124 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z3895,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2379⟩,⟨⟨Z575,Z3339,Z575,Z575⟩,⟨(R Z1317 u122 122),Z3973,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2483⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1481,Z4051,Z1481,Z1481⟩,Z2122,(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2846,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3789,Z998,Z998⟩,(R u65 Z1670 65),Z2304⟩,⟨⟨Z453,Z3211,Z453,Z453⟩,⟨Z1158,Z3915,Z1158,Z1158⟩,Z1826,Z2399⟩,⟨⟨Z616,Z3388,Z616,Z616⟩,⟨(R (R u91 Z1374 91) u123 123),Z3993,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u7 Z1977 7),(R u121 Z2516 121)⟩,⟨⟨(R u96 Z784 96),Z3611,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1516,Z4083,Z1516,Z1516⟩,Z2161,Z2707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3633,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u96 Z1522 96),Z4089,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 Z292 7),(R u120 Z2887 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1003 u116 116),Z3799,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1681 65),(R Z2325 u125 125)⟩,⟨⟨Z463,(R (R Z3236 u59 59) u64 64),Z463,Z463⟩,⟨(R u120 Z1193 120),Z3920,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1836,Z2412⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,Z3998,Z1395,Z1395⟩,(R u71 Z1994 71),(R u121 Z2528 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3691,Z854,Z854⟩,⟨(R u96 (R u91 Z1567 91) 96),Z4118,(R u96 (R u91 Z1567 91) 96),(R u96 (R u91 Z1567 91) 96)⟩,Z2214⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2924 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,Z1721,Z2342⟩,⟨⟨(R u91 Z510 91),(R u96 Z3297 96),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 Z1251 121),Z3938,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,Z2432⟩,⟨⟨(R u70 Z664 70),Z3470,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1416,Z4016,Z1416,Z1416⟩,Z2048,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2791 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3722,Z894,Z894⟩,⟨(R u96 Z1621 96),Z4137,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2260⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z3876,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1748,Z2365⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨Z1283,Z3959,Z1283,Z1283⟩,(R u6 Z1915 6),Z2467⟩,⟨⟨(R u7 Z700 7),Z3512,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1454,Z4037,Z1454,Z1454⟩,(R u121 Z2093 121),Z2632⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2834 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z939 91),Z3771,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1640,Z4156,Z1640,Z1640⟩,Z2278⟩,⟨⟨Z425,(R (R Z3180 u58 58) u64 64),Z425,Z425⟩,⟨(R u7 Z1130 7),Z3900,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2385⟩,⟨⟨Z580,Z3359,Z580,Z580⟩,⟨(R u91 Z1350 91),Z3978,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1951 70),Z2488⟩,⟨⟨Z739,Z3583,Z739,Z739⟩,⟨Z1491,Z4056,Z1491,Z1491⟩,(R (R Z2140 u44 44) u58 58),(R u52 Z2662 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2726,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1532,Z4105,Z1532,Z1532⟩,Z2188⟩,⟨⟨(R u7 Z296 7),(R u120 Z2894 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1017,Z3806,Z1017,Z1017⟩,Z1687,Z2329⟩,⟨⟨Z471,Z3247,Z471,Z471⟩,⟨(R u96 Z1200 96),Z3924,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1848 u116 116),Z2416⟩,⟨⟨(R u6 Z635 6),Z3427,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1404 91),Z4002,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z2002 71),Z2537⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2771,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3703,Z868,Z868⟩,⟨(R u91 Z1572 91),Z4123,(R u91 Z1572 91),(R u91 Z1572 91)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3858,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2348⟩,⟨⟨Z522,(R u120 Z3301 120),Z522,Z522⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3943,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1886,Z2439⟩,⟨⟨(R u70 Z673 70),Z3477,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1421,Z4022,Z1421,Z1421⟩,Z2059,Z2586⟩⟩,⟨⟨⟨Z162,Z2796,Z162,Z162⟩,⟨Z902,Z3739,Z902,Z902⟩,⟨(R u96 Z1625 96),Z4141,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2264⟩,⟨⟨(R u65 Z396 65),(R u57 Z3111 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3880,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2369⟩,⟨⟨Z565,Z3325,Z565,Z565⟩,⟨(R Z1293 u58 58),Z3963,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),Z2472⟩,⟨⟨(R u7 Z706 7),Z3522,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4041,Z1468,Z1468⟩,(R u121 Z2102 121),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2838 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z955 52),Z3778,(R u52 Z955 52),(R u52 Z955 52)⟩,⟨(R u1 Z1650 1),Z4161,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2287⟩,⟨⟨Z437,Z3198,Z437,Z437⟩,⟨(R u71 Z1146 71),Z3904,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2389⟩,⟨⟨(R Z601 u5 5),Z3376,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1360 91),Z3982,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u7 Z1965 7),(R u57 Z2497 57)⟩,⟨⟨(R Z763 u32 32),Z3593,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R u96 Z1508 96),Z4061,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2145,(R (R u52 Z2670 52) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2747 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3656,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1555 u27 27) u32 32),Z4110,(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2901 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3820,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,Z2333⟩,⟨⟨Z478,(R (R Z3260 u123 123) u125 125),Z478,Z478⟩,⟨Z1216,Z3928,Z1216,Z1216⟩,Z1852,Z2421⟩,⟨⟨(R u6 Z644 6),Z3437,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4006,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2011,(R u52 Z2545 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2782 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3710,Z876,Z876⟩,⟨(R u91 Z1578 91),Z4127,(R u91 Z1578 91),(R u91 Z1578 91)⟩,Z2252⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z3862,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,Z2356⟩,⟨⟨Z533,(R u96 Z3306 96),Z533,Z533⟩,⟨Z1270,Z3947,Z1270,Z1270⟩,Z1895,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3486,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1431,Z4026,Z1431,Z1431⟩,(R u57 Z2072 57),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z188,Z2817,Z188,Z188⟩,⟨Z925,Z3749,Z925,Z925⟩,⟨(R u96 Z1630 96),Z4146,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2268⟩,⟨⟨(R u65 Z405 65),(R u57 Z3118 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3884,Z1105,Z1105⟩,Z1773,Z2376⟩,⟨⟨Z569,Z3333,Z569,Z569⟩,⟨Z1306,Z3967,Z1306,Z1306⟩,(R u70 Z1938 70),Z2479⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1478 u125 125),Z4046,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2109 121),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2843,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z3784,Z980,Z980⟩,(R u1 Z1658 1),Z2301⟩,⟨⟨Z448,(R (R Z3207 u122 122) u125 125),Z448,Z448⟩,⟨(R u71 Z1153 71),Z3908,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u52 Z1805 52),Z2395⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,⟨(R (R u91 Z1371 91) u123 123),Z3988,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u7 Z1973 7),(R u57 Z2505 57)⟩,⟨⟨(R u96 Z775 96),Z3608,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨Z1512,Z4080,Z1512,Z1512⟩,Z2154,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2752 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z837 65),Z3666,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u96 Z1563 96),Z4114,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2201⟩,⟨⟨(R u71 Z310 71),(R u120 Z2909 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,Z1715,Z2337⟩,⟨⟨(R u91 Z503 91),(R u120 Z3292 120),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1234 57),Z3934,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,Z2427⟩,⟨⟨(R u6 Z651 6),Z3445,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1412 96),Z4012,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2038,(R u52 Z2553 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3716,Z884,Z884⟩,⟨(R u96 Z1617 96),Z4132,(R u96 Z1617 96),(R u96 Z1617 96)⟩,Z2256⟩,⟨⟨(R u1 Z373 1),Z3097,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3868,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2360⟩,⟨⟨(R Z551 u44 44),(R u120 (R u96 Z3310 96) 120),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1275,Z3955,Z1275,Z1275⟩,Z1905,Z2462⟩,⟨⟨(R u7 Z691 7),Z3495,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1450,Z4031,Z1450,Z1450⟩,(R u57 Z2080 57),(R u52 Z2597 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2823,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3760,Z931,Z931⟩,⟨(R u96 Z1636 96),Z4151,(R u96 Z1636 96),(R u96 Z1636 96)⟩,Z2273⟩,⟨⟨(R u65 Z412 65),Z3158,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z3896,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1778,Z2380⟩,⟨⟨Z576,Z3341,Z576,Z576⟩,⟨(R Z1318 u122 122),Z3974,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),Z2484⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1486,Z4052,Z1486,Z1486⟩,Z2124,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2847,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z999 u116 116),Z3793,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1673 65),Z2306⟩,⟨⟨Z454,Z3231,Z454,Z454⟩,⟨Z1163,Z3916,Z1163,Z1163⟩,Z1827,Z2401⟩,⟨⟨Z618,Z3390,Z618,Z618⟩,⟨Z1375,Z3994,Z1375,Z1375⟩,(R u7 Z1978 7),(R u121 Z2519 121)⟩,⟨⟨Z787,Z3613,Z787,Z787⟩,⟨Z1517,Z4084,Z1517,Z1517⟩,(R Z2164 u122 122),Z2712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2723,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3635,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u96 Z1523 96),Z4102,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2170⟩,⟨⟨(R u7 Z293 7),(R u120 Z2888 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z3801,Z1004,Z1004⟩,(R u65 Z1682 65),(R Z2326 u125 125)⟩,⟨⟨Z466,(R Z3237 u59 59),Z466,Z466⟩,⟨(R u96 Z1194 96),Z3921,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1838,Z2413⟩,⟨⟨(R Z628 u69 69),Z3422,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1400 u27 27) u32 32),Z3999,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u71 Z1997 71),(R u121 Z2529 121)⟩⟩,⟨⟨⟨Z35,Z2761,Z35,Z35⟩,⟨Z856,Z3696,Z856,Z856⟩,⟨(R u96 Z1569 96),Z4120,(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R Z2217 u123 123)⟩,⟨⟨Z315,(R u57 Z2925 57),Z315,Z315⟩,⟨Z1045,Z3840,Z1045,Z1045⟩,Z1722,Z2343⟩,⟨⟨(R u91 Z512 91),(R u120 Z3298 120),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u121 Z1252 121),Z3939,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,Z2433⟩,⟨⟨(R u70 Z667 70),Z3471,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1418 96),Z4018,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u120 Z2049 120),Z2573⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2792 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3733,Z896,Z896⟩,⟨(R u96 Z1622 96),Z4138,(R u96 Z1622 96),(R u96 Z1622 96)⟩,Z2261⟩,⟨⟨(R u1 Z383 1),(R (R Z3104 u116 116) u122 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1093 70),Z3877,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2366⟩,⟨⟨Z560,Z3321,Z560,Z560⟩,⟨Z1286,Z3960,Z1286,Z1286⟩,(R u6 Z1918 6),Z2468⟩,⟨⟨(R u7 Z701 7),Z3517,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1456,Z4038,Z1456,Z1456⟩,(R u121 Z2096 121),Z2633⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2835 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u91 Z942 91),Z3773,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨(R u1 Z1644 1),Z4157,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2280⟩,⟨⟨Z431,(R (R Z3181 u58 58) u64 64),Z431,Z431⟩,⟨(R u71 Z1139 71),Z3901,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2386⟩,⟨⟨Z590,Z3372,Z590,Z590⟩,⟨(R u91 Z1353 91),Z3979,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1952,(R u57 Z2490 57)⟩,⟨⟨Z746,Z3585,Z746,Z746⟩,⟨Z1499,Z4057,Z1499,Z1499⟩,(R (R Z2141 u44 44) u58 58),(R u52 Z2663 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1534,Z4106,Z1534,Z1534⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u7 Z297 7),(R u120 Z2895 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z3816,Z1019,Z1019⟩,Z1693,Z2330⟩,⟨⟨Z472,Z3257,Z472,Z472⟩,⟨(R u120 Z1202 120),Z3925,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1849 u116 116),Z2418⟩,⟨⟨(R u6 Z638 6),Z3428,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1405 91),Z4003,(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z2003 71),Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2776 u56 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3706,Z872,Z872⟩,⟨(R u91 Z1573 91),Z4124,(R u91 Z1573 91),(R u91 Z1573 91)⟩,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z3859,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1730,Z2351⟩,⟨⟨Z527,(R u96 Z3303 96),Z527,Z527⟩,⟨(R u121 Z1260 121),Z3944,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2444⟩,⟨⟨(R u70 Z674 70),Z3479,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,Z4023,Z1428,Z1428⟩,Z2064,(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨Z163,Z2797,Z163,Z163⟩,⟨Z905,Z3742,Z905,Z905⟩,⟨(R u96 Z1626 96),Z4142,(R u96 Z1626 96),(R u96 Z1626 96)⟩,Z2265⟩,⟨⟨(R u65 Z399 65),(R u57 Z3112 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3881,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,Z2371⟩,⟨⟨Z566,Z3327,Z566,Z566⟩,⟨(R Z1294 u58 58),Z3964,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),Z2473⟩,⟨⟨(R u71 Z714 71),Z3524,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1471,Z4042,Z1471,Z1471⟩,(R u121 Z2104 121),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2839 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z966 52),Z3780,(R u52 Z966 52),(R u52 Z966 52)⟩,⟨(R u1 Z1653 1),Z4165,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2297⟩,⟨⟨Z440,Z3204,Z440,Z440⟩,⟨(R u71 Z1148 71),Z3905,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2390⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1362 91),Z3983,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u7 Z1967 7),(R u57 Z2499 57)⟩,⟨⟨(R u96 Z768 96),Z3596,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R u96 Z1509 96),Z4062,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2147,(R (R u52 Z2673 52) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2748 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R (R Z1559 u27 27) u32 32),Z4111,(R (R Z1559 u27 27) u32 32),(R (R Z1559 u27 27) u32 32)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z303 71),(R u120 (R Z2906 u116 116) 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1031,Z3823,Z1031,Z1031⟩,Z1704,Z2334⟩,⟨⟨Z481,(R Z3261 u125 125),Z481,Z481⟩,⟨(R u57 Z1223 57),Z3929,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1858,Z2422⟩,⟨⟨(R u6 Z647 6),Z3439,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1409 91),Z4009,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2016,Z2547⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2783 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3712,Z878,Z878⟩,⟨(R u91 Z1579 91),Z4129,(R u91 Z1579 91),(R u91 Z1579 91)⟩,Z2253⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z3863,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1741,Z2357⟩,⟨⟨Z539,(R u120 Z3307 120),Z539,Z539⟩,⟨Z1271,Z3948,Z1271,Z1271⟩,(R Z1900 u69 69),(R Z2459 u64 64)⟩,⟨⟨Z682,Z3488,Z682,Z682⟩,⟨Z1434,Z4027,Z1434,Z1434⟩,(R u57 Z2074 57),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨Z189,Z2819,Z189,Z189⟩,⟨(R u91 Z926 91),Z3756,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨(R u96 Z1631 96),Z4147,(R u96 Z1631 96),(R u96 Z1631 96)⟩,Z2269⟩,⟨⟨(R u65 Z408 65),(R u57 Z3122 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z3885,Z1110,Z1110⟩,Z1774,Z2377⟩,⟨⟨Z572,Z3335,Z572,Z572⟩,⟨Z1307,Z3968,Z1307,Z1307⟩,(R u70 Z1940 70),Z2480⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1479 u125 125),Z4047,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2112,(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2844,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3786,Z982,Z982⟩,(R u1 Z1659 1),Z2302⟩,⟨⟨Z450,(R (R Z3209 u122 122) u125 125),Z450,Z450⟩,⟨(R u71 Z1155 71),Z3911,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u52 Z1811 52),Z2396⟩,⟨⟨Z612,Z3385,Z612,Z612⟩,⟨(R (R u91 Z1372 91) u123 123),Z3991,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u7 Z1974 7),(R u57 Z2506 57)⟩,⟨⟨(R u96 Z777 96),Z3609,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1513,Z4081,Z1513,Z1513⟩,Z2156,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z840,Z3670,Z840,Z840⟩,⟨(R u96 Z1564 96),Z4115,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2203⟩,⟨⟨(R u71 Z311 71),(R u120 (R Z2910 u116 116) 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3833,Z1037,Z1037⟩,Z1716,Z2339⟩,⟨⟨Z504,Z3293,Z504,Z504⟩,⟨(R u57 Z1235 57),Z3935,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),Z2429⟩,⟨⟨(R u6 Z653 6),Z3446,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1413 96),Z4013,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2042,(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3718,Z886,Z886⟩,⟨(R u96 Z1618 96),Z4133,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2257⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1079,Z3873,Z1079,Z1079⟩,Z1745,Z2361⟩,⟨⟨(R Z552 u44 44),Z3317,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1277,Z3956,Z1277,Z1277⟩,(R u6 Z1909 6),Z2463⟩,⟨⟨(R u7 Z694 7),Z3501,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1451,Z4032,Z1451,Z1451⟩,(R u57 Z2081 57),(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2824,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z933 91),Z3762,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨(R u96 Z1637 96),Z4152,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2274⟩,⟨⟨Z417,Z3168,Z417,Z417⟩,⟨(R u7 Z1126 7),Z3897,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1780,Z2381⟩,⟨⟨Z577,Z3351,Z577,Z577⟩,⟨(R Z1319 u122 122),Z3975,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),Z2485⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1487,Z4053,Z1487,Z1487⟩,Z2126,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2849,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1000 u116 116),Z3794,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1675 65),Z2309⟩,⟨⟨Z457,(R (R Z3232 u59 59) u64 64),Z457,Z457⟩,⟨Z1164,Z3917,Z1164,Z1164⟩,Z1830,Z2409⟩,⟨⟨Z619,Z3412,Z619,Z619⟩,⟨Z1389,Z3995,Z1389,Z1389⟩,(R u71 Z1988 71),(R u121 Z2522 121)⟩,⟨⟨Z792,Z3620,Z792,Z792⟩,⟨(R u96 Z1518 96),Z4085,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R Z2166 u122 122),Z2713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457882 ok2457882)
