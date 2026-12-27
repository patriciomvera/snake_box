import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178773) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 55530236715075) (lf 6376087583)) (node (node (lf 647175) (lf 3522875) (lf 647175) (lf 647175)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311039013063) (lf 131407143297191)) (node (node (lf 47830433718291) (lf 3375461) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661720085) (lf 15435874400) (lf 33538661720085) (lf 33538661720085)) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 8389107765) (lf 136903762043081) (lf 2072811))) (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 12986944728738600452128)) (node (node (lf 401425) (lf 3227975) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 136351656640566) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 57731139051561)) (node (node (lf 100615985488019) (lf 3178861) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 6107619411) (lf 7449960551)) (node (node (lf 14832345237) (lf 15704342533) (lf 14832345237) (lf 14832345237)) (lf 1135011022429847708) (lf 12765570287955625000986) (lf 17249050845))) (node (node (node (lf 1122439) (lf 3408169) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 109961363914776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687948871) (lf 59930162520133)) (node (node (lf 10134659219) (lf 3162451) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 13422559304) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 1117024664621465800)) (node (node (lf 1261025489527668744) (lf 3408249) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107974297) (lf 121510599237829) (lf 1076488969238724782)) (node (node (lf 14966595743) (lf 12080021511) (lf 14966595743) (lf 14966595743)) (lf 4228309023) (lf 68725718605901) (lf 17249009904))) (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (node (lf 57727112224777) (lf 14362001448) (lf 57727112224777) (lf 57727112224777)) (lf 1646665) (lf 129757943210148)) (node (node (lf 83418980840616371454885892) (lf 3440987) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318457409680) (lf 119861129461846) (lf 97318457409680) (lf 97318457409680)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 57349) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584825526706189451290) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 87046200935750735069642768) (lf 15301640199) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 175925887369248) (lf 139103053717661) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 55528088969251) (lf 12482723857) (lf 55528088969251) (lf 55528088969251)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 1433745) (lf 3375425) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 136351522422836) (lf 4094009387) (lf 4094009387)) (lf 128107668906181) (lf 127558852591782)) (node (node (lf 47832446984211) (lf 3506533) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464594523139899412) (lf 16912449632) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12396576851988690042896) (lf 132507057823949)) (node (node (lf 6241394717) (lf 14227767301) (lf 6241394717) (lf 6241394717)) (lf 68723570810909) (lf 119311307448473) (lf 1925307))) (node (node (node (lf 172037) (lf 3522845) (lf 172037) (lf 172037)) (node (lf 1026919682631049348) (lf 15704342545) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412634141899923931268) (lf 7181475939)) (node (node (lf 1450129) (lf 3424585) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 117660227125306) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 6715326495144419672198) (lf 3211631) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036711958) (lf 6107586579) (lf 7449927759)) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (lf 4228341807) (lf 14832853147) (lf 141304224653533))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 10201333784) (lf 127005875364007) (lf 127005875364007)) (lf 98531217821735768159698950) (lf 59930430971941)) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 16107765832) (lf 16040468655) (lf 16040468655)) (lf 15906480331) (lf 61030211084363)) (node (node (lf 119309428007061) (lf 3506553) (lf 119309428007061) (lf 119309428007061)) (lf 101717040857240) (lf 120960776315076) (lf 141303419347177)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 105015844192414) (lf 53332555767837) (lf 3219847))) (node (node (node (lf 1679505) (lf 3506485) (lf 1679505) (lf 1679505)) (node (lf 10920940892388331929608) (lf 15435874344) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 44535120453641) (lf 1892455)) (node (node (lf 99516339626131) (lf 3342685) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 128657222615126) (lf 3959857203) (lf 3959857203)) (lf 7449731143) (lf 59930565189677)) (node (node (lf 102815008792731) (lf 139269) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 122610110881991) (lf 25233924200)) (node (node (lf 88521156264080) (lf 15704342535) (lf 88521156264080) (lf 88521156264080)) (lf 5570601027) (lf 1135028616763637916) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 14227767313) (lf 55528894308389) (lf 55528894308389)) (lf 97926090784102505085681668) (lf 122610177917086)) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 116560447045686) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 84023517546404981246148614) (lf 3424615) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (lf 941365585509941392) (lf 139104127590605)) (node (node (lf 85837127663781805736280084) (lf 14630469637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021045) (lf 1117012018962530456) (lf 68726792364093))) (node (node (node (lf 1220741) (lf 3391779) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 16643981329) (lf 30239724216359) (lf 30239724216359)) (lf 1630279) (lf 6913024067)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 136905372803301)) (node (node (lf 7896026205551422750854) (lf 3359091) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091751) (lf 51132995624981) (lf 132507192058063)) (node (node (lf 2080595991) (lf 139271) (lf 2080595991) (lf 2080595991)) (lf 4228309023) (lf 1810525) (lf 901182))) (node (node (node (lf 900799099506311300) (lf 3309867) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 16107372568) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 127007486189767) (lf 13134550210374361710628)) (node (node (lf 46731190509587) (lf 3359063) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 61030076801099)) (node (node (lf 7969822186296669536392) (lf 3375485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858458776) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 4228358193) (lf 68725718556701) (lf 3285391))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 16912449576) (lf 58827831861283) (lf 58827831861283)) (lf 12101424440460528091144) (lf 13208364209916567371846)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 14630518874) (lf 3691405347) (lf 3691405347)) (lf 14966989007) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 10200743941) (lf 102815008776339) (lf 102815008776339)) (lf 8389107771) (lf 122060287959238) (lf 141303956185273)) (node (node (lf 3422855203) (lf 16643981319) (lf 3422855203) (lf 3422855203)) (lf 6644359235) (lf 6510338139) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 14630469649) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 125356540198966) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 66527500754985)) (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366442524820) (lf 136354877866086) (lf 103366442524820) (lf 103366442524820)) (lf 6107603027) (lf 8855504637150434525356)) (node (node (lf 10805813397) (lf 15301640197) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 52233044189259) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3227941) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 10200875032) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 106993846205060452603936802)) (node (node (lf 3422740499) (lf 3178833) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 10330320810210796666888) (lf 3506547) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954168998) (lf 1531274456545771540) (lf 1080995317913796814)) (node (node (lf 6375596055) (lf 10200743943) (lf 6375596055) (lf 6375596055)) (lf 4228341815) (lf 53332555816989) (lf 7382745150))) (node (node (node (lf 368645) (lf 3309873) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 12214255656) (lf 26940786663433) (lf 26940786663433)) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 46732801155093) (lf 3490135) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 5436465227) (lf 13355938164705535279146)) (node (node (lf 50029725442067) (lf 3473789) (lf 50029725442067) (lf 50029725442067)) (lf 33539064487963) (lf 47834326425623) (lf 811091)) (node (node (lf 2214830105) (lf 14630469639) (lf 2214830105) (lf 2214830105)) (lf 1441185969645944864) (lf 121510733455565) (lf 3449251))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455614661) (lf 13208364209366475784230)) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 92484965266054652776169490) (lf 16107913306) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040714443) (lf 132507057873125)) (node (node (lf 981886983818403986) (lf 12080021509) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860077) (lf 122060220711062) (lf 140754200363192)) (node (node (lf 6644129827) (lf 10200743953) (lf 6644129827) (lf 6644129827)) (lf 13624729795) (lf 6510338127) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 12080783412) (lf 93469629776035) (lf 93469629776035)) (lf 46734412128323) (lf 6376054863)) (node (node (lf 647199) (lf 3178813) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (lf 128106595147913) (lf 130857454854342)) (node (node (lf 30238650343447) (lf 3391845) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387141674136125476) (lf 15704342624) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 1712209) (lf 130307900350669)) (node (node (lf 6241361947) (lf 12483338298) (lf 6241361947) (lf 6241361947)) (lf 8389107757) (lf 119311441666201) (lf 2072795))) (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810742502000967812) (lf 15302008932) (lf 810742502000967812) (lf 810742502000967812)) (lf 125908377215173) (lf 1585320401457250336)) (node (node (lf 663569) (lf 3342663) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 138550679928886) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 66527500509225)) (node (node (lf 118208171532435) (lf 3195245) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307680279) (lf 16644964472) (lf 34638307680279) (lf 34638307680279)) (lf 5839151171) (lf 61030076833839)) (node (node (lf 14832607389) (lf 15704563818) (lf 14832607389) (lf 14832607389)) (lf 1135011022027194524) (lf 12765561280206010400794) (lf 16980484317))) (node (node (node (lf 1237127) (lf 3424553) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 116558433779736) (lf 100617059360931) (lf 100617059360931)) (lf 98530627489893313900199942) (lf 59930162520101)) (node (node (lf 10403094675) (lf 3227987) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 1117024664621449416)) (node (node (lf 101715094462613) (lf 3424633) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297269) (lf 121510599237781) (lf 141303419363565)) (node (node (lf 10671579287) (lf 12080701492) (lf 10671579287) (lf 10671579287)) (lf 105015911309487) (lf 68725718605853) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920688686960707141640) (lf 14630469672) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120453701) (lf 127558718357668)) (node (node (lf 86321931657363) (lf 3490139) (lf 86321931657363) (lf 86321931657363)) (node (lf 131953275027600) (lf 14362083414) (lf 131953275027600) (lf 131953275027600)) (lf 6375989323) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 1105925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834533905444192282) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 88521357631641) (lf 15301927012) (lf 88521357631641) (lf 88521357631641)) (lf 1597507) (lf 1135028616763703500) (lf 3178761)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 12483436602) (lf 55528894275619) (lf 55528894275619)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 1695889) (lf 3408193) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 128106595131529) (lf 1071984270166769830)) (node (node (lf 47832447049751) (lf 3539301) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387141674136010772) (lf 126459138850916) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 12396644407632502292496) (lf 132507057823917)) (node (node (lf 4093878293) (lf 14228168788) (lf 4093878293) (lf 4093878293)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 1794235))) (node (node (node (lf 303109) (lf 3178785) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 6778806339)) (node (node (lf 1712273) (lf 3457353) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146124410372118) (lf 102157552558725185994768402) (lf 7449927727)) (node (node (lf 2214846487) (lf 16644087928) (lf 2214846487) (lf 2214846487)) (lf 4228341791) (lf 14967070875) (lf 1153060608667254972))) (node (node (node (lf 79791760533807327459983364) (lf 3162411) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 125354526933016) (lf 819750800901554310) (lf 819750800901554310)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 15944596496403) (lf 3473749) (lf 15944596496403) (lf 15944596496403)) (node (lf 11745452199) (lf 136352864600136) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 61030211084331)) (node (node (lf 6789122479188201341064) (lf 3539321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858475188) (lf 990910679573102740) (lf 141303419347153)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 105015844126878) (lf 68725987057741) (lf 3227907))) (node (node (node (lf 1286277) (lf 3522869) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331913224) (lf 15704342568) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 57729796874309) (lf 61029942616103)) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 16107880534) (lf 3557187619) (lf 3557187619)) (lf 7449862223) (lf 68726792478797)) (node (node (lf 120407194837147) (lf 1187845) (lf 120407194837147) (lf 120407194837147)) (lf 4094124085) (lf 122610110881943) (lf 25233924200)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 6644342851) (lf 1135028616360984732) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 14228267092) (lf 55528894341157) (lf 55528894341157)) (lf 97926681079912863791333380) (lf 122609909481630)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 117659958689846) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 84023517546408279781031942) (lf 3457383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 1080978823360118928) (lf 139104127590573)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 1117012018962432152) (lf 208915598770268))) (node (node (node (lf 1351813) (lf 3457315) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 16644186232) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 6913024035)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 132506789388489)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 4228112411) (lf 1187847) (lf 4228112411) (lf 4228112411)) (lf 516151) (lf 53332555817045) (lf 770110))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 127008023060679) (lf 13134568224772871192612)) (node (node (lf 46732801122323) (lf 3408215) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 14227865684) (lf 16040452263) (lf 16040452263)) (lf 15906480325) (lf 61030076801067)) (node (node (lf 7969822190145161576584) (lf 3391869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 2214846489) (lf 14228185172) (lf 2214846489) (lf 2214846489)) (lf 4228358177) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 1679533) (lf 3473719) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 100067638165556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101532526851584983048) (lf 13208364209916567371814)) (node (node (lf 117110136316053) (lf 3408225) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405331) (lf 125358956118106) (lf 3691405331) (lf 3691405331)) (lf 16040730831) (lf 13429720636300764741676)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504365) (lf 122060287959190) (lf 141303956054201)) (node (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 97322144410151951708749891) (lf 53332690001999) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 125907840311491) (lf 53332555735073)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 126456051843126) (lf 11611234469) (lf 11611234469)) (lf 58829979623499) (lf 57731273269289)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (node (lf 101167217803412) (lf 138553901154406) (lf 101167217803412) (lf 101167217803412)) (lf 5704933443) (lf 9298240007368015970476)) (node (node (lf 12684894365) (lf 15301910628) (lf 12684894365) (lf 12684894365)) (lf 851282596235411612) (lf 52233044189211) (lf 1711436585126035516))) (node (node (node (lf 188423) (lf 3162407) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 98966247473176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687899719) (lf 1876069)) (node (node (lf 5570224147) (lf 3211601) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 116561655005256) (lf 7449468971) (lf 7449468971)) (lf 6241787981) (lf 1117024664621465828)) (node (node (lf 1261025489527685140) (lf 3539315) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 104465954168982) (lf 1531270608053633044) (lf 1080995317913796782)) (node (node (lf 6375858207) (lf 10201653272) (lf 6375858207) (lf 6375858207)) (lf 4228341807) (lf 51133398294605) (lf 141304224751857))) (node (node (node (lf 630789) (lf 3162419) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 12482723880) (lf 57727649128487) (lf 57727649128487)) (lf 7896134315035445444742) (lf 128108474179749)) (node (node (lf 46732801187861) (lf 3539287) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 16107864148) (lf 3288719401) (lf 3288719401)) (lf 5436465223) (lf 13355929156955920744490)) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 52232641372183) (lf 811059)) (node (node (lf 53328528777241) (lf 14630838362) (lf 53328528777241) (lf 53328528777241)) (lf 175926021685296) (lf 139103053766869) (lf 3482023))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125765) (lf 131407277777095)) (node (node (lf 7822230220957683957892) (lf 3539297) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 136354072559706) (lf 1482805) (lf 1482805)) (lf 14966972615) (lf 139104396091627)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 119311441764553) (lf 140754200232120)) (node (node (lf 87650737709102135901454371) (lf 10201735192) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 111063963566275) (lf 6510338079) (lf 3260687))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 12214255633) (lf 1351717) (lf 1351717)) (lf 55530505150531) (lf 6376054815)) (node (node (lf 9961593105864873607174) (lf 3277117) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 128654940913716) (lf 3288703019) (lf 3288703019)) (lf 119311039013061) (lf 130857454854310)) (node (node (lf 47830836387863) (lf 3424613) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387141674136125460) (lf 1966176) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 53331750412361) (lf 130307900350637)) (node (node (lf 2214830101) (lf 13422362629) (lf 2214830101) (lf 2214830101)) (lf 8389107741) (lf 136903762043033) (lf 2072763))) (node (node (node (lf 1089541) (lf 3391773) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 15435874321) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125908377247941) (lf 1585320401323032608)) (node (node (lf 1187977) (lf 3375433) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 109963645616186) (lf 15906250925) (lf 15906250925)) (lf 12175328513094859710530) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 16913399932) (lf 30239992635415) (lf 30239992635415)) (lf 5839151123) (lf 7449960527)) (node (node (lf 8117414157133615939732) (lf 1966085) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 12765570287405265141786) (lf 16980484285))) (node (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 98531217785703672605851654) (lf 55531981545509)) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 1925227)) (node (node (lf 119307280507029) (lf 3449251) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297241) (lf 119311307415701) (lf 141303419363561)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 105015911309471) (lf 53332555767885) (lf 3187075))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 10920940892388331929636) (lf 786472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 40136939708425) (lf 129757741613220)) (node (node (lf 99516071190675) (lf 3178845) (lf 99516071190675) (lf 99516071190675)) (node (lf 131953275011216) (lf 125358687682646) (lf 131953275011216) (lf 131953275011216)) (lf 7449731147) (lf 68726792478821)) (node (node (lf 10404369013426501148690) (lf 1089543) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819341499) (lf 1540282755446259734) (lf 25233924200)) (node (node (lf 88521290514576) (lf 15435874311) (lf 88521290514576) (lf 88521290514576)) (lf 4765294659) (lf 995415378645057692) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 55531042054213) (lf 122610177982670)) (node (node (lf 1302663) (lf 3440961) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769540) (lf 130857387475110)) (node (node (lf 84022336846697872777953286) (lf 3359079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 128658162139236) (lf 103916265447589) (lf 103916265447589)) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 6241361941) (lf 14362001413) (lf 6241361941) (lf 6241361941)) (lf 103916399665325) (lf 136903761928345) (lf 138554170359994))) (node (node (node (lf 565253) (lf 3211553) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 1966097) (lf 30239321546787) (lf 30239321546787)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 12483035194) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398221003) (lf 132506789404873)) (node (node (lf 7896026202252887867526) (lf 3309935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036613654) (lf 1744981) (lf 13503516619794991923246)) (node (node (lf 4228128799) (lf 16912449541) (lf 4228128799) (lf 4228128799)) (lf 516155) (lf 14698504347) (lf 7449862207))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 126454038577176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 127007083520195) (lf 13134568226422340206660)) (node (node (lf 29138736029715) (lf 3490133) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 138551887888456) (lf 12819226795) (lf 12819226795)) (lf 14832771277) (lf 59930565173323)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424628740248) (lf 120960776315028) (lf 9445818464107210014928)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 105015575691422) (lf 68725987057693) (lf 3252619))) (node (node (node (lf 1417349) (lf 3359031) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 1966120) (lf 1400875) (lf 1400875)) (lf 44535120437257) (lf 61029808365607)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 136353804124246) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 68726792478765)) (node (node (lf 102814874558611) (lf 1089553) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 119311441649815) (lf 25233924200)) (node (node (lf 2617548835) (lf 1966087) (lf 2617548835) (lf 2617548835)) (lf 5033746499) (lf 1826911) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 14362001425) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 112713432342723) (lf 53332690051153)) (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 119858981978166) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 87421443301523) (lf 3506535) (lf 87421443301523) (lf 87421443301523)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 1080978823225868432) (lf 9298240007368016167116)) (node (node (lf 12684861595) (lf 786437) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 1117012018828214424) (lf 208915598770236))) (node (node (node (lf 1613957) (lf 3522851) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 16912449553) (lf 56628540153895) (lf 56628540153895)) (lf 56629748359235) (lf 7181459523)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 16107651130) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 136904835899593)) (node (node (lf 13745439023113) (lf 3424627) (lf 13745439023113) (lf 13745439023113)) (lf 101717107859607) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 6375596059) (lf 1105937) (lf 6375596059) (lf 6375596059)) (lf 516143) (lf 53332555817037) (lf 7382745150))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (lf 127007486173379) (lf 13134568226422339960868)) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 15906611405) (lf 13355938164705535475786)) (node (node (lf 7969822190145161560200) (lf 3416479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399027) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 53328528793625) (lf 14362001415) (lf 53328528793625) (lf 53328528793625)) (lf 4228259873) (lf 105181121517887267174711324) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3506487) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101532530700077023240) (lf 13208337187768711561254)) (node (node (lf 117110136348821) (lf 3440993) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (lf 13893198023) (lf 13429788191944845393964)) (node (node (lf 837756402579759250) (lf 327685) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 118761685827734) (lf 136904835801273)) (node (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 13356277955) (lf 6510338135) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 786449) (lf 125905692565667) (lf 125905692565667)) (lf 125908377182403) (lf 1585320401457348688)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 128655075131446) (lf 12684992683) (lf 12684992683)) (lf 58829174300739) (lf 66527500738633)) (node (node (lf 118208171548823) (lf 3457387) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241058964) (lf 16108044394) (lf 103366241058964) (lf 103366241058964)) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 14832378013) (lf 15435874309) (lf 14832378013) (lf 14832378013)) (lf 1135011022429913260) (lf 52232909905947) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 100065759117336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47834057990211) (lf 59930430972003)) (node (node (lf 3422773267) (lf 3260753) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 1080992019110461640)) (node (node (lf 1261021641035644936) (lf 3252619) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101167352037526) (lf 12544200348022960848916) (lf 1080995317913600174)) (node (node (lf 10805829783) (lf 327687) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 68725718605909) (lf 17249042680))) (node (node (node (lf 368669) (lf 3195187) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 13422362664) (lf 26940786647049) (lf 26940786647049)) (lf 8486430125394151096454) (lf 130307497435301)) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288703017) (lf 136353669906516) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 13355938164155175485482)) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 1540282755446358086) (lf 679987)) (node (node (lf 6509830173) (lf 786439) (lf 6509830173) (lf 6509830173)) (lf 175926021685280) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 253959) (lf 3440955) (lf 253959) (lf 253959)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 1237015) (lf 3260771) (lf 1237015) (lf 1237015)) (node (lf 33538661834773) (lf 138553095848026) (lf 33538661834773) (lf 33538661834773)) (lf 16040714439) (lf 132507057873101)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 4094074925) (lf 136903762043093) (lf 136904768684216)) (node (node (lf 11208532131) (lf 327697) (lf 11208532131) (lf 11208532131)) (lf 1613893) (lf 6376087639) (lf 3293455))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 12215001142) (lf 29139809902627) (lf 29139809902627)) (lf 55531042021443) (lf 105784551419033653416149022)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 16107601972) (lf 3020251173) (lf 3020251173)) (lf 128107132035269) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 3457381) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 16643981408) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53331750395977) (lf 139104396091621)) (node (node (lf 4093911069) (lf 13422862408) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 136903762026697) (lf 1925339))) (node (node (node (lf 73733) (lf 3490077) (lf 73733) (lf 73733)) (node (lf 1026919682161262724) (lf 15436226662) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 1319057) (lf 3408201) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 116560715481146) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396149973036711974) (lf 138555109113976) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 6107586627) (lf 7449960495)) (node (node (lf 1302559) (lf 1966213) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 14967087323) (lf 16980353213))) (node (node (node (lf 1630343) (lf 3506473) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 119856968712216) (lf 127005875298467) (lf 127005875298467)) (lf 98531217821735768226848774) (lf 59930430971973)) (node (node (lf 84672462880915) (lf 3391829) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 128656283091016) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 61030211084387)) (node (node (lf 119307817394327) (lf 3473785) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280857) (lf 121510330671253) (lf 141303419363537)) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (lf 105015844192430) (lf 68725987057749) (lf 3195139))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 10920940888539839889416) (lf 15301640232) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 57729796874311) (lf 1062977070777794724)) (node (node (lf 117108257235091) (lf 3277149) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (lf 6375989319) (lf 59930565189709)) (node (node (lf 87421711769747) (lf 1106053) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 3080313)) (node (node (lf 88521290481808) (lf 15436144742) (lf 88521290481808) (lf 88521290481808)) (lf 5033730115) (lf 1135028616763703452) (lf 3227913)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 13422960712) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 122610177982622)) (node (node (lf 1433735) (lf 3506497) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 109963377180726) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 84023517438318590189256710) (lf 3408231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 16107995236) (lf 103916265447573) (lf 103916265447573)) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 6241624093) (lf 14362386518) (lf 6241624093) (lf 6241624093)) (lf 103916399665309) (lf 977398781112287384) (lf 2072701))) (node (node (node (lf 1122437) (lf 3277089) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 1966225) (lf 56627600613411) (lf 56627600613411)) (lf 8412670172896167501956) (lf 7181492323)) (node (node (lf 1543675923) (lf 3539273) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 1053962173398212802) (lf 136904835915977)) (node (node (lf 7896026205551489900678) (lf 3482023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437260579116744491030) (lf 51132995625029) (lf 132507192090855)) (node (node (lf 6375612447) (lf 16912523388) (lf 6375612447) (lf 6375612447)) (lf 4228309039) (lf 999920078253801626) (lf 901214))) (node (node (node (lf 684626317392527492) (lf 3260715) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 128653061865496) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 118211393167559) (lf 13134568226422340206628)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (lf 15906513101) (lf 59930565173291)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858475160) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 8191210140627843104918) (lf 13422878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 860289795624386718) (lf 68725718556749) (lf 3260675))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 16643981352) (lf 58827831877675) (lf 58827831877675)) (lf 12101532530700077023300) (lf 61029808136231)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 138552827412566) (lf 3959873587) (lf 3959873587)) (lf 14027448519) (lf 68726792429645)) (node (node (lf 120407060603027) (lf 1187973) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 122609976533143) (lf 141303956185305)) (node (node (lf 2885984291) (lf 1966215) (lf 2885984291) (lf 2885984291)) (lf 5570617411) (lf 53332690034775) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 14362484822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111478853827) (lf 53332690051105)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 12214599734) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 100615582834835) (lf 3539303) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366442524836) (lf 16108011622) (lf 103366442524836) (lf 103366442524836)) (lf 5839167571) (lf 9298240007368016167084)) (node (node (lf 14832345243) (lf 1089632) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 1794139) (lf 208915598639164))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 16912621692) (lf 56628540137507) (lf 56628540137507)) (lf 47834058006599) (lf 7181459491)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 136905372803273)) (node (node (lf 18143619768329) (lf 3473779) (lf 18143619768329) (lf 18143619768329)) (lf 105015642742935) (lf 1531274456545771588) (lf 131407411994799)) (node (node (lf 4228112407) (lf 1187975) (lf 4228112407) (lf 4228112407)) (lf 516127) (lf 68725987057755) (lf 7382745150))) (node (node (node (lf 630801) (lf 3244337) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 12080021544) (lf 57727112241189) (lf 57727112241189)) (lf 127008023044291) (lf 130307766132933)) (node (node (lf 46731190542357) (lf 3473751) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1695823) (lf 13355938164705535475754)) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (lf 34638710399003) (lf 52232641470535) (lf 9445818463007429755056)) (node (node (lf 6509830175) (lf 14362402902) (lf 6509830175) (lf 6509830175)) (lf 4094042145) (lf 105181121531399715324264476) (lf 3416479))) (node (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077006856) (lf 13208364209916567142438)) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 128657491050586) (lf 3959840787) (lf 3959840787)) (lf 14966972619) (lf 13429788191944442740780)) (node (node (lf 981871590655615122) (lf 1089576) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 13624713411) (lf 53332690001951) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 1187936) (lf 125906229436579) (lf 125906229436579)) (lf 117111747322053) (lf 1585320401457348640)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 16107618358) (lf 15906218155) (lf 15906218155)) (lf 58829979639883) (lf 66527500738601)) (node (node (lf 118209782161559) (lf 3539307) (lf 118209782161559) (lf 118209782161559)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 50033618214979) (lf 1957999)) (node (node (lf 12684861589) (lf 15436128358) (lf 12684861589) (lf 12684861589)) (lf 1135011022429913244) (lf 12765570287955625001034) (lf 17249050861))) (node (node (node (lf 581639) (lf 3375401) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 102264782405656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 56630687883331) (lf 57731139264549)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 1117020816129425608)) (node (node (lf 1261025489527685128) (lf 3375481) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 104465886920854) (lf 1531274456545656852) (lf 1080995317645164718)) (node (node (lf 12819112095) (lf 1105960) (lf 12819112095) (lf 12819112095)) (lf 4228309039) (lf 51133398294557) (lf 17249042672))) (node (node (node (lf 630813) (lf 3277107) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 14227767336) (lf 57727649128485) (lf 57727649128485)) (lf 8486466157489704943750) (lf 129757943210180)) (node (node (lf 83418980732527781374738436) (lf 3391835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 138552693194836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449747535) (lf 16040960235)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455803985946) (lf 12617996332616565440534) (lf 203416228479026)) (node (node (lf 6509830169) (lf 1106016) (lf 6509830169) (lf 6509830169)) (lf 175926021586976) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 385031) (lf 3506491) (lf 385031) (lf 385031)) (node (lf 1053944578930204834) (lf 12080382004) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 110514274869385) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 3309923) (lf 30238247673875) (lf 30238247673875)) (node (lf 29140480991253) (lf 15301640288) (lf 29140480991253) (lf 29140480991253)) (lf 16040845519) (lf 132507057873069)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 4094074909) (lf 119311441764505) (lf 1153058409375531192)) (node (node (lf 11476967587) (lf 1187880) (lf 11476967587) (lf 11476967587)) (lf 46734143692867) (lf 6376087631) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32fc4ce4c4d92ea2694347802b004e313435586b104ce26746548998997f2f3c4cc4cbd8006098a65dc43b0ce12ef634c86a3177931b626e8c6c977b2ef44ce4c27805a00a46134c07846a301a65cc02b004e301c133899d0d46114c4c24bcb979626a401480270ece25243ee8819196f32e40a04c3f91de1ffe04287d50ffd30de1bb835c979703f45e5810712fa30dc65c8c3e97930c2c1c08bc8987f00a40138141102e1f6c4228c3f12f2320465b8bc986d62f2265cc1df132930de61b8994996f0e046404c3792fa30dc3b9833b196b0e9461d4c3783be30da64fc83f04cd30de01380290282205c3ed884512fa30dc4bc8c9f190130de0158027172a0d0c1158c370ef932c663d853e9893231c4aa88f2979726346248bca9957218c46383070eba14ea624c57d1891316e6588470979703f44c68bcb18b631264c48995005a00a401381df0282204c3eb88c70a7e171c2d98c491359316e0158029004e2e142f6877b18b61f6c40b886702821ecc1e983b3061632aa62dc7770d1e15d4218802d004e22ac2398c5b130932b61fa845c995732ac4be4bcb995a0e9407e83ad076626044be8c3112f226540ef8bcb190132ce39487ae996310c42bc4cad995a26244ca802d0052009c0ef814110261f5c463853f0b8e321a657c3430ef932b64c680fd17fa2e12655c34312f132a66428bce994f1c2403a4ca59296099c424c7df1091328e37c8750908725144214ca1839a0b441e54c9f8702321a64ec30b193732443cb4c9998e60c2a64bc74b0ccd32565f68b8a979f00b40158bce9927108c32f4c658e1a3192648cb3510c92f265e48980991f2cd44644c8d8c4e19c2645c6270ce932266198988990f31544d64c3f8056009c5ca8343045630fa642cc671081320e2298682990300ac014802702820c2c63fcc6b102531f6168809898f723243128c798fb223d263bc6ab0eed31d61a1877a98e731ac4454c7190321f744a4876698df17e43118c6d89be1eba635c95510c531a634b876898cf25544814c658e1e01d2631cb47107d31864a48c5f91f2206262ec6b70eed316e3bb86b7134931661fa854898af1c8433c4c558f762692629c41f0a913146436895f1111313e3ec8942903b253440e4c4d8d56267411a897498971ecc27587b098931e0c4c84c478be2311604281630fee310e4a7881e988308d44ce86ab134930fe61b8778987b161c3be4c3b8bea1eca61cc5fd0f6530de3478c36986700b40148c32986f099c4ba4c35884a01d2619c5170a7530c61a1833a985f0dc43cb4c2d8fb62112615c75f10c2257c4984c298e2601d2613c5c70a7d309622b857898471e5c610c941183f25544a94c1d8b6e306e3eb89530f2d30662be877c982f15f43bd4ba7805a00a45d34c158afa1dda609c6a70ef930462c08776981f00ac01482e7060e0c9c606cb4710c1302e2f887b2981317b42b94c078d32300a602c45317661a0a601c02b004e2e8e5d18266979b2f344224c018c1615e25ffcbf7118d2ff62f687b2978f2f1c436486b8fbe21aa5fdc30717f3218c5fbc7d717eb25043b34bf392822554431830697e31f744664bef886215d25f6c53b17d7241c49788ca97d30c1c5f3c8cd11f221a25f2c955118d2f8e183865117c32d944334bdf8e0e19825ecc62717b12f760168027172e26143b489470fb622ac5d5cbab08e52f6e486893e97b300b40158bd78ca22f565bb876897a716dc3cb4bd1887219c25e7c6270ca12f36497894697970e045e4c78513592f1e3f08241927e1d9a001c9690006258404282410ff220f649e883c97631a645d8899c978b0d6c43cc7e110f12f0e2ae84e90f5d2f061748bbf805600a41834bbd930a2eee2298ba497472e8c4224bb98846125a5cec6a70eed22b63ee88ac972f00b40158029172e114c4a08ba50fae262446389030a761d643288b9c976f161c3bb4bb58e3e1ee25d9c71f0f612ec634786a3130a114c34448a1927a22825cbcb91172d2ebe317875e975b10ec2394bab88621a225d4c4310ce12e9e28c853a974b15ec2ba4ba38fb62e864a38768973f1f8449f8768973b2664354868897371da45bacb7510c52e4e016802717252e6628c8988972f1db44d44b9586860cf25c9c47309b611da5c8c4530d5e1a22427c92b109d2e3e174837706052e361738235060e19d4430890d92be24325c5c40d0ca12e26313864e970f14643af4b858afa15ca158c2b104e52e0e331866109a61c2c03a4b818cc61984269842696f713f45bd4b7f8c521b9436a4b7d92a224664af891896f70b5404c4b798c521b725bbc90316eb25544a04b738216042411c4b719492036453f4b6f864e19cc5b6c87316d724bc4894239846e08e459dcb3b001d2da6064853896cf08143324b658fb6241a5b1c10706512d86206853696bf08d41934b5996b223425aec7d710c60c125adc7d7118e14e25acc7e111892d5e2c1857496ab1fdc3e4c0630f921faa5a9c7c501a62d463e1800e969f036c5a6c00f00c61f0c4a687e896970c9c5a4c93f168f257c4364b458fea253445c4b4387721ec25a0c3810f292cfe2298570967b10345604b3b810a1f1c4a787f696731fdc0424b378f262cd63ec8956966724c44af893e9663047c2ba4b2f81e6153a596c0f306352cae5918b0f0d222c5a594c0310186064c0ba808700e9) (q (ReplayFast.packedGroup 6 0x53e349869514b904463c185f115f5000e2288682800325d448380270056053c4c286a30ed2251c3ed884504ce08ac07e8001199e053c4838975130a1a8c001898d0056009c3b489470fb6211401688ab08e610c4088899d04ce08ac669868c8003241c0008975029e2614001898d172e25e401586a3004e1da44a387db108a09ac4d2802d115611cc21884770a0604444ce82d904ce08ac4a087d712062f2c4b8834112fa334c345875308fe3352001c90712ea053c4c286a301fa00b401580270eda251c3ed88451156099c1358b9308e60acc21885790bda1ecc3d78ccb036e19bc0014ba78afe15d20a7c907029e25e45cbc02b00522f243b3414f92ea241c5e5897101fa25ac4b18b97174e2634603899d19ba26242c480f3029e26943568cb90e661cc4669809912fa338e0df833a980f241c5e589710d322f6460389991312335e2118589165d2e9e5cb8bcb12e203f42c18ba7133a32762298574974f25d4483869912ea241c07e802b004e338c3b2897d128e1f6c672833c972f241c4ba8bcb12e200ac013834112fa2e5c4c68cdd131216240798c9d0ed2251c3ed884504ce08d44ce89a50d5a335a5cbc907179625c41a0897d12ea03f40158027174e1da46718947133a1f6c5cb8ce5908a2ef61158266974f2f2c4b8858312ea241c07e868f177a1a644c489a5133a114c3b3868312821ccc3eb88c7174d338e48389750056009c11a8ba2979325043eb8863179133563718655133132ae4a087629807313c3b14bf7925e22aa000c907000225e4601898917ee32aa65ec7310d05300e483800112f2316c0158029004e25d466a898d0ece24fc4a089470fc21f5c3ed88d110c62114183830b0eba26542fa8c3b0f5e300c2ae81b7076a0f4434c84e9197933564838bcb12e203f42bf8bbd0ae617b46014c5b805600a41738bfa9807241c07e802b0052009c3b28941128e1f5c3ed8863108a0c1c13382e7045625f419f8bb1874a1eca3a2c6e30cbd11fe347802b004e0d044be897504ce08d44d286a5133900065d8868f120e2f2c4b8802d004e11fc3b68941128e1f5c3ed88c71156000461989890b1226140888473133a10c44d2874512ea300c245c22b0d19000623f8bcb12e226342c1857f130a26544c48c5b12fa0d04000447f97621a3c483848b131211fc603c8cd186511fe5d8898d180e11fc66a897c89172ec45e5897101fa25ac4b1802501e6301c0a8854f0916014266cc5ef0c3d301e34789070eca251c3ed88ab179625c40168027068225f44ba8c07180626944ce822b0e8a1ab44c2847308621a325d8ccd91762241c5e5897100021d9c4a087d7118e30cc4c48589132a26146718cd112f9338e48380fd067a08ac4ba86a3180533861dc8c3a975b26843728998822300b40138697175900065e5897101fa00044b0898d0b0615fc4c289951312316c4be8111067620341d287cd0ff2241c4b4802d005225843b3894112861f5c3ec88c7111a14fc3d887b309d606e430b808519bf0adc1ef4c5b920e03f40168029004e1d9c4a089470fae1f6c46388ab0a7e332c2f6861518b533763b38c3319b72f944a048cd919a1d943ee894899b32ec44838bcb12e203f466c897d06760e9423f898d0ece25044a187d70fb2231c4468c33131203cc0a7831903a20da41ee447f81fa0cf419d82d1120e11fc4c48bff174f25ac4b18ba7132215d42b9860b09f6026266ccbb1120e2f2c4b880fd12d6258c012876712821f5c4638cd518662624079815100a22f2c4b889070ece25043eb88c719aa30cc4c480f312ea301c4ce8cd799a632e266ac0fd131a15cc5eec5ed199511fe5e5897101fa25ac4b1802501e605442a7857508fe01425d8c907179625c40168027068225f44ba8bb1180e1d9c4ce8941128e1f5c3ed88c71156334c5ee898d186626242c48cd497bb241c5e589710b062f7435189849763241c5e5897112ea0d044be802d004e301c3b3899d1282251c3eb87db118e21144558bb1131a30cc4c480f319a632e466ac9850d4611cc601843104561a2a669c71f199b0ecc3d84cb99912266434f8c0304561a125d8c90701fa2f745d8822b197215d25eec90701fa300c1158bdc993b1a7c4cc8c898846153a643c3470ef531561a38778989b08ac19e4c418fc223442ae4c0f8b0a1df2483c9a9181e2f2c4b88c4d12f231544c68c410ef21dec4838c86988300ac014834512fa25d4173830710c621a43eb87dd108223346208777190f162c6444c55979625c42c2877b179625c42c28c4d12f200ac014834512fa25d4173830710c61f5c4208777188300ac013868f1881303e4d48995189a25e45e58971181e162c4c48c9d190d303e6078c4d12f21df462a8ccc981f31344bc8bcb12e20d143b8897d12ea0ecc60787b1045608d438f8685133933462fa8cca995700b40158029195532761c085c71939333e19e897c999b00ac01489ad0f7e0e0465f8be106153276015802919392f4e1c08bd299970ecc3d94cc98056009c11a869b04cd331e4a288d499872d642ae4cc192be2342483c8cb0fb6241c6604c4d989a03f46618c3b13293106620826699870e941d98c3112f931364c68bcb12e20d1c2c2877d01fa31344be8b950456330a662c90d1201330e347802b004e25d413388410fae240c660c9a5197f1a3c35586b11953) (ReplayFast.packedGroup 6 0x28ac499895313fe1f545198b2d07561f344fd821114060da434f876912861f644468d51146e0e445058d3d0fbb0eb41ee47cd86d21a7c3b489430fb2223449f87e110da084450186291aa60d045038369040a1f341c8875d14160e9c193825307b50eae4ff88c70422280c10283ab13f61f46079831c875727fc1088a03040a0c743ea8a3313fe1a7c3b489490fba206406483ab1a7a05023e2c6e70f87102c326451f880210cc23943ab93fe08441d58a2b0faa28cc463869f0ed225243ee8819019234fc083810112861f6447a888d0412083c4a989331206237c31489b312d6026c12e8137143e34dc1ef885b0a3e28dc6a4875f0fd217562918b508a3f14b451589b312d6026c3c785f50c3e188c0c784bb00c61fa43f787c50fa21f0c44288e7001e0e2c2ea851f06ae12842d2485b945625ac04d835514160be442d87c50fd235246a5c785146d352631486e5070a19343c984bf00c534fe09d8d3d83be287a596c9ff0422280c1028b2d062d34ce1d38328965b08144ff82111406231c59689fb0faa34fc51948c78faa28cc1d589ff0d3e08445018209041e254c4998903118e28ac5098d47143e18a450985170aaa08142c88d330a6e14e432580c906360c743e683690f3228da699c6290a2e26cc4b5809b0b8e172451b80630fd21f143e187cd1a7a0c5c2038391001e282c17b875e8f9b05241a0831d1a66281a1d5c9ff0faa28cc34f8211140608241078903118e28ac3148a171a920eac2bf83411a9e284c50f8a070dca1b9c3258769146e250c3ec888d1a9626cc4b5809b0a7e14dc05a851b001e1f0c3e287e900c607740c583b307b90eae50b8d490faa27fc1088953040a28ac3e68a13075628dc3728d2b943e33ee2e387928757081448189ff0422083c10487d5142e35243e68a1313f628cc34f88c7145601944b783ab019203e40568a1f1a8e26cc4b5809b19f6101c00787c30f8a1fa403185c90a7214646954cfb99f6352e2d98d2a8757287c51589030faa28cc4ff869f040a08441078a171a921f345098d4713f6280c4d9896b01361da44a189490fb21f744468819063a0da46a58391069e033c06b8a0b03be0c8403183dd07c21fa41d5825d0f8a04fc40481128f9b27ec50b89ff14661a7c296857b141e287c3b4894312921f643ee888d11ea20643e6834e9aa728dc6a8c6e50f291f360248a03136625ac04d832103be050409f80c9015e0c741b483dd07c206dc16d8113101220343e287cd10021fe40708085031a14143124d4f8b0615fc5078cff142535264ff87d514661a7c1088a030412083c48188c7040a28ac4d9896b013635244fd85830afe283c5098a1f081a351c18d80c90a7e14ec2e48d4d8a3614745a64d4993fe1f546a48a329a970da469b4d498422280c10283171a7f0da469d8d3e9a8f18a4373840f0c9934fe34f8a1f1a6f077c3b6894312921f643ee888d10320f8469ac25d028133ee314864d0a7e14dc3738d368fab27fc1088a031266240c4638205145618a43ea8cfb1a7e285c2c08a0f0d4234d269bc51b1a6d34fe69e8a130b0e283c3508d3e9a8b1aac3dd87789a8704fc6a0c86d12be204269fca2b0c5234d632686e30dca28dc69a8a2e9a7b145c29d8d3b81920c6a67dca2b0c521dcc3ba8343140e33ec32686a1141e161c2c08a13142e145c69d4cfb815602a467d4d3b945618a431d80a90a76032418e8d31141633be1c88cee8fab27fc1088a030412083c49988c7040a28ac31489b312d6026c032896f1a5a285c3ea8a0f0b0e16345098a1f13f6103c20385171a6e14e42e480630fd21f143e1800f015a03e418d8343140e0bcc3af4d37936625ac04d80cf01ae2d323eacd2d142e192c4ff8211140608244a9891b040a28ac31489b312d602ac054840d08161004509858b143e27ec0248a2f1a6e1dcc3ba83430eaa281c38f810703be04fc40887e110da234469c875d05e61b542b0800f09c617bc3ea87d29a730ecc1944d378c7601a40338d370e3a1e9418b4d37862e0da469a8795146d34d605580a9011602243dd87570ea61aac3a04d338722282c698c2ef0ebd34be044808707220f2a696c5810afa283c2068a129a571e0c50d4d298f5e1c7c34147c7929e1f1a693c1df07c134960ee8b5596aa0212691c4310ac5348608385628fab128c3ea88b69a3f1c743a84d1d85260a341f04d1b85ce0ca268cc6dd0dae12dc2514d178dca2d0268ac7211999344e06a83049a230dac1ee4d0f81fa15e2686c2e906d60c0a685c7e900c534263a88a2e9a0f0e04682ccf70f2d2cde59b89429a07145c680c0d90a7133fe34e840d0c992d463e28b5099fb10ec2ae4cf999f2252267dc6e30eae28ba67ccbf10a7133de4ab8cf58fb2250c3b34cf387021e5a678c0d9060933be4558a2e99db10343268beb0a6d33ae042872d0ffa23b44964b57823e2d5a674cbe10c9d22c64a688b0873f0fdc263842c873b0e7c037839c99cf07f419a831a99cb133c265865e99bb1ccc1228684997b116465e4cd582d616ba667c4d1084d32e622b8c070d0615e43998731024e0262603c02108ae1a0c344873304952f2e5608bc98b022b8a5cbc4d108592e4e39987549157019c03480ab0e3a1d5a23fc47f161d21163478033006a261c350866313351f6e024814088ff2b243508a6c829f053c56286a114d1))) (q (ReplayFast.packedGroup 6 0x36944fd8a1f03be381a6c7c6270d2a363a703c78b141630bc1b883ad1baf254c4aa8dd6915325144544de38f52378c3b34e058af62cfa6fdc6a313fd378e51b85b1128225544a985e5185e23426b3c0ab01521b8c3a987570e5e1a9451586e51445343e1dc88d0973f061c30f49438c5e1c846bf48d18f16282a43bc7210f0e28aa431c95710e20ca23d4c7830bc91e8644988768f3710c4687476b83be18922f2c06500d217945178b9f14461e6c5198a1f0ed6286c6d8896f00d21e843d485f1142e15c42b9845708a610a42a78d6701921d8c4a0894312aa25144318de313fe27ec08f80f3140e280c173881f84220c1a3d4c79b1466287c50d8b9f14461dac4d980a7014a026c2d885210bde1ea434789ff0f5e1d8c4a08943127e25544a2895f10c6237c47a8de311a2167c2d0861f0f6627ec2b084e5016e06c40be82c101fa02140a687f701e6253c501881f042234340b047a99bf6287c50d85ef1ab61ea2701c43b1c0315743388dff96d6235a6a7c0ab014a26dc0458495092e105c22f47a19a9e1e846fd4d4f944e37ec50f8a1b0be21ebc3d1c0ab01521c7c39087530df628aa3cdc79b1bf61dac3c087a3145e02ac0548089011631dc6a7479b8f3637ea46ac79312ae251446a855c9bfb05344fd4b9f973e37ee03280690bd137e61b48c229bef0e9419c4df58d4e1a126f9c6b5177137be3598a2e973f1e846f78b9f145d2ee605580a517712e7e05580a9173d37be38f8def143537c63598c929bdf287c6f6c5f10f5d37ae21885709bd30ff429b4de7875a1ec26f2c69d081a233646685369bbf041c6ae83b31ae60ca26eec6290c9d2dce1948b73064d1fe63fc8084966f2cdc3b1491398421d8a3ecc6a50cbd1dae50d806500d2287c2f285e90fb2162c519857f142e04cc6ef8a2f0b6214842f78c3b036e1ebc160871f1366026c3d4868f0ed6250449f895512be237c468859f0b42157427080b7010a1fec495880f199604323ecca1f015602a46ee8a330b0e15f45078a170a4217bc51787bb0fb21aac3d187568fb31eec05580a9144e10ec2ae88d7125e244c6ad87a90ea61ac437d8a231456189c3ec4ddd93f6287c2f88de3128a250c6ee4de38b6223d46c14de18be2360a6efc5f10afe162c50b8a330a421584468895f127e37763d78a2f0e3e20643d44ddb8e3e1d4a5cfc7070ea521b65cf886c9bb3077c30f8c790ed923de47c88f69baf222c1ee4dd5891e283a6e9c41d0cbe19ec1fd4dd1814e02941a3858b1b6d373e0ef8d5d1b9b370430f4dcb8dc619826e4c3690f2d371e1bb87969b8b03f42b04dc399ee1e4a6e0ccc111e136fe48689509b7b021c4db8143018204a26ddc797042236e64ae886b060536de07981549b6b1d9c5194d6781560294347869d1acd36ce6188a029b63022c0438daf8b4e18426d6c3811b57187c6d4c7971b4f307c4794da5814e029408f8da3868a054a6d0c62f0ce1367e07e8bee9b3b0b9c1814d95819236526cdc34f06352e9e08f8ba69b330f4c30f4d97869603cc1a74d9587fa153a6c9c211171136462c289fa9b1f08443284d8d8b0a321a3d4c0ab01521d543d487509b1702ac05487bb0d561d526c4c0ab014a361e22986af0b0212526c2c5810ef9360e0ef861e9b0303641834d7f846a19ca438c94510e124464a289109afb08441818be1171535ee3528a2e9af31e145054d77875a1eca6bac06900ca17aa6b9c8d911f221d26b8c8d312aa24ca6b7c51708762d66206855d16b214da6b6c0ab014a022c4db806912de117c21684909ad7077c3b3861f18f331e44a14cc3998635226b4c2110615359e24b8a0e9acb330449f4d638d461da26b0c707145d357e06480d90632280a6aec1070ac1356e38f87ae9ab3145c29b4d57981a0ca26aaca270d2a27fa6a9cbb10675353e3a0875297ab1a745ea8b8a9a93145c29c4d3f83aa188a69ecbd50c9d2cce3af8b330ed11f6634786ab0fb2289a698c2470d1934be12386889a5b283c35089fe99df287c3c287831416286c448c3ad18151f861ee87df8fbe22423ecc43b0faf1c84338479b8f7628ba1ecc71f075717d43d74257945608141d587d71026222c3ec8a3304ae27fc1088a030fc20c6c18b80c906d20e446778a37142e1b943cd89fb1a7e03f40838a0706760e9469e83d88f37162c2c68a13143e283c28b840d0b8e14ec647879a8fc318a410289ff0422280c0338065141622ac0648cef142e34b44fd858b0b1a05145098a0f0a2e103429d88c50fc224c46988a07062e0cec69783a09a5b27fc45580c919de285c04480871a7e03f40838a0707960cea1ecc14104ba0f62677c5810b0a287c50789fb1757077c3ed48ab840a0c6a12bc7d914660eac3eb88a710de1dd469b8a0306860d1c4ff8a0713f622ac50583a705de0ca419381070456095c12a8235142e289c2c08d2d1756283a455c7d914660eac3eb8d3714060d1c4fd8343140e1dd43b98813040a22ac50b81071a7e032418e863b015233ba455c3ab0fae1f645198d3714060d1c4fd89ff0eea1dcc40982050c7602a42c08a1f141e077c0248141019228bc18e8391115534de10889fe966b0b9c596c3b3064d240e59a8904918f0d0c18b47d987561f5c4a087d8910b1a443b1485b8d3e27fa40cc68f0ec51fa639086728fb327fc3eac69f0ec51f362d885508757) (q (ReplayFast.packedGroup 6 0x270c011492b9376008a491c9e7004523fe4f1802291fb26fc01148f99396008a476c9db0045238e4db802291bf26d4011408f811e008a046c08d0045011e0238022808b01140114037806e008a443c9630045024604880228087010c0114063910e018a007c887001d021647680848c7324ac31c47ef92561fba3e9c92b0fa51f3e49587ce917b24ac45e4829927a20a23e5c93d0f9520e649e8838901b24f44064805927a20123f3c93d0fcd209e4a7882691bb253c49148b3929e22ca426c94f1099200e4a788028a572534295484b929a212a41dc94d107520264a6880890bb251442e48d992aa38ca412c955104906464aa81909187255446f487b92aa21ea41ac95f1069224e4af88dc8ffb224c3fe47fb91261fea440c8931101206e449881a87e723e41f947f391f21fca460c8f911c5225647c88d883f724bc0fd475f92761d7a42fc9390ebd217649a875e906b24c43af4833926e1d7a31cc8fd0c7120c647f86388a5723042954829918614aa1f9c89507e50be642f82f8904f217417c41fb906607ea412c83103f51ff641a81fa832320940c847fb905206423f9c827032102163fe80848fdf1fec04240638fe6018a3f6c7ed00c51f4e3f78062801f1f4c00747cf8f9e003a3e5c7cb001d3a5e34c8a6c970f18a45c34d7d8d4235f2662c627198933b63498cec9973006c65c4c078036301a11cc03d0471394e3b38b069c93011c7244e3d8c4e38f26f9c5871be5315e3178c569c8f011c7234e378d52394a6c9c6951b25043e01d810e85bf028416f41e1813e078206fc02901bd038601480e0843300ac10c42158056085210bc02b042d044e01d8112821b00ec086423d807a08f211dc03d047508fe01e823e888700fc2214449807e1122223c03f088d111601f8444882700b42094411805a1042025c0270095142e051850a8a13028c284404d804e013206ec02901b9386e35a8d849b4b02ac71b4ccf8b0a3692651c6a5194532b60238cac972f00d4667445f806a2e5a22ec04708bd116e023845a8857011c22e4051806a10aa020c04100a1145605585148a2302ac28845138156144a07bc03101ed03e601880f881f700c407d42e181520b82171c0a905c50b9605482e483cf029c0f3404f8082013a0f4c0a703d10ac614282b096f7011c5bd4129808604a2095c043025504be021812e825b010c0964251808a0942125c045049504c60218130884f00d42134229806608a20f2c0a703c9093e022824e849b0114126442d806a10b2214c035085110be01a842e844b00cc11242278066089a111c0330445348e2638e1a873f00d41cf468b865a0ca4115875d1a461a2a74ac1df07b92ebe03983a2926725544998bae9d271d3c279875698071a74601491d925e2472748c6ff0ecd3a3e1df87b09d1b0c0c432c94510c93a162fe8ad09237255448d47f78bea35ca3f5ce890e4a02143fb894f0fd63a1437686eb00c51bfe4a989408dfb1bf437f80749d1706343cb47f58fea021214fc29f04f5368621d8da09d131734743c3890f2d3a163ca879307120e1c2e580629d070b0415f83269d030f0473fc5fb0f6539f606a838906091fc603188ed0fe139ee2fe85210ab939e63ac864c9cef16dc5684d7385ce041c1958d730ac939d660f88d28f8f1f1c007489b927a226a739c8bb1133253c44c4e718e3e39be21886829cdb16dc3c94e6b803a03141b3878904f5254e4aa89530f2939a62c6877c9ccf17c4732c7210f5d398e2848b45968a0212730c5ed0f5d397e2188503091d39761b487949cb714845684ca78842197a38bc70b194d1c5638a80730e2d227e4a6889e9cb3193c32a862b0821395e17783b906b93956123833e8e3301c403787189ca7114434443c9839207345c243c78792024c1e34e518d2e10ec3b18d650ac92e7e4ab88f50b9a2e7c3cb4e4f8782393630287b29c9704f409d81df14ca01245604e4988b613bc27e87509c8f0f145bd4e458bc2177c03a4e438b6639062f88d6a9c7f07341e54e3d8d221d945ed86749c770c6c18b819f01f138e61b88ab297032e0401a86629c6f133c2884ced8c4e33b271ac2ef074e0c9a719c9330ebd38c6231861c96df08d43178b6e9c1f08d4707867098fb011463e4e2f806200d42a74e2d8a322d8262ec58118b938ae108840d17d538a635886669c4f31fc1824e2585d20b9c5464e238afa15325c3c40d170e19345b289369c3b084470e8d929c43189c3148b149c3f321413347f5929a1fd270ecbe10605386e1fb84aa9c332bec2c38abe998b19c4662864c9ae31d7c6b8855c9c2f00c401a85509c2b1ab45174e13810a04343fd892b101d3846174830297d714dc5f586509c1f2db41934e078e420eaa6f9c6b71a9d378e37287929bab02ac052843108763752651c0ab01521cbc6514db18b0e37ca6bacc8f0a6d23264a288c89a1f343c2f28a1f0bea1ecc1d688d0920b25144824d0f8bca1e0c6874815928a2052687cd0f1bc628cc50b806500d215f42f54d0f9c0e281c51b8a170bca36c42d8857301fa343c6ba8a029c1b0ecc7054d758f16282c1dc8e0a9a1f17946ba8a1f1bc628cc6d88a171c0e37444fd8a071a1e15cc07e8a37140e077c3c58a0b06e20bbc1ee8c510651382e173886319e5381e50b8de31466179403280690b62381c2f54e098d621df2703ca370afa) (ReplayFast.packedGroup 6 0x3d8e10880d9060e21a45f8853f081a2afc62e8af897c71d6410886170a6214bc7b18a470b0a1ddc3478be29ec70844183886710d22d9462f86510fb61a3c6088abe97d303645f48d009ec3146c28e8b509e07171479e4ee58eee37ae3588af896c314642d98b60904b2244531423f9d8e37ac11f89dd1612265450e8a6515e22bfc53f821105d23b94583869f0eca25044a38c6718d630b4708837506e61e0458186291e063ca432785ff0c0215fc2bd86e714922b043f68d0b1d62209415987f49dcb30547728ed69ebf17b407e8b849dcb0eb43d88b050e423b9211fc23f1e77224453e45298a521f2a11fc23f1e753b5634f87651daa25027aec7f9101a044a7adc6f500c6249a7acc78116193cee6bb85f11d9e2bf2295c3e5089108fe6f58ec70a56299c531823f0d1e3054537869d0d22297479d8a68847f17c411f8a6f0afa39945348c7714d908fe2f889bd12ea27f47338f5b064237b43b18f590e4e20f411f8941104b18a417488d91e8e14a43e5820b04e220927adce1d14b13d662f88ded0e4e1c943fc8f57877a1eca295cdeb0a563b1a781c2110c521d944a08c6718d6193c7818e108a570ba42958d770bda17c45798afb0c5208442be8c150ae21a3c2188f29121e1f5c57a8c7715f13d5651289e516a914ae174852d0aaa35dc2f88af31322286431482110d3e1d944a08c6718d62364327865106060c1c05a86e70dd20fa41ba852b1a153d4e1088f289ea31a8c5614f4f80923d260ef813e9e53319c63586511b2a0c1a6f5cec71e5235dc2f68deb13ba2c244ca8a1d14ca2bc45838a7f0f0217fc3008b031e9e38147a48b009e9f2c1c50e899513ba2b0435187651282251c63581fb16023d067a08b049e9b15fc7a5c11f0ae537ae6bb85ed1e523b1c2f885fb0bf2298c53e8afd15f61e0457b8f4b1c0a15ec57a86990e4218bc3b2894716d637ac3384f4b8f022bdc55f86a30ece25044a3894918d62dac62f8f4b15ea2be47a0c7070d4a3d027a5cc6b05d228644ec89910e4218bc3f4867111b208cc1178431086a1fe43e580bb016a15c4183857f04aa04f45234f498d321d944a081fb128d3d1e31a8f458a4e23620fdcb6b05d218bc46c85290a4e3d0c33987230ff21f2c138820703f53d0e119822f16753d0633082051a193cfe68585b58b6a3cf6283861c9e7738145dd8c8309fe072c3084f398cc6197c79bc2a904453cd667285109e67047c19d4f318ec62c8a797c3731e5b08341814f299d8e15f43bb86b1164a15f43bb86b11e523cae57c85f116093ca62be87770d4e1ac43d78f0f0e422c5a793c55d1e4b39c43d74f23989214da620cc41127d3c8671a8a969e3f00840fe8b809e3b03642d985389e3710ec5644f1996123be45774f178d622c9278ac16301be20144104f1389fa116a788c781158d3c3e3c08b1c9e1b1a9c3414f0b8d621982784c41d07f53c1e27785109e0b193c59c86e70f913c0e3d987af0e4a1b9c37483751e030ef477fc3bb16a93bf62c58efb868a1dea77cc3ad18753bde07e833a9deb057c5a64ef38f0229aa778c8050fd93bbe3558b249ddb130c685492d925a1cb2775c5871dd31abc3bb4ee78146027c3114ee58d562c0245ec823117a1422771caff15ca17bc5794a1b9436006c00b801911d9227e1f884db0a7214dc06984630972227a770c2e911b13b7e76281609dbb0d143bc489f8826225c44f8b510c66111276dc80d0ff13b663148ed78f022c0a76acc6b13693b4e01f84e1088a3b4600788a29d9f1e0457b4ecd85d22f9463588d9060e3844315862d01b6034c1b98b511a163b2e2e28ec9881e14da763cebf1aed3b166218b389d872ce440180dc9d83187c63785c516a926d61b589b49d7f3af457885fd15c53af62f885f515c104460888b069d770bbc1934eb989e213ec24a4eb79842354275ac1070ac93ace54e86e515313ac6024826a9d5f0b3c16982029d5b09143464eab8d66197a754c6ad0d053a9e02380430ae93a960ef86208fd318bc3f44e9b9aee3a6a751ce1d153d3a867108e9f8dca193274ec3711aa13a6e6658a8c9d3318a43264e33963a1b945874e1d87721eca5ecc0930c25183e01980310635183630780950c1927de048808d0c2527ce0e5812a93df105c2474041814a01024f5caff0b6e2bca4f3c54f034215224f1c1250675277e47685b71271271e00e89c693b701c40ba49d7808e011434649d38ab20caa4b3c1ff12cd273e51d834514e5272e1088b8e938f03b44e1c31b063226fe15382249377161c4dbc6af0ef926d61748211060526be1d383da9327161c4b7c6b50ef9259e14d822292c70bbc1d38235064e31441ed495f841e2e224aac6951c39253e3488bd88047269c011494d931e25324a2c98b128924f64bf893c927726bc49d4939932e24e249bc9ab126d24d64d189349263261c498492f92f624ba495c9731255248e4cf892291ff266c47f48fd92ee23f247cc98311f123b64c988ec813325bc04c48e392de238a46fc96d11bd00de4b28036910f00944434041805e0102027c02f009d012e04e804a809b0274026404b8072012a026c039009902664b380988037006c04c40198032026200bc0170131008e4f78022929b275c011494593a6008a49ec9c7004524ee4fb80229273277c011493793e6008a49ac9eb004524c64e78022925f)))) (q (q (ReplayFast.packedGroup 6 0x1fd459c87ff1056342c62188ef03c2058c30380d90a4a352425f853a87e30ba40f98f671f720fc452a83ad1f693f467978d011f9f146c28e87c69f9b1adc5924fcb90d2317c5f8886717ee2d9406c8049081a3ea43ed861b08ed3f26786845717013f1e3fa8b390ff21f2c6858f2f08053efe100827887e329c417485971f7e2c9c1d68fc3136a2c4c1f88fc598762bba1f8c58507e13f0e6358c3b0f662bbc2f685850ae63f0408f8aa29f8321bc19487b3181303f46044fbf946a27d47dec767128231ac1d68fbb87d634327dcc78303e53ede06d80d31a161fb45a887e7045e012c1334fb586d63e1a7c6c58d1f193ece41a89010c9d3bee2c28efa9f633ebc12385790c123dfa64ec58319393ebe12384591efd3eb604e80a104d53ea620686a10a6e1d645c54fa3856e0afc1324d4d85762d52418c76712822f947d143eb8ece1ecc2fc85fb0f6225046358f8310f62f94103802b05d23ea443d8be5041a081c108802b05d217147978d4d0fe22ce446c87270e560aec41883eb06b60c0429d4fa99f423ea428d85371f570fac46c4fa98f9e1f2c41187f902c63e9e15d83629f4b1fd459c8d0b1e5e103c29f4fa38fea1fe459c8d0b1e5e100c3e58fa18a3a034c67c44038a36100c29b4f9b85d227c45188f9b10c22d1c43c83291f3f3b6c05b835c9f370ba47c1830501a627c45188edb1f3621ba76dc3291d063b6c0874f9d94a627e44dc876712823e6e43d835d1e760d6a130c211119222a4627876713e228c45888aed023e15e42b984310b062b2c13085370a670ff4332426180563534299850708e209842374f9998da18727cbca0713f6333c50b4f9588c6188a7c9c40d0ca93e4635889a69f1f103429f4f8d8d6a1dda7c5c58d1dd13e2628d863510b93e1e06c8e9518e60c127c2c5170ac13e0e17483751f03036c1824f6783e63d9c3c18f729eff006c00b80449efb0c140bf835c9ee73dcc5934f378cc6197c0fe8f369ee73dcc5384f7b8df23dda7bcc04908ed3dde35286609eeb1e1c5904f73946a27d456f83ad18761ec43d98aef09d617b42fd8f710eca1a643518b1b1c0a2b327b8c941129631ac43d87df1e293dbe31486e70dad3c1631487271e093c5617483ad06d63c525cdc2110d3e2e6c7084f6d842219527b3c1f30f062b7c5388d770bda17d4577857d182a2e1407e8f671e2e2c4a7b3c77b05d20eb44da836b10c231ac5a3888b06523a54551834514a93d960bf8f3b8576311278ac30506ba0f6c74a83dd016205f416d80df100a1fe277fc0b11e2907ce0f98be896af114c5ab4be99e7629fa11fc8b90a1107ce11f81f316122fa45838bf915a62bc428c8f671dfe3d9467cccf90ecd3d9657886010bfe2b4c28c80d31ed93d1e30085ff1e8e3d927b6ca1d132a2774174876712822f9446c853707d63b5c7b2c6370f8e3d9459c4eff95a62bc45328f671dca28744ca89dd05d23db418283751dfd3db65698af114ca3d9c7728a1d132a277406d8eff8a321d9c4a08be5118614dc2d0859f0f661ebc0ae84b509ca3bfa7b3ca651dca28744ca89dd0b7616fc3e48f6d0bfe18047b34f6d943a27743d987af0f020ef41dd8b030e4a2ce27b4c5bb1d913b66397868297d308fc0f98ad315e214645328b0905d23b1c6bb8ed915fe3dac52480d91ed22184434883517e214ec1fe8781160618bc58086a717d2197a7b4c51905d20c1c102878116063da429c88c5106a18bc58086a717d219827b4c2e9060a0dd430085ff0b763da27b5c5851a221dda7b4ca1d132a27741748307041a1f247b3c78116722c0c7b2c3bb1ec71c9c3d84ed994ca0ba44da88611db220d2688c6b116092fa63838b0486e712e431241f385d208fc763882506e635dc2f885fb0bf22b444c889d914322bf43b3894117ca31ac6888b390ff22fa446c8ee51e5e14dc29c83eb01a61f2c0f98d0c9e5f17242e287c89dcb0ba47974be995a227644c8851b0a3a1f2c1038d0c97c70c1c5c6c7590a6619421b9c3730a5f224457e43f19e2e1dda1b9c2e90aaa35dc2f885fb0bf22b444c889d914322bec5f18af31a222ce43fc87f5113220344508ecd148e0364297837317d2340410688c51196233c41a8bf710d60c141ba8d0b1dca160455f80490812141c23b84710d360fc4224437381b20ba430b85c90b8a342c1b9820d06162184434883517e2317c29d87db07d6104a297c5f90bf617c42f682e90eb2146c28e852f17193b362c28ee4971b27644c887c7040e310c50c82e90aaa03641838b8d10c221a42c0887917e2317c55f853f0fb6012420481db027a1f240b1811306e6395a688c3bb0f621c9c7674b8d943227644c887770ae615c434786b50d4e03f42188abf15ea01247a18675027a206c48b452f8eb228644ec89910bda185430b85310b9217142978d4d1a22291c2c287770ef615c434786a7068a10c457a8b8d1529344668883070b0221a455f8c5f0fb53536103820d1a9934463bb85730ae21ad407e8431157e04ec0248471181b2fdc40b4be38be228644ec89910bf217ec174821117c630345f48a470b0a1dec1a28a951bce0eb44da836b10c22d1c43c883506523a0c1ae862b0c5a2ce405b87c6981b2f8c10885f1143227644c886171d9a0eb44458d1097c717c42f682e917c63d8c52385850ef615cc1a280fd152a0eb41948c0d1369) (q (ReplayFast.packedGroup 6 0x255c4a8886510f20c141ae87b10f66312c0bf80b11b9606d462248e59886058a1b0c2e906ee371c3ca84c3178a0d840c1818d06ba18e6182886510f902fe50e899505d20ddc05f863912a221e41ae81b50f6518e617483771b8e1e542618bc519ea0d8443e818306b9174e63f814086c3174c3e988e6817f33dc1bb8b9b143a26541748dc70f2a33d443e80bf031a2fe418240bf89860ba41bb85d311ca23a4473881d00c63b9414586ed10c221ac1b0894b02c61d94005800d017e1a6431c88348da7394c2cb81f3075a1b4c6a68a5e9aaf006447e4d4d8f663df44de89fd05d20ddc2fd85f91a9a255c4a8886510f20c141ae835b0f6202c479d4d4d8bea29842fc85fb0bda3df44de897513fa0ba41bb8dc70f2a16c42e586151a9a1d9c537857d1c4630542a4857101921a3c1fe843108fa0c1452e886717ee11ba6a6c2e9128231ac43d8e1106b61ec414a8d4c990302c406f4c5b803224da414caa1200e294a369d01f0b2e0ba41bb8f7d18b62d744ab895110ca21e45df8e111dca0c144e5835d06b630ec3d887b3040e02c415d85fb02c620844118805109e037c13a87210da621744148009204a28545108a250d4e30525aec7b31b8e16c43b082e906ee17d46408d571ffa281450a857d1c463f040648b5c9aaf241c5df8d5712f93ff62fd83770f2a2f146e385cb1efa0ba449287d3000a00ec4e288230652058c4378e2790f60d72640cdc70c2e17d42f685b105d20ddc6408ffd013a28547a68e23170a27e406480fd1c4e04fa7fecdc70c2e17d42fd85ed06ee1e545e285cb1efa0ba449287d3000a00ec01c89d510463d340b189b906ba04fc40a887c9efb0ba41bb8f7c98b7165c1748377205e316c4ab895110ca313c43c8bbf1c223b94182835d06b630ec3d887b3040e02c415d85fb02c620844118805109e037c13a86d310ba20a400490250ece28c262dc5971b8e16c47fe87b3204226a462d897ca05f165c1748377064240bc4ab8951102a219443c8bbf1c223b94182835d06b630ec3d887b3040e02c415d85fb02c620844118805101a213c06f811304ea1b4c42e88290012409404f809d027d40be2cb8dc70b623ff43d98dc706ee17b42fa861720423206640898d1e9a25c2810cff3124a1d9c4f8501fa03e0ba41bb9021152240b47bece8912ae254443288791ef940b63d989d1142226242cb82e90bea24948128acf183e290c815c5851f8140864e88a111312165c1749021204e40a681287b2a04f3a246488e7ca04b17e42fd82e906ee24944ab895110ca21e4182835d06b61ec4811c0cd1e7524962fc85fb06ee371c3ca85cb178a1f243f88b39124a1ec417483770e4e0aec1ad86f310fa21944e54bc585d22f12810cc3b20413bc677880dea0430c845fe9000a03f28444c4859715ba1d9c7f9c2e906ee250460f8c6b10f6371c744835d0f66172c2fd8ff2a03b256c80dc8f70c3d3cf62e58f3ca03315942ae80bb0219405e2f685f51e9a298280ac6b7153d404e35b8adaa02302bc2928560a01f1c8458c500d81921532805c5050c4540262828b38a00f17b42fa8f4d15d940160648e22a00715f42c58a448d9f1b3c13a4cb78052009c65b50019522290c7ef8ace9fff047c0a8462198da18827fec2e906ee28c45088b9b1442027405187671282251c6358bf7060a03242a883fd0846283435184769ff7108c2a44ff9840e2d327fbc525016e15827fac41d0a913fce1748ee5060a1f4c058882302c53fbe5fc8ee49f1306b430f4e5383e60eb47c48a651ca63fbc3d982e906ee06d4302835d15c621f443283051396036457f8f6b9ed629227f7ce5314ca3fbc3d88dcb85d20ddc39582bb160a2c041ad86ab10fa2204432895d1c22272c3ca82051b962bfa7f7ca65143a26544ee85971fdd3fc6174895712a2219442e887906ba0d6c0fc86d304ea0174106816301a60c227f7cc4b1f330ba41bb87ef0fea208c7cc8dc70f2a173c2e88d0b178b3b941458bc510c13e66174895712a2219443c8feb06b9394e17483771ca6250460f887b0f2a0d6c3d886cb0f0e2c0a7c4c2e906ee171c6e3895110f20d6c3d887b305763e247cc4fed8da609d27c4c5c71b8e25443d985f90bf61ec41bb82e910f20d6c15d835d12b623dc4ab88651192307c2cb8c271fd23e244fe89bd0fde2ce4411816301b60c2429c81ef1f9d3f8606d83089fbf16147a54f8991923fa43d985fb0bda1ec415d8c3b10ca165c1748e111f063b941828feb040e036441088231fbe3f84427858504ea3f042b98f89023e27143e54f998bf6171c6e38957189e3e643b38a6e9fd70ba47c1830501a6058a7f4c51d01a614e27ccc5c71b8e255c4648c2712b623dc627886505d20ddc3b38e111f063b9418289f11462081c0698f989fcf2dac419477f8b1a1abc3bf4bc38c062f0a7f2c4e90ab93f8e3018cb29fc3275450a8f989fbf27e44dc8f9987e2100e2fc8f9887e31fd42018b3883e707cc1f8878315153f763148a849fb7035c0a040d18fea2ce47978fcf19f214dc20784071a1603443e34fd98d5a320a7ebc7f516723cbc7eb8fcf19f13f5e06b80cf0807342c20187c69fab18b431587c69fa717d47c243f183e60fc47dcc78316113d9e3908b0290570dac1d682e910c221a4635887917e2222c1ae835b0f621ecc1ee83db036a0aec275817d05ba) (ReplayFast.packedGroup 6 0x12ec30f4fbd84921a32121c24306713e9e0c980c301ed3dc67b88111164d3dce174836b1d2a0d7443d888a9ee309842968f730be23dc43c18a629ee31d9c2fc85fb0be20984296878313b228647b8452b809211d429584769e8f1a6411a876516923aea79dcabf1c0a2bd21b0c2110d3e3c12130c26116122c1c6bb8ad314ca28744ca89dd05d23cec57885ff0c020d847f787671e8e25042dd859b10f61f246708b391f4e1ec27ddc6a919053e6e1dc8f4b152d3d1e28c8a1d132a277417487671f42250446c8f471dad3cee5698a1d13ba165c1b08767128231ac43d83ad0f62312c1b583eb85d20c141ae835b01a606d479d426184c235dc2f889d91432298c5688fbd15f509861308d7707d61e0c5384d139e5e2ce21f5c5f90bf6344c1f54e1189861f221f5c5f90bf6384430b859707d63e6c0508a31140a1d9c1dc894b0fbe0f7a7cec43108e93e6e2fa85f90bf63e6c2fc82e91fde1d9c4a0893f18d62d1c5e08f2f207e0ee44e28ce087d718542fa85ed1f3a1d9c1f58947013a27e450a8bf7023e15cc2bc858308622834351847487d717142e485f90bf6165c1748fef0ece2504635887b17823cbc685881d07d63eec002816318f30dac1ae43eb99c21e0c4fa426184c235dc17485fb0bf217d41f589fd12ea26f45378a5f14b21d9c1dc8b431f42250449f8be518d62d1c76d8ebb1d0603646808b39060e07b47e743eb8bf217ec63c8e110b2e036481b83eb15420ee47da43eb8bf217ec7eb83bb07d531e62fc85fb1c2231e42fa85f90bf6165c8228f9b95420ee45a1836b1f3541161748767127e2d1c1d6903f9f7600ec01e832f13893eee3b3894118d63eea130c261207e35da821c207060d40fe174903f14de297c820c76701b22504635836b060940fe2fc85fb1a2740f4708437585d20dd4689503d875a3ed61748fb487d703642fc85fb05d21d9c7eb894100fe31ac1f58306a06f028c04f809d0c4a0504803c81511e93f5e06c82e90ece3fbc4a0894917ca31ac62f8bc1060e081c7eb803b007204f2130c26114de297c6bb89bd12ea27f417485fb0bf20eb43d8836b1f421d9c4a08be518d621ec6868f8306b607bc14382bb07e109866bb85fb0bf20984708ca1113a22b747b8876684c307cc1d687b104c231e6051809f146218945f4cc790ecd09865f488651f062fa4627876714a62c9c43285f50bda0ba41b589b50f8238441828b11040a1c1c1304be997d20d847cec783164d2fa62fc85fb0b2e0ba45f48a531f420dac7ce4be9911a21f42fa85f90bf6165c174836b07b60f741ad835d05b60b7430c8be913e22ce462181631fd62f9c7f44be98b2e3e843b381631282251c4118c6b17ee2dac42787ef1c2200fc0038039007a275412f827508ea1fa44e68b5713c90d863b38b751f0507ce1b081f317d1394e1bc879505160d6a670c3bd07762ce2606c505086e11d20f9c36103e6401c53c8e5314fe33846bb85b10bda17d430b861514f615f45c28c151c4615c43bd854901fa1a3c064843102860ff423e8a3b14ee04ec606846e99c329fc6708a3b206330bc4ae87df1ced407e378895e9d9b0bbc6994e77875a40ca670d00714f229fc77e8a73077238745a18ce10bda3b3453d8c1f2061394e1b08a8903e6401c53c8a01138225e453f90370ece25044a48c4f183e23dc72987b3173e0ef41dd90390b96407c73b50398f660eec1de87970f2618742018379204312f45aa4e5394ae1d9c4a38c2d128221ec60f8597140227044bc85ed0bf617e42fa8a7b1ca6172c2e690210f6240e459c8c430f920de43ca828b20770d6c1af82f702c540e6395903b15061a8c7028a76a04328044e08979077639de81c8b389ca717d453d85f90bf617b452b8767128e30b44a08c1f140227044bc87970f260de41bd86e3204239dc3d88e5320770adc39582bf150609a4702804914ed39de2fc85fb140227044bc8e76a06f28ec544900714f229fc81b8d76a0731f241bc87950dda344281bc5ed0bea29ec2bf8f4d14e60bbc1dc8767127e2d1c19480fd0ae54086347869f0d462a046498a769d9b1e5c3c9837906f63b32803ca7f200e2a241d6902112ba307c3ef8c3b0f6629ec2f69035a06228ec819c3711d2940c67ef858514e640be1778fc0a053280c00b801b003224ba766ca7f0bf217ec50089c112f23b34729502194fe171c617501f8f5e1c94688500794fe3ff62e38ff38ece3dae4a08c1f185d3b363938d109cef0eec729cb390f921bac688c7871509249660f8dc6904b171c73b436186c224944128a64924b0d8417481f306ee249457883ad1a222184435887912ba0d743d9859b1b8d34461d68e531d9a2b4c4e58aff0f66344460a8ebe9d9b2bc417483770b7a371c4ab8865060a272c3d980d915fe3dac75f4e5395e22c1c7668957189e1d943d887b30d1e1a64351871f1ca63afa766c37705d2371c3b3894110f60d742cd87b29ca72b046418b00924b0d840f983ad1efa302c4c889d914323fcc3b38afb1ca621ac4ae89250f65394e6058a1913b226447be89cb15e6394c8148a469ca7302c61d8ecd15c1353625288b700c626c40074c7f836202dc0b14c4599ee371a5fcc68f0cc52f160db81ad027d23a60dd85f316711b4e31386950ca10d86729859703e61b4c53283ad017f28744ca89dd05d20ddc05f8b0706c2))) (q (q (ReplayFast.packedGroup 6 0xae615c81f504e542f61c082112171218e1d982e710c62d0285dc38503b20f8285cc90510ca42de32790b58eb60c0a859c4b5082124e650f8019002e24e2858c62d215f0bac42e50ad8f6242ae1158df6a1530e1c3788794a14f18b417588d8a14b0d0c19c50a3807e1f2484f50a1838604a284fc4e7213b06ec59c509b86520af419550998a4610cc2b15097819a0bb4182509587022194482830b06060354066875b05d6193c32886ef0de210045a64c358a9a153c0d18c34a127107c2cd50918032006c0214f9b886610dc7cd508f8bfe32ca846c22b21171cbc34250898f0e348c2d750878aea421627d8caca1071a643b2508187fa152283fc3fd0fb141f621287d8a0f7028c04e8477141941e62ff87ae8c730ff431c42878a32168213ac1ef050e09d283bcd650ecd41d606c813ca0df21f48375073827e41c640d88daa0df0d6c36587b0a0db2544835c8930b3d41a6440895ca0cf2fc442f506588fa0fd42144c3f987e181a831cfd510692f9e5f3853a90672d944195061807200f44f0905f8422099a82ec0d90fb530a63888c28a0b73eb41088a20a0ab10242375035807e00ec2b14f9980c622fa5a9cb531a1534463c18af883e71fbc59c88eb0c0e14643e484090b7614da05fc353017e29fc7cc81f320aa0eb46bb85ed0be217d453e8a7b1a22416c617895d183e1f7c81a505b8b62171c53c857d1c462e142a4857101823c5408e80f1028605d482b85af09ea32b2688c3ad0b021ec42b884531a21416633887590ab9344654187211a21415e355877ca0ab02fc54350538b9a40de1bd8796a05b23d45cf8f3d1a15369e6d3879283e73e643c787bd03e50de61bc8794a04f077c1ef50178b063d2a800c2351d753e6605f8f9915153fc6319822f0ce53fae1fb84c708513e6605f8f9914fd3f861d68e949f3335dc3c185f114f93df63548c929dff1f240eb82db1671372e0ef80de96bb146429b49af88663f0a4b7c1dd031a187a367c4230b3518e606485508b3715ec2a4452f815e043a184c57f0a9907ee2ed854c817f0ba40f981fb061227744ca8a1d14ca14bc58483770d9e0eb405f8ad30f66312c3d88dcb0c72166c4ab895112ba219443c87df1f060d741ee81b5105f20bc0f0459b932a28741bb89dd1b8e1e542de86e3105626d45c78aff040a3c2a05fc3ad06ee0ba42968d770bda02fc2cb8ebf0afa15c42cd84311b8e255c4ae886511521f7c4da8305171e0f6c57f80c904be09742a783fd084611cc56046cf86122c1231cc37705d233c4430886b10f225741ae8dc7036a16f47cc41f983f21b3a2cdc2e90b62166c711835d019218e2492c865060922262c6896e8a5f1eec582430985d214bc1bb830913fa26f44448a5f0b8e371c4ab895110ca21e41d68c0b06ba0d6c3d98c4b0f6206d415d8b3918863faa444c3090a5e0ddc0fd82e9075a302c53187b3187617b45308b8501fa249451c901714b20ca47058b470c2e22241ee49258afa15c409990331e2a222c2d88924861314bc1bb81fb05d22d741d68c0b1dfe3df42e38dc712ae25444ae887110f21f7c1ae87b31876312c3d881b50bda3f8418480a1135e40da7beceff18162b447be87b3187640b42f690009dff0ddc17490271dfe1eca7f0c03b007a26e44ea832f1fbe2712184c2e912a221e41ad82bb06ba255c4328309010a1fbc59c885110463fc428e8fcf02c6081c7f050518cc2199435a8426a04f171c67890259922371a77fceff05d2409c605898913a2409281bc9f9140a3f7c50a4eff9422171c06c903696bb14bc1bb81fb05d214b46bb85f10bf60eb48288f7d16ba255c4a8886510f20c1477f835ca0a317c45ae904992ba1f7c8194fc38a4615727d3cc1f1f810c26014802b06113c565c28e2301823e9a297c52f03e607ec53887bb14d914be0fd82e903e614bc78a89f5146a2b7c1d6836b1f6a29546bb85f10bf217d45778fc3209216147c18aa316863f0443d83eaa09f145c2ae50238d5e320a7b9c12106753c563dd8f731e2a408a4dbc58d136d368e08f85851b45408e2cb82e915b627b45168a51075a0dac3d98c3b0f62312c2f68aeb1fbe161454f8fc118d621ec7c183ea967f160459f4f15a07a2b6a297cf15204614ba772c89311e10dd61ba8ee50f91408e0f9902303f541362778512a0471eec7b9c3ad0f6617c457c4f1583f60eb43c18a3513ea14b417487b31876312c2f685fb15de15f45c280fd1ee629547a68aa306523f047e18b4710f6222478a4f738f6617ec62587b1146a27d42cb82e906d609847b9888d1116219443d8375060a408c1ad50498bda17d4824504b8b0e3fea824cfdf15dd3e9e2be8e230a923e9c07b83f50b5e01c43c384f5095507ee0f981fb0f1e1ef27f7c4230d663ee637c865e9f371f1c6704c458b8e31127b8c431174d2f7e3528bde9e8316e4824486d963e18a45884261875a0dac74a41fb85d209847b88b0914ca2c1c6bb85ed03f629247dc8ebf1e9a15fc54b8f9b1e8238142b98ac101fa1a8c43683289e833d1c58041fb8f062bc430085ff160e28744ca89dd1e822c0434c87651282251c0fd8ed69e832c1c50e899513ba1d9c7f7894118ce31ac1ba878116060eb43d883611e822bfa824c15b0b413dc67b88d76a08f04342b35045809211ca81fc1c7018d0d863928360905f1fbc4174fd78c46) (ReplayFast.packedGroup 6 0x103429f8537030a1d7428e851b171a1fb419381ed0f95459e1a5912992f600c401990caa1e3189426e8508a1df10348788cfea1b310ec2844c47802a0044009834b12f600c4019831b068e24ac18e897f076643bc49d839113060bbc623898f22524362623c34b12f600c4019831d0022004c00a90ef12760e444c1897f05de0ecc18d8347125623f41b481d112da259489185811316265c4c381df00923f84446888b102a21c443d813f02823aec1e0835d18961ecc07f80d70462311a877c97f076600540088013069625ec018803306360d1c495831d06d2265c0ef90eea2b717d44cb50efa2b60f72345c871198e1a2a0e8c011002600541a5897b12fe074417788f922ca24ec01880330766265c18d831d22620da43cb895712ba313c3ef876707ba26ac0ef90eea2cb00c4019916387220c720e8c1d122b30ecc4bf41d1869625ec01880150026004401981d110e21e84446894b0ece45628afc1df132d074600a8013002207444468c4f22be449c49b515f83a225fc193834b12f600c400a8013002200cc18e836911fa08d48af899ea2c316f43cb515f802a004c008915b1276008c8aec7bb18ed456e4458c1f22621e5a0e8c34b12f600c400a8013002200cc0e8915993560c6c18e8997068e0da474a892a83a31d844bf832901fa0d2c4bd8031005e00cc18d831d06d20f740e8814d069d455e28c85bd0a710d2e1a5898f132e33444bf4f2d86fa3cb2705c37d06060ebe14683da869700540098011075e25cc1a58585126e45544c58e0b0ecd0d2e1d78973069604740358031005e053486a85729f4315fc2a74e0b92fe0ecc4cb8555075e3a043d88c4b1f42382a86bc5c719e53e864bf893f168e0b9c741894118d60ecc4cb83af12da25940128edb1672034c797837d06090d2e0088013002a0d2c49d897f0766265c3d985f121ad382e2aa897305ce25b44b28015002600442c289370ece3e8449f8b471d021ec46258eda869725fc1d9806b03ca44c41a58e0aa2ab15fc717515389ce19c21a5c3af12e60bec018802f01fa05340a585850695452643288710fbe0c0c193825321370e041ed4ff9841a3fe27c0c37f1f01096e12d8976a043180c21b855c9cfb06f409848e992da25943cec7b3189630fa1d7c997002a004c00888e9126e25fc17381df0ece24fc4a4894b168e317c3ef83af12761e7419383df11fa09640a080d9128a443470b88ed0b6239023cec011002600541d7893b229225fa1d7c01500260044474893712fe1d9c4a587df129223dc4a08c6b183e077c17383811cfa0c0c74a8d1d075e0ec489881df12da25940128d6b0f3a189426e902091d325fc1738015002600444cb909b127645444748944a2a30e0406c85c7229f0c144328f8792ae33ca474c97f1f0e0ec41d780110026005484d893b0702265c71791230b0e263c4c388e912ae44c4679514b8be6402a474c10705ce25b44b2802510ca21c4663909706060cac84c81ed0f8e23a459c84371d693e1e0088013002a426c49d8381132e077c4bf82e71f0e0f744a2888d224621c45b1898ea137004400a8013213625348a589972246262c8a6cfb5228d452e4bf8015002600448a4c3a7228d426e4cb897f05ce005400980112136251488688ed0a4217bc6ef509b92fe041c0ef82e712da009406c85170276204c4088be518d62d1c6608d03060a0ca484d8f850ac617142e4837d2145451e3c288f89f9703647e55145827a35041954f91806a00cc7c886629ae710ec6b951438dca44ca5f3c2110d422f9a8a0c24b0d1944fe39287f497f300d40198bf8a27b225c3f1804b01b210421e0c3c1065244ee0dc87b2a2731bbc7b69137897e1e4a89ac0b102c144ce3c48934a263443c4cb41038782040c194512f881612ec237512d9aca158a895c785127511b60a0846d0a11443601a80312219449e01a80330ed21a3c3319127133544a62fe90d6a24f1a7c4bb5125928a448e2be8e2ea243435c49d511f87ce128a88ec7a106553e262fb8f88a23716c470b5119906a24fa88bc3bd1cfd445625c84bb1ab1444e109837d060544461df8e830f61443e00a8013002216c42e38e17128944362ed85508c83307c3208792a20f1a7c883510b8e5e3f62320cbe511b2190429b51098ece24da883c211220b18a469e51038d3e084469e510181fa07440a550ff83be33d61ee8cf5111943f634190fb8d121ccc1254ddb8c4e08d475d886f10e6319c6168bf716d6193413484770ce61b8c16c85031bb543e600a80130022008a87bc049081a22344548476a1eb04740f250f38c5618b45a84fcb84223f2c1834be7881a2e2c183875917cd363e00a801300221aac4918d8f11f93ffe018802f1ffd43c63ac853aa1df0d1c4b950ed82aa05440de81e4a1d71eec011504d8926413424b50e983be340c873cc490c3d439633a90e3820a3d0a870c99f0d56008a86fc40f080e2d3286ec1d10c3d436e3178e00a1b300540098011020e0ca443a88951aba148486bc78311d943560e081e4a1a717d474d50d18de20e0c3ce4ddd84263772382c7050e0601d2867c347219b03cc18c50cb86d20c72864cdff0ce9431e11a810708761a6c0248d2111ae236c616881b0f4209a409f83d50659431635b8496a18710fc2208b3aa1830e5c1cc8074a17f1e843af4f1d8a323c7222ec3f508b9)) (q (ReplayFast.packedGroup 6 0x3f4a89ec5f3133607442b18e3d189b03f462650e38f0a438a880c5fd0ac143e60e880150026004407e811f12fe24aa871c031006601b4035831b07453bb601880331dda005400980111b1e24dc347876d128e30b44a08c6b17ca319c4ef898b134e438c4bb50eb886a11ca871c68f0be6266c4b68965002a004c012801104222d4c49886ad1246364c369840f080e438417682eb16a21f2c7db830b06fa0dfc3f64fb78be6266c203840f042225b44b2802501b244f47db829104d543862f9899b042225b44b28025060e3cb406c8fb696a717cc4cd821112da2594012840d17163ea47b687590eb618b431584c30a763e047968b529b1f363c4cb4fff8b8e438a6c7c01300220054307892f03a2277c4c590e11276363c4958fff06760e940088015002645327ffc1df01b20054009801101fa04ec40a888d04c2451a6c7c0110026005487587790ef6183c49785f31336277c4c58031005e3ffc2c68147131e261c0a5840d01fa3f4c4698c671b1e008a875c0110026005487090eb127543860098011002a183c49789df1316171c679895712b6232466388f721c225347ff892b21c745443ae8d00a1c300c401785f51a063f4c30f910112e5277e00a80130022183c49789df224645644c7892b21c2265c0ef85f521f21eec49d91311b59438600a801100264564495860f125e1dec3bc8587130e008c891898f132e17d40ef868f0be6266c4b68965002a004c01280110d5623f449182110092446c30f88f5102a210c45490e1027e099c28f8c0d0176438a870c015002600446638cfd21c1459e1db8b5493bf0054008801313be24da70bc7cd1ad5277e00880150026183c8b389971256077c893894911ee277c49d910d1c2e23b42d891698be2187a4efc941183e004c0088015125e45a44ef8cf2a2d30e042f9899b002a004c0088941183e45a28b3c5f31336004c00880150c1e24bc018802f22ce15fc4cb898f0ece250449f8c1f1982051c0a580fd19c623b4886893b070245a66a887871269338e29085ef0ac1051e0e8806b028e338c0f2516780d600c401790eca2b3162c7174fff83a216147ff4f938b8e35627c8c78711d93bb618d897a9b37145c2b14c47835a06bc3d94bf985a2093245dc0150026004445d80491262161c4cb898b12ff077c06c813a9177457c09f45f38be63e444d548558f2a186e60f888a8be70054009801100460054009801117f200d401880330cca1b8c383893b0eca250460f879516820da418e897a869716c43c9425b857a096a0f6c1f703da0c0a12dc2b307b507464bb80150022004c12d8923069625ec018803303a2266c18e836922b225fc623893712da25940128bf90eda251c49f894b16d62d1c3ef83db07ba0b7416d8235064e1d6c19686750ce606ac8b8861b09d206242618b5484b707444cd89a7006a00cc12cc6a50cc507468ac80150026004462389370ece252c3ef916707ba096449881d1131e0f6c12d8291129223dc4b68965004a23f416d916d132e075c42a87f90fda17cc25e84c30c39215600a80130022311c49b897f0ece25045f2893f168e33048ac894b0fbe459c1ee825b07b60a4412c8931117607444c788fd05b621544c5916d1b36145c34f8947185a0d2c4b280250fce201402580dd0a76192c2038267045a1f2a6cdc51722b225fc4b68965004a041c0e98d5d065a158c273822d0fea3bb41f841d183a2005400980110b06457c49548bba2b225fc00a801300220744179832901fe04244b985831299215e179851d11b1096e00a801100260964498915912fe311c49b81d10ece252c3ef916707b60b644a08c67134e186c115825b11fa094c11a864f133e18a435689350e5e3a44343893b09021bec3a84855988e07441a5897b006200cc2c48d9a84b3456400a80130022311c49b876712961f7c8b383db1282319c34e82590c360acc45d88550816195432681ed04a6189c11e82df107a215a45dc01500260044623893722ce45643b3894b0fbe0f6c16e897690ab456400a80130022311c49b876712961f7c8b383db04b2186c159869d07ba251c5fb894118ce25b4012916903121f2442a916b05be262c1298f928c3725fc00a80130022311c49b8767127e2d1c8ac834b12f63aec47c8e9122dd096600a80130022311c49b869d22b225fc3b3894b0fbe459c1ee83db127e2d1c4a38bf71282319c1a5896d12ca009414891730312130c3f68d0b10720964196832703561d6c17982f10f961004328821504ba0b6c23b847309b61fd212cc96d22e6130c0129159002a004c0088c47126e1d9c4a587df22ce0f6c14883dd03121f2445d88550d3a251c5fb82b322d60b7c4c58259081a11dc239861b22eb136c2855173a2b200540098011188e24dc3b3894b0fbe459c1ed82910d3a251c5fb917122d2102c25e847704b225da8b4c01500260044623893722ce45c434e91590ece252c3ef83dd07b6251c5fb916922d625128b8c97f002a004c0088c47126e1d9c49f8b471282307c8ac834b12f63aec47c879722df459449d516ba2da0acc8b581d7132d45b60ee8996a2d700c4019834b12f60c6c623896d12ca009468587c90fea20b442a82df04b20d3c099915503c230344c75169802a004c0088c47126e1a748ac897f0ece252c3ef916707ba24fc5a3894117ca319c4b68965004a) (ReplayFast.packedGroup 6 0xd617d8147133e026401a897712ae2d024bbc099028e267c17d8035002a004c0088c4f221217cc4cd80150026004447e90bd108a161c71740358be6266c00a801300221b8c37289a7126a1cbc0e8806d002a0d4489186ab1db21a1412482e10ea239242408e2e805f03642f9899b002a004c0088977042200bc467886b136a0c2c8b588f8805f051c4cf80d912ee026417d813306a200bc01a853a97cf1a842068bed1c7900be2f9899b0422005400980110eba145c183894d10ce00bc5b28be7130d00d62f9899b01320bec0998351028e267c00a801300221034498802f131e340c4cb91310b664482017c6af006a00bc229858109253bc62f9899b12da00945f28c6b060e0c2c3ae837f0a76103c8a64e5f86fa084c1854b9b88762d4e29085ef0ab920ae09387a78c1615ca2c8c0fd067d051e3d3898f002a004c00888fd0be6266c01a802f132e2e6c296851716a620ac49b88851282251c49f894918ce2fdc66088f7028e24ac2c881df11d224c4778855d1cbe188a778c7a722b6263a415c7a7131e2e6c28b8997002a004c00888fd013207441a18345125e24ac06c81df1056204c46988f30fb624c42fa8e17813200d4017855d0c4610c4281848f0eea12425cdc9970f4e263c2f9899b002a004c00888fd0d2a02640e88035006225145cd8343068a24bc49585511c5e08440ef85b10b0e261c21d8e171276443447685210bde37342ae4e17802a004400981d101320d144958343125e17cc4cd896d12ca009484a8f869737004400a8013128a265c3d3898f11fa02642f9899b03a225b40128937110a250449f8c67183e31ac6608b9b11da443449d8e1702660d0449782111b260e0437786f106160c0c74482ed1de1385e00a8013002224dc495910f0bea35aa5cdc0150026004449b8997006a00c429085ef19fa24c471785891c2e24aa5a9c5f313361a5404c81d1002a004c0088841185a251c3b689ab06860d14497892b01b220aa0a3c5f313360054009801111fa1a54313809903a20d141a08937125e2214881821112821b4c5c58c6b028d262e16e820f04c923a634a843b081a41120a3c82b0982101c7db814721c120ae2f9899b0422319c6358d930da60c2c183829706fe45623d3c7a70f161e9c2cb81d10aaa17cc4cd80150026004447e8099130620ac4bd8343068224dc495888512961f7c4aa83ad1bce3f841ee872b03a623a2415c9830be6266c34a89b518d625043b689ab002a004400989552246262c0e88099068a24ac445859712da25940128fe110551e9e89389830f4e25561b591288f4f0054009801111fa23b4893898312aa17cc4cd8627013207445cd897b06861e9c49b8291110a252c3ef83ad07b51e9e00a8013002223f4476912716a617cc4cd8695013207441a189370f4e262c28c88cd0b66265a871c04921d51e9e036806b006a00c401987a696a7260c4aa85f31336189c04c81d1002a004c008864b173625ec1a1912b126e0bd411788851282251c46c8c2d0a322d4c8714b9b8be6266c00a8013002226d41748b9b10c220d44d58519224944ae4c181d10be6266c313809900da01ac01a8031002a004c008803306860d0449b892b110a24fc4a5912b128a1e9e2a8831d0f4e0e82895c5f3133625b44b280250a32103c203883505ee1f2c3f685bf02b6076406b87fa92ab17cc4cd80150026004404c81d112aa25ec1a1893712da25946bb85ff0c02379c390872b126a2ce48958781127525561b582e912a944ae2f9899b110a250460f8c670d2a189c4b680251d22257c3268793070a12fc3e4512780220054009809903a200c4019912b224e25ec1a19165126e24ec8658e90a24f0054009801111fa17cc4cd912717c2364a895c011002a004c47685f3133623f434a809903a2450c497912710d231ac5f889410eda26ac1a291231256262c06c91572255450e0088015002617cc4cd9165228624ea893c0150026004447e80990be6266c0e882fb0422449c1a291231256262c06c830b22d70e0489551598be6266c4b680250982453620381471a1544f630087b2a24f17cc4cd80150026004449b8627125e23f4881912712761e143c08983134644ce1d68d8ea24f17cc4cd8015002600444e586e5226623e2880c127067d438e4a290e3126143e61c480d50615438e2bd8e2e9ddb14848804e3d84222f9c3ad8b8a9b1f1c843d84b538d3a38f4232826693bf17cc4cd8211002a004c0088f6d0ca21b4c3718629133e24d43978ed90d0a10c4115846f04ca183e28182d90ea10c56200862b0ca1051e4b2802505da0bac5a84099802a004c00880230132260c0098011002a183c497836b1b1e24dc2f9899b173625da04cceed006a00c401780150026004401990e3062a24bc0a3894d16a624c44cb89df01321434227849093bf005400980111b1e24dc4ef898b03a2449c19d894918be43e204cc1d1078a0f0c04c4b53802a004c0088d8f126e277c4c585f313361a743b6894118ce2f946358b52828f438c0098011002a00cc0188315125e363c49b85f31336277c4c587671282319c5f28c6b028e261c34e8b5396a625da0a3c9df1316005400980111b1e24dc3b3893f1982145c77681d1028e10c42b1913d01fa267c19d833d049211441e28098828f15544c58035006200bc2498591028e265c0a5914781fa))))) (q (q (q (ReplayFast.packedGroup 6 0x197c33083fd040a179481488e3142607ec064830705d235e2471c0a7014a145c29d80c901b237f22f2c661040a197c1fe80fd141e029c0528069043e27fc35185e51426109c28b853b07ea03240a689fb0092099c11586888bcb107447180ed03f715340fd85e48e8b0ff43a2879297ff2ffc0f88a271a6e353c6eacf250ac9353e5dc8a0f112a25246fd876297ff07c45138d7b0d1e2ee40448087011634dc3b1893f198215942b08eed1f0a1d642928a1b142627fc3b18d0f1a6e1ecc4a08c670a92283c51189b3013625ac1fe865104123e6c4684bb983e2289c70a8bb91a6e288c05580a9014a125424b843107fa1d9c4a0893f18ce33042ae87590f5e1c7c4ff869f0c9a1b8c6844bb983e2289c05580a50d522ee424a8a13086241dc28b8d370ab91ea65ff853683e3155405580a51baa34dc8408947127e2dac66081f10f52283c6a78a130a2e15742188def09291ea666089b3013625ac21d8cfd0aca3dfc3ac85250a461ca43d98675036e3d0c4ff41f1944607c42d887a9143e442451b4d4f8cd215546f78d4ea10315543b18dd58cd202ac052808b0d1e1a5c84e8a0e9a6f17d450f41f1943e17d45118a1f110a24fc660894117ca319c34881f113f6375431390810ca234dc8724e51836e1fe20f8ca23110a24fc660894117ca287c6ea9081110a252447b894118ce313c34886271366026c044808712d6022c3268651052a07c450d8783146e0eac5cf86ef1fc630ec39580630f9222fc59c81b7188e3944284862283e3221449f8cc11282189c4d9809b12d6148461c8eed1bda23642ae82c1020a04040f890c29bab0224043808b1426145c2ae8dd507fa14dc2e385b3146e1e0c50d51098bea26cc04d896b110a25044a48c4f183e23dc5cf879307563f8c61d86f10dde1cac7c48b54a1d7343c2a650e594064386079854ca18319443ad8306a13b125422e849699d31a841088ce91369274e3ae89d2a1232a344a18ab2a0b30cf45fc833aa04b06845cb801f01f13ede18d8317033e3eda800c3171fa30e341c780749f870c6c18b86610cc6067c2698fb7855601d27d8c5f50f5e157427484449f5f24346608f7f0aba159439487590a4614948724f7f921a330482c4ef1868e013a76fc2d5079e025439e4ea78afa1522731c4d5034601d2294c5270a513916461859f050e1ecc27281b3016205fc16087ef0ff22ce441187cb1faa058417a88d89c7717c43b18941129237b446688c311ee103c20682870f66100c30e81b30582398a0c1c5a50b3e06cc0c18ede9c5f1eac2a8865d0639385e4828865216a19423e1c6ef0f85340e79e861d0c3e14140c38b5499b7281c00c8017003624f248fce051776072c094426f8c521ba413786db06be220448f4c6599ee1e5c61ac61719e930a63d88c4b188e0adc59c4655805a00ac32a4bed8d0a1a0c2268247008d2e3603189270de52e0e32190b489170ee45a183270e3e122a495c9fb0032006c00b892a93ef0b9c19349df83ba172430f49d795ce400455449ab89122e5a4d3c3e51f85004600890c093470044848499f802230a2382c0110e09266e0088c34932f00447d7498f80223dfa4c3c0111f61023e008808e930700444fb408d80220232021c011008502460088090808b0044022497b80223a9a023c011008d25de00889d692e70044722471780221c5a37ec0110df925b60088e3a92cb004463247e580222e0a03ac01100e9013606c81df00d6397c0a08fd10fca01324aac4d3085124be2fe87ae9177131c2544845832a05d23eec29b04f1137626e909c8be7089418e43618bea1872159c62703a20264159836081332e244af809886c33d0c59c826505221f22159c2331f4619ca0e8c20f013308245a6406b84160bac1834033820e04ea017ccdb0a75009606c8be6802b049c19d4013a04a2e3a008c5f3133607444b68965002a004c0128011013200bc4b98345068224dc49788fd04221a7c3b68941127e319c4618cc10066268c31491030dca1ba449d806b128a44348aa899711da3afc4c78ded19c61ecc29086c9036e16942cf818306c101ae63385f3133619447788b8d01b6456446c40338022005400985f31336074404c802f12e60d0449788fd04220d1449b869f0eda25046358d0d0f1223e2017d15f005d00c62fe8d76805f02640e8802f12f600c48b2898312aa00540098011068624dc2f9899b11fa1a7c3b6894b0fbe1f72018c02f12f600c401990cb00d501b60248f7922ea11ca035c0150026004449d809903a200bc4bd8343126e17cc4cd88fd0d3e1db44a08c1f1aa224d4036806b006200cc18e87890741051e378803587061e52017c147005e22341be80150026004447e899705ba349a017cc4f198e219442185f31336051c1098011002a004c0178945026600d41be8e5f12760c0c886875d11da1d9c4d5912311fa263c4cb82dd03be17bc6718d27026a223c13588f71c2e21120a3c011002a004c01789450266051c4cf8035127625dc4828815108622a46279109002200540098945132e008c0ef85f313360054009801111fa0844891898f12da259401286ab22ba161c45d8987108a041402487db13be3034133826b01aa102c1598b5492ef004400a8013005e251409980351276443447688f512ee448c4c7899703be17bc88d861e92ef04cc17d83510131) (q (ReplayFast.packedGroup 6 0x317c8be872b0e5226cc04d8dfd168a077c311896f08d937f65198257144e1a443b18941183e3e526aaca1f1466095c51386910ec6252447b84bb13f6077c4a587df1282307c8be8a2f0e561ca4390871f136602ac054809b0dc61bec3a987bd0f1e216c37a892113173e543fa485b85220a5c1f046fb898612f431244bba2fa095c513872114661c7408f84bb0e3a047c50f8a3304ae289c3488763129223dc4a08c6722fa1cac3948627013625ac2c1857f141e284c5ea8cff21de0a543d6910913be3c0c3e444bb8d221d8c4a08c6b18ce189c05380a501360224043896b0116053425d80c92052397c4ff821122061b4c18584c106fe0e047ad4257946645f438e8a1f0112021c045885b0ec6251c4a58c2d0fbe095c50b86fb13160ed415b83df03be27ec4ff811f1f4612ec6fe498b84ae285c51986fb143e1c7442d876312961f7c4a48c5f1366026c4c587b3189617b42fd808510b23d2c2b9857113f603f422981df027e283c1ef83dd0092337e14782de931728cc42d87631282307c1d68f5c8df7095c50b8a1f14661c748be885b0ec6252447b8947185a26cc04d8089010e25ac04586fb141e337c4fd811f0afe284c6aa90ef074a1eb41db89df06760cfc1a0822b205227fc4c582111d820f5413250ef881a287c3b1894117ca319c4d9809b12d64604877853f0a7617243ac87b318962e2c2fd82951f4946062068a1f0ec62504633871d1366029c052809b0112021c4b5808b0192052c1a0902913fe08440698bd7062a18b43d98c4b0f9617ec3fc4d5599be27ec519871d22fa216c3b1894b0fbe251c61683b5056e27fc7d183db040a08441b48a0306820c5a66fca3304ae285c37d8a0f143e1c748be885b0ec6252c3ef894911ee317c4a08c1f0642077c4ff8049028204fc0578f95201635541da8cdea01717e48054f95943e445c7aed177141535564d9809b1eb91bee8be871f1fb228ba12bca2f146604d42aa917d0e3e216c37d86ad141e164c0998a1f0bea216c6bb8c3b14161e241da83b7026a287c2fa8763129223dc49f8cc11282319c8be871d064226cc04d896b1456095c314872517ae193c3fc86e9101a3c1480c81dd1f291bee51980ab01521d4437d86e31456095c8824d2d9aaa216c5198d891a5945f63d883ad22fa282a8bfc6270ce545f650f8089010e022c3c58ded143545ee6f98a2ea2ef1e148bb8a36a2f31b943148d510c9e0da41028316a2ef287c044808701161e243c58a2b143645ce2db8de2a2e30224043806700ca0e841e58317067245be0fe82248f4728bc3dd87a28e3b33bc38e8a07076645bc5158a2f0f6202ac054871f0e421d443a98a270d561ef238ec63b00ce01a438e916f940e287c0438089011645ac8b6c787143545ae2f88ccaa2cb0fe421546fb815602a43aa87510df61ef28afc18907b9456e064830501e6280a8acc7db05bd455629085fd19f939763718e5ca29b1ecc0db8560a2870da47485131874a1ec2895c517119944a61c291278ba21e5a892c5cf081214da891c3450ef9448635387788c83190420948e991d2446e21d910f9f5e2292886c0d906153f962758fe4978733045e151099366026c1da83b7167143ae10f831ca1cb0ed484ec72b0f6142063a28536a0c7323c8ab48ef80c623ba821c089010e022c748876706e225045058c1f0f2616f47cdc78b14353e661b887949d170e0c1ed4b6387662d8a70ac3cb186137f610890289bf70ed41db913e9bdf0c6c060896c9af7075430f4d7985220f6a6b0c0ab014a108c2484d4f8dca193a69bcc6b183e0e24745830a9a3f167c36487ae9a133e642844c598a2e380a5ffc0ab0152019c0348d8b1a3d2ee66608cfc91c7171c40fc40d0c9a15665b289590f2507ee1c08e9083e310c476c413583e2289c0fd8d7b026912ee05380a50682054a191c2eb208504d669b8ccb17fe0c8c2ac85230a4a1d743ac81fb0d1e288c3b1893f1a1e34dc5dc894118ce283c5f28947185a2fdc660813514261ecc3d782c1036e31ac04480870116281c25d902911c6137c23783fd0a9627fc064881e91c726cc04d896b16721f1c105865107fa01ac064854a864707ec3478a230ec624fc69b8bb91282283c5ff8cc10f661ebc16081b718d626cc04d8089010e25ac04590210aba2ce43fc84330646281c25d9029214e27fc3e58211015e0bb41834323936625ac084832320c512ee0fd868f14461d8c49f8d37177225045078bff17ca251c6168bf7198204d450987b3074a252462f80fd067e0cec115834113fe27ec875804904d203241ea8140826b03f405380a50a2e103481085370a7603240c6814d13f6041c0828135140e11dc25d89b3013625ac3d987af074a0b0419f8b3904561f243e7c98b13fd0be63e782f883f72ee450781f1144e2ffc3b3893f1982251c5fb8c2d12822f942aa808b03f6288c687869d1a6e238c50987af0e3e1a0c62c845a91c703f44d980a7014a026c4b58517081a157429b853b086210cc064818d202205344fd813508ee12ec344822b13fe074413341fb977207c45138767127e33040fd8d370f5e1c7c4718a130a2e39bc2ae48e39fea155404585e588b61a0a0fdc1fb146e1d9c4a08c1f015602a42d887930dc634dc3d7871f1a1107ee6b08bb903e2289c5ff80fd0ece251c616894118d62f9404480870116) (ReplayFast.packedGroup 6 0x3e5c2c282e707020c14064814d01fa218a513c0692086284a4e9c5c71b8523462fc8cb281370ddc3ca4069826a288c50f8089010e022c03489ff01361a3c4e98a2711a228cc3518a0f145e108c6b084531946113425587671282307c3c985b10b6e154450d808700ce022c034878b0c262ca42d748d193fe026c4e98a270d1e04d45118a2b140e343c609834511a1343e50f8135144636c4045858b0afa285c2fa8d0f048e35b422d8d289adb04d45118a17143e021c00f841d02563ce46aeccb51861343e2be858b026a288c6d8808701161a2422d801f004210740958b951e712ffe6ad86849457026c34783211996343c50f85ed0bea285c711857d0efa36f45c249d3826a288c34c869b146636c4507409b813628cc4e98a0b0ec62504501cc1f1f31274e50f8089010e022c3c58a1b0b6e2cda04dc9ff026a288c50f8a030afa285c5ff8a270d4e026c21883d90d05211e4e98d5c813727fc5018bff144e04d4511857d142e36c45078d6d13f601245178ca31456026c23983fd142e35b44fd8a1f07b2287c0ef813514461a9c33182051b62283c0248d0f0d0a08ac1338551108e032462f81408137287c2fa89b3013625ac45388a5183e33041d58c3b1d6a159416083a5036e281c07e87eb1b652ffe2be8bff142d362688e891697ff04d45118db1141e35b44fd8d0f143e077c21d80491366026c4b585f517fd280e09a8a23140638245174a039ada234650f89ff026a288c6d88a0f13f6012404480870116077c6c48a030686281c6c58815111a45ac73b88d11435362e6878141027e03240838e23142d36264fd8a1f03be04d45118db1141e27fc0248d0f1682255c40a900d028135b6687813514460224043808b1ba2162c8148a2f0d622d041c0895710ca1df41a28a070a9a0b9c8ad48e38c4e238a6aac1ff0449352e07985508dff1bfc3b14d35870242f44ab879498c72f946338c629a5b319c63590b69a3b0f741f082b505bd333e00e81fd12d9318e73c853693170b9c19548e98e5621de3d882bd22fd1e8e50f85f5198226cc04d896b0eba0bb41758c3b0f5e2f0c2b087cb0582394238ecdf90ec512ee1958c6304cd095e00f80f6826b04d438e8257142e333c687917d0c7601944ff84bb1c4615f443b80f706861e8c5139057145d1e8e1a187210f4628ac3c4917090ef343c7538087011601a400f812508522e146c4861110ee289a25dc257142e04d431d80ab014a01a45098a2f0976283c2c086b7218a12541fa842c8977287c09a917d11d2289c3d18a370b8e1c845158a2f0c4e1c7419082571f2e285c696871f015602a4024840d103e12ec37184730ea61d44218876f010e022c2b887870c2123a638e8321026a095c7cb8a171a5a45f438f9023141e012420684bb08e610c451788af8d561a0a25dca1f0e3a0c8409a82571f2e077c0448087114e22bc60f881b028204fc06c80fd22ee38545014257a2fa04d438f8a1f015602a412b89fb0976283c4ff898b142628bc4748a270d56362c3418751146e10c4371837291d31a8450f85f51366026c4b588e8931704d425d8a0f143e095c4fd81df0bea155438e917d1a1e1c7c31d89b3013625ac4ff80490d4228bc4c58a2708762ffe7d78811114a050431c84729317343c05580a90112021c04586ab0eaa2ffc341845b07ea007c3c4812b0a920f2c3b9833a8977155409a917d0e3e1c7425d917b0b0e18ec4dd86af1dd20d0c05f8a0b0f121e145ff87be8977287c12b89fb0bea1c7409a8089010e022c50984bb068640a405f90e91416171c6a548d59b4e187a25dca13143e095c4fd81df0aaa1c748be81350e3e18ec46a86af09762ffc51748d5810e28bc35b8d6d003e00843e7c12b20b112ee28b8a1f0bea1abc34184310aba331c47a861f0b8e1e0451b42578e3a45f409a871f068a095c5138a2f143e02ac05486ab1b161d443418a370dc610c41b98a1308bb162c82b43738bea145c2e388d484af1c7409a8345143e17d42aa917d0156029404586690f4628bc51b82571426171c6b78a0f0b1a1adc862845d0929095e3348555014e029404480870116162c6e88df302aa054c8148a0f019203f41c0843b13fe159410888d318d60c2a09aca1f1466095c51386910ec6252447b893f1982251c616917d0e561ca438e83211366026c1b98a170bea04d425d87cf0c46262c099859308c2142445c8d1d0fe9262e50f8373142e17d45198257144e1a443b1894911ee1c74190917d0e521cac4a38c2d127e330409a84bb0f9e188c4c58d1d876e30ea4c5c9b301361fe43ff880d117e436480c47cf8d22287c4d9809b12d607740ef81d70ff21fd44068d0b203219bc3e744bb8d221d8c4a488f7127e330450f89b301363f5c0ef81d713f61fe440690190876283c2c48a130a2e1714236c40f11990dce50f8a3304ae289c3488763129223dc4a08c670c4e12ec4fd81df1aaa193423684bf06e511b650f8a3304ae289c348876312961f7c25d89fb03be25046338d55171234744a48c5f22fa1cac39489b3013625ac23685fb0f5a02143fa83df07ba216468582df031634d2236ca1f1466095c51386910ec6252c3ef84bb13f6077c4a08c671aaa2e2468e8c1f22fa1cac39489b3013625ac236898b1a1511b612b8a270c4e287c51986910ec625046338d550c9a12ec4fd894911ee))) (q (q (ReplayFast.packedGroup 6 0x46ce2d88548a363115c02351af87020f72723c4591c8e0f0c1e28a16a35b34ac34451ab8d1a1cc4399801893df38142bd84f113dd46a61638752a34f0ebc16e826a9fb707647ed51a5824a15e28d1c9a30679468606781d0a33f1cc439989a2854b1d543a682a505c146766168bf704d211d416c85030ea920e641c87eca3371c5c3a8519988ae116400b8046929b006c00b80191299044e0578112983b0dc48198c1d111545d6239917508ed25b64b680f900de08928cbcc1f1cd94656024876d18c204f25d1c0491745464e342824900054646277845aa31f164c2a6513f84423edc33251158e4e44fa82ad11520a944b628b912d0ec5382e2fa85c719ee1e5c3b3894911ee36666cc8c3a907716f42d1425b8a3216cc67c423d9c463a9c0cf84d300e9085e1c0825b07b60c0c7058253047a20ec10b509b876619b43d84e11870222344ab909b07ba2d04679829118520624708518d87b631cc181518b868a013a791c57d0ae1369e2d9840d1e46369a8c4c29d04f9461e1248338985726d43138c2a9e271a147898688a30b025c757868d0d0a1aa422d5183848e1b021cac6a900050e4e1ca839300e9460624d8b54a2fb0c5c6cb831ca2f717f47015177887635c2675c7b1189633aa6bcc2971af10ebe14983aea2e30bc41168b2ca2db45b45338699161545b6348869f14d1398e589869f14e101960328e629de301947784fb780ca3eda800c06520013f0e0328fc280230194008499f80ca267a382c0650e09266e032899a932f01944cb498780ca261a00cc0650031005e03280168037019400d497380ca25ca38bc0650e2d391e0328e468dfb019437e4cb980ca32e24b2c06512c91f9603287e496f701945bd407580ca01d28b2c517223344643b34b4b8d3208d45a58764a2b71a441098b89052e0c0a8a3c6ad0e621144343511d98722bf2884c6270d221932877c9e913da278486cc6f90dc1430e03285dd0bb201d285ec19b2199410e1a080f32085353e3148d4ea16f0aa418e4c5b80ca006c62d50b389f613fc69850a18f8e1f241758f2c903f1b9440f509f80ca25cc38d507d952e08d45804fd180ca3f42821d0cd06360a9c80fc1a307410c7e15582a9063d403673b861b1f313fee30e896f1a113f2e2e38de29aaf019400d8d569abf019419e86891abe1a127e4c5731f7f03040944e1f9c3e1b4a7cdc4390a0a11d27cbc2350d2a189c10886511202242c5a3884910d60c9c13283d106053e56169824a9ebb0ecc3db4279859a09e27aac06508463fec32f866313ce135415480749e8708d434d86749bff37fc2b24f0389ea0fe42544ee9824a0cfa769c01f025538ee34885b30a3238ea6c8c1c31b213b0635286849d4316f43c94e9f8d521a1273cc721150920ee41d88369ca3168c2cf81b5226938f63148b329c2b048c046404f80ca013a704c61b185d0cbe1dc82ef065d37f605f8a749bf30a641704db3881a36ca6f9c2490d0937be27d8a0e9bbb10ec6e8c721198936f644987b30f5e167c16084e519d536d63148e9e9b671a4c6624db194ea0bbc5394da78bde18726cecaaf0422296a6c8c0c502e9362e1d390329347019400b89a29adb1a545364d67904a2b4c2de8af0969f146c1058b4e96e7077c8738d008883145c6b8875f088210fc3d08b729ac3019400c801b002e24ea6afc1c916f534ae169898f80ca263a245c2ef0915207e349881e91c71a4c4714c4d8d4e3132694c6c51d411cee3748ddc8e7301940c980748bcf1ce404b873a8bc7178c03885e6903f189c40f4d258d4238f2687c6a11f95074601581d099df00fc8614ca385f602fa63ec03d1e8531367dd8fc8984726747aa4b298e1241f24afc69512bd28de1f68ed28faf18bc3eb4a338d2a407a26ec0a309b928be01f909e94570f9c85941f9851607e2513c2cb1f7d288e27a91648fbb07fc3ee4a1f818a4282491c0650032005c00d89228007000c50bc065002e006c00c89769427039c0634a0f80ca31f24c7c019131d282e2e38a0798461db24ffcadf1fa62bba09ac81b119d02ae1a2888881530da4064831881172ecc3a84089902a210c09f8c4d04cd019e1c08d9c80cb01945198a2f00ce02a4055813514461ac43a8871f22f9021e2db8c2e80cb287c6778a370ec201945178067015602a4044808701161ef43a98d670e3e1d046f6916c93f7075c69249b3a0a63c024b5c5f10b6e187244fcbe51ab1218e08f834106790d962bc80a7874a2ff2052c01d01ed019e09a8a230dc61c1c033406992da37bc00e905880cf28dc032c0a712ae313c6da80a712ae331c40a88c9143e02940348a130b8e1e3c033806510c6281c1a1889f142e145c29c80c906320e8450f8365228e30c244fca07068627fc09a8a23143e019c03285551c363e5c50781df0092050409f8d5f01fa0e841b28c3090c7287c053895d0fbe307c04480870116218c50b916b0766286c3c58a0b05de0dc47f08d911f81218e6688a1e814b02940348a13143e171c3d1c8c912ae1e4a052c0a512ae029e0348d2b1425029605f8a0b011602240439029198e02940348a13143e171c50b8d590a2e04d44d9896b0f163af43c98373134e25444ad87a3106a23dc44f8360814b02fc505808b0112021c81480691426029406c91571f3502962aa8865144e28cc0458089010e40a405380a513f6) (ReplayFast.packedGroup 6 0x1d8c4a08c1f0f2e2c2487f8a54a4571e0c1d28bfd07fa029c268922b085e12242d8868f24c61adc3579260a4c715c42d8868f24be0e94910868f0d5a0e948f7925d074a1d944a08c1f0f2e1ec471c86e523d149865929225074a4976710925ca4bf2b7c577912b164d49763c98957120a19348f5525b983e1e4c59240a78f0e029a10bcfd10639029e3c580a683db07b410b52599c4615f406085749c4f2b1c5358b1515d2389c52751f19b1e2ac4174837720de026a61bd1ef0eca25044a3887b16d61ec473c8e25212230dc8f850919562424452d52518e7a285a798cf312421492626383f7084d3cc6798894110f62a1c9068ab4a487047c09280430b2a0fd42b851ff9b2216ba8f2cab719462a224ebca9313ae2982156c0ed01d60e741568074a3b72bac78d8566859b3ed452a40a7814e0b32820c0e9018d389e21d9044859b41041e580971a4647fc16382cd05a20b541e391e50cb60e942d7878323f2389c2a6841d084a490c047816f00ea0ab41b491da92e332dc4b851dba47a2c8c5928ab51aee31945825041812a348c90e4e27878e47948ff83a50796025c16a82d11a4616bc0ab91f92082007c062833d24a249243468e27172a4852713c65b07fa1a3c92b831d06d248c421386b31646476c3b6875d2406389c4a05257a3de1d944a08c4f10f61ec473c8c79130227245048e11157131e61748c78a4a3196c34785790ae611f43ba8427085648c4352831d150e02fc5538ab9156e2ab41c08a0aa0830f2c04b8d230b5e47e416682d105aa196c1fe808f02ea0fd420c81950d1a0c748209215074a47bc9288ab916422b7c5778b1b15160ba492b525187960b3416a863b074a1a3c92852578c5e459292ac14d06660552820c68d078e18ec1d28579023e4854820525399462ad2820c68f24a62ae456f8b2714aa2a2c1749040a4a747bc928c7631282251c6278c6b17ee2dac83d87b11cf243bc7088bc197822602877c03f21de1f5c4f251e58f16479235cc7bd0ea61ae28f2c78323c9493e6ce8a74a48f491c2d74e799cf22a0a6eecb11163e2c9c5658aed16321b946ee524d88763312925c6090036005c4bd524988fa4912923d1f90a99479684483cb014e4792920c6ad2491422604a9088a3cb479404b809305a2348c2d791f90a9a49049235249a48a1a32923c48923f20f1c92186c2a48b0fd422d52439c46162c3ba833d018a04aa883c0bf15662abc55c8ab714b629d43729106a483479404991f90a9a0b1c16a8097247948fe5908721163548f691d87530ede1ef2917ce33163a2ad4587922f1a9d48ee24384cb0a2147963c591e4a42f01444c1848912f547968f29217246b07141e55217a3ca0e7c71f85aea3f3030c90b51e5a3ca47e41e38783246a122491b52399c661e5291bc7bf18ea484a91ad22b05a20b54919c68d0d7947e68f28093073e0e9435b89db2451479691582d105aa1a3435d922b05a20b5434683a523ca1a3c1fe878323de1d944a08c6718d61ec48f491f915722a2c4da8a7093b70144217801f13b5479616a8783058e024c1cf91ff074a47940388073246248a40ba80c30be547963c1842f090e4792918c07100e60e82915c47d07ea01428ffc78b23fd48661c08a80a3ff47fc8448019059a283c90c865b0405486e2b4845aa11307340e29088a4331e1c049921b23fe0074691922b0912029c90c85aea45f2d94916c9591f3148ae8ff8d230126008400e83a5085201c40ba922997fa16ba913c9051a9d486e3c5921aa44b38cc59252239b1e2c3290fcb171b1e2c7290dd1ff243e196c90d87871a4548868ef87b2a43f0084216839f243a01c400e8175014e16ba90dd21b243b07340e285aea437006450782cd040548662a69217832605d290ac6b1242702fc55a5211817e2ae278acf151e45483e05f8ab11b1e2aca859c097012a00743c38247040642cc13e806f02ea16bc27a84f91a6148361748c36805f00bc3b140fb82a2054c0cc80fa8ce718bc339520b95b6145c575507da0fa2992904d1db017e480e5548517154d460e01084272306480a903c021003a16bc0ba8071084e4816244847d0ae1480e101807304f948067328b1aa3ff1e2c8fec09723f702541e551d3a3a62b528fcce2123e547de5868ae516162b0c8fac43b0fad47ce3288d29150a084453551f19642363c58d51ef963e363c58c51ed92961f7c8f68d8f23c21eca8f6cb03204e293a8f5d1e90f61403e8078b1ea3d32c343908b0aa3cf0b848f2c7bd0ea537465928e33162e2c745878aeb1e3637427cbc2e71f2d478e57785f5161147568ea8ae4a3c32c042fa8ae6a3bf2bac2fa8b04a1b72bac58b8b1d1e361c8486d51dd962e399458e4f1b9e362c5a710ce21161a18bc58551db964a2b6c5918b050b8e23328eccaed0bea2c1a8ebc5c7160947562fa8afea3a7171c57f51d18c522f5a8e7c7df1215473633f8202a397132c21351c98bba388a8e3c69122fe2f6c3b251c583aa187c0dc813ea38708cc3918672969f2e2c7f4853f169e14da423c8d310de211a8e0c753058637e2262cd590a6e14645704415882a124426283faa37f0bdc41a51b387fa46ca8dec1230af13e862bf90e09deb03cc7d0415b82b63bd26bac40d1ae946ee3548f549dd3005c1248ee8a3730cdc3465069a0d20d728dbc81d02c146d62a789e701ed)) (q (ReplayFast.packedGroup 6 0x1a3c90b8203040a48ba1cfc071073e1b0c23e86bb07fa1a3c2d78d9116460cfc9204ee9a4260e7c22f86c30d76450c77480c3254f16bc2f692a59aee2ad2774c47d0d1a0ff43478977048e4a942f68ee916454a961fe868f240a2c8c951d1df1dd13a8e7518ab4a2871aec361847d085a4a8400e9142a54301cc11292310639450e346922512ee07f418e8b2322862c92243c787090d4a7e1d98a8ca53b0ee45a54e25a3f20c726d8ce251b614a6e5589299a3c235da94bcae916064a2c61d44878f06121a94ac3b915214a4688387b89307092419f42438c12182c2ba89e31346090c4bd4487890e029c34789830d5a4a42949c763005e250428b8c6715ca2bbc6948ae8a52317b41fe928d0ec6250463387b30f5e4a2c88287211a522c6a8f6cddd1c421d8c4a08947189e319c5fb907b0f661ebc8f48bd70c9a00ac14a923f1a5227a45598ae9162a2c0c7f18b9f1e01260e34783fd0bda1afc4c18ee923572adc70e8aa09dd31d8c4a087b318ce3ba4883cab907722a8a774d107077247b24c1c0511306151477485930f9e0d04930833903fa270a774c6090c1615ac774833f1caa01124c1c5a70a9a46ac3e790e101da27cc72a8982a35718243058ee912f6091c72a856f235539f60aa89c71cfa0542943cab916362c8455192838e422d0a8f6d1ed155d441e8838a98a4831d8c4a0893f18ce2d1c94192411572122c5515283955e122c54c5241a20e122c8f6cdb51565441e54e8eb31d3144161d68aae97670eb455844878d1e4a0c2438bb30d5a365e94489d78eca251c49f8b6b168e424474d83ad23c2275c61d8d8f16052ece2439283085201440388073099613449188feb0b5e1a3c1fe91070d7e365c2a2831d040a08940fe801d02ea025492091051765365e88392470a9a024c6cb91e7062e2ecc1029105875a4a2c55b91d1155d121e941868f0f7a029c9438489090e1ab494687cf23da16c422f854721861d8c8828941183e49dc93cc3ad157147b694687bd24f2153487080f501da1d8c8f6928f95722c6c8998b20a3db0ff49478d23012a13e40958753067e0b6411591eca51f16bc9238d91012a024c19f874104561d4c16c91eca51b2adc8f7c3ad23dd47b64a0894723da319c5b5928b1a521fa4585528b875a2aca93cc3fd085a0e7c03885af1b220cfc115927916262c6c5938b210e42471a943c0a71fd610a435f807100e6132c26885af1b220cfc33e824923cd4a0e05392051fd610a4028807109a248c42d78d910ae61514941857f250d4a2655b8aa1077247ba943d107250b0d3c18c5283a40a3fac21486bf00e213442d78d910af219fc19f528184222a2a7a3cab915460e9c7a3527f963e1f54535527b812a348a93cd27b24f249f65888ad515ca474c895527b963e38e456c8a0b160549e63728d29245b2d944a3922d0ec62ada93bd22b0f2e378c71c40a78f16029a93acb170e422c72939c23514d948de79192370ae949c635886b7085149963268b6512b22c946f18b1ca4872ba42fa8b02a46f18244d14d739b1e1bac4d5c7271845029e3c380a6926f2ab45468a5b14ea2a945588aa9147e08d42fa8d72879f15044d542c787562aa2053c0a70b4e0b1a199cadf0a2e2bba163c2c70cb6029c1fe8333003e0fd420c841d0f0624dc1e786a7242616c41d281a1078e0d0c904831b06d2032487fd0ff0f2e2c9287fc957119214fc76fd0ff15b10f3e3c1865b09a217ac36085b107fa1a3c9218579039248dc76f83cf141e1a3291bc3fd0b6248dc921d26d23c948de1d28579066e1ec438f868ca41f490c2bc45eb834217aa904c31d062e0d0407c49378666029c3c182c7083a196c26886a5074a24da87fcd8f15ad24de2f5920f034306849324333858e029c90485410bb649c491b8332879f02541e74333878e151c32d868f2426430c18d85a9063a0cc419980c7053a080c87f8936a4e3029c90482c70cb61a3c35286b1078e151c1d291ef241e43fe2ed85b1074a410c18e836921fd49be5548107147d4826163865b014e13443478b971356414423e86b30f064822936c0bf24d72a9c90188cca413134490481a10bd548262b884d107fa4822934caa7194629e2933ca871b8e2ad2904c5eb241249960d1831ca4c30d0418d42c78f0e0b1a92ec1c9038a031c0464f4795722a8c58d8b271e8e29c2915cc2f155d47ee2b8848909a210bc2a08570858f029c2d382c6a3530b548d442c7814e48ac2ed85410b620e941fe868f23f60b1c35b86af24aa0f1c919c7bf18e90b1e8fd82c7014e1344832922b0a82176c2d883fd0852008492e83cb078e1efc04a877b0e7a0cc4919525d8d1e1aac5fc83a507960f1c0e48b9524ab02fc5598aaf15721b9492e51fb814e48ac2ed85b10d1e496c91591fb090e029c34785db2186151c1d287bd220947ee053922b0bb60b1c861854724aa47ec91d5255874a1a3c3de86c3220b2ecc3a982a105460c743e7c0bf15662abc55c8ab7249e1ae63729104858f029c2689065245617742a085710bb6151c04b809305aa0b44163923b24c2007c01084170d1a1ae41e381e50d7a1d4c020877124aa1f3a930c0a72456025c91d84d10a82176c2d8842924c21adc91bd237078d498634782c705aa1ef493043cf812e0f3a931d2250f26255c482864d161d49863a9925b964632ac912925aa1ff) (ReplayFast.packedGroup 6 0x15ca280c07124620e7c18e831701860d0c28085aea3572c2c53489b515054696481864ca28719ec56b504390722bba7a3cadb12ef475c592467ba2862c6a1cfc31d062e0d1c07c41178f060e7c7a386a516460e7c7a381170d522e5c2a383cf0cb6029c2d8868f234a430c35285b10d1e410c18e82a3053a169c2b985710cfe19ec22c82d7235625dc0918a16a0870b0c78c4f47822e16c41cf865b0d1e481c3598b970a8e3d1c55b8b19160e29bc5938c2f1aee255c4ae88710fbe365c73b88289e8f16c48d285b1063a0da43b289411296307c3ef879715722c247a390431fc2295278ccf191571481e08b839f0d82134432d84230bd717ac90951a58eca250460f89ab24213dae9358e539ed61d8a6cbc2351c6926ae3cb837119e629d2489c371070229d2161c91304fb30bc55a41178f060e7c3478787022e1acc352827d05864a241fe8d9723ce3e848d28ab116362c5454d8ac514d22c04526876307720bbc4a08947127e307c43d8bf7168e414c7298f7916860f0462585071355479e05f92b4a34b14543908763128e2dac877cde7212142ce0838ecc858709f41cf81170d4a1acc3c382c3251249242138071099601cc85985ed0b5e36442bc842b09fa025c8f350b38b52399428acab314d64a7454e42c38d1e1e1c1cf81170d4a09f435992490586117c3b2894716d6424428083ad0b5e055c92b445f956e2c7c5378b1915ba2a8457682ef128618bc28b8fe685870e7c08b86b304fa117c21392490cb648c428a427d873e045c35286b308be1e1c32d80a707fa1a3c85990ef04fa02fc55b8ab3154a296c55c8aad156229d439087670f5e25044a385ed183e2fdc7a68a3f1ef21854679427d873e1e1c08b86a5251a1a3c3c3839f022e1acc35290b3014e196c22f90ef1f421d8c352894712962dac3ef9185238209f45588b1b1cee293213ec65b0d1e1c843eb87e90f5e10c411585ed0ae215e48d28545008646ac101827d059e025c161923ca3832c048998aaca30b2acc5908b031cee293a877c42721de17b4304842b230a463e05f8ab31cca2ac28c2c07123060d042ca92310aea049490451839e6601a2877c42700e2492490385af1b2215e419f842b012e0932859c39f022e1a9461bc787252e0b1c390929a97b71c845ed8cba93070eb4552493796422ba45818f9315b116ae3d787b305c74a2c3908bb2822f117c3c3839f022e4a9c2d582e28e8313ec21545ada45e1ec22d5c65b24263e841a78e9b0bda0c6c2a28fc885c70b8c213865b2462492459185152562484228ace9b0bda38942d745018bda3a6a171cb230d5249d43478763128e2dac8488b43153d045e22f8787073e045c17186c10cb6029c2808125008642cc69192511d5e3ab42b7856d248e481a280c983130e0cfa171c6a90e824812156cab30fd22ac2140c5ed0b5d045e1cf80a70cb61e1c22f8937186e1094360851505020ab485980912482045c8c742ad9a46184c92885af04924614062c0c500850a0672a898305c649441408091067e0ab433f867d018e16b42d58500986f0ff4509c68f255124de1cf842325551d062f691dc88bf024c1cf845f0d4a1e1c04a8d231e621acc2158c010d1e196c8c190ef04a21d0461b923b23ce1ef43a991c10546080c8be808d017e284c49b4c37812609440ab8173011a080c8c4917d186e4a241d692b58eca2f6c84852b395662ab45588e07155143be04986a5012a348c79880a7067e0934100822b0e821acc0d3863b07fa1a3c91d91e705064a343b68947189e2fdc5b5907b21de4a5c16387e9222a267458d8ac5160247848165183884e132c8c151cd95722ab42e38aa6a307024c03980950e82479a798c1cb230511f62fa8a9288bf0e7c053878708fa108c36080951a461094049873d0cb61a3c171845f254e182c2d78cd502ae05cc0e18075011a15e42b9867f0a8a46ac05f929f1e61117e04a845f08b619fc880445f812634c422f828102e6048415680c6a307070c2d7447da3060254691865b08fa1b04213809300e609f4953860b0b5e05cc0e1808d239a15e2953d1df1d45460e04a8d230126196c23e9183011a05cc953447d891211f4955860b0ae10b1e6f382c715594ac605f8aad14ea2a3475183810766319294ec2ef25394abe1d692ad955a17d455452ab964648841d68ab9155a2a9c7058aa8977f2efc4bc52a996461d8c4a08be5164a2bac5828f9315b54a8e1778d70a5433b9c50e483995c6171c567439f8f060e7a10ac839042949ee017818d1199496e1778aa09d5b285c75689769bbf0bbc6ef52418182010a917ca9f07722ad290bc34f13850e7e3c3839ea287171c5804ee9955e2d0c54c45a99562387454d4487a44a2c8c92d87631282319c592864d23a50e7e24380a7073e484a216c4f91a450e7e1cf86c308fa122435d83fd0d1e16a42d3854d21c203b4216845f0cfa13fc19f83390e7a010c1888eae885b247c21645a9873e1b0c23e84890d760ff434792051dd2151c2d491430e3e477c3d751ab8436080c14e831ca2872c8c3469143138e031c19a92a2a2872c8c22f92a29dd30ff4347854d21c203d4076842d08be19f419f8d91025649ec2d7445f9a6225da216d24123b246aa1cfd2130d763ba433e842d08be1b0c23e8489073e13fc39e8093059e184c2ba9143003a03049505143964a)))) (q (q (ReplayFast.packedGroup 6 0x16c48779213073e0da4852834304560c6c06490ff24ea49e45d9928b04fa36fc33950efa50e09f493a8957122243ba867c7830f0e045c3c583cf0cb6117c0b5868f07fa16c47b5801f07ea15c488d90cf251d44ae59092791b1d446e4ab8c4f2575433e2d889ab1b92068418e927d01f13dae92f8f6b25193cc60c58d0a9bbb297c11a8a909ba333cc5424bdb963e44ac56c4117822e05ac2ed845f09a20ff43478bdb1e62419479187870f16014420b8dd097b7045c0b585db0a8e117c26885b107fa1a3c358927120ca008479187870f162f6c4e18343240d2f6e16385ab0f5a495208bc16b0a82117c26881171e6241942b8411782d6176c2d883fd0d1e3cc43c3878b022e105c6ee8bdb0ec625044a38c1f16d61e4c8fb86ef0dca490c8f64f31883a446a712c6a70d5e10ba6ffc6b10d6e10ba4edcda1087637fa3bacaa514ba2b146cb8a8e8d874a2430f45a79aee2ab222fc5a702d7029c88d801f00420fdc1fa845f0f0e1e0c36185af0f1605ac3ba8e2513b61abc90285e72426477c0ba809323cd276e4ed809501263cc439e90cf0d7938961fa83f7003e196c35392130bce38940498f311802477c8f3477582d60fdc010878b003e0fd420e84170ee905d60ba91f9108a01bc2f947758d7a1dd404a80931e621cf4867d26d22811dd62d791f9108a491c3ba922c82d70fdc010878b0b5e007c1fa86b10d6e1aac86789db085e024c0b58f3100e609346008225067e48c41cf923ca19f1aac1fb80210f16007c1fa8f23219e024c798824d067e481a8c1c58b21c1433e35586b10b5e05d48fc884500de17cc86746c38f161b0c2f6911b0f0e117c010801f014e482404b8093242a184c8c192370d5e477291bc42f00e601c41129231073e484a8c1c65b0d4e484c75183432305284e7108a12a42b48242f683f5083a105c35e92bd1d3548262f6926b246e4aa48f3c68f242a008400f91e724121abc12690a5242548261fe8b25244a10bc909807100e6089490483690f2a255c48288c9126e3a6458752a98c12182c00d521580421a9c12691e7214a485291bc3f50042007c20e8417246e1efc93586bd22823bf44f9926d9862484a91bc60b0afa48da935c4ff0e7948b618c9212a41f49ac58151e787ea00848a091dc94272414488864d23ed1f3e3e78e9915091f3e74c8f6d14d51b0e3c3845f0f1617b435585aa890f1ebc39092a688bf446c1fe868f245a1e1c3c1845f0d86106420b9205090d1b0e36183f70f061e2c2d7801f07ea0ff432d841d142615e47988e252425117e88d922d0f061e1c3c580a707fa1a3c22f86b3240a275a22fc3f70f0600843c3878b0b5e007c1fa83fd0d1e117c3e78f311802275e4eb8ab723b235da4ebc7631e322504633929725521ecc6da91d48f9f05d403782251c4a1f3a22fc3f70f0600843c3878b0b5e0fd400f868f0cb6107435291e71c4a024c798824d18020cfc4eb845e9c4b211471251e787ea00841fe80bf156e47348f3920f24d94aa68828db524f148b63c1878b22360ff43478787245a4aa42f692b8a5531e1c2f683f507fa1a3c20e91dd25521824305801b256a4af61248d5b0d1948b63c58787257a1a3c1fe8bfd220a49e494586290dca48b432652bd8bda1a942d552bb8ec64a3295ccb25244a2c8c3b1894118ce307c3ca87b31c723a6488252b794f2084452f52b59f2e1eca959c3b315414ac66658a98a557145c67e52a799962a7294ec2e10ea54a0613b8202a4af4a045384487890e495a949c3b31535380e3908e02a513077c526511b8f160142713ca2913d22b1c58a89a1149e29ac88d8e26a3d72a641d991eaa4fb0c740a4831697b72c9c58d8aef16422b343b1862f17b549ae2e38ad8890f2c8c24387630c5225045f28936a4c734a44818d50a4af49f4589525195ce2ba468a8a92a4932b5c56c8d1515213e5e1d98a9e92ef2c449498ad480a31e0c02840f7955e296c5588f97151901461e78117014e014407b86ab24261abc7f5842900e2134435592490eea25da924c54d01da1e1c12191d70c1618244bd85ed24a209148528ea289133cc409542438f7e31d495340f7822e01441e780a709121adc9388feb00e2134412180f70afa433a07bc54d219e475c30485ed085615d492c80f7023e3a6a91ec0bf24772ab4917ca8d19a22aa2867c787017e4aca5ecc09717b1090e35b927109a201cc0388feb2462090c2a287750631090e867854d01da48bc8eb860b0c1210ac2ba81290686090a917c787245e31d4903522f8f0e1dc418b916f214a481e16392971d361c848f04489879e122435e4977a4621efc18c85450ef51226909811709121efc63a878724ea0b1c74d85ed240901464bb8117079e014435b921292ef045c1e780510d5e1adc244868f07fa25da8ffca99077247aa4bbc7bf18ea1e1c710928715b625dc93144f7a2de48c418b43cf8f06045c35386b109ee0f3c90a87bf18ea41463c38a23a4ea288c5cbcccd1519288e93a8de68a03295c6bf8a7289ef13dc90a811689ef140408b86b10cb62e5c27b878723fe1ad4353854d21c203d451191d70c1618247df842b0ae9288e35886a720a113de08b86b10d4e1ad42808a230f0e348c27b8f2320a147fe2a287750635414693a82c6972f0d0c18d85452465140608b865b20a2485435a9249172e196c28051d7a3fe) (q (ReplayFast.packedGroup 6 0xfbe894916681a30ae458a8243161a388435f87830d1e1d8c4a08b2114d61a3c06885ed160617d457483ef12961f7c535868f0af6152c54e8f4d0f1646122a5c93f168e251c5b582350cea0cb421880fd0aed0fbe3c5928a81a3319c56c842f128e2dac4748a33183e165c89480d107dd10be20786ef0c990fbe6258c1f225226844f48a290f922ce42fd8b0281a32b644d089e914521eb433880d12146103c2e78bda8573090c34782b914d22c2c1f788990a9610ba44cc68f1955152e4ce89e5144a319c60f8d4f1a52378c6a8820f097e063c221cd0b0f5e37ec3d943ef9616388434785970ec625041f7842f8f062c6a1f7c6e5133a28946338c1f1236353c6948de31aa20a4c10484bf031e1fc40318851116e0fbc5bf86db0e4e0dc413943ef89c6447a15cc42f04861afc34787210a960ae43d7878313fa25d453887631282251c6338c1f16d6353c6948de31aa21f5c4748d8f052612fc0c790a28573388423082b886ab319c60f917885731e0c3b28d8f128e2dac3eb89410e42471c117823504661ebc17d8597104e06ec273891b183e00f451787f9109a22841f788d906aa0ae403082731edd0fbe273855707de110a413cde70f1628221aac35306aa354493c42b99166213415c454b8f06090c5338721085e388435f868f0b2e209c3b287af128e2dac2a591d4904f0bec2308ad51626278451089990e4238843b287af1282251c5f28b6b0fae470c4a18ff11b1e139c51781bb11323f3c3fc88d9114225dc4138cef06aa282c61f497795aa2c4c00680b3088615546a489770b9e104a5bcc37f07b910be3c1842e8573209c00684a30daa1b7437482b888232274208454b8f5e19c421885ed227d03463b2894716d625045f287af0ce23fc43d884e70376034461f45358422353a217c2431c421a3c2cb842f0eda25044a38c6712362dac29a8a3516362c4c590927914e2480491f8a8b0fd21f5c92b8353076a1cec88184e7145e1944373884d11660f9415c84a316f114d634782430eda251c5b5894118d6307c633842f1c421afc29a8d17145227a44d08b0d162a2a145358dd123e623a41db90a922720e0410885b107fa0c2c064818d0a961f242bd8b391fc62ba268bc5350d1e090c3b6894716d6250460f86bf1a2e1c843eb87af086217b489f91418f160b1a89fc57b0ae114d634782430eda25046358c1f18ce14d468b87211bce090c347876d1282307c6338c6b0a6a10bc3c59105249e353a29ace21161a2a145358ad91ba247cc1c082110a6a0c2a68bca831a2e2c2a856c0fd027d3646390867392ae2444856867288970494225804684871e2c1218ab70f0e47ba28ac7870f164a3222fcb170fd22c72156c073227d090e121878724ea1e2c140cde71569090e8a087830f161e1c053868f0d66145414086650e161c5c70082428503088410f878b0f0e090c8618e010aa201d418890591b22490425382810b55090e15687830f161e1c3b18da105c625044a3894b17ca307c5fb87df1dbe16ac625845f16362c541b88f9922521bb412183dc88bf312c390872b08be28a44f489a1164238e456385551f3230bc8948d790b8e0f7462381f29b432ac43908ab2855b379c3c5878715622acc52d8aa51ac61ebc4a385ed16d60ab43eb8da1045610c455488630b2a15c228ac515250d45063c1878b0f0e1a3c909842f0d66450493c4b7596ea34328fcc0ed0aa134ce6f38a748e070bbc63c8d33036202dc11c46598cb21c0c7db51f18c6219c25b3cc6b183e026c5c786e316cd380607a8e00a3cf1ffc45f91e6835f06e40d751ed86ee0ba41ad41af835e04fa8f3c47308ea12e4285493383b22d5228ac7631282251c6278c1f16d642448f38515162a2a6c17783b906e241bc3ca45158a2a250c39087d70fd2363c4be8a05151e368421c8435077a2a4c63e82f71266147405a80bb1bba465477a8a3c814f195c05351e794d229ac9418a58a283450453a8e791bcd45063b19141017e251c5b58941183e313c4c08a09154a2ac452d8ab3055a1c848f887d70f5e368421884e7086a17b40dd8aa918fa0bb42bc893301fa047c05a9195147d45063b28941128e313c60f8b6b212245045428a8314e6250c52b5141a3ce450458a51e78a2a45061d691f0a237246c36a50ff983e2d02867d0cf159943be73a8cf2a19f2aec2e38ac0a0ab0f141e180189ed708d44a182e716da2cb2712c7b323c2363c9214e01a18615426ffc5b1140d316e00b8c5a9b7f15242a880f30b2535ce39587f493af1c8470045eb886a31f22a0ca651606250c54b442f8eda313c217445f8f66312c3d88d8f0e5628a44f489a116422b1c57491290876181482a87f51a160e0c6bc8e90885f1ec473c842f1b1e28944f2899d1c222c6a217ca2913d226847088b208487311c6b9416b854e0e8a028c16b09a2117c05380510d4e1aac71290650a82176c791878b0486484a028c783014e117c0b583fd0d1e1e1c3c5805107ea10bc8fd89d6885f1a9420e865b09a217aa08bd2790f61029e3c1811702d61344053842f1bfe0ff4347878b0f0e16c49128e2124ea1ec49329104885f1a3c1fe80a7022e05ac2d884d108be10bc902878b0f0e3daa1e7c3811511029e3c180a6873f17d456740a7a19e05ac26881171bfe1e2c1e7801f0cb6029c1fe8787073e0684909439f8d1e) (ReplayFast.packedGroup 6 0x3dfe09290589cfb2abc5408ad515fe40f45254e27a0ce14da6d9caaf19462a02156c34b055a2c5a65dcfe719751c0e1d38702855b0d2c156921294472ae456f86739612295454584a7a4f23ed2156c34b20a219cc06883431446029c70082ad218601d475391f90a92162c1d08317043e416402184a70911288e068834b1445321e12690a494471e1c3478b25190e2c3a339c67306962c92339c7870696288c1a5878724ea03441a1868f156a2c744d289ed145a2b6c3398b0494270d0c5094d3ba482270a670c2a105460c7265fc017257132561028d3a990f0d0c6ed8b1c86971e1c1a54c5995c629845498a451cee31446cb48db81e60d1c2c58e7c8edf3ca448747499a42041c90088da8daf103436b44b3881a0c6418b80c9040a32521bac1fd00890d2e06886b10d6e1a3c710834b0ede1d240288375156229a45858b01162a2b1458d86e506e233a47cc92631506257420687df15ae39dc5978a4c86eb4a3c1a5874900a203443b786b11c421adc34784b30a9216c41ba49db83be05021bac3750a1747fc94b43759e4610c493b895712ba24443ef87d7230a2b1c7a6850a86970344358868f197e0d2c5588a6916162c0458a8b1b0dca4a642be837515060ddc108809b2172255a1bacc87201a29321a5ccbf01a21ac435b868f06962ae459089ad13ea28d45668b1314e22c2491f8c5923c62bbc948843b1dfa3dfc4ed8a5510c2229407e80490f7211cc60683a519c2102c6188375151531662be8b851e4603f421887d7122e1e847668aa318ea02fa1a5c68f01a21adc3588cbf1b6638841a58c59249a2acc4d089e914522ba458185f51966406405f918315d217d421d8a6b145227a44d08a4f1c4e3ebc2058951136630ea926c68f01a21adc3588cbf1b6638841a591ff8e420b1a6edc355121e1fa46c7822b074a42921a5c57d1e4610c41a58ab3017e31d42858ac686971b9439087d7198a243c1fe8c1f06963a9a6d9cb0d155e47fc05f8c750afa47547324cbf81a21ac435b868f197e2c2c5808b1515ae2b1458d86e5081a3f2c4818e98997f12cc8954a139fbe01a2259c0d10d621adc96d8e210d1e284c74e8957120a244465f854b1ae64b5c2598ab3145238e4581928b03dd35ce58691051b1d19ce3398cfb0dd633ec3768d731cc934a61028d4e8daf01241dc8dda8967103437287211a5236cc480890916ca00fc2188439086a243448c88ad12b215c43f48b7f0dae33ec2c281f514ca265455684b31491284e96e8a1318b34b448bf87ae942738845098ae523d2475462c4a13881a284c5748b03241e17d46b74a138dca1c84509924d12ae410c3c952dd95a62b3c96783aaa5b72a9c96cd2cf1bcd4b5e55292d11bcd142e5598a6b257a2a72259cf79237e12cc45c850aa5ab4a5455352d38e422ba2968c721158d4b3e3908ad8a0d30bbc1b88f99074e41a2966c2210cc94b2e55a8b17153e365c53652c9962a2a746cb8a6aa58f2c0c0ef8a4ea58b0a9c0ca8074941712fc50552c386e22aba960c1bf0392054a95fcf9915694af66cb8b6d1e85481e2e38ad691c72a9c6ee8ebb152107be31385c70f2e255c482842f12a221e4464840d1716238c29b853f0de21d7428d835d06b605fc0f79206a27344e450652bb959e2b8c7e58aeea573006400d88fe92bf1ba44af528da51a2b0a954c55113860c6c10d90c2864b19d41928834a41f483c590528d96162b549558ae4a5132ac45548aa5240633f2941c2ef06b93a7693b91cd23a63a74907527f94ce365c54c527d80920b7a938cb1b25562b7a700c06f1c01145656690cf0a2949b630f9254a4cb2bbc8218c2f1551497e08c8042a4ab30bc5564f818eba3e02923c75d0a7148f67a588631e6618243058a0e863f0c7c86152378332066c18c522d947e30bc52a40b5816a037a90ac51d01b948262c490e0a40f342c8dfcf61237e2d42902c431191548063d0832ca3f7145c5484bef823e2fba49cc01b12712f8e6338c6b17c623628f9c2ff005d47be1b583daa38f2ab41748a7ea2ff2af42fa8ac0a2cf287461f515f8146027c31241898312347280cc5b121860a0c21d862719661ebc3d98e1d222e1cac8af87ef11a623cc4078f3d0c3e40640ed8f00a2bf319c60f87c3136544fe6bb8a74a273028c04e8a15087611d281bc2ff0a7526ce1bc89b28ba3174481b4b4f8e76240c8544877881a189c2fc85fb1d16171c47188770de2255c48288c9169d21de31390a90486342c3fa872b2272243c43b5139881a319c5f28b4e9ae717e42fd90531366342c6b987b086f31bc41bc5137985e2ac228acc2f154903460688514a24f255c70883ef876a0fba69fc0630f9222fc59c85091a7d3dbe284861c9d171bbc217890319f537ee5198903028d355e04f80a107bd355600b8d569a2f252447b894118ce077c37d86250972442215acfa30f620ad415e8264995703f409d4bdb8bf217ec59c87c9145f17341c28796944b08cc395917e9417130c326497792961f7c4a08c1f070a457c3cb46bf983e319c37791372211152e01f803d0ce903463c380d085730b7474542438712449a068c2430d7e0ae45868a6b01a249fc3c18b21162a1ebc3958cb3134227a45148461128225246278c67183e23dc5198b03173e152c44cc5cb0dde1e4a2a5c0630f9222fc59c8509188e188a14dc29b1aa9))) (q (q (ReplayFast.packedGroup 6 0x474a88fc2e707020ecc7e08c1f18d6236488f87968c37186c67949039206194a949c48725261eca977c4950926132c28952ed90e24b2a975c347181d2db65b68aa4a5d32e545078c30a5cf0e946c752e5a15a15e2824c6090c16006482452e394262c5a970c2ab07454b7e507833ca5bb010c022833ca5b7189c34984b28fc30ecc7408ccb16722f6c3e4895d03ba0e143f052c5a47e4b1294dca991626475494d8a4aa5b31a546ed52d785e61f2a964c3c5024230c2661c51719854b166668aa2822b039408a80c6a5731c24653471b80e201bc38d529b8a2e171c6e7529980de08843f251f1868e40067e890010632088407780749ebb17d47ae443f887e47c23f1c7e31a16012c106826aa5231ac47dc51959b0628ea6b9c2e7232a35ca947c1db0c3d35ce17383b31ae54a1e1a28e688213042c0848b3aa4971e1c91c4d418f0e16aa3a2c5c717ca307c3a28f928067077c8598d4100652da65f28c1f16d2236280ec1df203948f60fe824c9cd31adc734521b95de470e61d8b08a32b426c59651679aee2ac2678ccf114951d563aa91339b4a1d3a88fc531060924c600b801b003224c2871c36b05d233c44da8a38899f133c289509f81b6172429c4e458a3239127fdc0291ff5026634a80988fd71c9c3f54f7f803a3dfa824c60b24952e8e3518ba29077146441d423d80ca08f2159c695056540e677390389c8b00a472243eb89d60faa69fcee71a7d3fee7738ffa9a073b9c6814f058e4a3c1204cc6550131369e28b8da6985302846144e598caa396270fc6951c3d40964ee91669fbf1a8c8ca4fb58d2223a278cc69b21c5289634a8a2493df113c4f74e1b8c5e470a706c35321a5261e12489869c130d0491e423d855608f26e4c4d5213d265e12489969b23176c2a44d3389f6486a25ac4b5223d22ee2a3902487ef0fdc45d406585560192628c09f01420f822fbc5f7186f075c30f4b6d93062b0453b8fb51481112e2c08573089615c24a1c7571d2614420f7c78303dd207e5868ac71afa29aa140d27505010b365b6894283df207c0f78343186e1e1c704834718a20b3240fc1ef0f0e207c3b98d32903f0ab43c38c370eee161440f8a229a67484461b857301fa34cc7ef881f9bfa328c40f8aa69a6737f405f91cd1c1a2a32509cac90d3629b20f7c787251e1e1c0f791828ce72a5c6cb8a6483df0ab40f78c370efa161470d86730f0e34cc6e4898114122ac44e48a3f15662a940ef8e091426296c102869b009202246c888f519f6402c6c786eb0dda0fba704cab3156234545464dc9855a30dc3be85850f0e34cc2e39049055a30dc3be85850f0e34cc2e391331c124612628d133259231448c24d33954e4b6456b4673986e0ab43be85851b921e1c40f86731571207e40f8d33155a3c645244d338b8e26ac4ab895d11921f7c8c287211a66379c7ff8a3e9b932a9c56b878725b12da66e48b688bab14942ea5263843e3f0a8ffca491c0e293a65dc721197539f61d68e7ca383087c5c05183a3822c0a8a8c0ab1d353c668e38371132a277450e8f1914fd22261a38888a2874a545698acf1522290c81990b998a242ca833c3470ef941461a187789cfb0dc41748e7ca03321c47084f19875a39f26ced2952065207e5588ad716022a0c8338a4c8a170bbc85f8d9688830bbc8198a3c83df142c22082cd03de2ab405f83430f0e3162166cb1b22862ecc89b9049183e3f7c2c283471b620b320f7c50b03de48441a1918283df1104285881f2172171c4d5895d0fbe255c43881ef0ae603f46ce8a751cee3b344e7481f86860d1c40f8f19151a33343c38da09e33171c617895712ba21c43ef8e77147a365c51c481fa0a22a9a220c50b25361104584899513ba287457f8ad3155a2b8c31383ad0a2e207c53f91c71ae72174708481f86860d1c54b8c271491110678c84412172171c05f90191bf911061a183470881142e40f8d730a1539f606c8925924a38426b9c55516122ab41b88b0115a62bfc156877d0f0e2f2c581840d0d26498a285c81f0a162c02613c2ef11b221bc5b142cd9f822a6a0f7c5c71356255c46485810b0a309c73e82cd1382280453a8a77075a07ba40fc2ad103e450c5d98c3b15ce47fc3be481f855a142c3be85810f0e44ac74e8957119235cc96d85c7184e4544552881f156545461b883ad1bce363c8a8526981f20c6418d92312589493615380748a171e1c28540f98186064c07c520186ba21740da8517187d47fe2c2904883df0dc40f751f983be0eb444688f51fc20f7c2018625222e379c1b6836f056e141c5aa51838f0e4a1a8a8d2d113d228a40f7c69303dd2da63ae8b69063142e63c392daa03340644c08a0915522ae49018aaf0bea26ac3d78c3b12ae1cac1db88c9198e42c47f48cef0ab91106220922ea0cf0ba48a84d9da4d202fc55c89ab0702255c46488651ffe28fc7ef8db11b3a0c0a80cd019154d0b361668aa7157228fc43bc9ab0c37323c7ff42cd8c3621dc93c82cc90ef0ba44d589571192309c8a889b9148227e434988771aed41265588b1b16022ecc5269049226d186e56f8a4314f226ac30d8260a0a32b7c94a8a4311c6314473b4ef98c4e10347134c599606345454b4441a03231644d689f5146a2c4c5518aef23c6189c88382ef0881316677c8c58a0333be45674fe78d36299a156c7830559) (ReplayFast.packedGroup 6 0x334e6699368a73f08ac57183210d5600841fa844d0cbe299412587070e2e1c241578b0907664e7c1968f21020e47c4524539f876605ec5608ae3143a27744ca886f10e22f9444682b91996312c7278ebf167238043e48ad30a2e44929ceccaf19a62a5a9cdd15d0efa32bc1a3939a8d1729245718107076628744ee899515a61a2c44689570572332c6258e4f1d7e1e2c556925506e2173c499539b952e332c75f932d95fe2c243c3878b16061b94996503f9eee32f410f8311261a40fc27c801708a61ccc1629342a07f048c81f8572a7331a143a882c504954e5e54b85f115294e5644688711d363d7c69c538b8aea15c40e5938aa7274e3c7df4b979bce2e5a9c8c5b11d4d421e2be908717094e3e04a81cb271b32b4791538b9f7e04a42a6801f0bbe10a29c4c54f236a030400f8741970a1d042ba4eb58b163ad29c3c1bd03cd4e161108074a7030a84170537f80424dee0fe8f12a51f1c1c6f85069840a0c2a7fbc7db05ba03543e44439886a10e459d4f858b724a3a7a0cad515e616cc57f4f0f9ace2bf458485b315bd37165408af315fe14642d98b728907120c020492596a20dfc6854635a1e618d43794637a14e0bac37984e18c6e2362221c381124906c6787863b0362110c3df8efc8887008400e8b250b6e0d142f78adb0886032418d837517620ce2221cd49187623141d28cc11b8906c631d90691e1e2c942db8443068a0c8409985210bde26944f689c3019203cc0728adb25ba35241f188c51126167c2d08d4911962d944628cc119863e147fb84e10362043440588b31faa10bc2524f0f88863c3a6e2c3451862429407e8fd315b603cc9c0444394da15546e28be526f60d14633877d0d1e18a49bf864f0aaa37145f2937b183e0d14633877d0d1e45e459288c31e8208141078317088612c40085383828a42949c0cce71385371646985210bde1ecc1d28dc518613d0629085ef1e814dfe31d86c5244a1b9c37485210bde230c2218f419e824df63c28ab4888717bc4d289ed145a110a9bdc5970b1a162c5648adb081a16cc26250698d1e11fc2c68cae99ab2a4c8348aa8848b16bc66a816f142e091498647f795522a345568a750fee28fa709c3f9095713d4255493387b60f7416d8932888b1ffc45185171f0a1574709800d0889124622684190921329e03a899f194d336656f8aef15fa16cc66c53798c4e34f285ed377217a14e29bbc5190a2e2b8285ecd670b662bf220ac44d08290ea616d83a9204d3a4e020848581ea0d1c2c590bd02a90b263ab865f012e0b24242874c8eaf197c7498757090b121479a5375855201d29b9c5b31b9d45261c083b319e638448a4895ca6e30bec4d5535f876640645b141ad835a06ac194482fa6be2b720d4c2210cc105f60d4817d105d24d600d8017003224d2333c3fd0d1e199a9b7c01b264d4db65718a971606292457f82ef216618a485f536b8e161d429b4c6a50d054d9e97b8b00a5f3005c97c53658402092a5bacb750ecd4d8e14686e91a794b9608d92e49b3700fc01d8d9b13a944b601f803b225a27529b0c40d005d4d36591934d161d4d7e565840d16212cf65698b3d15fd4d761b687c8a6b71a9c27c53598076384a9abc69d16154d565539143a2862b7a996d32d16113c867908aaca5572c045698ac125562b8a9a9cad31a922b8a9a8d16d0ec94d3e150875081a31ab4068505b9402416c4fe534d8d3e29b2980caad1a4e28fa85bc065216d32365898c8d16352dfe354930096fb2df45bf534b897e12e430e5349964218a45895347889a0fea4edca9713b628f29a2cd7f14d94d0e79a87508d2f1a5c34c8a5ca5cb0d0419d4469886211a497253418082052a99fc21d0cc14cf6348869715854cee5898a8b220629c2691c4f51a46197c38d84c8a6732c7c58886e5164d4cde34e869f14b94cd60ee83dca667077c525533187f21a0a6b6cd6d162d3dce7b9808c833b07ac5a6419983ca06640ce854c8edf189c1738f4304221dba997c62726513ad6073854e863f162c87080f3068e0c7c2c58347165e01443be484792ae307c66388471d694cb65718a97155a2924859932b86e2254c43750b9964a294454f8b0515d62ad485c8d8a9b83370431153299b121d74863403395fe292c54c8aaf00662b928d5d1ab15612ede35a8bb69b1310ec11a81071b123d0a993c45b09f14c965c08f39044601cc213532389ea0fe427c496d92da270a990c6e30cbe489298fcab51d762a7a98ec347136d4c6e91b81e4a6331154341531784921a1a98accdd00314c4e1d98aa2a62313ec27f8682858b0b241628684859f0b2c1678684975f01c45d74b7b89f2283c5bd8684a61f2b3c5698cd115214c3602280470d114be600d801925f14a6e56a929b15fd4c2e54082e715314c26344868305a61cf2756d1ad1d5913e63448d2b0d0513d627c84f50d054b4634284fd0d113f9e9688ac4829f053c5618fe716154c1e1d98eb2a60b008479c44c9a602197c2648074a3f747ec5495303988e0f72980c6630552197a8d1c98f23454bfe9678ad6a5fb26844f48a2916a94bee4cc89e114422d5297cc047008615e296fc11f068a4b7c799526d8b8e49b491652f78ce62ab2936c1df24d907be3c581ef0bda350260dc36918354bd63ab874d05920b8230dc5c70c354bce3728a84a5e31e5c3ca920f0dca)) (q (ReplayFast.packedGroup 6 0x1c7c7ec8e5b95a62cf429b4dcfa4aa369e6f1817d8f122c0a085c10b0f163afc0be84df99962a5a0bec10b0f163afc5f6800302161e2c75f878502fa33444e2897d140a2a4454c8aa3147a2a5498e8a8f18760eac2068da705820edc26f8f930fea23248168957028d34ae56a8de315b105f6085878b00061e1478783951d7e05f4345c68b17db332c549468b83be04cc30f88f111e6307c47a88c92536373c4e2897d140a2a445518bc31d9643441f78c3a82fb042c3c58ae3152e106c578410b82fa042c98e868b0f063afc5f68d2b15c6377e54b8ddf155934ae5f68ebf1a5635d65548aa7151a4dcc5554d2b9d7e383470e8a9297db28f45248cd114891a2e0be810b263a2fb4355800302fa042c98e8a65152e2c24556936d0e5e1a2a0bec245072a480c3c18333189a05f4099914319a7171c8184c4d95c6145c569417da3f64c3c901875d0a2e147450a89d524ca379c6bb89570bf217ec4388eda8217000c6268133068e351441c824521a6277450e8a6515822a5c5848ad315fe2cf4556837105de042c43e888d06b60d741ee82c718960aec0be410b952e2ab41778a1d13ba26544648871198e217429d8f2122e23b34810862b015e08c43e5810b0ff120e65778ae510722b3c55e8d7524c9313600186ab0b1e45749cd8beda1a62bbc41c8bb1948a40c455445e38bfa413a2b6c71f1bcd106e2fe8cca872b396c9bb8ace861b1c7c5cb4195832a09161d6929e832b06546f38a8c832b06544378c1f10f64a0c100caaf1572354455941e79d662a8a0cacebb24de0cb2097caf315fa1b9457b4123a2ae14ec08dcacd081a2c4a07cc3b31529000e08d93690d56000c93183430042087c7bb8743032a1ddc37c871f0e1212ac3f283470342198c669812f024603e43d785ed0b5e3af20f1caa30766486a0cacc1518ba2e02097c5450247085c5cb411b8862046c3558003043e198c66e80210eee11ec5c08c152322116c39882a48237000c10f8f770e0e1b8c3559263068e0d0c3f281a119ba00843b987431d8208ac100811b189a03d4711411b8342046c07a854c82372e041ca811b14ca2a5c3458b088237048c3c581691d7e2ec421640038d56000c00f8d2b025e32bc1a1811b1e1a3b045f6845707ea1154124858f0082197c9b781e30e2d046e2b680030e86046a097c003032a115c001819507ea15b4355865f0e863b04125809304561c5c37186630f7610c4695812f20ae0d1c186831103ce106c3c585e30247048c12245e38ada1aac001819507ea197c3a18ec1273e2a5a122caa3048a2bba091d3550b8e33ec2b4812312ad106e2f181a502ae106c5718a9322d62b820cac6ab032904be2b686ab000639ac695858f003e197c38b874301de3b041258093026204ba72dd3771cb539ae22681949a5715b400186ab25322ca420e80750cbe279c07a87731727154403283188adb000c3559051180e06541fa844d08aa197c38b856d1c023cd40f482a50e3e3afc3d74749948a360c571456d80061aac8288195089a1ddc6038c550b1d12a66668a948837106c54a8ad1148e4ddc1d98748883717f4290855d11a6230c2d08ccb152216f4551424594aa2b7c93c85170e91048e4388cc71c6a28fc55492031a41000e3558123000641443bb81950836161c122441ba322116c0f4824b25a10916355930d000641440ca87790eee315409192990b1e4ae403a847b08a21204331830d03d2005c152871f0836072473582c683d30b145c94195a1f64da20b9ca551fc22ae2097c347263a4c6c9a0400382461aac98692990006024c097816708360724090824b0d0a1c7c397827b085a0b1a097c003012602543dd81230d564c3494c871700ea197c21084c708b63b64344824b259205cc3c6400382461aac986929900e204bc001871700ea197c21092451c92052e04b82e0825f1a149688733002d01c69b4873126b5000e355930d01d201c43dd81230d02000c1a18347049604bc04b82cf018e05b40b784a921b21e32001c68101d201c43dd86ab2532304c18c8fd1032a407c063814b1112000c09782d1230d052e22d8d33012e13d42d782e10f1a1be472441238d564c3465e81e9024613e400b8b7b1a56114c16282cf26861b8c38387170df21c2407484ab0eaa052c3b9856d06320654063414b8d5603a42298d2b132e08ac975814b01fa287c2b7842d0f1a472412285b10ad20ecc196886f10ea21c460f8c5f111a355c81f8aad154e33ec55c503fa07e27d45668a55161225c48fc503f86e21e626e9c3b3065915a654b8aa3147a40c4546442d871e0d9a0a5c0c70ae605bc30841238d5632f494c809302460b840a5841b1f763cd48cd41e98d564c3434286890e3e1ccc8cc812308361c5c89881e88837059c82041e98d56197c2298cbd25d64a6479a92f50f7607a481f905683d3048c2be87730ad2109c03881e9039e05c49344135826a05020a5c1230d02092c0a591bc82371cbc355865f085a1ccc398929907ea106420d801b0d12010403a824b195e0d0c91b811b1ba632e4093814b839a30c208dc11b0295334e9b487310d561a24695871f1db24a649ce8cd3152e0d0c82882470e86197c21693a10832106c6e9804100ea078e08d81e3029703bc0a553a186864b7496482c69ba7374c20c858e82e704840b98c31018e487407484d100e9) (ReplayFast.packedGroup 6 0xd0c6a286ab0006022c787878b068632bc08a8145067a30c408582492469045698e8caf0b0a0d0c18d937f1385042e657858520863c3c3c583430b620cf46188249048e0e9471f83cb0b5e04543c38499008a0fe4341871f2386483c8e98b7d1d39022e01983431a8a3c3c3c586ab195e000c085808b0ad6182c4c3833c82171aac2d8803306863514787878b24d2000c2d7878709ea042c19e824712da007c255807309ed042e1a180030d56030498a824703924292060c9c3018225b2045c34317b238fc8528c31048e34ec00f89f2806716c408585f300061aac0ca9057068e022c0198aa30996301c7118ea701da03d44bd891f19ba3fac65e8d6105462172265c3b31f8900ce2d8810b032a022c2db8615074216c40858195011616dc30a84cb20ae0d1c35580030a9a15240648417083e1e1c255878b048a00cc0ab9228806700cc1228c3b15d21b9466a44cb81161aac3e6854d0a92132c07689652619132e00186ab004233742a48955085201cc26582e10ea21c7c5a2c78b172d1f3654a8cd115c118562d8810b032a022c2db9057068e1aac0018c071c463a9c07680f512f6247c66e89551fd610a465e807309964c5417087510e3e12a4151c78b0c16475a045d057068e1aac0018a9727360ecc6038e231d4e03b44bd891f19ba2554214807309960b8404541958b62042c2f980030afa065415181e30c2a161c2be858b063a03245c346158b6e15f4334861515262a542fa8d770f162a3230ac5cb0b0e15f41d98cd115ca28544ea898d14c2400c55e86a10f6618542fc87cd111a255c15c902705b62f6a3e6c04903be205443888a9027e45c423a8f790a5603fc1f28ed08547042c2be85870b161aac2d885f300060a8c01090fd044a0fd422a80730552154428880c927321c7c5c387cd15463d7457747cd8b1615f42c38b870b6e0c3c1d0cebf0e1d0c3e2be914085473c4c8b781fd05420aa472490fc832b042c2c3857d00061aac1878773032a0c4c15389c322de008478941958d5616c408585f30b1615f418787730006271c18d80c903c603d41b48587170e16dc5a287cd261a17b475f8cdd0f161e1c8c492310742080c2558fb7054608ac2d78e4902ae1a0c38f8194970f2a5c5248ae3265a041c5788eed20e2392a5a2c6ab004243f422a85b102160c3c3b985f30afa078c2c385b70f9a3afc3c592311f6e14449cc871f058d1f36387878b1d351c3e07c87b2861f042c2c380030d561de418787cd0e1e2554010896587ea43f2387c70f00e633844a147cd8f9a042a387d2f50996250c16282e08be7000c3558d4522ba1eec2c385f3072e0c3c3d2801125ea132c2a845f38f761eac38789650e1a03d42a885f3004210a2085c5b100061aac5c3810b08d24bac3c1915d0f761e147a08581197a36943d58369072e4bd42818b450b66291c5558a63157e3f8435090f69b4b36940f482a50e3e3c845488b43154d3c862d98a9516862aaa5e5d36d15592e1e0018aff15a62a5c5328a1d132a1aac08584690aaa4bac3c1915d0f0a1e045248af10b022f2c5568b030a3216ec2df8b3d00921a841778629170e217c37488ad00c622fc8ba41f1821611a48ae858100061e143c186ab25d615547908a6514922a5c5698aff15e22f2c5568b3d0a32012435082ef1cb6389c465862917ee2c0c0f884729e433e7c2b48b459e422a422b4c2450ad227644c88a9515e628645558a63157e0bbc8fc86a1081a232443888a90a6e3aec8b881031ef23f3c11890088ad314640ef85f10c3e23d4464853722d64ac42068a8e88d3042c5a285691a261aac97584691f3f28f48b58a4688d31aac9758f0f000640c40ef8469272e2a3430f88f3183e1e4c3c481e688d3013c2348f21a2d62b42234c3b303be45ac6658c4b0f6227644c88af31432298c234862511e623ec60f87df0f2643441ef86ef056e1f82234c5ed143226444ec81df0a06361c55f80490d421034283846912b6223c8688bdb05b60f7a234cc5f115a11a42394d13954621768b58afc8ad32d14355800302164bac3c58d130f0e15a44ab922d24ee28d44d689f515462ae466585ed23f22cfc28a456990e222a42b48a35135a27d452a8a7115462b7c5898ab9269245c4177885d1c6a040c7e7822b04622e4459c8acd0236141402486a108ed15a643888c9048a36742b48e9d155e260454689c91412296c51f917103be25743ef8e811896409c1ee82b905b60e143f08fc70a3a3b2a2b4c8710aaa09141b88c2f0ad240c45a1895105de3b344dc89f910f235dc0dc8c4b1f3d36765219031154d344e355878b048a2d14001810b25d64734689887111523c846ce888b06e2307c3c392f09e432d14355800302164bac52a8a7115462b7c5898ebb04562e44867811b00921a8423b86151c39344e122888d1b3a2a8c56f8a5514e20ea44fa89ad146a05cc740836d1896344a6cec5c71b3a290a5a2c6ab0006042c9758555132a277450e8a6514922a5c5698aff16120ecc81f85970f162ab417783711d06173c5a2887d111a0d7415c8e9b189606d44994b45952e2ab41778a4915fe28744ee887111523c84081822b04622e445608b3d00921a84239847722ea136c5a24e83952e0bbc6e78d771bce255c275887102063a0c812503f952e0ecc584800315fe2b4c7878af10a32373c4ab88c90f62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232482b82a3008a4bac2c085150c2a28fc5528aaf03be3e3c0648145172e1ec41d28c31214a339c06041458f5a0514345cdd70f2d18566a284c50d56000c045905702160a8c02285f90bf60e7c97585810a2a165c61783ad06e2255c4a8895b119221e447b915f0c2626e45258a41081a14dc29f8de70eba14741ae8f6506b5184e0018d4502161aac0458c2f12ba1f7c2629057054639dc02245159b3a2b7a1cfc6ab0006022c82b8d4502160a8c2628045073e13146a282a323c61aac001808b20ae042c02282fb0a2a04cc98e91d50bf617e42fa917f142a27549328aa9107210344ab8951075a0dc43ae851d119221e46f3835d06b614fc0bf82bb1d8514566a282a30d56000c04590570216131402285f520ae042c6a282a323c61aac001808b098a2ec4022c5ed16122b4c92a8aad12ae25441b888c910e221e428a85970c262b8c9a98d590192379c59e871f263a045418d926906320a9c80f85af13860074022461391920eb45698a1d13ba160472d87590eba379c625835b0576480228acad31d7e2bc42c085191cb51316151810b1a8a415c04580030f163afc2c08789098a2c2428a8ad2898b131427b879312ae241446485f115a22afc5798af71f1e103431480c91156194a27bc5f115f913162f8812e8547000c6a2810b0d56022c15184c515a62b7c56792eb1486077c30f88f3183e30bc6958789154d131615180031a8a1aac82b808b09ee13145e485a70a2b000c57f810b01161e2c3c48af1160614646f18c8f1cb5131635580030116415c6a2810b054613dc2628be5119223cc4ab861f0c3a1e4c25e851524ca4bac93645158d56000c04590571a8a042c15184f71192255c3cb829717ca23cc95088c511261e2c28a92eb0f1204bc96385190b3e127c6f186c913c226641f787b48a2b23244ab8ae525761e2457444c58d56000c04590571a8a042c15184f70a2a2b942f9878b098a42f420680c9157a0c6498e83691b521d222f9cd771551145635580030116415c6a2810b054613dc97585810be614543c58615081a292c3098af28c2b290455f861383be455c30f80c911e6306c18c45158c261034520901d0a29184e525901d245517ce97585370a7e146406487b3074a17cc74d8c31214a278c673896c8be71e2c18c831b01f20e34265822489ef2c2457792eb0b02295408d81df0c3e23d446485371aee1464233cab907f31e2c57e42a38006351408586ab01161554151931d07f22c2456f8b1306662b3408d8d59118a232c5f28cc111262d944798d77209e187455c843108ce1e2c76c8afd26922c843d7859f0d9219321fcc0030116415c08582a3263a0fe409985550cd213dc4ab895b1192331c47b8403075630ec95082c1074a15ac9879383186115ae7c48555209e3e4c6cd8e310766111227bc6ab0006022c08582a3263a13dc93b8ed9086235dc2b545e5913e234a2b5c555155e2a94553920316b113de355808b0006042c3cb8369063203243c48d2b1e4a330a1fcc555132a277450e8aff15a6313459e8d771ab22ab446288c90f16224c5e1895715e21ecc2cf879321a212dc1f742a38aaa000c6a2810b0d56022c66582a307f22a5c6bb8aad099613dc4ab88c926a603244e144f780062bfc0458da687f3000c0458d450216332c2aa83f923f61a2c51e43f98d56000c08583f90997091c244cd5f06710fe60608d5c854729545848aa315be077c30f88f51192331c6a4904f019210c418d83191a5e26fa14dd0310f162aa20a2c3690631042e82b857d137611743558d450116000c0858ebf053605145328aff16122b8c5608af10d4235dc55682a311a60d540be42a38a42271c776855d01fa10c46188d2f078a4b744e193230a8a0fea0a2c6ab0006022c82b845d137615f4085829b1d7e05145728a6120062af43a4804903be1a8415141458d56000c04590571a8a11744dd857d02160a6c75f81450c3e077c5258a551482291c51c86a10a420fe44ab845b8f2e0f4c3d943f98c3e2414663855d086238c476c8db5258d051647a8815198e1ecc1d290a51862091c07e89c31dda03240a2430f83be012430f82a391ea20540448c9502810a6e75f84df1d7e1c3c14d916b15250a6e75f85210536331c793429b91ea187c66881df147905d675f8e9a822b2a5c52490b31559042e82b845d0d56000c08581150e3e1cc439981750042006c4e3857d1386150c3c5829b172d05d64dd857d138e4c347898247168904564e3857d13760454342868306ea34cc22d8317012a0c6c3c588450a8616ba08ac57d00421a0c34283f508aa045430989c72552150c3c581750b5d04564e3857d0126092c14d85432551042e82b857d13761aac085933109ea1792085d0570e3e0c3a045c0030d5616c40198caf0686022c22e857d138e042c08a878b0536011438f857d058d01163428683048e0fe4022429d94aa29c45848bab15990a6e244921d1861045601983430006022c4e3810b0d5632bc2be89bb08ba351475f81150546357c1e28247008a270c07a878d1db21cbc37e83f90dc20a6c513829d062d0a8e1a190a51862091c07e89c301920a8c4088cc11ba90a8e0a281950b6e392c52a41959c9629220a2ce4b148d04565718aef0b6e2b82085c0330686000c04589c70d5632bc2be845d02564ba419e8731048e4c64022408b8066) (q (ReplayFast.packedGroup 6 0x1248f340478036005c00c8d8f126a011c4a68c391f21011e3d985ed25f100de0118c5b1aaa1a643b6894b0fbe24fc5a3894716d625045f280190036005c02388df110e00dc4d18235076645c41968b2d0eb61d741798ccb09ce1ec433a85ed0ab606e4395894d16721fbc2bb87c7101e10d41f2810f126215ec4a289390a6e409c16e8f2e89cf32cc39484e70ced142e2d184b70f25119e29085fd030615741f684a485670e941d9846682130ba461540238032005c00d80230036006400b82b310720422159c7b50a16336a084c1091262006400d8017008e268c4c78b910b0207bc30885768213006c00c801711fa0acc41d892b0b16005c00c801b107225340238807197e01c4491843b0d621ed466d83b3046a042495e8f4311f2245c3d089f720522cbc21291f0821308d434d843b0036006400b88df110e00dc3ac875b0c6618bc3188b2d126a21cc43a86f9185a2dac44a86610cee158c81082051f46042241dc0190036005c0238807197e01c449182b3107225343da8cdb1aaa4ca43ac90c6900f1ed466d80170032006c1598839129a20ec4958d55265e201c491484585ce4d7a41dc2b30f6a336c00d8019002e162c4bd850b929a334449c42b38032006c00b894510761aac0f78a1b0a32211447f89230c4e1ed466d8d55056624ec3c2850b11f10ace28c8627081a006c00c801711be221c01b85bd199a33b429b8ef90e521bbc46288cb11920bcc4868b65185a255c6658f432252180421a82b29077006c00c80170f6a011c41d88ed21fa07ba422c0190036005c023807103de286c41dc7b519b645ac49c4427884e197a3e6c6ab1db11ed649c80170032006c3da8839129a268c4c787cc907315f44bd47cd996a0cfa3dac7b51256268c4c78b952052006c00c8017128a1f343dd8d610c3624e23e6c0190036005c4a289a3131e2e5481487b5125603643e6894d107207bc62e80190036005c4a28a1b0a3235544d1898f172a40a44988be7197e1ac499248398032006c00b8807808e263c35586888f9b006400d80170f6a24ac4d1898f172a40a402387cd0d563ab23e6c0190036005c4a281ef143617f43e6851716e624e23e6c1ef1436006400d8017128a16cc49c47b5868a468a221c3b305ce110a234c6a90d0d119e19f893c806700cc08b878b144607bc2348b24822f344c584403388ce2c943559057022e00cc2a647558d624a447aa90868e1f1e2459046fd9eea2bf2233d2c516121e2474d878709ed045e0f1857d0efa2a8c0198349180e153c00184d1022e10a2019c03301da0d22019caa314e229540648a3513ea26b41a480331612078c0ef891f159a01240a0881523f245ac23341738eaa05cc15242c588ae15cc08cc11d02324c5402141e983d20b1439991328d7315bc0e584f88c834c4427c81cb0ae918de06b85388c6b39143d74615808a022c1a181f08c2715f41a3848501e6054487a8154837f0d1c6d18f33037e4c6a28ac4531b0e408c27993088a1b3c34271cf950d11131664e8fd9023a467a220c75d06090e7e61d8aa885fb1a7c35c42a3983e2f9428c91610f2614dc14b818b0982342c3e98063100e2274493839f0882037417e82a30c6a2362220c00d016619021cfcbe50a3214dc26088c3081a0ffc37982a301ba02cc05888d90d9a20ea151cbe50a6e13047f4863716a10a6e00680b110760a1c27184a48463388c2a784250bd105d62c58485063e3bd487084d10bd105ce288807305c1042e3c780450686022c0018469021605cc14d817504622b946688a9885370d1c2f685f10bea3814570829b148908c60b9804506860d1c0458ccb147a077c30f88f3183e378c118429d80de17a2118ce9b0f124a9a0bac04506861e3c234810b1de20d1c6c38e0508a62eec48f850d039636bc92c4173808a0d0c3c784690216161c00186ab152e4e6c08bcbdd1c09042e02283430f1e11a41a3808b0006042c3c58117132a277450e8aff152e29945248ac115e20ecc6e780490d42255c4ae8c1f120a210c43887df234e332c62585ed1d7e18045c2857d01fa3f04196875b04621f0c59c8933070a1f2208bc003011601141a1878f08d2042c3c583470f123e7c08b93971d66077c46a41178f1e45ac55f8a63025e077c02487931996255c2f68ebf102a42b45c24115a58e187a085c04506861e3c23483470116000c122810b0b2e04540b9895b12ba045c47b87df147e2a9450489c913022a3452d81df204e0ae4312900b0f620adc28387e082e7022c001878724ed045e122895d183e1f7c61d8441022e29148018fc11479045e1229032822b2bfc92a8aad1492255c74188710229042e0228343048a1e3c1a3808b021605d408b9255155a2a5c0a2cc1f205d045e08b8a47112228fa08bce9b0be240c4555410b808a0d0c234857d02e9011604580030d56415c6a2810b0546131402281171d7e13dc97585f1148e184c5554117873e1e1c355808b1a8a042c00184c520ae0a8c02292eb0b0214540a28b1302362c8408b8acd13ea28d42fc85fb0e4e2ce40b9853f119e206c14e426f86de4d720b9cc4314aa077c55c927913ea26b451a85970192033c06b816304de14dc46787df06320da40b9426f91661d7428d8fcf04e20d8c43f88f70c4a141c3e484a306da09ba0a2c0031a8a042c355808b098a0e7c3c3927712ae) (ReplayFast.packedGroup 6 0x236c290850115e62afc5318a7d152a2bd42ab876e9b5b162c01b87570f7636343bd85010bda2e142b881430a9a153c2ef90649b1300dc35b86ab0eae1a3c3ac87850f0636245738781048a15f46d384311b5a2a6c6dacd8f153936b66d68daf95ea45ac5804dad848a1d743ac8dad14ba3f9c7074dad848a1d743ac854116be36a66c78a6a8a8321cc5b58f430a8245ac5314da78ae215d49c581cb1f7e153a573ca9314c22b9c5548d9710e62dac6bf878125a536263ae87590a422afc5318a47152a362457a4da59c422362280c0370d561a3c3ab85011502299c54c8b0b1b3b3dac7ac4501806e1aac280878522cd14062808d9d1b4a1e146bb8a8c9b4b0b9c1d98b5f1b49367652b8a731b2e32fe3c28a748a03189c01b86ab0d1e21cc5b58d9d197e14026cec86f18d600dc34786ab0d6e36746d38a59136a1e145464da7806e1a3c2328da587661ee43908ef288cb21cc5b58c2d10de319c31382351e86084482f84650da5367653b8a5d151e2b147b58f109a9310ec6a492bc9abb218441a8d498f02388268fc62722ed343e01b86ab197f1e0473c4c7395ca2aa453d8a6102122b9a1d0cac314ee2a9452e81091589048656a8aa714be2b5c0848a78806f1e0c3dd8777006e15f475f858b0ef21e14090834307422fb42908c731bbe2922639d16b1c1a2a32090c7bb0eee00dc2c585870afa1d5c09047359fee2ce2090c7810f0a1e0c75f8735024236ca39ac0bf155214845554121817e2aa452d8a3f154a34cc02485ab0f5e1c7c6a440378f761de43c28783006e0d1c1a280bf1aba2a3201bc7bb0ef21e043c287830eae00dc09083430c2a49242b4c6150dae1cd451e8a970b6615a239ac73516db45ac55647358a3238841228b7d05de41f42d98cbe8daf053c5798abf14c6291c5558ad1152a1b5c57a4121806e1e043c287830eae04843ae8d610e6a2bcc5788abf14c6291c6878ad08e6b14646398ad482431cd450b8c7316da2bc455f8a6314fa291c0908d0e98e729e45698a5f154e290c130c9b518e609825b6cb6d14ca2b04524802514fd2db668f8b6d0be216cc350840d0a6e2fac5f2821111e6344c51d4d758b66389a6b0ca7d0a3229e26aecaad1aab45ac5554d498d0a1a0c11584310aba467446b4cbb94ea2a9c5578a5b004a2a925e5ca3f148a293c5208a4d05de32ea01bc7bb0eee1de43c087850f061d5c2c083951d7e35241a18615006e2f2c6aa91ff24a135561ca8d751c1a49426a4c7bb0eee16043c28783017e3afc53a8aa715522ab45558a3f0b6643a25b6cb6d1575285e50b862919462aca6a2ca5b05d2295a69dc3ad155534ce52d86a1154934ae5358a5d23ea2982063c0c70119285e7ee8a808e6b1cd450b8ad482430ba45538025147d010e09080429a3f295c52d8a39207a297a65fce21048a217c3af8bf10f42396c74d85f1272e32fc57a47578d621eec3bb86b10e0e1eec164c75705921982689cd8314fd340e2c086af08a62cfc27f895499e31acc95c4ced9dee338a673ca6b0dca299a672c63311b207dc33a492580d6397c492830a89c7138c3414ce18bea29ea656c4311959336e3df87788037006c2b84cd58b021ad46c384531f7613cc9774cbf96be298a65ac021238132b638f8f0c85930b249c04ca78f024b3a650c0ef06820c6264ac9270ded03a6074808c8e271c4c0d44c8f99ca4bd2643c4792395115679c877906923e2c286932508aa491262eca911bba2cb262dd385062d30ae37c8f0a983708140444c098d6a329a603c7dd0dc12f9e2c38f5497bb1df43bd86b70f7d2f2609f8141015e038233ed2d10d123c4c922930486eb008400e83750cfa198200cc3451e66218c6508018976330e45754b918b7a2be241dc09510752e1e53e8a73083629ea202c7c7080a1f225bec2ef217e3aea5acc38122192d1607881a30a992cf62c5834701e60542597c45926223c8a091c78b1d7d02a647a88f31192307c09180a922c1288e0ef90e6943714645b94a179b8a292a4ebc0d903be439c29f49c794fa2bc45b98a46937f3c7454349a3832e01d2075c0eb0119263e8318ea093170d0c82c80930392321a1ddc72b07761ec24c3c5b720da39b24bdc7871e061b82318c6311e8925966f38ab692ab15d435c8570929b198432f8221084a01d24a2ceaf24d61cf427e8570927b17c456947378be22b0239acaff0be22bca2cac6551331024639a8737002d023e2bc857308a61652046c08d0122023c00b493b9282307c3c9911d15dd24e69958e34926b1ccc398801688a31144754493195f22bac5438a51160a2c942f781df125716dc6d6492395520bbc549491f86823cca162ccbd058a15c247fc9411186347a47ec89f1a0523e66048ecc91db10ac656801f2369237e0fe824a91ab0bbc5a3832f0cda08dc294883491971b342cf48ab807600f44c589c4913f1ebc16087b2913b14648bd48878d622a7a43fc5fd13ad217617d836b0606217487192b690bb33c456a44d389a6152241dc097079915de6248538808f0d0c18c403795ce2a6c6688b0080373ae49774019a5d616140df811f090615da00bc017131e006400d89a3006e011c49148398d3e14d2403c6ed070e1e523dac5cf05671bac3c94047808e1c7c50b404785661ec201bc01b002e006401b893d131e011c1d289a3067d06e69a58536821f))) (q (ReplayFast.packedGroup 6 0x1a3c564856f153e2b6c20683b3028a16f457c878b156a0bbc1b88fc1183e492a0a2cb25161e05143c48b1d244a18a48d28de2828b2ad40a2827c93c71e2c55a496d99360c0a476c56f11d9248e70883811d1923b642e8af911031e2c909485d953e207e8b58b048f7733cc22185b120091e9e01084570a191e963578c048adf0d142c28f4b16621e944f1856e8f4b161459884591e96073496f456fa36215bc72a477b839a2dea3bac77d0f061dec35887be8ebf161c5ee47579ece2c02381ce650fae17b42188f228daf24d4343447d88fa2a5a2b4c585023a1e9a2a0cd031905149e5a083811b71140655a8aeb14a22a7c9058c2689fb115c341439b833e0a9c189839a84a30b44128449f806e2c121e5c2e722910e866b381f3a0c633ca012ca5515be009456641219fb616fc5ad8812804b2a2c5388025162503de24f9180806f07cc07b87830f76362401b878518ea15f45f040378f0a1eec0f98d891df603dc29380370d6e1aac3ab81210afa4e243c084fd1e4617b48c742cd8876432467e41f38a4e00dc35b80410d561d5c0f983cb0f0a150446d83a1079600dc3ab85410f0a0b34355850114ce2abc54c8d4915c914061e580370eae1adc02081f30a82236c28086ab0f0a0b343c1868f0c4e2b9c2fe88ec87970f2c16645578f0a2a9a2a0cdad03e707cc166c0370d562a6c3c18dae83e71e143c082451b6a00dc35587810f0a1adc34781f30eea29741668ac683e71e1401b86ab0eae1e0429387830d6e1a3c2a08e210aae08d47108bcb0ad210ec0f98aa88ad338847a1890f122a369444a8d211245155e5318a6114b610ec2fe92a28a8300dc355875707961e0471087850f061adc347857d1b4e0914218854125ee36a411a8ebb1aa90f2e3c280f70a4e1d5c56a8a91154e377431392d516f90e9e19d833913e6007412641f3874e2df207bc783006e1adc07b81f3157d09564488aa483e71cdc3c28d77154903de3c187bb01ee1e140f982551a760f2c6c684b395c230ec57843cb8f061e1455580370d562bd4531840d0a5a149c35b87570f76291c36b834300d24b6c102836915e21b4c8e78fe084ab14b407b81f3081a1e1429380370d561a3c3ab87bb0aae09542b4834300d23dfc102896d03fa2e54852812707961e0471084b317d619443d285b3121246a45248a65115a140c7bc456981ee1e143c1852d0aae1eec01b86b70eae1e042b4425583e61e142938783006e1adc355868f04a9155e07b81f30f0a149c3c180370d6e1aac34787bb1b1a095675f825516022b8c313843b10fe3b5a12ac52d0b6638b44628cc111224a220f9c7570f0a2abc3c1810995e6224457f40f78a5a149c01b86b70d561d5c3dd80f704aa3bec0848a8114961e1465d82e91aba155a084c7bb01ee095477d85270f0600dc35581f30212298c53e8025148d07ce5418a69004a2932084c5270f7603dc12a8efb081a189c0848a571472036429d88c5106a1e146a241098a4e1eec07b82551df6042451d81f30b6617c47168c491a2507ce01b868f0a4e1c0c107820912f2270450086270aaa1e1453a83ad0f02343c54281f31a8e1d7c48a885f144a19c43dc82f70c0210e23afc049081a2fc462f88ad0a763f6c78c91a083e701244808909121a2fc462f87b9144a3f6c2ff860103e51c0e02489791382189c20686d31c3e2fac4808909045e16ec2d988ad0f0a45d478c8a75237e22e2084c02502121e1451f42558a4e1e0c01b86ab0eae09545798ae114c62bd453e840d04221b4c4808ebf177109563c280370d56149c347875718e617f46d9825522cd155e174885c84ab33f446b8b6b17ee234c633843b081a189c68f8c8b08e62e2c12a8d4481ef1d5c01b868f0d561e0c476850101ee1e142f891ab10c22d1c9b340f78eae00dc34786ab0f0623b428080f71502299c6ce8a9881ef00dc35585270eae10342ab8a5914e61e1408480f68aaf189c293855714ae0ecc11a8b7d197d155e01b8627081a1aac29386b70d1e1d5c173855712ea27f42ff83b30ebe217c3d088810f0a0c9c07b836b0e061e0440f843509420fca476caf314c62a5457a8a7d0aaf0b9c11a8ca68a4f1e0c01b86b70d561a3c3ab87bb0eba155c1ca8dc51b9e37546eb852711da146454a823518ba36346b08ca788ca2cb262ec8ed0a32149c01b86b70f06155c35587570f761e1436b48ed8a4e00dc35587830aae375c3478a911b8a1d743ac8c5d10e62dac6538d7e8a4f00dc35587830aae375c3ab83950f763bec2938d6106861e140348f7f12da07f48528781074a23b45f0cad112bf2a9c4488ad291db1464433cd8f15ed149e3c185570f760e5477d88ed006e1adc6ea87571b9e37143ae87590d1e08442938b8b17c23602293c0370f06155c6e287bb072a3bec3558dd70d6e37543ab8dcf0eba1d6434789891422274456885270f0a2a9c42e83ad19d21e04433886115b24b3c5b28b6b10f2257c3738ff102b631e249ec93d15a1375e57a851915ad375655f85191575373e579851915a93716531851914bd23b65218519148d155e2ab8d890afa1eec3ab80370d561adc77e8c7527121e1427e85710bda1e042d544fd91da419404b84fd09de01cc386929c9b131e143c180370d561e0475f85aa8edf041463e45578f0a1d643c180370d6e0104355868f0eae36242c58dad15ce) (q (ReplayFast.packedGroup 6 0x2ad26a9c1ef08362aaa684c5fd1ade16f46728ab89723082c67490a688db282c23648bd89d60adc3fa44d98b02013c357845300350a6e29680371572042c0f7829b1555104e28c85b30a6e0ff401b8ab902162ac414d8aa5081a2abc9488e6515650a6e28c80371572118455685b7130228240858ab1053623145f288c9112623cc4ab8b9f0b3e18743cb8793096e136414b8d08853700dc55c8519155a16dc29b86b708c20a6c45e895112b6224c47b859f0c3a4d2c1f384d9082639cc28448bd955e2ae428c8aad0b6e420214dc0371572146455685b70a6e455c2968461130228247658407117a378c89490d11a162074458829b118623cc8478ffa853714642d0859f0536058404184a4917b2a9c2de851912ae25444ad88c9112623dc8ab8537081a103c6a485a10b3e02c40bf8aad172218740b084d9117935262f88aac9a8b1d9c4a08c1f0b9e061c26087929a4344a43da8d0b07de44543d84d1f8d7e3ed45aa4d13876e3932688c3b50f6130de2fd8c369a1f17ec6bd42a397ca0a8c8ab4d0385da034c1834ce98eb21d745f14ce5806e2ad266dcfd50c9e193410584048e0b1c144a64cbf8cc2253411080f50a9a1784861878c997715ec7aa40438086059e0b380c6994f189c1664135826a14e25a6c02916990fae7c183ea99370c849ca40fb8ade03ea2fbc78f0bed048606b812088cb0c845cb41798f1e3a720bbc0211cd503b63508464811b03b4046416d82da02320b3c167011905c60b8808c824b049404640e381c60232073c0e701190396072808c8187030c04640ad815a023200fc01f02ed007600e8178988300740bb4129803a04a2095c01d025504b600e812c97c3418c8b04b918b6630da204c5190b7610244664b3d95c229144c780d914f5284e57e8b090bde2bba46dc0a714a1235606491568caf195c37c8c5c916b0ecc539487f814e24c23d4cb0903be2952380c6b517cd03c6078858b0299080e10f82028cb32b7c5688aa71486307456946578f121ea438287010df2195c1a1865919b5195e3df8bb71d2642e42be8c150cae279a3d4c7010f0e1be437187a90cb2336c3d4c343164a1ea442ecb9115b51ea63c992ed12ad1c8e5d88af88bef3e648e64505817e2a320b7c16f0119127e93180e90631120e28b8c410ecd06f628b8bc2830f145c3d441558d3e38f20a2c187031e187a053c0a709062b240aa8585028a07bc58b8a1314da2b6c5828aeb15f216cc21d8b5311a62f946ac840907fe17bc66388f511ae2dac6618a2d13da269430e85f70a0a230c28c82870b3e339405887cb18fa22d43fc86770e4612920aac1bd10ba2a7c1a28145014e07bc57c849f0be22b6c2d9848315922c5c02080fb15d610ec8aa8cc3198e032447a90dd02a921760a280a703de207e40f8af881f7047c1a280411efe06fc07d41bd828a217490f8be1028a029c56d81ef15f22c942de885d037a2a7c90f8b1718722bac51689ed134a17b42ff86010ae603f43c48ab51bce21fc39587f890ff30bc6f388d512a106f60de9233150d21760de8a8724663e5a0dec145014e07bc57c8adb164a16f428c8483162e28b44f689a519e6255c4388cc71ae62a7c1a281bd074a0cec79980fd15d617f48ed41bd934a28b459289ed014e2b6c0a281ef15f2146458b85bd19e6255c4388d73153e30e43d98aeb0bda3d2a053c0a7153e051458b81bd150e3e5c51689ed134a2174592927313ed217668880a710b907960f28aea8d7b18bc43f46138192110a0dec483014e04c6079834700821214098861311b61094866924d063504c659e83470b1636dc0de8eb51dea04c2053c0a70b161af457589e71e96120c86a80411b451af62418145014e162c1a2877d0d1e1af477e4c5d8f12484a35ec5550f7e477c6c88af90a421e0486d40a78b160d143be86bd0cb631cc54381450906317457580a715f2148434785fd19462ad43c490da98e703cc93046bd890605142c583450d7a1df262ec11f210d2f866bb8be0984f162c3be4c058b961e4a5f8c2e70c4e1a547a94be18f122ad2127c1fd049d2f2e2db8b0496fb189c11a879712ae257448289110fbe28cc6bf8c8b07ba0f6c27481dd1dfd27de80c89f68907120c0a28a9f16fa33343c4927495cf0b9c5734b4d8b42167c0bf83e71699120e241878f14bb0d1452e4b7d89062ad46518a87068e1e3c52ec58d17b9120e5928b050f062be42f88a5d15d64ad408f83451aa5054608f8345166205442418c0e94bb2c942aa87850eff2ad40d8d1df1aed05160d8814523be1efc3c292a483cb3e5c61c41518676054c0a892c101e207920d8c14515d62df41a28efd22421dfc56d8b0f1592103452e8b2503622a1c5828bb98b8e3e4c4648f86836329745928b7d068a4484587877f15923bf456d840d028a2bac4f689a5160a3d1c8ef8f9303622f944648af911e6255c5cf878b20722ad252ecb7d068a4484587814515d6127c52e81b11a2129765be83450efe44840a2849f161e2b2477e8adb081a482c5438785156a0ba43c08a5c96fb05145adca9f15d633445824ae78422248a52ecb1d0f0618a46ba8af8944b0b9c1088fb288ab1a9c76e8b9d0d4e3e342c58c5508aa3c7c33e49f387020b9c6dd4145828a23b63578540828b15bc54f88ed0082184c0a28b0522d634420a2c8ed25d61a9c5928b0f0b0a) (ReplayFast.packedGroup 6 0x2f0c2fa83b50ad50e7601b8ab9019a006408589aa839328fc0d2caad006e2ae40ce8aa7019a0064085887714e906760668981141227240ce8a75034a28fc52d8ab5006e2ae44898aad03be4dc44ab895b12ba205447b87df26023a5416d81c90b0e189430f8aa50a0e3fdc26e41c994b6069451f819d14ea006455a8aad006e2ae448980cd26e225743ef930105b63a544ad88f712ae20540ef804f0392260450489c9076e0e74552876b2016141c39a439d98ee108c7be874b218907261ce839f1556067492781a5155e28fc53a886b19ca2ae40e4891312ae0c2c06484330b0e153c1fe8787120510ce4c08a09139210ca1cfc19d249e069452d8a75147e0e7443587df19ca2ae40e4891321f22544181875d073d10ce5528d3321290e7e44981a5147e033400c8669130228244e49301155a0b6c16e8e950be20edc2cf80f71b790e764ae8ce50393067453a80cd26e22ae20d2c019034a0d1422e8ab4834b296c0ce8a75151a03344c08a09139233941e58ab8833b006455a803702162ae2095c343048e0ce45ca81c9025503361cf8aa700322ab455a803701162ae42e685cb034a06742be80cc833b06945468ab5006e2ae41cf8aa70032022c53a85b1130228244e486130a99033601b8ab900321aac2c58587019a2acc76c8cc52115033651f8aa514b6012453a8a8d24de2ab455485f51b6200644c08a0913920e7433e822b0fee211c8a284310866201c066819d09c50e7652d8a75130228244e48aaf249e1b943148d33169e289425d8d0b045a17520d2caad156a00dc55c85b71556006404586ab073e2a9c2d881a50afa15bc78a860b209224d46f941a5873e2a9c55a8019155a00dc55c85cb0b9a022c53a85b1130228244e48aa914b606942a885490192162c2c38a3f154a077c3ed8813102a307c44688f51a26402c6b941a580322ad4355839f154e16c40458aad006e2ae42db8aab0f0e0e741fe8903209619f41238a17083a162c2a28d4902de06949c380c69a931074212904b0d561c5c3f2807505920a843b98e4900e242247b94a1780320e7c5538ab50d5616c455680371572412c045867d048e2a9453a8a5b122615343be80c9068a28fc0ef8ff50fb603ac40987e518d641a2481cab31572244c5578a170402493c3728902998b10c411587f6882707f4111439f8a5a33948e6429b96be1d6c6bf40198032104c1cf81ef15562ad46a49151073e07bc5558aa7006e2ae42de84131a92146451f8aad16e60a6c53a441388262ad207dc58501f5104e556839f03de2aac5538037157216f466285f108262f9446488f312ae1ecc6aa861e998b2a941cf8aa703de2aac01b8ab90b7a00643588cc5156229d44d583a112ae03646638a3f17360d146078aa89aab0f4c8b04d418dc60b22662caad073e2a340f78d54873f0e7c00c8cc51a822ad43588caf0b1635d451f4d41956a33145528aad006e2ae46bd858b0afa28fc6a08aa89af700dc55c891314ea00643588a5b15623314552869b155a0e7c4c08a0913921df41a28a3f0092077c6bd81eb1a822aa49c4908707fa03f409f8813102e20546358bf71c22425c7cd8f19076e0ed459d4d4183be2ac46b085f51a822aaa6bdcaa514b60124558869b073e00644c08a0913923ce41fe841d1a862aa421d85f5221e11ca6a1c125210d33161cf80190156161c5db84230d6a013c24b849309de1d543a58c928eab133c649439f956a296c5468d7b14ea2ab412280190d622ac411a87550b0e264c2118ef12522124c1cf8ab30862331462b475594b62a346bd8a75155a0914558823500322a94098869b147e0e7c02481df0afa3314848875501fa350c1964d7b806e2ae45588a5b151a08d454689811412272412289f69aeb2ab42be8aa90bea2ac45528e6515661e0455c87871556077c6b04d73968246bc42d83b516a935862db8b6c97b3421c2a74b6d8bde37345cd4019955a00645b6922e8edf331c488855d0aca322c05d876e96db00645548ab5006e2ae45588b6d155e260450489c917b2162c2c38aad147e2a942fa869308760eac659872b1aba331c488855d0aca26bc64580bb020a31f452d4d5d92ae051c6a9c5f5205a344c3fa4bd994b600645548ab515622db455685f5006e2ae455786951bf62f6455585211aa60d0c3af8aa5194f30ec8558ca697b32ad45588b6d00322aa455680371572357418f8343195e0d2c1d3cbd91c7e0e9a6aecaaf1bf61a544c08a09139229d492789131a6a1bbc5d488651c2e34266ca830a975317d44ab8e891fc6344c44f8b5480332ad401b8ab116da2ea45558d0914b62ae455685b70be22abc34a8dfb1aa60d0c00c875f147e0c3c5524d5395722ab42db8aaf1412272453a924f122626ac69a896d12ae2544377875d05da0bac4328e1711262d341854d09955e2ac452d8695151a2db45588aaf046a3a6c2f68f23170a10c407e8c8b122e1e84122832c998b245c3d0832d1ebe3a6a5d4cb6d0afa2abc55a803715722ac452d86950f0e2acc6d086e517523a9c1fe8cc5086215c42f68e6497531b9431385b10f261ebc4ab85ed12222ea47914b6d954e07bc555851916da28fc55685b30be2077c5b9861f14ea23d4464841325492db60f78aab16da34242c28a8d068a2ad473480fa9a132ac40f78aa715562abc5548d09154a354c54683451cd2)))) (q (q (ReplayFast.packedGroup 6 0x27ea0d3ce890e6904de2f885b71292313c47b8b9f080604da033c78f0002079c0d382ef0772020c3348767128224fc60f8b472222019a09bc1b71d021142033cc4b0f6606dc2fd89f300a6414c09b8066834f2acc09bc6e5155d019e4f48cea800304dc42f878f0002069c0339338836f1bbc3758b0c834f38cc35581d50d0638cc3a58735026e217c3c78431010626ac05f8c0313f6033209bc13708ae157c0db8127067e339c33f8e550676024c0d384590862075400084611c661e3c100856f0e96184c39a808302e6328c0ef8773019a1e2c2b9812f0bda24aa100c127067e08ac71986e30f1e4ce46b18941128e307c6168bf7055e184c48f873507020eb41008171018e1e2c073812f22c2201a157c6a3009209a43078474836f069c2af813708b210c40008e330f1e265c00b833f055e03f4270811f0d1e1aac309933919ce01246b18fdf128e25245fb8c5f08ea04fc5e284bd18da06da0d3c55f026e116421880011c661e3c0d38997002e0cfc15780fd09c2047c34786ab0c264ce467380491ac63f7c4a3894917ee317c23a8c4b0f6604fc25e81af036f06144f941a79c661e3c0d3856f0e96184c39a80830702328c74a80cd0f16222c0978c1f17a5069e3c787b3034e1e2c09785f10105069e3c7933919ce00046b18c4b034e252c3ef8941183e49dc4bb8791098606da2afc13708b207540008e330f1e0e944058017078a157c355867f2672339c3018d6305b625044a58c1f0fbe15ac3c883da8abf04dc3c784591016005c1e281d50002118471981730abe1ef2405c3a503aa0abc12483c30d0a180e719878f0c061aac99c460399ce07540008d631282252c4bb8c1f0fbe15ac625879109864c0c4f9455f8e9600646518734826f020c71981d50f1e04dc4579338826f00040ea878f19ce358c4a48c4f18be23dc2af85791f7a17b45638b9f0f5e227c79e87b3025e0edc2db813713e5157e07e811f1e9e184a228c89f13e50756041878f1c6624d40ea885f024e1c7c6f6812f17a23002000ce330fee0004191c73108a100063fb890310be38cc3568001089a1a0c0eac71f169d000671987f70d5a00040ea8935262e005a0eac78f06461cd42af8603267207543b346039c66328c00c455f9c661ab4481885f0f1e1e2c341812f09071c7c49743239c661ab4697855f0f1e1d2c99c876712822f940ea81710f1604bc063808d11aa201a0eac1a71206217c6738941183e49dc261879112961f7c3c782011aee0eb43018977036f0f6c16d89f280031fdc218800103a904360b883668003157c481885f19ce0694041813306421e3c99c8767128224fc6278c6b198226ac61d8483173e15942ae83a5007602ec00081b7021a148c19d880b0682200c3e3873501be0c8a0eac4310fee240c42f878f19ce184c0418cc526721d9c49f8949189e330462f88f712e226ac2418b9f0aca15740ea92a1007602ec3ac85230de21bbc34f81d100c610445eb4cc59206217c0418e330f1e1d2c39a8ca3019a26ac63bc9fb180714842db90ef0ab92f463409131067d157e481885f0f1e38cc5e8843118064ce43a5873501fa217c3c78083194603343c5812f0bde14842db90ef0abd300e07e8767127e33044d5856497a3240c71986ad0d061c7c42f8b4f93561eba481ce330d5a114c6978b4f024e240a5a7c78f08a62d5c3098bbb0af215d440385ed0b02020c99c85c71ad52d3699e9356958f182c3048016908f2c2c3728b148e970d0c02241f7a3d607dc1a28ac703de47a43d785ed1e963b8a33cc5bd054507de5858e21161a1bac3768a2113c21e3c2c2858b0b1a020c8e9885f100e07bc3fb85f50a2e10ec097874b108e330c46988d701662f944618b6b1f26167c5a686c903ee19e2574c6c90b3d2b1e719845d0b1647a404191eb075605445724ac383de1854512c78b142f02fc06641d5961a1bac3768a2113322e7c0318d0b117e0754636850883ab28844f08b0d0c46075488a83aa93f71e2c0974903926a13f409244e188ae11be22c8127262a049221bc2f109c1046622b8459023104de3928403161a300c47a40679356020c3b38949189e23dc5cf8f3d00ce100c4fd408392062bfa033c78f13561d9c4a08c1f0f224bc426185b1129223dc950893f0f5e33044a38bf718d61d8423085550b9a27ec0418c6d0e4a2f0c637843713422c3429285650de21a743f68c0d08de203409b83fd0c9604346df80670e6927ee44f8d1313e726dc58686f125f926de37686e525f526ae2aa85f523aa240e3728b0290ef18148a6485f95d21b945724847872a389c42f840d112a1d2a403cad90dca2b523fbcac70dca2b0a3a5cee325191216079858b090a43b239ad2f31501184e52786e5149517564ab8c4f0ece1ecc57d85f1160d070e2ea81c31881175606281c3003d15ae13e8ec124ed138e30e861f097a27ea26eccb30e52454a25dc7631842090a219c72917a10e7e1d98e10873b18041db87b283930e048b041a5868a26da0cec0d90741033655a8019819a00644c08a09139200dc55c81c9000629d40d28a3f033a0f2c52d41c9806e2ae400c81c9021629d20e4c1a5147e06745578037157203344f98a5a833b067400c86ab22462a320cec037157200640ce8aa7019a19a450481c9026616145568aa924060e744ab895112b6232466388f71876) (q (ReplayFast.packedGroup 6 0x29f41aa88b514761e1c53d871f151219a452b8a0112f227045428a870e4e1c947ec8a7700921a8c3b689471292252c6168bf718be1f7c3d991a7035e44543ff8c3f1146077c295814107ba141c79844338866289453e443394e60d668b58a7e86ab22d43d8415195f226fc46d409990ba33ca041c2e707663e9c5a0406795322a7431480190002019c041834914b22a5c0858a9b01322a3c2c3815106a9026654b809906ab243c3818e071525026654b8629138a28146338c1f036e19343e18793152611f420085cd0132149470142cd836e07de4878702836f319c60f864d0f260ff49c8415198ce307c32691b30f25020e0338a990032000451e8a591a6a020c0228a7281072a6c54e8083151e01244be8a051a6a29cc54b81df06aa204c453890f027e05047cd87e90fae0c3c05785ea81071adc61e40679532019c52c86a10d2a2a3c4dd8a9a80cf2a6400c834914b21a540858a9a80330004099858b00322a6454e862900ce020c0a8834714b2273c1c08b410422255c4828865034f3424329415188ba2a6c34a8a58810739a4099834714b234d44e7406780322a640998001151e019c1a38a59139e1a8469a406780322a3c54c800108ba2a6c349813114b234d45394019868a11747348041090a00642c58e7914fe0eac0a88a7a8033162c1a2877d0d1e00045a08957122200645868b0b23ee2fbc3eb40199682255c488858b068a1df43478d3514d2054469540018f1e38cc03387f706b24ce400c861300024a1c0f340018f1e0d6499c80010032184c0fb86e5145227a45d683b301061cd45738ce681071e3c1ac93390032184c03387f70b1a38cc35b90668033019c3fb8e330f1e0d6499c86b70866201c2c3808303be069c2f8812f059a1e3c1ac93391c6610cc403808303be121c0d385f1025e079c3c5801905de326c6c541a780ce1fdc3c783592672161c71986b7010600040d3861f0b6e04bc94985870599069e0ea80670fee38cc3c7835926721adc00081b711e6307c44f9293061e23444f98caf034d121e3c78359267238cc21988070106077c03387f703aa161c35b80011c422eb40db885f135633440f38caf19ce1cd424385031cca188c4f48a29161a23d447988fb0d2a08444328911183e1f7c26e90f91a2635ca243c78f06b24ce471980670fee10cc403808310be33440f386b70b0e32bc05f80cd0e6a04cc02789ab092a10c463b443380ce1fdc3c78359267210cc2c080010a5a07bc0978e330d6e020c0ce85f10e6a32bc94944338f1e0d6499c80010a5a07bc09785190b7a388442f85fd010606740ef8cd10e6a187c0f388f306862da21acc08303aa1d9c8728941183e06dc468830f145e27ca187c3b71cfd08ce1c285cd140d019e3c784610002019c99c8b4d0ec608cc1db87b30bf6020a119c1d50f1e019c99c90e508c200045a68e21128e2dac2198941183e06dc4f983850f2e173404141ab8cea0afc3384153876e4c0a054c3412199019e3c780a903ce019c097916b010502a60d5885f08c20004054815304663d2c8428b308467184c04182330e6a1e3c033812f0b6e077c67981f392b623dc8b440a98f1e019c09781ab10be11842be8585100e184c0418d670a32077c0ce8735068602a48b441538356217c23081f31e960d1408f8b310082054c27d81c125bd07ce11987350f1e019c09781ab10be118400086132712201c06c85bd03e508ce3c78067025e06ac42f846100020d0c6738041029e020c0df85f10b6e0c3c30940678356217c230800103de15f404183590a9e339c0648233090e382430981df0092050440a888d1cee019a243c0010afa05449c444518afa1df46578345271108ce00081ef0356217c1ac8ea721860a0c04181d5175a06dc9838233090e363c3d8895713d228a43958bda86b306ac42f80830f1e07544688bad036e0d640f393070466363c3d8888d13d228a43958d790fc10d6600081ef0afa1b8c02882cd995e2892119c78f260e079c488887103aa06ac42f800103de15f47108ce7046a3d0c6cf832c83571e3c0d581e719a2020a0d5c1d5087611840008e210f1e06ac39a8343010608cc097852116a616dc6b088d303be2da4309880700821212119c0830bea06ac39a81d5087600045d681ef063e184c73289e914522c343788693075632cc3958d5319ce22a43b780490a3d06ae0ea84610002339c0a781ab007a08cc166861306b22c34510845108761f5c6c78915076e22b47f1810e88a300048f483aa86b307545d681b70dca1bc41088a29212a2ea404142cd99ce07540d58233007a00041c08bad03ee1b941088a291356020c6598d5d10ca331c181875d19f906ae4d5800108c2053c67381d50876388433a89171092418417d905b122a22544878c6b183e0e045d681b7059a26bc3ae852506060c147fc818d19e505162f785b7128224fc4a48c1f198223dc3cb8297118614842b081450c3e457c46c85a1035602e46858359236d0abe3768e651b1e428c3eb42018b863a1a0eac001108d019e3c580cc800338cc3c7806726721aac0ea80830002079c1008cd110be15f43be810b069108063c780672672075471980830002079c3558c27068e02fc066916b13f507563c78067267238cc041800103ce2b0c8b5812e80cf019c041413791de181a033c0670f1e00040f38767026e) (ReplayFast.packedGroup 6 0x1a347ce8a0c8adb1a94516455995fa39ec5774531a47e323228ad0f10c3d136626c85c30b821fc226cc7970f260e1437787f0892b0494063447f93e226a459d4377a6221dea0fccde90cbd026e516809b146231ac60f8b410dc627f41d6807b00f201dc02b805300aa26d45108b8f040a30ac7bb92fd1b1e308a04dcc6b00ae014c03c807b00aa01dc04d92fb139627f204dcc1f01361b8c0fc8a1118d62e3c5b3820507fa108c330868f0eca251c5fb907a83f3307c6e38c1f0b7a026c03c807700a621ec635837705d20eb418291ed241a034c298816311b2208c42781f888e71a8c23943e987d23eaa225c5c3140d0fde4318bf91e650f1e1cb8d4a85eb1eac71780f5133d0b5e31682f510690b4e3e987ed10461f2c1f38e50855f1bac157419f854e067c03a424f8036093c357931d0b1a136458782d30f161e1c23f424f849e35dc06687af0f120142127c01b15b607bc2f689ed134a28b45368b0f11b62be45928b170d2a37ec31385fd0c0217fc2de8aeb073243943fa8d0b05ae3e5c3d6824e87331bbc2ac842e85af07641c2868a849f0d0c2258a5d199e44c485240f78f123a8a04cc789142d006e1278c5d00360e6412780a7009e0b5c0f78a87164a29b4528921315b62be458e825d01b214642de83810132453c4ab82ed10ca03dc5ac4399849e0e6402892130f16180a1ccc24f18b90b965288a9f21662baa127c24f00a21ad400d858d1f2e1ec216bc6b50a290b4e7cb8722849f029c027824f19aa1e1c763827f8f12033213cce85159d093e3c480a70036195c35a86610cbe088410f824f084207bc02780cd04f215b4370897b09da12542c08ec6849f07bc1fb8789049e09e4370871f05a60b548528b9684f303340f78a2704f24294592837125962b6c57c858310dd093e39f8c0680371e1400d40e98d6a304200dca170f061ad43c2871318120e6400d88c70cc209143cf80e90eed006e35a801b0832197c35a87850f3e41443bb824501d31604391401b8f0a1ad43898781043e09fc6048399111203a402382e5078e0914391804f0d6a160400d8cd5089e093c2f382d7002e059e70a8166892710c4249476f8d621d5638b894c8e8f1aac84547358f0e3afa38ac0f309dd050e0a190868cff03341bb914e8c27304c00183488c072be44978aea8bd71efc5db45e5820a040459d45e18bca413a2b5c587237514061a28c26829b1efc5ce4107960a1e0c57c889126f90146028814d164901462b58adb11b6014454380d9145a26944f68e7d07022ad43c58be115f1014658e92750e3e178454f80511bea08ac083878b103d041e54f8f97019a4c7c177893906e221c4837405191b6178454f805115d6041c2b58adb161e1e3c912847f0f162be47768e751d4111fe58e8629014e1402028cb0f0ad62b6c053927509b22b2420688db163a18a43c7922500a21c7c536847f0092193448488ad1cde11ca2f0c0510f1e16363df90508b07307c8b0456b8f1e01442b58583150e1e3c028857d15d62c143df8cd120a22a7a2c1c78f014e0bec2c1857d1262147e3c5851e8b0701443c7856b8f7e1dda2b1c3b703a646ba200c4311cf506c647a81b084a741cc77641db912203320d8c5f105ba09247c28f3e80a301440a6c78315f22c142f8878501cf35dc06640cb8b160664073814c80a349d435380cb161e2c7459286290e2a0144912856b0d1e1c9c39289ed134a28b446d8ac914da01240d88aeb04a614d46a78e990f862a1c107840d15b615f4582854f0ac606dc0648a9f10263a040a087f503b6342a129c1b115d649d435380cb164a1c54028922516ca25643c985b11d4e3d1a0d8c0cb13c615540d840cb964a49d43538b0f0d1e15ac58e8629244a27b44d28a2d11b62b245368af90e4e1c94129895712b624146a78e990f860e741248209041e10043fc8d0b0f960e142e181d902b2032c3f94253945a26944f68793028e094a242c347090915ae35792748ac71e0c919455f86864b62295c6a70f4d117e353865e88872be42c28a510afa16042c2829f160a2b2422f8a6d15b617c402484431192210c8ab815101920d0c023831b06d208148b0895b11ee1ecc30e83a508d62ef4852444391ea255c221445f95b6146429b8be5119223cc4ab8a5108871e5c3c982971a1e17c44f689a511f90a7e3c7857d1e8e15f46b381ef0116289212fc4070ca109761da8f6281ef083451689a513da03dc129c5c10b86342c124c39d0fea445483c40f7945a26944f68443153e0844587820d040a0d4c362878f05f633cc4ab895112b6257440a8911189e224c3ef839d01ee05ec0ec90bb235e1fcc129825d04be0e940ab845f02721d9407e8b23067e395435382490cc24b8414f836681ef03dc2d1859f02c217fc762451f99460332277c31b0442266c18c449788461ad42c38497092613bc3aa44e19776114c24a83350e8e1a1a243c2cf1bf21d4222ecf390cc6197c0fe87431be90e5e4b9839712e6088418e8973044217844cf85470cc910ce3b38aa0823b32742c184531f761aa408e857109fe46b21accbfd0af10d560f48172835f00dc46d40d194e60d642198a8914ae29f40d78bc714e628ec0838a8906aa1c7c45a8a0112f227045b19171065a1d74179822b057e1d9c49f8cc11786393c2b18b3908621f1c343909914ee034454341af8866))) (q (q (ReplayFast.packedGroup 6 0x66611789d90a420662117c03d007e08bc46b8b6b18ae1e1c4f4422f93ba08a62fa803b007e1592113c6b113d9086682f89bc83331da46b2903481df1aa42298c83091a13cc4aa40a185e24b5a04fc5a106ae1eca04ec9c715a1026e6708a7e80f72be401b8afa80f3198c1fa8b8080ef173c7644057808e009c01c8b54808f011c4fe4055872e154421280110639014e638813e808f01dc03c805500f6014c02b809b1846011c5188699033228d43b2894b0fbe02743908a2918a20dc4343409d80ee01e402a807b00a6015c04d8c23014202740238a310d32066451a8765128e30b41348235140a08ac4a587df0f62027c4fc83a501de28041a08338813f01dc03c805500f6014c02b809b1846011c5188699033228d43b2894716d6089c21f87af014202746168269045e252462f82a91362027c4b485e7027e02bc2ad8b510ce21f5c41b89210c4e1bcc10c83011d21089e03b807900aa01ec02980570136308c0238a310d32066451a87650f620e94050809d128e30b41348235140a08ac4a587df142a08a411389f88453218c0778a00844f01dc03c805500f6014c02b809b1846028404e804714621a643b28947185a09a411a8a050456252462f809f0b2204fa0ccc199129223dc50e8783143217c49504199808e28c403b807900aa01ec02980570136420c6114047808e1b8209cc58b1e9a368c0e08198808f011c51640ef87023142023c0ef1402026c09c8c511aae0da41b883a5141215b400fc8c7008e429461881fd049a262c92082cb06ce1e2c0c9801e827303bc500807700f2015403d805300ae026c61180a1013a2234447884311ee04e434786951442089c1148caf040a281411a8262845301dc03c805500f6014c02b809b184630ac97e81871a2a28120c3c3431f8504e64548843102a280403b807900aa01ec02980570136308c050809d013e3eb41348205045608d45028343172a0c6c07e80c9027227e47348863227103be03b807900aa01ec02980570136308c17d838118a2223442180ef25f61a5482d40ef830e28a41c08c511116307c44688430f1e01dc03c805500f6014c02b809b184630ac1028fad0d3628340778cf2830f0e04628888b183e223445488430f1e01dc03c805500f6014c02b809b18461c8c37189b719e603bc506869b1f5a08141148e2881df16c482581ef1e1d028e20b85488137028c0778a310136081402a805700ee01e403d80530ef64bea077c18700aa015c03b807900f6014c05192fd145a00dc51a89b7006e28d408587231401028e51683d91462026c1028003140203bc32e8003140200dc51a86a7141a028404e809f04c608ac6fa867d0d1210c405182270afa161447a8a1113f2205482e40a38006280401b8a350d4e027405187770e86197c1c083fd18a2223445484708cbb287401b8a351082307c6518a090f162f4c50c43d981de2834351809b040a0aa2077c0ef013628b41ec86a90d123aa438f89350e66237c32e8a150f5e17f44138a188cbb049c5ab8ba51cc2023a1ecc6a91e1a28741ec8541142903be5168453142a1134354809b01de28c40018a1d0ad60f643428f3703fa1974643934f044503be22980ef142911de07e80c681df28742fa8be91dcd026e02a807b00ae01e40298077030e4bf40778a010e2628c43cf8a3508ee026c510447784221a7c41c8c851f59026e3898a3101de28043cf8a35145a1a947bb86630dc611dc3518a0d084628443b38941183e026c504873f0f2511de3898a3117420ff43718713146203bc500879f146a2fdc23b8a0d084628443b289410136282459b873f8b7a1cfa23bc09d014611da3cfc0ef14021c4c5188a2d00aa01ec02b807900a601dc5ef92fb04221dee34f8fad185a251c3ea47138e261b863708a348e27061c0778a0100aa01ec02b807900a601dc97e87130e451cfe3c58a188e470e0442a8c508e2701ec03c807700ae014c37189b70d4e1982370c037145903be0778a31145a00dc0858a348bcf179c63087688bcf027404f814081df015402b807700f201ec02980ef25f61a7c0c38713146a1b8497e87d50bce25244a5836918be1f7c18b80c9013a027c0a0873f13f115b61d98a0481df1b84064809d013e15b43b38949145a317c3f2814101de27e2389c6e10192015403d805700f2014c03b809d013e1c4c97d87d51292252c62f87df028227e439183170e7f0d0450283b31aad1c8e1b48c508e27032404e809f0ece251c4a48bf718be05044fc80ef133e199433083fd0d1e1aa483d46e18ece252c3ef90cb18a1179e75b876284530ff483d4227943a4a848af85f5053e28520c3c5e70f0228d41138a310452288451686f91f723ddc1fe820505521a8c506910b1be228545088713030d0aa639f8764845328b405082271462027434f85e70e461f52113c781146a089c0858a2c844f28b411382291ef62882114ca010f0228d4114822b0552210404d86878f122822154c2110142027413142298bce422a113c5e712ce1b84113822903fa01cc1548a2d0e5e25ec34347738df2131c7dc46e192ce179c3708fb914591b862f3865d145a131e39787870dc2131c7818ed88e7f2f347d64723928e30b484682688e2716f43c38a188bcf179c51886ab1459179e34780a1013a20644a38c2d17ee09a41158a2d0d1e0274051872f0d5a) (ReplayFast.packedGroup 6 0x3e002800e86af00143e3434b800a1f2a197c00516a10cae002804716710c6e00280470ff10c0602380050fe90be600280470ffd0aa600280470fdd0216002804701090a3602387d28513011c3f84063808e018a131c0470fd9096602387c8849b011c6854239808e31f2117c047000a1faa114c0470471089e01b8a9e843310ec66141d5808e00144c68a7b14c22bbc1e58a92827b011c0028a8115324c2c4cc8a6722922c4a09bc5f70f2502de00282f881034cdc7a88a6680ff353c5898adf2692046c328407d95fa2c4c56f851902362faa029ca9f006e2a8a01fd25b156d00f6023800510f60bbc5a18e1d07723b3488883c109d63b6c04280bb016e214446c8e5706c60a247f640399d2e2c5a004c35b06c6060463f40078f162ae2002c00713e22f1c0028301138900164ee800713e2001402989b8800b001c4f8807f13aa26f400289e5007200fc0048b57139a358c03e803c80ff001c4f889dd20ee08a203ec947040a2fdc23989ed07fa096201ec00713e200f401c86a3194a358a004c009000e27c401e803913c21f5434f8947185a418413389c1040a31ca004c9bd000e27c4120807f000e27c4004869f13c21a8c4e689d1000a2794660807c80ff001c4f889b900a6277203ec11d1b3500ee49a91928013274400389f1225a001c4f8876913a200144f2803d007225044a38c1f185a099c1028009138241844f68bdf13ea435c4ee40098012272401c803d128e30b4133820517ee00144f289d1000e27c401f83ad13da1ec438f8fd9139a11cc20689e126d21a9403c4009808e00244e28039007a251c6168267040a09a4146894918be250460f855513a2001c4f8808100fa00ec4b0807f123e26e409e813f01ae03248b189f51e920f541eb87b30f2a281c8b084c3026d01fe00289e5074a0f0c1e2801708b227b449a91b906b1002601e893f168e0aa2003c9dd00123304003822913a900264088009139a001c4ea800513ca00f401d807f138a27740ea89b9263a2704173832b10ea225411441d5807200ec7a4407f902200144f28009139a00e401d89dd00fe270498e821880ff01fc4e888110012273400289e5007625fc0d289b880ff204400289e5001227343578039007614041134009808e001c4ea800513ca27b44ee803713ea020403f803b12c200fc2fa856511a6331c60f88f51e7a0eac00489e102162e7c4e090a90f920e044948d510e59002660f803713ea00144f2800300122702003c26313ea27b44de800713c200144f281d50d4223b44e641d5800e278400289e50216270411789d91a6a1e1c0ea422f93ba001c4f0800513ca00f401c85b70be233cc665895712b6271442188f70ade26e402789bd1d4a417c28186a11b0e2732003c9dd000e08bc1a189c1000a27942b789b9007200ec7a48813183e27b401b89f5001333cc65185b700120332117c22f13b227148b589dc845f271400289e5049a08bc3c58464849b147c4e0422f80061e1c028422793ba08667a489b8800f00144f28219000a27943538c19000e27643c589c913ba303c4dc89d101b20ba43c189f50b8e19fa003c00513ca27743538c0f137230644e880390076089c467881b000e41d44e04007800a001c4f24227800a279478e82199382001e00189ec800b086418d800513aa08bc003821901d2273434d89bc843308bc0038669043218bc31389e913c2195c4f686b105921dda10cc03d0072152c48b8849044e278410c822f1382152c11389e1121e319c48b8007000a2754334832f138a0d0c63a824d182e160410289d117162732197c7a1060300f4154c03b1ba5089e48b87a1109200144ea822f000e19a401e80390076089c4e089bd04ce08141268dd3138909366c68343182e01a2113c9170f42245462f822713a222ac1178007000a275401c803b1df641d44dc4227845e001c00289d5044e3052117c22f13e1014e01c803b03be014a117c9bd0d32001c01e8039007e1da44a38c2d17ee2dac1348c57191619dc16c89ed13d2278438f86f90e9e1d4c35989cd0a0611d20ccc57b1911001e003803f007a27c43de8767049a251a003c199000e278401e8039007e0c046458917109208620ccc00713c200f401f89c113da27740cc872113d208bc1808c8a845f00dc4fa800513aa19a401e803b121e245c60f87a10f1227246bb8891185e0cbc2f689d9053e27141a58cae8333379c3d780cd0be20022003c00704c600f401f80bf019a066462b878913d106664ee89c113ea243c60f8cf30b6e00263c589d8800f001c13189f4800f277400289d50cd2001c4ec81ef063e15f44dc80090ee21dd2004c00513aa15f401e803b007e32bc4e283b3065a21cc4388b6b111a315c73b827f13d1001e2f88e6513d21e246bb89c8800b066400289f10d3226f2002c03f007a08bc4ec8521007617f42b388d716d6315c46988c3183e02040048007000a25844ee89ed006e27d42db859f0b420aa473687970de21bbc0c08d4c855308bc4ec8521007600fc2fe856711ae2dac4ee89ed006e27d401e8c5711a6230c60f896105510c6e4f083018d2a26f20ccc22f13b2148401e803b12c200fc0cc89f50bfa159c46988d7183e230c5b58c8b0cea18bc4ee82a9808e16dc73687970b3e168414b84b703022e320ccc19913e2098e01b89ec849b1e045b58c5713d1)) (q (ReplayFast.packedGroup 6 0x2bd430a8a7c813b2b8404e8af51c0e30ec57b87891a75027675f852d072a1d840d284410686027403d8f0e88830694357852d0ec21de403d8ebf072a3c3c3df861501390a7e75388d71c4504fe2be8ea713ce17a209cc0d907023e1c4648865088214e2086c0ab008204e407d4089853e26444928afd01122be43588af1021a04fc0018a7d08ba0ff43968a950a0215bc5688bb915c11cb63dd87b108ef08ac38f8ec0827f2be4358808914c6249457e8af5027e4bac6078a7d068a1fb209fc92515fa022457c86b115e2043461d8ae0821b0e9407c83450a02303c568833b15c203f47e9874511a502265318a47124a2bf414f8af10f7e077c35880890ef6000c2b58a7d08ba2afc396841d009201c437186f90e2e1d0c5a0878d0d0a255c123881501d605b423b813e80e31ac42b580031eee259c48b878d00e2248c1238b2f100e4154880407180063ddc4b38223054e0a8403883c5021901c63588071100e39223bdc089148e24943bd829f15ea02fc0668afd14c629f43c48af70f7e1ac4578883d0dc62d044ab89111c0e2b843818cbb0d362afa41ecaf5053e2bc44928afd0ef629f453180bf019a1fb43c48af71b1e0edc390825d0f7e1ac44c88df10cbe2afc212841d00920eac5708d431156421c99f885f01fa01d426b8f4902f60c0440987f121fd1fb64c88a9501f208d43dd477b95ea0a7c49287bf0d622bc40ef877b152a03e43f68ae10afa298c11a883d10e224446cb832d019a03f43c4857515ee10c462b483d924a2bf44468e7712d11dee57a8a630ec226441a18caf1832498c82c8e1915c23afc07e80490d3610ec09f855b1021022614f89250f7e1ac45238af115fa2b44787861b206229f4066861515ea022441e83431b0a3afc3c48e6515ed02265318a4715e20a7c49287bf03be2b447878afd0c3629f430a8af50ef6081481880cd0d62264455f8cb500921a6c41e834320b2022407e8957027e1e248948cfb102e2bdc433cb6b1c360aba41ec92515fa40c406680f912c11dee3588187185603e4433472d948e2a5407c899105ce1cb4570857d1f4e1dea22ac1df1b550a7e3b0807b107a24cc57c86b1107a115457e877712562bd452383b3053e2bc48188969819a25866c78930925720f449589338fda2b82495c76100f62bc43538c1515a211545238afd0c3629f40858af888ab24ac22a8af49257298c41e83b3132208d44928afd0f7629f46f58c54907b1d8441e8a9512562be2106c20d049924ae3588edd20a2291c53e892b15e124c63c48af692571ac43bb8a630ec2264430d8ad11c3230545708ebf125235045a049298702077c6d585cd0b96255c4ad8865198e23dc84b89af113e0c3c8a58567065511565ce858508a924963b0807a907b01ec57e423b863620f411d4923a6f6198248bc6a50ee52456052855092071f2412648fd9fb238145dd86ad0e621ae235ec43b0d79044e0ef8f4902260502477cf070549237e2f685af1d7d235e9c9908691ab228418d48c78ae62e546188575039a37ba45ec12520b122be046898b1da522ae9c79086912b388c75380c91956421a447c6b1014d21d62c583470e2921ce734883980821212252c8390949217e308938c847f0c0411f429d80e60a7242ec08d0a9921563df905103c5213e04b8093264d211e1a48c18908b0c4c2a8484394e6334453d483991660caa41bc4571e11052e97a894302961442418cac10d362c02413ca3d151e3d3c52c481f866a031a40dc06f26d60a843f241eb83d60232277c0f3068215fc277481981ea4b3403a439b87361992405c89114b5201e65e89351be6005a2a9c5890aa51ffe3c28aaa8ff3267439089a08fef33dc3f947f5a2da2cda3f9c0010f25010e02189968fe31bb4375824c8fdf051c894824c8fdb334457847eba5222c823f1cbf110dd0a8e15188d28fc30d2c18d429b921a2d1c14d44d9865e0932050c3010499001600280a0808f011c26c447f808e11fa3e9c04717190b4e002804705a50e7e0028047073d19e600280470cf1179600280470bc90abe02382ae8f3b0014023879c89c7001402384e28493001402382488363011c00281b08f97011c0028cda8f93011c00288bc8f8f011c0028d1e8f87011c0028ae68f77001402389f68f4f011c00289228797001402383ca8f43011c0028b7c8547001402382a28f3f00140238d208ef7001402387ba84df011c1374405808e00142024771808e00144924439800a011c21c4635800a011c31a4467808e00142334445800a011c2224753800a011c86f473f800a011c4994733800a011c8a4410f800a011c087472d808e00144224215808e0852391c04726b11c4e0238f5a8dc3011c3f14687800a011c73e467f808e00144d9404d800a011c0264677800a011c8934675800a34fa1f7c005008e0fba32ec047000a2f6a32bc047000a33aa0adc005008e056a2fbc047000a38422f3c00521e516460028047222915b600280471b79159e02380052141159602380051c75060e0028047030514a600285288ab7011c0028fae8a97001461441d1800a011c0e84549808e40b2279c04719dd13ae0028fce891b00147b04475808e3cba239c047000a3c12238c0051fa90fae023800507d511960028047106110fe02380051f490fc602380051e010f66002804707e10d6600280471db5) (ReplayFast.packedGroup 6 0x45c328864f07fa1304862800f0a0637044d34117920224245e188f7113e188c7eb823e81df032c52a8b2516122bbc8f180ed15461d2c54580071626098455c87a9135a2b34077810104a6045c3ae82eb043224046608bc3113e26bc2f24219819629540248b2501da2a8c3a58a8b000e2c4c58482611572495c3d489ad062a19441a5840b0f122c8439d826301aa174c3b8411781da2a8c592874b1516001c58980cb14aa2c241308ab915de1ea492b91e3159a03bc08289ad0432045a129c0070f124d2210cc0491212242c62f88ad11ee212443587db181a3f5c4b78eb11e5a096416d832a822f032c52a8aef164a2c240768aa30f52001c3a58b1324ae2a2c1308ab923c62b340778105135a1e24590873b022e1f6c06a84730f5d045e409881718d630b41818eb107a230ea077c04904a60fe2076c321019600cc2be81e2819703bc908878b01da032c1a285010b16045c7a58b31023e3ccc27d833d039a283a08bc09d16361a3c0038b1315de284c2908fcd159a329c58440ef81960d14003831f01e631cc4e181fd10c6429457783a5223903b60658eef0a01032e07780cb01da3f3409840ed94e22a8c58d8235000e2c4c5458b25166a1adc0768acc81df3bbc065caa314e2162c0038b13184e4c4c1a38a8b24ae0b9c0658aef01de2c6c4768acd0d423f046358f29136a4d243c48ab881df0b9c3f18b5e8197309c1a380bf15724c4c61c83f8800f001c06591e301171e2c0734007822e1ea40658aef000e2b3458491e3013a022c5b6861f01de2c6a045c09d022e1ea406581e314aa2bbc0038acd1e2e16c410c88550686498c0458a7120b2012407e82528433027410c81170f52032c0f18a5515de001c5668b091e2e224455c845d090619f453882471e6e2c940248545083a094c03880fd0e2e05b40634483813a032c5778b0911222ae458d8e070e1d117604e80cb15de2c244488ab90a4208640f18007159a3c5c3bb87bf14e2117458d87890d361af4590445d9fea19f4038854d048e03ac38b42198196045c0f18a551e2e478c5848aef000e2b7c2c78caf0b19045e0658aef000e3c5c08b8aa31dba14043df82190c2a117405f867d1572091c3c59325013a0fd42418f0c8433032c1998adf15de001c5668b0923c62c6c0f7927118763f8c04e8f0f11a6331c1d683b7076a086446188f506561684621896f2269045e1d98b0901963f12077c8f5198e39ec656892e81972c9407780030196295454586b11612045c228857d006620ac4034451894e2b7a08bcb2501962954077800315162c2403d84f7022e2b7c7878a1a822f2c9407780cb0d6232f42be803312aa201c22b8127079201c472a833f0e2e03ac02140cb964a03bc0038b090ade2a8c065916b00f5032e2b7852b0b0a1ac465e8003008215a44aa93150232032c99240ef94e22c943588b09000e2b3458d869b01de4bac6078a8b068a2a8c7b5916b0df903be52a8b1b0f52022407787870f1644aa077cb250d622c240038acd14e22c6c34d807b01de114484380fd11223d3c55c88170f122dac3818b2081df2c943588b0909ee01ec5388007159a012456f8f0f0a32360c5b988f51516061c1a18c1a811300cc2be81ef022d001e59280070d6a3614584808901560d0c52a8a8b0e022b7c07783fd0a823c3c27b89d68a831ad42a081ee81df1c040038581161203bc94881ef247e13dc3d74089800e1604551803311122c2405f8ab90f1645ac044400783c6157c2b5873506862a2c0558a5515de2b7c58491e321d202fc0038f0e8e6b157c0558a5515de1ad44dd877915be1efc58491e30006163654590e91e1e129e3c584a70199157e0f180ab14aa2c6c57786b51612478c3d487350b0e07bc56f839519b2157c5b988f5151623242c68d591c0e0ff43f54735a3c62c240f180ab14aa2bbc35a8caf15163d540f78adf21d2157e2d8904b1e1d147e1659364882332f41aa43a994e2495c133409b81363afa091c0d301b6136204dc78b019a026c23e83ad02461e3c3df83a9017e042c0f791e1063e365c3d88871111a1e1c39091848137026c3c3924281371e2c06683ad08221e2c06681230f1e1efc3a58ca30135048e09187352485048e75f812308fa477c1d9851f0136042c208cd8f23c1048e0919051144a3afa1d4ca650bea29820f8c049075207c40894123824617b475f82ad0d56477a007c75b05d60bb4328800f082112a61088bf30fa91106144885883e3203418d41a78be217b475e8ad1148e3d3454a41a58f6a24c209cc38310b63a4204ecaf100f7027406680bf15f20114568807b148e0d1c439407b81122bcc3b0807b15fa2be40858af5013a033453189911aee37ec872812fa06217e42fd85cb0b9a028204ec76100f62bf40448af3008a2b44531809d14fa08441c0878915ee04bc3148d511a6a255c350890510ca38640d3409d8ec201ec57e8af902162bd44988a6301122bcc390855f095101163b0807b15fa14b47878045152a02245798a63132203e41e58a7d15f207c457a86270d2a333474587210f422bdc1b8827e808b14b404e892515fa06945238f0f027240c453e80cd06861104022877b888648ca220c34314c602245798af50d2a376c49841a5868a303c57c86b701f502763b08ae11d7e027455f807b01122bcc206852d15fa3c3c6b78bb915f2))))) (q (q (q (ReplayFast.packedGroup 6 0x160435b808914ca36141a18a7f068a2dc4524918b0eee14b404e8d670a3207244ab88c910ca14f45ac83fd040a08448628c9715fd022654b808b05de03340448a7f0a5a1854580878918b1022e296808914fe18540f78d6714ca2c0454b83b30f622d7c7b3886f183e1e2492a4089804a01f454b83b3132a1eec3d2907c80fb01f4580807f1ece026c6bb827e80ff026c3d7407d80fa02742968c4d01362b8c30a8a7f033a022203ec09b011500964ca802514fe01fc5248b71019e1e2c03e40cf8a5a0e8404e407f826614b4067858500fe03ec54b407f804a29fc4ca83b305ce447c3dd87a70106426c3218b0115fe00945828a7f132a01fc09980cf021a2a5c1d9872c819f009453f852d15c6026c626808b01132654296809d074230e433c87af01a60edc1d983b511a63f943918eec80ff00945248a7f0a5a01fc3c5819d013901fe53f8a49132a01f634380cc804b01f401280031609009603e852d03de027458286b10a32359c5808ac1132a00945248089068601fc5f28c1f11862da489291570a6e1e4c8948797185e18cc067829705a501fe1a1852d03de027403f8a49160232d456088131082423c1ce8a6520b203f40ca8049019e0d0c58089951062061c45e820507c608e41334089960a1ac458080250a5a29240f7809d0a32359c31d8ac1132a2a5c83e8a65106201240908089108221bc453890f04d22cb48b884e7073a0b6c1798439021d02261d9851917ca307c89287930f2e0a5c6c787d280ff2b8c2c7841b195e2a5a012c52d03de359c04e899502664bac151802480fb14b403e81ef160202746b38aff15821a4c31383990a3214b44ca8e5b1192255c847839d0fde4394180407d8a5a1854582402581364aaa007c785000f003c003807d004a17b459f91e2801f01f4012800f11da0cca003c02500fe2c94007807d0c2a2a2c3348adf000e2c4c0768aef19462ae43c5809d1e1e0222076c07f14aa01f42b78ccb154502262308061125e227c43b8ccb1fca111203fcb09164a003c03e861515162b7c228809d1e1e13dc50d407d801e2b7c0f7809d0a32001c5898b091e1e13dc03e8aef00fe2a2c03089ff187603f41d28c31262501f603e807f85f6003c0f78b0909ee2c6c082921080fb00942c08b250d6e2a2c65792eb011101864698be51ab214e4203863480670e7444f832a804b00cc012834500822c940308585023e3ccc5988f4b067a4b046f7406181da01fc003800f15be046c5668b1315de284c7878d6f0bc22c6c21887cc804b003c56f807f013a146400380250066018403f8acd001e2c6c019800716261a4c1a1862700d20814787807c81db003c56f807f013a14640198007159a2c4c59080ed157203bc58d8219004a0d0c96d8069071a45bc09d4219801e2b7c003934900fe02745898acd14e21a840778b1b247e227457780fb006503be0778acd001e2b7c0038b1314e21a849a4807f013a14645458f0f1c5504ee973833881db01fc1a9878c81972b7c7878e2c80ff00cc566800f15be001c58981ef0f1603340768a8b05d229c492b86a10f0e2c8403f890b10d6032c2b78d8114a9032e19980ca81df018401940ed8066003c0f780618e962c92019ca71154600cc3c5806081972c4c5909349106601fa019c03301962a8c066800716260b9c566800f15be0dac4da8d7d10c24d245a38e35164a08ac3a340339516032c007803281972a8c00781ef00c302748b58b0880671854592400f801e018406585870065003e566800f019615f40308032801f018455180071626003c58d862701962954577932914e1018658480ed15de01840078b1b0afa2c9435b8caf242203bc082c7891cca2c82077c57d164a1adc65792110f1613da030c0ed15de29c40658a55159a012403085ed09ee3c8c5c280fd1e92205c5b58431001e2c6c0038b1314e21a543c3853080c3003c58d8e6500c21eca076c00f1636381c61d806196421e2493c400f964a032c52a800716261aac5848a71009e003c3508acd0b0e26ec77580330f520d0c2708a8b24ae478c03080c90a9a03b42d8901b121103b6065804f000e2c4c538800f0d422b3459286ab0b0e00cc7758a5516121ea44dd84e106862a2c92b91e304c22ae403080c90a9e0ff406a8aef135a094c2a685b10ca6187c47d87890fbe2c8468987af10b61b9c052c591049901863508aef159a01847eb88f510ca331c18387af0eba1c7c2ae84311d510186577806102760414080814104c22ae457789ad113e045c31188f510ca331c3c5830b1cbe1dc42ac837f087a015a030c81511ea344c44f8060801f2c9458486ab019629540038b13135a013c0768aa30e961ea4545925704c22ae4007857d182a306412984e1159a03bc18a865107fa102c2a789e70192095c05287db015a204c635877081df032c52a8b25161203b4551800f0afa1aac60c804f182a138456680490e96001c58989091216317c4248f4f075203f4115857306ee0cfa007c0cb16121ea48f180ef08c2003c48488f7113e0c3c030c6231fae045a007c9ad000e2c4c0658a55164a2c2402780ed15461ea43a58a8b24ae478c57780ef0b0e14b4007846104c22ae43d7830f0432018402f84730e1d086618787af113e045c31188f510ca3cb4181837f04c611cc44d87131cb1045e636823e801f11843ad875d1a26) (q (ReplayFast.packedGroup 6 0x6a6086800304721c045478a3d03522a4c54d843b14b21a6c024897d152e11f40ef855b11e22044452861f13b641142d886388353221c11c810d18320d2411c8003021a1c040f3908701fa0a7c45d8227216e06a2113c5b1021a08e43808a3d21862a5c9cb81df104e401c30f41e7983215f49c4854f0622198a04cc037092d000e54f8003021a00dc3558aa3003e042c4238a90800711f454f80991ab6000a04cca9f006e2a8c085801f152202640334003806e2a8c00f8a910d56000c2b58b291e1a3b04783881b08263ddc37180371546007c548810d0c2615f4549847d0ad62a3c001803714b204345398aa3152e28f44be89291681043608681e714e504360868239202a04c20f3c10d110e296417d810d0d1e2a641138aa31a6a02640f3410d8472162c086877c84732a4400f8052821b08e40868a9e84730d1c3c58504802733cc6488012821b00dc551801f1522296454a897d184e0d1c5398a97272e16dc086895712a2219444980130472084454c4239840e081401b8aa312fa30ac54e87e502f603066bb87af0e4a0302009c38112da004c185875d05d616842cf87af02fe13940604235884a0f1a116cc430339086647089570a1507565cc8528835b252c3ef893f168e0ec40d683dc83931dcc397848683671a6411a876516920cb2013c027005609aa0c0c5070c3209bc1ee415b8ece25044a48e910756307c69b88f7070e1c9c39280b70ce9054624d85bb0b3d05364a488f7186d04ee49f8b47128238d4116803c819f1a446bc83af26f101ee3d987af05c61d5c06785b700f5033e3d787571aee04ec067809c82774a4c8ee8ccb027607bc00c858b068a1dd209dc7af0eae0e0409d872108aa293209dc7af0eae0e049638daa82571ebc17d80bf019a02743c48757019f1ebc1c0801f0ff2033c07b810583ba36aa07bc033100633cc4ad88f712ae21941c080c100160bac1828d8301bd033e468872516290306679895111261ecc1db889f070200cc18d8c430a5216840ce914f05da058205bc5cb056501ee3c5807a815f0edc6c7408b8702255c67987950112170c3f84089873a423c1804079815e0ca2034c40d0d423a62022c15b016d00962bc80210855007e0228079004a022c04e80690e960bec2e385f11aee03343d9889f073a0e9400f836922c2256c04488f71002100c18040898a32255c4a8895b1192224c47b85390b42360c4ef80b101b901a601285c7011602742f88d770a3214b404480690be235dc06680ab8f5e1e2473c4089804a022c04e85f11aee1ecc1ce83a5011202ac3348079004a171c045809d0be2146454080c11b0623cc4788c1f1bc615b2060c5f10a320c8451d89cf1e660cec53d80fd00c23f4a055c025011602742f88d5b008a1aac03c80250a5a4da47608431048e3cdc1fa8c87264a206c7ec80ab04463ddc37180ce811701142968ac2811317c428c85c70a5a01a667989510f5e224c44f839d0b3e1684272832b188606741d04045808a1e3c034808b242501a6022852d0f1e093c034807901360d0c05387b30256163c1d28c13018230c2034c0790686011404d878f0a5a093c9719221074a2b244d28b17014e236c5368aeb1e36429403480490ab608ac1028c9e808b01e4044878f008a1dec3c38120808b00942f88045013f1e2c3c380cd00a2379a044c0250112255c464888102a102260448079004a171c07b8443013e1e3c0a640f78f16499a044c0250b8e14b43cb8793052e022400d809f98ba1fca044cac9004a14b40f7809d0be2171c4d28b1711b605445f288c911e61524468889f1a1e0c0203cc52d004a01e4022878b019a07bc09d802500f201143c380510f1616b203cc0250be2146408285c7013e01e429b83fd01124a44949408981ee477203cc0250112041404f85f10a3214b42e386a70f5e1c7c7868685086201e40fe81810dc637a422f41818be2227c3d787b30a32171c736898706e6255c4a884e5112616840d9832b1886060470e8539033b02c40bf816083031c7c33485f10a3214b44be8a8f152613f429b8a9f0ada02b41ff86150da20d5c8578a72813f17c428c85c7118a232444989570f261e5c14b85a10302167c25b87b30f5e227c04f81b30d921394066878925f9048602887ae820b022401285c7024201143c58105019a09144ae8c1f18761f7c0e4819d15322b941778d8b2056292a0e4c78b048a03345478abd05de362c8158a40833b00942e3808902420114082895b11ee254443c895711921e2c12280cd081a100c5cb91170a6e14fc3ae851d06e20d741ad817f0576058e0b1818798860caa09dc615017d04862e385f1256204847168be5119223cc4ab845b0c3d04868b58a8e820b14b43cb81ef0f16244c30a827c81130094044852d03de02742f881051d3504366798a72820b1e2494940ef983e03b63c487f281d31e2400040cf86e62cf2044c6af004a1e3c29685c70112006c30a80cf0136075474d87450f16234c04e87af1ce2178a067c6af01d2114c7dd850d0d121d0c1ba408991da1abc23080250f1e14b404d80891d36093c045c78b10fd0226334878f0a5a171c3b0861503aa04f474d85170f16027403085e319c610c44838ed900021fcc4c38b87131e255c06990b1146d01f62a081ef0006210a012cb05004a14b403e808911da07ba044c02500fa) (ReplayFast.packedGroup 6 0x1e1402540798336200403c80dd03164cd203cc0b300f1066e40483010a5e0afc19640f999f2491c28e83588097027457d822701f22bc44c88afd039e2b44787876713a617540cd814d12ee012c3cb8383189608ea0e7c09d15f62bc411380f915fa12cc0b18aab132203cc7d08ef50b62134410b820514c6073c0f387b3140e25044a38383183e30b415a865d016e24c2113c1631556027457d834114c6089c800818115fa09ac05480f3039e10941b48dff0aa109ae04e8afb03022bf41a081631556089c80084b10c76298c578899115a23c3c70589d30ece053457089411292252c48f8c1f11ee1f7c1d2912908060ae411dc79f0fa5089e0b18aab0f0a298c04e8afb15e61f544a08c1f18ce1a7c1a0816315562bf48bc89308097012c57e418182c61ffa025cf0f00961e5a0b1c2cf013a2bec578816314fa09ac57e83ad132206045688767128224fc4a4894b029a2f9443d8b4711ee1f7c6f38d77187608ec1698a47007a2a541a082d503ba0b7c258828507b60db4113824c850b0eb42a583d718860964142903a85bf0d040088ca118b50b561ee83df0c4a0da41b6836f0f920c6412680c9097214fa169c71f075a2bc44c881df1fc20f7c312836d06de0b643e48503049a2be42838707157e1acc3a8423b813a2bec57881810ece35dc6f3894b0fbe252447b82cf029a250456883ad13222bcc11d81df1fc20f7c1b6836f056e1f241268853081e1bec16f869f18c508ee04e8afb15e21d9c49f8d771d7e17b41d68c3b1bce2d1c167814d1282058c53e826b15fa291c01e8a95023e218c1a0823b15ea069e12389c3184a039201ecc4b05de00f4005835883030b3c1358afd013a2bec57883ad0a5a1d9c4a4894b029a23dc3ef8de71aee30ec6258ebf05a62bcc0c081a70276298a0c0c09d15f62bc46bb8ebf0bda379c4a587df129223dc1d6899103be3f841ef862506da0dbc15b87c9065609340c08d171e750b4e578816314fa26441cb86cf1f422afc52381df0ed60f7c0c082b706550b3e1d687b3013a2bec57882cb06de0db42d8816314fa0eb44c885ed1d7e17d42fd85f90c2e1d9c4a089471292252c6338bf718be1f7c6f383df056e1f24195831b1002214c12684751142130c25f8ad11f42291c5e482cf15e6442457a8e05157e1a74505912f0c561122167c6cf24fa2afa165c3ad186a35da135c3ad013a2bec57881ab86e231943d9402f8eb21914017404b95a2359c099809d15f61d9c4a08c1f0f26298c1c18991070a1bbc03188bf04c61f9c04e8afb15e21d9c4a488f7128e30b44a08be518ce1a7c02582090355012e7d4851500960f5c13542b385da0d2a151c2a30bf20caa151c941183e08bc3d7427f877e4272134c5cb0dd62cda133c4590dad0986888865684a710e4338424f86360bdc1a5423f8df21cbc760891705961e243ee8f768477363c7674239824e15e2114cfd1084a211433242278b223b3a10cc6290f89028e051885c83db0e043dd82e703d9040e29288d881ff3b3408180ff0451079e04e876915f5073e04e8afb0d461a6434f8abf15ea019457941c58dde09620dac62709ba1f1a0d2c7891555058e1b582e906a634ec6f38d771896058c1ee83db188e1f2415b8801055223ac0d28941038a31ac43d8607060a0fac63c81dd03be32020b1c36b05d22234445886510f60c141ad8c79057606d4058817f02c507160e28aab05d20dac4a08c6b060a252c3ef887b1a7618141ed83dd18f206142a580b111c907166bb8aaa8357264414a824d013a2bec325852d0ece25045f2848d1ace14da0d2c09d0ece2bea0cdc09d15f633dc2e78c2f034a2aaa0adc53b24f60372097cadf1a0e2b72096c1e306cd034627a84ac80cb1aa47aa85890b0e32ec2118663040a324c371846101a21c1c38b86f90356019410f81ff03fa04b41a6914702b61e2c09793150c1a05a41b3819b039d056e05f92ad02b501960d580d10d523d542c3858908463ce4649871701ea1544032928483571aa464980d10df21c5c383842316fe06ac0e28f3901ea38042a8878d032e078c2168331078a24d476041e3859e09ea0e2c6a91eaa16242c384230cc6087c1a840d18d523d542c4858708462dfc64981e3133e25cc2a880f501a20d440d540d18d523d542c38c9303c6267c2118b7f12e6154407a85890cc6081406887851b6207120f1c6a91eaa162402782190b0e108c3318c9303c6087c0f387050dbe03d42a88065032e0c640638685066a0d3a10cc4230d52324c248934709da133a0f3c6a90846198c10f8b7f1926372438d855109924d1c04641e38d523d542c4842316fe198c64984131e72078c6e4871b1229078e3548c930dbe1a120adcab714ea2ae45598aa9147e2ab44c0815a838b03245fd91e4825f38dc3548b7b038a3a7c16a83a50e3e1a2422684530846198c1028c930dc63d5436f85890e7a1c1c59487171c26079c09788df0f7104be2d885dd1276078c068812f05ce149a0f3d263011a2e4a0d5c6a90912108c5bf86a90cc6324c12384131eaa16240278b9301ea023420a807483530cdc6af41458d52114c093812508324c8c1fd412f800610ca086c9411186307c2db8e6d11960512033c627191606ac11d40538b820862001c053035208e40018a9b153e019c54c8a59021a28f44be8a971bf6439413f812f1aed))) (q (q (ReplayFast.packedGroup 6 0x1e1413540198032008420e806f10ea223c79c406f8afa006420e854f13ce1e2400982570ede01440378e611f9101be00c841d0afa279c2a782570f161e147fa80210f12024c1e4807b170a071c037407b81261e2c4f387850a9e1e240098a1f00df17a414e807b04f6199418983668033008c009806f0e0200640988083025202540e5842b1e45020e2be8740803301bc380857d0046004c00c9389210e22ac094401980de020c10e928104ee0064011801304a20d9c15580ae8107020c01187010afa01d4212807b2712223c32f408380de1e2c0258785000e008c0098701003215f44f39087115604a45a2885f10760d9c0ff80830dc602be44786608107008c009857d0f12000c0418e791bda29fa037c0190afa008c3c48013015e490470a81990a9e1534061806f0bba068c42f809704f60f341b340c3815e49043c5857d0f0a08c2057c57d00462e142ba84fb0e0210aa00cc57d0046006406180c503322f6200cc0190f16070c62081c71709008e00980ab01a202bc371802301d60194353845f0cc2109420e896701e215f408c8367022a4cfc39c89a30a99045601180d1015e1b8c07580ab0d4e19844b3801300ca117c20e80f102320d9c3c2878b02da045208ccb2f07922dea08ac57d018608c2078c9230cfa213c1254023815e1e240118001001d008e05786e301a202ac03286a708be1984212841d033e0a9c11183931246008c71140af8f121e2c0258121006e02ac075806500821a9c0688013015e15f4597861312aa046416283770c2207040e380f102d61f92057c0ab01d61a9c068804b006e001c032867d0456026c057826681d7030406880eb006e001c08a8013000604f41d9916b132a29fc3e18a64822b165c0758037000e0344009800313d616dc4ca8a7f14ca0b9c10883b30f4d03ae13c80c081a31e14003810b160a03043c280070026042c2f892b481831e2c02540af92ae21c400980030f662cb417388b4815702ac00f800e81571e2c0258013000645ac569407b89aa134a009c78b0025008e0d183a28027004c00740198326065c711401382b2004c011878f00323cac58287bf1dfa1e2405540198046004c025815906420d4c3c4801900f601fc2f880ab809600048cb88f30b6e1ebc8f48115009616dc6f1895b11ee3994361407f9c42000457f8b031602299434a82cc80f7026c000804b0a5a1ebc3d98757074a16dc3c9807b12ae256c07e80d080f7026c0008c3104ce255c4a8895b10ca23dc3d780c10ead008e3c48013004601ce0258071960a17c48ee40238026012c0ac86b10a0201c4011875716062c04039857d01363992039cb010c5e29245608995195e29fc532838104ba20c4057808b10ca244484b8ff104a501c63588be680470564011857d0d6232bc02585f10b6e004c09580aa8047056435885010026008c1a1926320b222bc18c838f0edd008e009804b0be201ec05540138f1e012c0ac801300ca1a9c280878900e61d2c011809b0cfa091c79b841d00e21b8c385871701d605b403f881f018e16dc07e81a9025a0da43cc895712b6034666388f71dda1d2203fca7f15c601fc38f8f0d086239ec73a8b40804705643538789165203440118807106e440403882470e1608f40b8812c80e71e3c3df9051182a21fa009c789009603a4103878f04ce256c47b89511126255c432890502b20a8c35585010a5a0d4c039809b0f5e030453f899515fe29945248ae316060e0410890970a4230e439286290e4e004c32990f90066060c2e083e70acd030644985b7232a16dc1c0823b002603045338ae5161a148407b40c18b6e08441058a6b14723e1406042679cda1e541c08a7e80e70564355857d004601cc49a873122021a044aa40238d56056460c83c507860cc4133802280e71aac27e81590a02013c2be8c15183213844038685048e05c415c842900e60ad215cc1591d4e04fc14e82b5975e04b2151c04b04f31e24090cb050be20482103c78f02b20d0c3a587bf182e1e24028860282d7259c0b5836682b31e243c2878b040e001c00f804b1e1e24f400f8ad915b6056447692ff0f5d056600f8ad301f6290c0ef8dab07020562103c3530f161e14003801f04f20e5456c8a5f1312012c7878ad315b603dc0acca790216399c56b40f799e625443d788930e4a03dc2d0859f002600cc0ac84a1040e0d5a135c007003e2b6a11dc02900560c2a113c0cd156d0836250849b09b1073e42588b104e612d436c4181867a333c82c41638af6153204ec61d0aba136c271404b8096058c57b404b809629f40c08afd013a2bec5788991034b0e0468387671d2217342e58c4f0dda17dc12c830f076a0a8a0b1c1630349040e27982ed0205066e2608712817702ec1ac4149876a0c3c30f840307aa0c0410682648273047c7a5857908ae391c799833f1caa052440f8171132d012e578804b148e077c04e8afb13220c3c0cd83b503022bf43b389411292252c6278c1f11ee1f7c63781390602073c0f3cb9f1fae09320cdcaf1061e012c52381630f661ec462581e703362bf20f3caf103be027457d89910ece31942ea894912960e0c47b87df07be0adc0e7c65d0df630120cdcaf103be027457d82fb0f1e1d9c4a4894b18be23dc3ef83df07ba0adc3e4828f10a6220c45c838b00be062c0c7862522b21422025c1631556) (ReplayFast.packedGroup 6 0x18ec094c12904a31e14125c047044e2244078423d94da1a8c564410d8a42250408686eb232d08ee356848884631a749b0422390c60b4448f40618bfa0182020c5cd0081070e35281c2843b165c2f442158b2e1e32103c5970c2100762cb801c83ef165c256416f8b2e12ba025c16f009507c62ec804a83df177402541e98bb6012a0edc60b0095074e304804a83630b6c0d840618a420182013c0270dc10726486832483871be40e441c18caa1f2a04bc09703d106fe44c867e8197165c06541778d5a05da0dbd33b0189054628c8150824700a409141af86820fda0d4c02d0809068e0168752833f00ac10a41938bbe424a0c0ce63018905d64a780ea82e30fd4643416d8b5e012a0b5c0cd0e9905760ef86230c1e0f8200dd25f0035000e001900e825f000c097415980064d320a7c00323b1050e0019216807f000c01f408f8006023a09fc00308fd04f6001886c8263000c4b2412b800620ba094c0032671048600192b28233000c1e74115800636fa088c00322f9042e00188288213000c088410580060d3a07ec00306a103ee0018a6e81e3000c58340eb800626a2073c0030f81038e0018b1e81a3000c55040cd80061ef2062c003164d030e0018aca817b000c2c940af80062bb2053c00315b9027e0018a888137000c529409980061b0204ac0031631021e0018b108107000c35d407d80062caa037c003160e01bc2f8809280f70c3c44f830080e7145c2e387971b56255c4a881df03ae23246638bc30a7215848088ccb113e1c8a037cd7700a31e241134045951616dc53f4041870a041201bc003164e2ae45898ed514e1008e0018b07164e2adc60e8a5280433e647368aac803f000c591401b81c6031a00cc003164e2bbc8f1855d1aca2212009c0bd0942126c022400f872e0bd2003c83114c9000e0108019001e03340118003068e010401b8e69000e006c00f81ef1e1e2b5c55d8c2f0096255c6638b9b00262b3a020c0a70005006e41c80038106001c01180030036004c04d806f001e16aa00dc083000e007c037800f00a22b6c3df801b0afa31d45cb401b81061efc011800f000e01bc043834300e641441d382ac8007008c00180410686264c0f7809f006e006a020c00305f6006403d80370e0201f4020407b809e000c03d8099003501ee2f5801a800701ec0378023001e03340f787830b0e001c3af80010686000c122809505de280c7e040ab8be24a9204fc0071e1e007c04f90131b09027e00f800f019a30bc4ad88f70032290c0ef809b0c3d025600380878136021a049c787009501be00780cd00de0062043c00f1d3501be3c3806e80f7006403d804a8047008c041c019001e033403fc78300df224402540478f06012a011c023008e01bc5754047808e01fc1a18007003e1efc60b8ada80ff011c04f800f0032012c021c5f11d350106003801f001e033494a86588047003c00c85f501cd00665828023003229944ca800f019a00dc003801f06e22b4c02083ad00862c0400980bf0686000c380907d05de258c64d8aff0f620b741ee89390e52074c377873e8087003c0668037000e007c5698041075a008c00c8a6502661aac03791c714fe0d2402187b70bda32e4791846f1709010e3558037000e003c06683710e3e13f403f8865136a0c145c78aff0192081476093690fca091c021407f8d56003c06683ad006e001c00f8ad306e221f44ab835b168233cc13686cb0dc616c458184c71d4d01be01b80478216001a020c037000e003c02080cc8047003c0668023160a00dc0038041813635da011c023160a00dc009858117b9008e58280370d56001c60c801f15a500660d780071492007c569858b001e03346518a7f068e12143be80410d6e236a009c041001e033401b8007003e0064358802316022b5c534899d1832011c001801305de16c464d87331b162a0c0ba8a4c808f007c56b857d001e03346578ca31505008e01b8007008e0064358800f019a306401180be808f007c2aa800f019a2b4c52f81ef1576209434d8c2f12ae256c4ae881510e222a447b87df1b2e000c07d8a4300923e6c8e281f0803300dc003801f0082003c066801915a6297c0f78ad715762b544128c2f12ae20544328871136a365c53c8003037e0d0c0c08a4301fa3d3a00cc037000e0104010817500322c0452681df001e033473b9031111a16c440a8894803300dc020802102ea053c00780cd000e01bc60c8019008e222c0fb91850f0e012c084908f00f626545328a491aee37ec1b883ad073a17b439f8f230962419409f407b801e076a023c00f019a0eb460f857d029e003c066800700f61b143c388c70096049c0848087001e033431381b70dde307c1bc8c67179e012c43d925521ca0dc402385b10b862144753824d07fa217c32884d704ea0c040ae835e80f7000471081b7244501be01080238686006600c80028043003c50b4019801e03341908019026202fa00cc00f019a0bbc2be83b91f82307c190829f0b6200dc003800f185e0332009c57d0a9a3a9c0a1829e801f1e2c025800f0f12008c0098003076630e4928400f80421e2400c800f006e001c0118013000601fc8b580c080431e240078037000e007c01180132491003e0078019161e1e2401180191c4200846b68001036e243c0288013000635b47109345162d006600c80aa8043)) (q (ReplayFast.packedGroup 6 0x29c0c880f1027e03ec12b80f104f6218441f88f1118a021c35280fb014e03ac3d787b30e3e1b1c7dd84fd0d0a030c131822b213e018c713861d08d6052212bc0a701e202bc0a78517053e09ec46288f110c2427c0318d5904ae18747c487af113e045c23186c71ae1018e07585c71e5a018a13dc8350d8e1eba132ce27118a1b348354263810e1b8c258842684af053c3d9423582ca089c071809501e207fe09f8e6483231464060416586a6000c09840d79eee1a9499f81ff262a01d40b4836681ab107432f407b80f6029612880c480f7094c043852d00ae03c407180eb0dc61e3c00f86ed0dd6033403d85b10f2216dc2e6824d014a077c0b2809f01aa035c04a416581e2038c0b280c90aa2108c0618191060608147bb80951b1e0eb409a419183be21a463588f71116402c2b18e95076a0c020b2c0f1060a31ac44581419cee04d60608226814b038c04380f1014a050404a40a59be21e3c0668b290d4a3ddc4a182a1029501ee071801f04a6021c02b80f10dc601ec04d80a5013e046409a80fa8283363c73283b3021504d607583cb12da042c1028e651eee0252052cdf101861e3c06680f101c6035407d809500061a6c1d580af09de03440908b6e80f71e3c06680e30dd61bb400f8253010e14b402b80f101d61b8c0ef807b05f6035404a80a5070a035e09a80d701f504d66f880c281af1bb43758263100a012434d8bc910ce205a052c78f019a035404a80a51b1d03560328164814b03c407580fb076e0ed41d9879712b623dc0a0407b83be03ac04f81191b561a2c8a785fb0bf20ed406a80a080af038c03d809b01f6015c07880eb026a0eb41d983b5076e089c3c280d7018a1bb40a088f3183e1e5c32e8385014905060ef86250c3e100c08b85f50cba0c6c0248957101a2054089413581e2077c0758135044e1e1406b80c50dda1a2c1c2827b049904d6078903104ca031202bc13505f6015c296807b013603ec129808701e2038c07584c30322089c1d68235028201246c780c300ca025211ac1df10b640cc1ee836f00c505060ef888d102a050413d818d10022f220c8c0f10f0a0ab406241659eee2ca435282a6827f17c40604135813e02fc113807b0f0a064206bc6eb0f0a031202bc07b013603c40ef825301c6029c06b809f017e036409a8057097a130c2608cb0826b0a5414b8c9910b5015e078861b05da1d7407580630b92015c0b240d7803e094c043807b014e03c404d81df0eba1b8c09f822101ae1a9432f83fd026a031406685c725ea14dc2818c7a826b1d740788109051603de511853681af038c04a8d8f012a094c043807b014e03ec078809b0eba038c07586e3075a089c3c280c501ee035c1fe80491d56030a06bc3b7076a077c3ae85c7026a035c3f883010bf2399209fc253010e029c078875d01c603ac3718f77012a363c09f80c50a6603da09fc3ad04ad03de37686eb0b8e14dc5f288c911e6255c20183ef1b1d01ee14e832104a6021c09f80a702661d7407880e301d6042c11a807b09de027c17480fb044e03043c280c50b6e03da11ac13f014e094c04386e31be2007a03dc29d027e029c129808700f61e1411382e9013e08d416f407b815e04cc078829d064204fc053810b04a6021c3ae80e301d61b8c06280cd003e1bb43758041049a01ec4a882ab013e0ba46798227055b16dc06042ab815231cc1a083690e2a1e5c16485b10cb6045214ec13f014e094c04386e301a200fc173809f01e61e1400f8df1019a0aac77a829c8557109410b865b054f08840a5429d81e23344057413f81e20a9c062813f051716cc023413f84a60a9c062829d010e03c407186e3055a0aac1418291052a0a2c00f813f04cb04243d9413f8eba1d6c07183a502420ed41db811f123e03ec19f809f0456104c17582ed17be0254001813f118a20fc29b866704c904fe486891911a2315c36e83ed027d0ab63ae80f1097a130429b8be511e6042430e42ab81e20aac37b827b1241059607882e905da0592155c0f101d60e941d68121076a0edc48f809f05da0bac3ae875b0dee018c490909f10960cbc2c88301118a09cc24e89190db90a9e14e875d04a603c407180eb0dc61e3c00f86ed0dd6171c153835305560bac1768cf312ae256c46488f7213e0c3c0b28403076a0f62155c78f019a021c071809f0556025415692e7123d0ab60908d8e85571a9494c8cbd25ea047479a42a7819a021c098871f00063eec352874d197a3cd214ec29d018a0a8e3c2814f1aee089a14fc4bd098613041b08c491ab101ee5e1807a80c7018c64a429d829e02bc07880e301d601043f880e307561c9403d420d80061eba0c8c0e3018a1bb404d875d01e203ac17482eb05da089c06085b70be20644106859f11862304479895b0f5e343c1174191818a1d7410089510f5e224c574416585f603ac3d8830f18961ecc13d81870e4e075c2f8824d188611d414e80db06fe05940c8888a830f1ec4393830f18960caa02bc3b7076a2dcc02b85f10bf2061c0b2405781b2077c1db83b516e6340409a85f9119e015c1bf87fa814b02943d7429d813e03ac3d88c4b04f61c9c0eb8b79049909ee18782798b221ec20e9c1db03a6005a13bc5190b6615dc6c141a78682247c1118863023e38fc0d3426d8b12314a135cd8301e1075e0ee81d70141095e3c2822684a7) (ReplayFast.packedGroup 6 0x2ae3c280ab000e0522055c0070f0a011c05585a704aa001c3c280470156169c3b389411292319c47b8891227e16d44c08aaf0d3a02f43c08ab2817b227c3d7821d0e761c9412681d70b72187a055c5f1132a471c57f8aad14fe0154021836b0eca25044a5887b0fbe0d748f783dd02be16742a584711dc1010e57f869d158100767c2824c802329ec2fe913e800f094400380110bbe00747d080430ece24fc66083410722011c13883a500aa17c467685f280ab0eb45564043800e0e4412280110bbe00747d08042803b011c00380110156064c258839106d209443b38941127e25244a582711186330447b87df00aa02f4362801c817b064c04180bd075a0ae438f87ad0d5a2ab4386815c8157001c023878104a200442ef829d0ece252462f897112961f7c62784b107220da4055898325160eb45568a3f260206c440540ab9292252c62f87df12e20f6c1ee92c7073a302c3d987b114922bfc56087c903b21a743149363049901c64a08949129621ec62f87df12e20f6c1ee87b30f62312c62382b7204a077c0ee8285147d007604183ad003a13a473d8aa880ab29140188a3e803b0edc1da83ad06562aa44598eed0202119a003c781000d003e02a8240800f001c00780f3015216243e8801d03d225cc10d854f082e01c4138925f1776302c06a40718f0a091200ec00f2412001a007c007003a003c03881e912e602ac2bd854f082e0c74088821b024a2e942b980c7089e071c10340ab80e207a42d8800704a21d9c49f8949198223dc041810f0e3e39ec3c2810908623aa415c4071803a001c0b18007003a01c402387850a9a154423d81091d521c7c041c92f0f5e17c45714071801e039c3d587190aa20c7420f9374803b001c00e8193001e01c40f48547009e020c47e80a38f0a0422041c57b04a6020c8264071800e03d400e819300ea15ec3c280a3008e086c055807111fa0426070918280e3251403884531a6102ae07a8007003a064c03a857b0212028a00ec00704a200742d881e90a8e150c02780ab0f0a1d9c49f8949198223dc05e810f0d5a124c73d410f95c617c43a440ab8f0a0ae2007c00f251e039a00ec7850556001c0558047003a02f62d592af04e1007607a86ad0646013c05e828b011a007412388df17fd02f60b7841503ed02ae15c8046808709c402340138eba168a003c781000e0e5c0f48251002604cc05480ab0aaa1e140218aff152e2994556813b0fa9004e003897305060e5c0f485b104a202043b6894918be25c400985470179004e0038251072e25cc040876d1292317c4b8828303d216c400980bd863a08143c2894b0fbe25046338081017a252447b8c0b0be2100c4c1889f0b6a075c30f40bd9606292457f8a65155a0654314839d1a7a0eb46f384c118961cfc1b784728027001c1cb8973017a0a0c0f485b10192004c0038251072e02043b681e90f0a043a009c0c904a202043b6894918be25c447b893f19822504461832105f61e140a185f110161d2430f852116a64b1c999859f0b4210c40aa849900260fec0f5414395820b1413840bd800e0e5c4b980bd02230c7410d8142817b001c0f48397017a25cc2a187850542369c22b808d0213086c08840d58eae333454b40bd800e07a4055c785054d001e3c0800680ab2d1c15a400784a21d9c0848785008e02ac12880bd059a1c1c02a868f0cbe32fc4a6866101aa151410f81670342001c070c5f10b550156023825102121e1405e80ab059a0e744a38b6b0e0e02a417d852d021e032402a90eb0aa2196c20e894d02ce02b40bd81a101c216ac40085f10bfe0c045818a651c362c02166c0810eda0204054894918be25c44a38c2d189e02a408780c90aa20c741fe8205032a22444058ab3147e2a940d88eb0832b2c0c8e88afe821f252462f810f0f660b144c1410f873a252462f894717ee17b42f887370bfe2c0c5248aad1bce1c9c53281950f36043a055c0ab160902f602387850212094405480bd0a9a032413889830ece252462f82c5875a2ab452d8bab147d0ae657585fd25490ad61728ab482130424155c785008e0a9e1228271981630e4571410984a23e840848785008e0914021899515fe2c0c5608aad152e18a434e82ef0eca38746668b33128218042ff859d0e4e21ec1b1831b04e214a2150c24518161d5c5cb410984a21e14007824501ce1c1c023810901ea253434786a50eda24fc5a38c0b26cd0a36079828c853f038c7338094853b00441c88711084a0e6c2a842959b06026a146c41f0aa50a2e20b934684f70a3447342658c8215c2131c707003d095e290892f113e21dc7d88fe511a9094e2bd859b1dea114c702804f091e13342788512802b461c00a42358682400210ec89f049106be22b83fa83431a944034015802a005a0cbc1210f610646058853c8293027c6518226827f167c772861e80373bd420e857f1dea4384268821d0342065c10f801a8213041418c407b8682498c0d740639036104a02bc253046a018c04f86e3010e015c1108f77003d015e00f825300ae038c03d80a7046a04fc37180870d4a197c1fe81090322053c0a441918d4a32f432f80cd25ea0b240b889548213021c37186a50cbe0ff409f8109008e14641328536829302bc28b8d5904f6231209fc0f10b8e16cc02380c480c7007c11a825301c6015c03d8ca3044e)))) (q (q (ReplayFast.packedGroup 6 0x24a013c00301aa009c58991d315fe01366228767155e03bc4a040278ece25046358c1f17ca0354013804d215201dc5df802f02221a4486b8b00809b000c3b3894118d62f944d68b1b1612439418780ac804f000c3b3894118d6307c5f280d5004e2d048548001221601340179165208633ca026c76712822f948858131183e090c8548c4f127e1d7417582ed034614dc29d818321ae0182013c0d508c2009c0018b09135a1d9c4a488f712822f9449f84610eb61d741738ecb154602e48858b570146295434f804c8173000c5848cc123c62bbc4ff889f037a02e2088c1930ecd01de00187671282307c12190a917ca1d6c3ae82eb05da04440d186910cf614da017c7590c5a18ac03b802e804f000c3b3894118d62efc4a38c2d17ca2c240c08a7124ae2e44254830317c636046748d0301b618ac76585e7004e0a3c091406196e22d5c00180612085028e001875d0eb61d9c4a08c6b17ca319c01581111612028c59040d580062a2c4bc8a7f1502274c2e38767029a00043788941128e252460f8b6b11ee1e5c20183851c161f1c06a8a7a8223319c5f28c1f1722236485482430221064e4a08b910ec6250460f90a918ce12ec217824d091a2ccc17681a323e62f5a0b3c1670ec50186049816f0b7a018208dc00318d62f946338b13159a046c5c8800314e2495c6928f6d17163ea418a90b509860a5c091418383060e7c54941839a8a06f433b41758b7a341a0b7c72f0126100475441678cf22502070c00301c1058e3c48aae82bf1e2402b415b828e344c0de879e81c32b5452f8ad901c22b7c372910282af030455741518d2a1a8404a88fd0185028e84f80a2828717e439287ae822f045c3b1413f844648f4431413b955e2a9c67f8aa4827305645878b1d14da18a43268b770fa900be09183070c7e00ba08bc5b3000b17c428c8941127e25240a68be5118615b447b80050a6e167c44f908f07ce1292084c72f1d8102b60a186270d221d9c4a38b6b1282319c26e8b91015a0c6c232807f0426097a083c30110021d9c4a08be518ce05d43488627087e09342368d17242903760ee836f07b902b631386910ece25044688b91166613ac195404787821e72001c78100060942002c5c50371000e3c28047020e0014383800312be02b42d987670a3225045f2853720fe0422056c7670f0a01545568b03008e000c002811712be1464083870712822f9463581091bce0e741388bdf0d4a1f6438f8591040a0ff43428fbb09fa200468685370a7629941158247158202b42df8ba301b9045e0238107000a1e1412282a118162a5c55682ef021f1d9c073893e81ef2b4c8b58a90800b001412840c981e2029c2d9851903be09dc13580f7027e032447983fd0256126446181af0d5a114c1438d2f02ae125206cc1210f6501a62628068809b252462f894118d62f9406c82310099028e633810f0e762f943148b910145040e0ae822303a5028e24688d905da068c29d82ff23a1001e31486e9014500163b38047000a1ebc4a088c317ca000c1ce8d77000e2bfc56a8b0d0b661464392813b0a71001e49f8047073a0014001800715b22c0c28c85b30aca15b2003c89f0f5e250446182490e4a22e40818151000e252447b894117ca16cc5b08f6e820735dc001855681730c3c46c81170172188c0ef87228147083c32740079aee001a002c0470146011c2f88003160600146f380078f0a2ab2002c5f115a6146457f86290bfa2b8c30085ff0bda1eb4393859105f20c6c40088b91146001c54b800505ce4462003caff15a601b4003876280db2bfc34f8a64800f25045f2800712961f7c63385190c5226540818155155a093409c85bf0c6e2922002c66915a626543b385190c5225044a389491296319c5f288d9086e215c5fb87df000a101c25083f3088e1a742048bd502b649ec0aa806d033d0576431811f045648142bc410f9a8e043a0aac6e9075e193a0a1cf81213d00ae0168029005643044bc413b850e08b4019413198662632088c2ed034640dc328410f8e760932081c5190ed20e744a08be5000e1da449f82d718961ec44a587df1282319c31487270b222ccc18d832b05ee0d2c137840707b649ec74c8291049900c65538031159d01a6061806901f504065a38101172e312c1ce90e51a720c9c18d82370cde19b433581d5039104065a3839d04c1039e5a38b9708ee0c9a070cad90c522b52055c4530d19018e00386f480230f7c66f83dc800f14647b440038f02018c008800700ca000c3c28130800f1e040318785044e05940318785044e001c00880ab008e03c42f8809f04c6007c5948bdf0d4a081465e8511075a0dac174918d05b22ed43a840ab8546018e3c28063008e1e04084407f85d60aca031c007002201940838b2917be081403f8785008e2dd43528aad0be21ebc38f86850d063c1c031407f800e29fc3c2807f14e900463c2824b000e02ac3c28011008e039c2d387af1d361c7c027878101c1013e5dd8e0508a62d5c0938d31040e049402789ee81cf17b42f88e05238e2bfc5568a7f00aa2c0434886270eca250443d88d90b3a31e206ad10b150500460038785015611843b38941127e31ac6608047002209c40418bc1220a015416087ad118635dc1ce8aa916a614847f290a7001a035412b400d801a0fb40c140d58c4e040a05ec0851259) (q (ReplayFast.packedGroup 6 0x18455940279b1e024c097401b8016007c013800b010e006c052811901e2027c075852d061e05240a780af199635dc44f87af044e057c5a0895712b225744828865198e24743ef878901c604f4392859106560c6c44b884d101a03ec10886a10ca60c0c515875d05d60bb403f86db05620f9469390468293054407d40778b223a3c180401b801603c40a4805701c6006c005809f010e029403b8957120a14d407d4077801601dc05241498f12006e00581488007000c00d41a3800608520b5c00302d5008e00180228197000c06541a180061ea20cfc0032625067600193488337000c691419580064c820c9c0032459063600191e28317000c7a34189800648fa0c3c0032399061600192248307000c8834181800624da0bfc0032309058e001927882af000c0c04143800626b2097c0031641033600180cc8247000c55140e180062a2a06fc00314a902ee0018ade816b000c58d40ad80062c22035c0031599019e0018aee80bf000c589405d800629c2021c0031571005637881c48027000c5898e6d15fd002e001804300162c4c009801523d23884586800122da1d943d78b371282166488d40158016005454040438016010c540400b8026002c5808a8317ea000c58d8c1f194633cc1568ab08017004c01386910eca25046338ca900061a443b2894716d6250460f8c670c4e002c5458a7f02220c3c00cc2330369002e00186910eca24fc4a38b6b11d2189c26e8cc1128231ac63380ad16120c3c195805d00162bbc00c8e070a461494070835680bb1a443b2894716d623a431384dd061e0c04429832b11ba0c6c4a587df128231ac633805d00be0dfc0ee8d1d0422364c36983030dea01fc1f287d680171a443b2894716d623a431384dd061e0cac401894b0fbe25046358c670a5a002c1be821322b6397c69682ed1b96216a005c6910eca251c5b588e90c4e1374187832b100625046358c670a5a09645058d1700ce002c06f806a80cf000c52a85550d221d9449f894716d623a431384dd0656200c18d8b471292250429681230eba02d4254806707661ec405d8d1a80cf000c5518f7100cd048e001825918ce236417382ed00fe2a8c0e081a9174e12dc21883f2815b048c3488765128231ac1c48a070022084405641238d221d944a08c1f0c4e319c088894716d6313c0da83b70bed046e37785cb166d006631388d9214e0bb400189ad15de006443b84f280231a443b2894716d623a44a086bf0c4e319c60f811112961f7c08d8c47076e25dc220801082371a4431384dd11d206d4042838510b2062450341118de21e54149864e81fb1a443b2894716d62504077837b089503be60f83790d22189c26e86bf0f8e0fc489e40e18006189c34889ad05d6082c035911306062e24328818b03350356044824d018b0e14225400d981617c4290800d16a502e65a383b911f21eca021cca302ad00de1d981ec8027004c0218037012a07ea01bc0030086030401b40b3810609c43d6896b09bd02c65758cc10a4217f44978bc310ee227c05e400d801a095a051c93f0a4217f447f856c8027000c02180131626028c90c8e908147000c5898001002b328c0b140138086004c0fd801480570e7406240158006004c02181b726921e2401b40138086004c00080150d3e328c05c40158dde1bc43b289411296313c6338c1f18d6230c65187df040200ac1448259049a2164416881d070217dc679839d073e0e941da85b70656135c2ff87af09ca028c52c8d1d03c204cc84b80fd02c200542d2852114c1028e1088d69060606743ae85a48027000c02180270a5a26b40c08a7124ae1d9401b894112920d4c6338c6b118623dc05880a301aa004c0ee80ad22d102c602f84c1098612dc32890c10eb218b43158e510b462084058834a8147000c374870e8027000c3b2839d12961f7c4a088c318d6319c4d680a301aa0dfc5c18d6906061944059817f030a1d74175801307ba16841f383b50bfe1f8206ac003073a26b4389824d018b164468882488147000c4d680ad014502e63c48a5a815b06340c7830a814709ec2eb409581260002022c3b907820982021ca8100861a7c52b4043950219a405f8a7f1bfa011402187890006295c5458a85012a082417e409580062a2c3b28941183e051c44c8979166e17341268259061e246c6338a850f9e050c0c38591076a073a022c0030eca29fc187894911ee250460f8a8b008a17c46f68c0b22e6281c44f80bd07a6188203bce6d0181010e00180e9151500be6608521187224bc43b9021058202f2013c027003e009c56d8027161e00bc021407380062c92017c02700e6056401740738006009c5924043950e009e001802701e2031404f80a70b8e33cc4ab890500de015c043807300860252039c003004e03c4062809f014e171c679895711923ffc04d890500de038c02b8119010e01a4026c00301e203140a78073015d010e6c980fa804f000c03b8003004e2c4c8e98aff009a2a02013c0270ece250460f80a3015a00bc02185c71f961fcc0028092805f1d9c4a08be518d6307c854802f18ce00ac088402f8eb600ba056c003004e1d9c4a080a3159a1a7408d40a380062a2c53f8a770b8e1d9c4e9869d081a37944a086ef140e1d6428e851b17ca2f5429f818b03a2295a013c003004e01de56f8ad314f2038409780618b6e) (ReplayFast.packedGroup 6 0x1d944a08c1f026e252462f894716d625c40508ab3154e439489482ae81430eb401e40118012027c008824501421a3c05f8cbb08463ee46c79296817f1a5c04f40a1813e004412280090c761ec40498da10ff200f204fcab1176606ac580401180220216163872101264a5a008c00b001213bc04980110d1e32ec34b401180121d940088941128e25244a58c1f12362dac62f87df0b5625c40bf87210c5e1f5c3f48d8f09ba01544c181bb057a09a421a82f9010a0c0445b88511a32128c0fa86d50dda1fc48298272811302ec0568e67022d01c6098898880c71d5400540478d2e2b143518a68806f2b5c96a88e28023002c21186cf033205d440c85b1017d002600480110086379c04f80a0802300445858767220a266455789411296006460f87df006e48aa01ec7651ca625044a58019183e1f7c01bcf991b1e00566bc84c30fa50046008899d15622ecc1b8876719ea3a444a58019002a1f7c2a583da80231a443b28627128e2dac4a08c67183e04446548009002204d4571813d036a00661d6897680231a443b28627128e2dac4a08c67183e044465480091552344c0da8385140e1734556400980e200242aa8063048a00445858aaf15322b541b882ef00321d9c4a08583006d006663292b0802301c403182450012004400c899d15ae033c4ce803c803301c40318011048a00242aa86910eca25044a3893f18ce307c5b58b4719520de47da8019026a033c0234011848a2ac44c08a8d0d2200443b28dfb036625044a3897716d644ec0da404795224b54177804680c7017c05a86910c4e002405d804302861d944a08947127e319c5b583bb09ba058c6f3818900c6442420380930a3205f416b824f11b1018e02f80b50d221d946f381891b1e0eec4a587df12822f9405d8d79012602244908062819f0dc43b28e531282252c4bb85cf183e1f7c1bc8d771bce054c48183da80e3006c0048071028602d4021805f015a02ec348876312961f7c1dd911711a20cac0b180dd019e11d408340a181260622038c00922da4d444a08c67183e32a405080ef0016189c4a08c1f026e1bbc378894911ee251c5b585551f6a137407f813501fa0154081837100e103fe09b8aad030e197427140efa3a648aa050cb01240e44da01ec767129223dc4a08c1f17ca252c3488ab116022b5c1bc89d30b8e414c88b84031132096412686470c9218f419581bf0a6e1ec43ae848d05760afc3fe401982fa03f48478a991dd20bbc1dc8e35007a18c407f40098aaa03bc004801922da4d444a08c67195224fc5a3894716d6028493f8b0a8143307c1bc818316022a6c2d4811b20a6445c17791110bf202820c1cc1f06f204d43394019a2da4d444a08c671952251c5b58ab1151a296c5568aaf14663a0400c4009828602d4021805f015a048c0c186910c4e0bbc13f8765128224fc43d8b4718161ec46258d8f222e38d47668085055200f407f885110460fa4004827517ad05d60f8909281df03bc0a180b50086017c05686270d221d944a089471296319c5b587df09ba23a488b832b034a037c7f0826f1416345a077d35122da25044a38949189e2dac47b81a5035a0dc4077916d26a22504627894716d6252447b81a502ea06b66338ca9183e2ac45568aaf147e23a435f814711a20c3c0ef865d0602079a0d2c00b027e31ca077c765140e25044a385b70b862dac580899501de2bfa0bacc1f011702547cc4011956226040088aae80370bec005c01b003e006c543801b00e6002c0d2801b02e9002e005808b00ca006c11e801b034a0e040d4cbcb140d069606081a482eb05d456d41a58036494a0bec3bd2279052673687930b7a2b4a0a2c4530d5234bc0a28578827b18147ab4135983e414c88b81b4823316dc569410d8bde0432075c02b02a103863178941183e246c3c986d50b32399206dc4c107061f4a069c127078a0cea05fc6e3166d028e5588aa9154a45546b28c68813f019c0b18c3880c31a6402e4037875a06b41dd879c80672ac48418a5a8037006c04586a50066029407880610be200dc08c80cd009a1ebc65e871f1f760d5201bc03301e201842f880a50b6e027c075801b01161a94334863b165201940668cf30f5e255c4ae871f10ca1f7c01b814901a1013602680a680c300cc05f8134806700cc53f80ad00c2028c0ba8ad28147018401980ad14fe0e044ca808b003601945608a65027a1a8c6b18b03140e250412e85c3183e09243f882668067018405185f102fa038405d876704b616cc4a08949029a036c06988c311ee0a1c448840302c2310c019417d8be216dc3b38d07128235ac4bc867914f1028e00d808b00ca2ca403080cd0d4a17c4051916b0f5e048c38f81499be623bc9b440a38036022c0328061019a1a9433480a3197a025c0b9871f1bd9028e2db8767029a250460f919719e6028c53d4061829202fc06080611bf905463f8824d0b821e4a0a4c0bf0182010a09ec91712ce3dea045c08b01e202fc11380c10f120a7a045c0bf027a05245808a7f015a26545329083189e4394060808b02f9052605f813d0ece1e240a480b503fe04ba0a4c0c11282307c2f885b70f5e374473c87f9029a08ba09ec043122626045588aad14b61a648418a071282251c2e685b712a62dac87282af01262aca03fc789016a0634732812e80c3260455681a51a0e))) (q (q (ReplayFast.packedGroup 6 0x307c049827d00662ad43c88adb0ba20eb41ed815307ba26941424019804a006467b81368033006400780090d4a01ec025c6e3004f0334647814a804b0094025800f047a009a012c04b00320094004404f819a052a025ccf7009e012c95f404f8096003c55a823d0eca250460f827d0f220b2c582404b8016002400c800f0d4a01ec0108b2900ea03d40f78551083a1d9c4a08c1f008a087c8758e5d1eed011602580c7095605b498886b903964c9a019c6eb163900be3718032804b068c010c6a500f6245c513810880330064007802117ea00046338c1f0f2a38e41b88aaf0c5204ea010c0190002003c01287671d22250471c8c67183e1fcc01092c3001616c474c83fd022900861b88020804b002c00c8001001e15540408b370b623e8400c8001001e020459b87651282307c3ca818f1c72319c2ca894918be3e645528aaf14b628fc0128aad028e0c3c05b8049064209344048112804b2abc5568b971d36051c2e587270cb90086552869d155d00660078093003202043b286c5001219a44a488f7127e09c4041802f058216dc187840301790066049800f0032020412286c51816009200cc00b0012069c00780810eca252462f8941183e024c0108019196e01140be804f1ca6252c3ef8941183e16dc2e0879100aa2bfc62581470e7d013e4058a64808b2ab42db85f11bb100be571802f158100f62de8118804b1d9449f8b47001219a454b8025155900c6005891f10c6091c50780e524b900961778044801f0024007806500b200f43b38941183e09f40188009001e01643b380251282307c13e808b1aee17b42d886a9013e013c0cd816c809f002c37181950cc2108420c8221043e012c03a403d8012003c02c80250d52114c9848fbb09fe051418640258012003c049806500b20092007c059010a0004046800f0ece250460f80772471003e0058059009e0214046800f02b22c3c3b2803d12820da471c8c671a521f42042c059012202343b38941183e021413e409f8ece250460f8f9901150236004804f00b2114c04687668123013c122805901262ec4004804f048a0164229857b1c0a2eec13281cb0d1e02443b280ab127e08ac5a3931e804f1d944a08c1f004d013e027805902b21d944a08c1f031609f2027c09f0346002404f804f0d8a01640ac8765127e19a4058409f80b205643b28941183e09f42d8809300021dfc049859b07fa04e2046c93f168e002455a848b153d022e02c8ab4809f2eec0938091009d0216018809280f74a6400540779c721d9c4a08be500e224fc60f8f99154e2aa40ad8aae806316f4018405b80221d9a02cc00b00121ab402c8245010a01ec3b3894112962f9460f87df00e204dc91d86e301161f6494c8cf100b60ff403a818102f63a6c62583710fe211f40a9807680f701ec042c059010a0024032808ba47609143b38941183e09c4045408591fa002202cc00b019a00243568059010a1d9c4a08c1f026e1b8c04681790fb24a6497a8479058e1c7c9b4408d8d5a1cbc76c8df30e9e1d34170850f053225ea042c05900f7033400486ad08a6442c3b38941183e05e409b86e30592099202cc0cd00121ab4230806511fa1d9c4a08949183e317c47b807b00b225c4042927700021e5471c818f1f322ab49568aaf028e0b1c2e5889f0e4a19d2042c00b0d5a1cbc8458ed91be6091c22682a5011a120423c854e80f7002c03280f30682132c4e1405b8d5a1cbc48b86f91f72147c234847902d5016600488fd0ece252462f8971127e33044a08c1f00ca28fc5258a49148a04f41bc889920a605bc1d5824d0b22293a012cab5004a2b6a029c94117ca01c433c8ada807b1d946109238806f335c00540338a3207e2013cbcb04f900962de8ff2803329242db8192802b293c0868a448023250460f8148801300440048043112202b2008c00902c6009c05a400980222c5c00880090c762ad44d28e970141004604f8037048a00440048033007a0dc400a80190eca00944a891611dbd00561b8863b0d8a00548418a5914be0bbc8b0810112a100f60298033806e091400880090066016c31d86f91be2011c3b2803d128e25f44c28975185a3322019c059006e2a344c082450022002437c8df10066296c0238aa5127e2d2c0d9829b0eb61d7417882f303921cac1ce8438806f027c01b801100b2016e44880192106299200cc3ad1282252c00c8c1f0fbe3e64617908f1b1e05f41dd8d7909864bf202cc01113023684559803314b6251c070869916d61bb43758e1b01a900de00880090c761b1401b80530ece00561d683711282252c00c8c1f0fbe45847cc8c2f13120052029c01113022a9c0198a5b0b7a14644a08c4f0d32281c59b8be507060e14847839d21ca035415480530982208c0c88160806f002437c86c5002218ec6f886970eca25044a48c1f18be423c1ce90e505f2249c01b80a11f32016402d86f2806f002c154880f0df237c419080a314b62a942aa84ef147e01240898aac802300440498280804b2d1c5cb8d8f0cd6368471a8a9c8023004404f80250d32297c52d8ffd14c90096008809f010a00941228765127e2d1c6c79367006e171c50380931c71009604f801100120094347869914b6002c03d8a3914be334c532402580160024049809f002218ec2d585ed017e247c4319017023e47f40128bf8817f) (ReplayFast.packedGroup 6 0x1d9c4a48c5f12e2007400285b70be235ac00a401d80e2018a00dc007000200e47f78046800f45b4000c0070002000c06f80bb00120304009ce43015900060038073000e004c022812f000600043b680090182097412488011292317c032806b01be0174024852d0d4a2ca403d807502f6068404e40138062001c05a8045025e001c73380ac800f001c018804500061d944a48c5f000225c44a08c1f17ca18ec062800d8026003456c40078062011400187651292317c000800712e2250460f800b018a000c3b2894918be25c44a08c1f00262c72005c6a500f62ca403a817b0016004e01581510fe200d2005c003149e002c581400f8d4a1cbc0e18fb902e21a0a006c5bd22c23a8406d8b5c800f011400480c100061d944a48c5f12e21d9400180c5000e002c58187571602251c5b590e5055e0382005c5b71c81001e5268a4f1cce2922002c01b0aa100060008045025e00c43b2894118ce017c02e80070002000c06f8765073a252447b8143015a068400285f11fae164400e4005800237b40564001808a000459b80310b6e1d944a08c1f0f2a063c633859500262994581800701d5000e0028073000600c4005800502660032005c005001600b4007811d0479003e0078003004a00c2001c005001e00b4018800303c900b6018800502b21d944a08c1f005a39b4582402d80120014058401b83e207bc042802d00e9003e0058005006e006c007800901063ccc08f80d3132e0d9201bc00b000a002405083690102010c01e8041006e109411e8dff011101060048005014202041b4815900ee281c2d8826c807b027c0548083048e0892006c0530ecd002e002800d0016006e56d8b051c162baa006c00500162d6c05083690062003400480a1007a0da40028037047a026404886e30dfd0036002807d0351002e0028133001600c456d8055000a2c12005c00b000a019c01b800306124b8c04c81ef0b622cdc371809080170034020800d000a01f42aa8adb160a171c3b1814d128224fc4a4894b17ca2d1c47b87df0806006c0058a9e803704cc1d987b1003603e2005c00500fa1d8c4a38b6b00f2074c58b800b161d00360028009001a02c63c4818480ab1d9c02a825a8017057400540ab846a002a001c003001501e6111800a8037006c03c40a989de002a051c49f00150286054800a813f31cc005409d80362f22048c94d0015023665a800a811710b40054089822a002a042c2170015020e431800a81033f44005407181ea002a033c0f30015010e1c6800a807b0e3c005402d8442002a007c3410015003600580f3061216c43fa400580160014004800d00ba02b401885f1001e02d4352807b005a009c3848235033e1eca016c005001a002401880ad008645ac091400f801602b434c8089006e000c03580670eda35945cd4005801600340048005001e1a3c03d80270dc61c24060823500b6020c6e1400f8016003400786a5253200c40028009004e1b8c384823500b6020c59b400f801600c40028009001a003c01280030f1201c2012c133007a00b2007c00b001204cc11a8709004a003c05483691bfe08a2012c00b0682000c09f803d004901c69498e25076611f202cca5f0d322b5a002c009001a03040218037026600143b3894117ca01c433c80f6800b01640068037000a297c34c84c515ad001602c8009001a030401b805b000a047403fca650d322c0202cc00d006e0024060803d008604cc016c02d01ed010e0058cf104690036006805d00be1f544a08be500fe0164021407f801a0024056807f033e302c060407f801602b4079834118e6270c0fe886300ce37dc61d405980160024060800d015a302c1d2819f123e01fc008c05900150036004800d010200c404280e900210216018800d010200243b18941183e01dc0768083801616c42db8fa1152e0ecc13840778016020400480a906d21e2400086fe801b0024018800d01d2016a006c07708c200241a980850cd213141388767128224fc4a488c3198223dc04180b30f5a0b0463684df001a2fb2042c00922da4d444a0893f1292319c60f8cc111ee32a4042827101060b043d684df17da39b495885b70a42051c04e4085801603cc18485b101d901de005800900ee010402cc6ad00b1010601e813322da00b4020407780160d0400480f318e602a44e183691fa207f4146823b0b6245b4503405980760f1497240418ec625046338ca9128e2dac60f8a5f15aa2b4c56b830f21ca37ec08d8041036901564a080290cf100b628c802c8083197402040458f120022021c06b019600c60608008805b23340168166804b1c7418b401180221d8a00cc11f184a00c2007c763128224fc5f28cc100e2059c56b8acf22aa2aea004c00f00e6003c0048019008601540048019004a003c352804302c61ecc6f3871f1be61a94066818d197a05ca010c00b00421a9403d8b2900ea03d40f78551083a011412390eb19ba4624101405582460bbc0b1810e8067114c0ed82388033003c021805f004a01ac34e876512961f7c4a08c6702c6312c6bb805f028602b42f8830f01ba024c097819d02aa086400c4025801e010c0048de71aee1c7c7ec818c800b14642f885b30ece23fc0024019849a0fc413c400f801e009400c803315b616f411e82c2806700643b38941183e4afc01280190ece252c3ef894110f6)) (q (ReplayFast.packedGroup 5 0x9c0e981cd038e1c5c04581a28023000c000800500121a94066800700de015c05380f10b8e1e4c4ad88f7001a002c208400f8006000400280090d4a001c0378057014e03c42e3879312b623dc0068cbd019a002c04b8017024e0064047400b8006000400280090d4a001c0378057014e03c42e3879312b623dc0068cbd08a63f6427c871f032e2d5c0198de101350026000801101a2002c0048003000200440908007014e002c2de800500261e4c3d889570e3e3f64464800e8027000c0008005000e029c00585bd0252442c0958b5d1192255c61780508023000c0008007014e002c2de8011002604ac3d18b5c8027004400580130006000400380a70b7a1e4c4ad88f7000e0032009c001000a1ab4005800716ae114c04d8d2f019217b40478cb902490046000806f0251003e0958b5c8017000c00080f1000e01bc05385c70fe6256c47b800d0016026c4ae87df028100360018001014e03c42e380af029e3664026400b80060004003806f014e03c42e387f312ae241402b80e3010e01a40024007800203c400580d122d60004001800b024203440028007001a015c0608227007e039c4a88f98801b001411f80068017000c00080f1000e0014352807b1652019402786e30df2002c2db85f10346465c05588f30529002e002800700ca030401040078002000c07880070136002c0ef815f018239b42db81f2801700040018227000e026c07883ad201a008c04a4009883602ba003c00101e200242f880d90002000c07880090b6e001c07d8087000a027c0088205018603b43c486a112ae489c07140098182001e00080f1044e22440018001000e034411383ad012a3e643d98951029e15fc05c40078002089c07881330642042c6bb40058002001c07880090be21e2400240098182001e000822701e22244049800102c90016000820c80070294000c003000e037c00480310002004c05d4001800e0014000806500d61a8c02e4009800e055c000400780021a3c00380090ece25045f28c1f006216f40178792801300240058ada8013003c000868f000e001403d8cf100ea0024040800d000604140bb80a2801b0034007c0070016002406080010d1e01ec025805a801b001c002800b0012003c3b38941183e0304000868f00f633c401d8323010201d41e28169025a035c37181488017000c0048005000e0004032823d0ece252462f89711282307c06080450015001e018804500021fdc2db806c800b000400280610169001600280070c76000402c80310a3216f4022876719f234144a08029070a2f9460f800c800b000401c801b000e000434780030012011c65d842300fe) (ReplayFast.packedGroup 1 0x18001003d000e0018001000e01bc02b80a701e2171c3c9895b11ee002400286a500f603340068cbd0016023404b81e3002e004438f8197001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h32 h44 h56 h58 h59 h63 h64 h84 h112 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1696,(R u63 Z2398 63)⟩,⟨⟨(R u7 Z294 7),Z3596,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1830,Z2639⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,⟨Z1286,(R Z4141 u112 112),Z1286,Z1286⟩,Z2005,Z2784⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1494 32),Z2257,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z889,Z4001,Z889,Z889⟩,Z1731,(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3645,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4074,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,Z2663⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨Z1322,Z4160,Z1322,Z1322⟩,(R u57 Z2076 57),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z677 70),Z3929,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1531 u96 96),(R Z2299 u61 61),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3509,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z4020,Z924,Z924⟩,Z1763,Z2547⟩,⟨⟨(R u65 Z396 65),Z3697,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),(R Z4105 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),(R Z2698 u84 84)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3859,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1404,Z2154,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z721 71),Z3947,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1553 63),Z2337,(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z967,(R Z4038 u84 84),Z967,Z967⟩,Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z446,Z3737,Z446,Z446⟩,⟨(R (R Z1210 u84 84) u96 96),Z4123,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u7 Z1971 7),(R Z2749 u113 113)⟩,⟨⟨(R Z601 u5 5),Z3895,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1453 u61 61),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨Z761,Z3965,Z761,Z761⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2374,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z849,Z3987,Z849,Z849⟩,Z1704,Z2419⟩,⟨⟨(R u71 Z302 71),Z3614,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4060,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1839,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z490,Z3782,Z490,Z490⟩,⟨(R Z1294 u58 58),(R Z4145 u112 112),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2034 u56 56),Z2791⟩,⟨⟨(R u6 Z648 6),Z3917,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1500,Z2264,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3458,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z897 u84 84),Z4005,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1742,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3654,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4080,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2676⟩,⟨⟨Z521,Z3820,Z521,Z521⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2083 57),(R u63 Z2823 63)⟩,⟨⟨(R u7 Z688 7),Z3933,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1536 32),(R u125 Z2312 125),Z3198⟩⟩,⟨⟨⟨Z161,Z3515,Z161,Z161⟩,⟨Z942,(R Z4024 u112 112),Z942,Z942⟩,Z1772,Z2554⟩,⟨⟨Z421,Z3710,Z421,Z421⟩,⟨(R u71 Z1146 71),(R Z4109 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1941 70),Z2703⟩,⟨⟨Z569,Z3863,Z569,Z569⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2164 u105 105) u122 122),Z2896⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1583 u96 96) u127 127),Z2342,Z3320⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3569,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u28 28),(R Z4042 u84 84),(R Z976 u28 28),(R Z976 u28 28)⟩,Z1806,Z2594⟩,⟨⟨Z453,Z3749,Z453,Z453⟩,⟨(R u57 Z1223 57),Z4127,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1977 7),Z2760⟩,⟨⟨Z609,Z3899,Z609,Z609⟩,Z1481,Z2201,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3969,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u1 Z1649 1),(R Z2379 u112 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3993,Z860,Z860⟩,Z1715,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4066,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1848,Z2649⟩,⟨⟨Z498,Z3787,Z498,Z498⟩,⟨Z1309,Z4150,Z1309,Z1309⟩,(R Z2059 u112 112),Z2796⟩,⟨⟨Z656,Z3921,Z656,Z656⟩,Z1514,(R Z2272 u112 112),Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3479,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z4009,Z903,Z903⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2684⟩,⟨⟨Z526,Z3833,Z526,Z526⟩,Z1353,Z2124,Z2838⟩,⟨⟨(R u7 Z697 7),Z3939,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1540 32),Z2329,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3524,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z949 u84 84),(R Z4028 u56 56),(R Z949 u84 84),(R Z949 u84 84)⟩,Z1778,(R Z2565 u58 58)⟩,⟨⟨Z428,Z3716,Z428,Z428⟩,⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1949 70),Z2712⟩,⟨⟨Z577,Z3873,Z577,Z577⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,(R u32 Z1589 32),Z2348,Z3324⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,(R Z4046 u84 84),Z1022,Z1022⟩,(R Z1821 u44 44),(R Z2615 u59 59)⟩,⟨⟨Z460,Z3758,Z460,Z460⟩,⟨(R u57 Z1231 57),(R Z4132 u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1993 71),Z2771⟩,⟨⟨Z618,Z3903,Z618,Z618⟩,(R u32 Z1485 32),(R (R Z2217 u105 105) u123 123),Z3096⟩,⟨⟨(R u1 Z800 1),Z3973,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1656 1),(R u63 Z2385 63),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z3997,Z870,Z870⟩,Z1722,Z2444⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4070,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,Z2656⟩,⟨⟨Z504,Z3801,Z504,Z504⟩,⟨(R (R Z1318 u89 89) u122 122),Z4155,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2802⟩,⟨⟨(R u70 Z670 70),Z3925,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,Z2278,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3491,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,(R Z4015 u84 84),Z916,Z916⟩,Z1752,Z2511⟩,⟨⟨(R u1 Z382 1),Z3689,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R Z548 u28 28),Z3840,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2140 u44 44) u58 58),(R Z2853 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3943,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u63 Z1547 63),Z2333,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3550,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,(R Z4033 u84 84),Z957,Z957⟩,Z1789,Z2580⟩,⟨⟨Z437,Z3722,Z437,Z437⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,(R u7 Z1962 7),(R Z2724 u61 61)⟩,⟨⟨Z587,Z3877,Z587,Z587⟩,Z1434,Z2185,(R u57 Z2926 57)⟩,⟨⟨(R u32 Z751 32),Z3961,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 (R Z1608 u28 28) 32),Z2360,Z3333⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1826,(R Z2620 u59 59)⟩,⟨⟨Z469,Z3763,Z469,Z469⟩,⟨Z1237,(R Z4136 u56 56),Z1237,Z1237⟩,(R u71 Z2000 71),Z2780⟩,⟨⟨(R Z631 u69 69),Z3907,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1490,(R (R Z2222 u105 105) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3979,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1679 65),(R u63 Z2390 63),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3984,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1698,(R u63 Z2399 63)⟩,⟨⟨(R u7 Z296 7),Z3598,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4057,Z1057,Z1057⟩,Z1835,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4142 u112 112),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2011,Z2785⟩,⟨⟨(R u6 Z642 6),Z3912,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1496 32),Z2258,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z892 u84 84),Z4002,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1733,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3651,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4075,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2667⟩,⟨⟨Z513,Z3811,Z513,Z513⟩,⟨Z1334,(R Z4162 u56 56),Z1334,Z1334⟩,(R u57 Z2078 57),Z2819⟩,⟨⟨(R u70 Z679 70),Z3930,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1533 u96 96),(R Z2301 u61 61),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3510,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4021,Z935,Z935⟩,Z1768,Z2548⟩,⟨⟨(R u65 Z399 65),Z3701,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4106,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),(R Z2699 u84 84)⟩,⟨⟨Z556,Z3860,Z556,Z556⟩,Z1405,Z2156,Z2887⟩,⟨⟨(R u71 Z723 71),Z3948,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1571,Z2339,Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z972 u28 28),(R Z4039 u84 84),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1800,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z448,Z3739,Z448,Z448⟩,⟨(R (R Z1214 u84 84) u96 96),(R Z4124 u112 112),(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u7 Z1973 7),Z2753⟩,⟨⟨(R Z602 u5 5),Z3896,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1454 u61 61),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z766,Z3966,Z766,Z766⟩,Z1640,(R Z2376 u112 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3988,Z854,Z854⟩,Z1705,Z2421⟩,⟨⟨(R u71 Z303 71),Z3615,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1841,(R Z2645 u123 123)⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,⟨(R (R Z1295 u28 28) u58 58),Z4147,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R Z2035 u56 56),Z2792⟩,⟨⟨(R u6 Z650 6),Z3918,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1506,Z2265,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3469,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4006,Z898,Z898⟩,Z1743,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3656,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z522,Z3823,Z522,Z522⟩,(R (R Z1346 u28 28) u59 59),Z2086,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z691 7),Z3934,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1537 32),(R u125 Z2318 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z163,Z3517,Z163,Z163⟩,⟨(R Z945 u84 84),Z4025,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1774,Z2560⟩,⟨⟨Z422,Z3712,Z422,Z422⟩,⟨(R u71 Z1148 71),Z4110,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1944 70),Z2704⟩,⟨⟨Z574,Z3864,Z574,Z574⟩,(R (R Z1423 u84 84) u96 96),(R Z2165 u105 105),Z2899⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1584 u96 96) u127 127),Z2343,Z3321⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3570,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u28 28),(R Z4043 u84 84),(R Z977 u28 28),(R Z977 u28 28)⟩,Z1811,Z2601⟩,⟨⟨Z454,Z3754,Z454,Z454⟩,⟨(R u57 Z1225 57),(R Z4128 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1978 7),Z2761⟩,⟨⟨Z610,Z3900,Z610,Z610⟩,(R u32 Z1482 32),Z2203,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,(R u1 Z1650 1),(R Z2381 u112 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3994,Z863,Z863⟩,Z1716,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4067,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,Z2650⟩,⟨⟨Z500,Z3789,Z500,Z500⟩,⟨Z1312,Z4151,Z1312,Z1312⟩,(R Z2061 u112 112),Z2797⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,(R Z2274 u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3483,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z4010,Z905,Z905⟩,Z1748,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),Z2685⟩,⟨⟨Z527,Z3835,Z527,Z527⟩,Z1354,Z2126,Z2839⟩,⟨⟨(R u7 Z700 7),Z3940,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u63 (R u32 Z1541 32) 63),Z2330,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4029,Z952,Z952⟩,Z1780,(R Z2566 u58 58)⟩,⟨⟨Z431,Z3718,Z431,Z431⟩,⟨(R u71 Z1155 71),(R Z4115 u112 112),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1950 70),Z2713⟩,⟨⟨Z578,Z3874,Z578,Z578⟩,Z1428,(R Z2169 u122 122),Z2909⟩,⟨⟨(R u32 Z745 32),Z3958,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1590 32),Z2351,Z3327⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3577,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4048,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1823 u44 44),(R Z2616 u59 59)⟩,⟨⟨Z463,Z3759,Z463,Z463⟩,⟨(R u57 Z1232 57),Z4133,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1994 71),(R Z2776 u56 56)⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,Z1486,(R (R Z2219 u105 105) u123 123),Z3097⟩,⟨⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1661,Z2387,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3998,Z876,Z876⟩,Z1725,Z2450⟩,⟨⟨Z315,Z3635,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4071,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1860,Z2657⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,⟨(R (R Z1319 u89 89) u122 122),Z4156,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2803⟩,⟨⟨(R u70 Z673 70),Z3926,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1528 u96 96),Z2280,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3498,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z4016,Z919,Z919⟩,Z1754,Z2541⟩,⟨⟨(R u1 Z383 1),Z3690,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4102,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1920 6),(R Z2695 u84 84)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3841,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2141 u44 44) u58 58),(R Z2854 u127 127)⟩,⟨⟨(R u7 Z706 7),Z3944,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u63 Z1549 63),Z2334,Z3301⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3553,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,(R Z4034 u84 84),Z958,Z958⟩,Z1794,Z2583⟩,⟨⟨Z440,Z3724,Z440,Z440⟩,⟨(R u32 Z1168 32),(R Z4119 u56 56),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1965 7),(R Z2725 u61 61)⟩,⟨⟨Z590,Z3878,Z590,Z590⟩,(R Z1450 u61 61),Z2188,(R u57 Z2927 57)⟩,⟨⟨Z752,Z3962,Z752,Z752⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2361,Z3335⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1827,Z2626⟩,⟨⟨Z472,Z3764,Z472,Z472⟩,⟨Z1269,Z4137,Z1269,Z1269⟩,(R u71 Z2002 71),Z2781⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,Z1491,Z2251,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z814,Z3980,Z814,Z814⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2392 63),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3985,Z845,Z845⟩,Z1699,(R u63 Z2401 63)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3602,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z4058,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1836,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,⟨(R (R Z1292 u28 28) u58 58),(R (R Z4143 u56 56) u112 112),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2016,Z2786⟩,⟨⟨(R u6 Z644 6),Z3915,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1497 32),Z2259,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z35,Z3452,Z35,Z35⟩,⟨(R Z894 u84 84),Z4003,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1736,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3652,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4078,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1875 u5 5),Z2674⟩,⟨⟨Z516,Z3816,Z516,Z516⟩,⟨Z1336,(R Z4163 u56 56),Z1336,Z1336⟩,(R u57 Z2080 57),(R u63 Z2820 63)⟩,⟨⟨Z682,(R Z3931 u56 56),Z682,Z682⟩,Z1534,(R Z2302 u61 61),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4022,Z937,Z937⟩,Z1769,Z2551⟩,⟨⟨(R u65 Z405 65),Z3707,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4107,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z557,Z3861,Z557,Z557⟩,Z1411,Z2158,Z2890⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1572,Z2340,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u28 28),(R (R Z4040 u84 84) u112 112),(R Z973 u28 28),(R Z973 u28 28)⟩,Z1803,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z450,Z3742,Z450,Z450⟩,⟨(R (R Z1215 u84 84) u96 96),Z4125,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u7 Z1974 7),Z2758⟩,⟨⟨(R Z606 u5 5),Z3897,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u125 Z1458 125),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3967,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u1 Z1644 1),(R Z2377 u112 112),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3991,Z856,Z856⟩,Z1707,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨(R u71 Z308 71),Z3616,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1846,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z495,Z3784,Z495,Z495⟩,⟨Z1306,Z4148,Z1306,Z1306⟩,Z2043,Z2793⟩,⟨⟨(R u6 Z651 6),Z3919,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1512,Z2269,(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3470,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,(R Z4007 u56 56),Z900,Z900⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨Z368,Z3658,Z368,Z368⟩,⟨Z1105,(R Z4082 u112 112),Z1105,Z1105⟩,(R Z1902 u69 69),Z2679⟩,⟨⟨Z524,Z3824,Z524,Z524⟩,(R (R Z1347 u28 28) u59 59),Z2117,(R Z2829 u56 56)⟩,⟨⟨(R u7 Z694 7),Z3935,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u63 (R u32 Z1538 32) 63),(R u125 Z2322 125),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,⟨(R Z947 u84 84),Z4026,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1775,(R Z2562 u58 58)⟩,⟨⟨Z424,Z3713,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4111,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1946 70),Z2706⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,(R Z1425 u84 84),(R (R Z2166 u105 105) u122 122),Z2906⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1585 u96 96) u127 127),Z2345,Z3322⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3572,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,(R (R Z4044 u56 56) u84 84),Z1004,Z1004⟩,Z1812,Z2607⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,⟨(R u57 Z1226 57),Z4129,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2762⟩,⟨⟨Z612,Z3901,Z612,Z612⟩,(R u32 Z1483 32),Z2205,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z3971 u56 56),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1653 1),Z2382,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3995,Z866,Z866⟩,Z1720,Z2437⟩,⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4068,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,Z2651⟩,⟨⟨Z501,Z3791,Z501,Z501⟩,⟨(R Z1316 u89 89),Z4153,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R Z2063 u112 112),Z2800⟩,⟨⟨(R u70 Z667 70),(R Z3923 u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,(R Z2275 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3486,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z4011,Z907,Z907⟩,Z1749,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),(R Z4086 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2687⟩,⟨⟨Z529,Z3837,Z529,Z529⟩,Z1356,Z2135,Z2844⟩,⟨⟨(R u7 Z701 7),Z3941,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u63 (R u32 Z1543 32) 63),Z2331,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z4030,Z954,Z954⟩,Z1784,(R Z2567 u58 58)⟩,⟨⟨Z433,Z3719,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1951 70),(R Z2721 u61 61)⟩,⟨⟨Z579,Z3875,Z579,Z579⟩,Z1429,Z2170,Z2910⟩,⟨⟨Z746,Z3959,Z746,Z746⟩,(R u32 Z1595 32),Z2354,Z3328⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3578,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1824 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z466,Z3760,Z466,Z466⟩,⟨(R u57 Z1234 57),Z4134,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1997 71),(R Z2777 u56 56)⟩,⟨⟨(R Z627 u69 69),(R Z3905 u84 84),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1487,(R (R Z2220 u105 105) u123 123),Z3098⟩,⟨⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1670 65),(R u63 Z2388 63),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,(R Z3999 u112 112),Z878,Z878⟩,Z1727,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4072,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1864,Z2661⟩,⟨⟨Z507,Z3806,Z507,Z507⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4158 u56 56),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2804⟩,⟨⟨(R u70 Z674 70),Z3927,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1529 u96 96),Z2289,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z4017,Z921,Z921⟩,Z1757,Z2542⟩,⟨⟨(R u1 Z385 1),Z3692,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4103,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),(R Z2696 u84 84)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3854,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R Z2142 u58 58),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z717 71),(R Z3945 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u63 Z1550 63),Z2335,(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3555,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,(R Z4036 u84 84),Z963,Z963⟩,Z1795,Z2586⟩,⟨⟨Z442,Z3733,Z442,Z442⟩,⟨(R u32 Z1174 32),Z4120,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),(R Z2726 u61 61)⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,(R Z1451 u61 61),(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u32 Z755 32),(R Z3963 u112 112),(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2362,Z3337⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3593,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1828,Z2627⟩,⟨⟨Z474,Z3771,Z474,Z474⟩,⟨Z1275,Z4138,Z1275,Z1275⟩,(R u71 Z2003 71),Z2782⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1492 32),Z2252,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),(R Z3981 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1693,(R u63 Z2394 63),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3986,Z847,Z847⟩,Z1701,Z2404⟩,⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),(R Z4059 u56 56),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1837,(R Z2643 u113 113)⟩,⟨⟨Z484,Z3780,Z484,Z484⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z4144 u112 112),(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2022,Z2790⟩,⟨⟨(R u6 Z647 6),Z3916,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,Z2263,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3456,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z895 u84 84),Z4004,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1741,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3653,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4079,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2675⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,⟨(R (R Z1344 u28 28) u59 59),Z4165,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u57 Z2081 57),(R u63 Z2821 63)⟩,⟨⟨Z686,(R Z3932 u56 56),Z686,Z686⟩,(R u32 Z1535 32),(R u125 Z2305 125),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3514,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z4023,Z939,Z939⟩,Z1771,Z2553⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3708,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4108,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2701⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,Z1417,Z2161,Z2893⟩,⟨⟨(R u71 Z727 71),Z3950,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1582 u96 96) u127 127),Z2341,Z3319⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u28 28),(R Z4041 u84 84),(R Z975 u28 28),(R Z975 u28 28)⟩,Z1805,(R Z2593 u122 122)⟩,⟨⟨Z451,Z3746,Z451,Z451⟩,⟨(R u57 Z1220 57),Z4126,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1976 7),Z2759⟩,⟨⟨Z607,Z3898,Z607,Z607⟩,(R Z1475 u89 89),(R Z2196 u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3968,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u1 Z1647 1),(R Z2378 u112 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3992,Z858,Z858⟩,Z1710,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R u71 Z309 71),Z3618,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4065,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1847,Z2647⟩,⟨⟨Z496,Z3786,Z496,Z496⟩,⟨Z1307,(R Z4149 u56 56),Z1307,Z1307⟩,Z2049,Z2794⟩,⟨⟨(R u6 Z653 6),Z3920,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1513,(R Z2271 u112 112),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3472,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,(R Z4008 u56 56),Z902,Z902⟩,Z1745,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z370 1),Z3660,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,(R Z1904 u69 69),Z2681⟩,⟨⟨Z525,Z3830,Z525,Z525⟩,(R Z1348 u59 59),Z2122,Z2833⟩,⟨⟨(R u7 Z695 7),Z3936,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1539 32),(R Z2324 u105 105),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3522,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z948 u84 84),Z4027,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1777,(R Z2563 u58 58)⟩,⟨⟨Z425,Z3715,Z425,Z425⟩,⟨(R u71 Z1152 71),Z4113,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1947 70),Z2707⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z735,Z3956,Z735,Z735⟩,(R Z1586 u127 127),Z2346,Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,(R Z4045 u84 84),Z1013,Z1013⟩,(R Z1820 u44 44),Z2613⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,⟨(R u57 Z1229 57),Z4130,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1991 71),Z2770⟩,⟨⟨Z613,Z3902,Z613,Z613⟩,(R u32 Z1484 32),Z2214,Z3095⟩,⟨⟨(R u1 Z798 1),(R Z3972 u56 56),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1655 1),Z2383,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3996,Z868,Z868⟩,Z1721,Z2439⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),(R Z4069 u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,Z2655⟩,⟨⟨Z503,Z3792,Z503,Z503⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4154 u56 56),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2067 57),Z2801⟩,⟨⟨(R u70 Z668 70),(R Z3924 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z913,Z4012,Z913,Z913⟩,Z1751,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),Z2690⟩,⟨⟨Z532,Z3839,Z532,Z532⟩,Z1365,(R (R Z2138 u44 44) u58 58),Z2845⟩,⟨⟨(R u7 Z703 7),Z3942,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u63 (R u32 Z1544 32) 63),Z2332,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3547,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,(R Z4032 u84 84),Z955,Z955⟩,Z1786,Z2579⟩,⟨⟨Z434,Z3721,Z434,Z434⟩,⟨Z1158,Z4117,Z1158,Z1158⟩,Z1958,(R Z2722 u61 61)⟩,⟨⟨Z580,Z3876,Z580,Z580⟩,Z1431,Z2181,Z2911⟩,⟨⟨(R u32 Z749 32),Z3960,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1601 32),Z2355,Z3331⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3579,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,(R Z1825 u44 44),(R Z2619 u59 59)⟩,⟨⟨Z468,Z3762,Z468,Z468⟩,⟨(R u57 Z1235 57),Z4135,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1999 71),(R Z2779 u56 56)⟩,⟨⟨(R Z628 u69 69),(R Z3906 u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1488,(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1673 65),Z2389,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,(R Z4000 u112 112),Z880,Z880⟩,Z1730,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4073 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1866,Z2662⟩,⟨⟨Z510,Z3809,Z510,Z510⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2075,Z2806⟩,⟨⟨(R u70 Z676 70),Z3928,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1530 u96 96),(R Z2297 u61 61),(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3508,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z923,Z4018,Z923,Z923⟩,Z1760,Z2545⟩,⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4104,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),(R Z2697 u84 84)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3858,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2143 u44 44) u58 58),(R Z2857 u127 127)⟩,⟨⟨(R u71 Z720 71),(R Z3946 u84 84),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u63 Z1552 63),Z2336,(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3559,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,(R Z4037 u84 84),Z964,Z964⟩,Z1798,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z443,Z3735,Z443,Z443⟩,⟨(R Z1186 u56 56),Z4121,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1968 7),(R u125 Z2728 125)⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,(R Z1452 u61 61),(R Z2192 u44 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u32 Z758 32),(R Z3964 u112 112),(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2372,Z3339⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3595,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1055 u69 69),(R Z4055 u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1829,Z2630⟩,⟨⟨Z477,Z3773,Z477,Z477⟩,⟨Z1277,(R Z4140 u112 112),Z1277,Z1277⟩,(R u71 Z2004 71),Z2783⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1493 32),Z2253,(R Z3103 u123 123)⟩,⟨⟨(R u65 Z824 65),(R Z3982 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1695,(R u63 Z2396 63),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
