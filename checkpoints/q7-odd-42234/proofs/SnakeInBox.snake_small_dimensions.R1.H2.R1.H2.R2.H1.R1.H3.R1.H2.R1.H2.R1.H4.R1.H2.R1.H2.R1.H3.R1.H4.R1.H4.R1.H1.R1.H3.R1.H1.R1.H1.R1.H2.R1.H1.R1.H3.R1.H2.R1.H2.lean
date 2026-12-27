import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438225983) (lf 155653) (lf 155653)) (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 139103053717661)) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 1044961022799544484)) (node (node (lf 100615582834835) (lf 3547567) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 14832345237) (lf 3391859) (lf 14832345237) (lf 14832345237)) (lf 9076626847213796245654) (lf 120960574963860) (lf 140203773485231))) (node (node (node (lf 1089541) (lf 70927023841401) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021021) (lf 140202699612367)) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 11953940561512599404548) (lf 127008828350631)) (node (node (lf 101715094462601) (lf 3375445) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 15906611405) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3391869) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 8120868889) (lf 140753462198448))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 11274616849) (lf 100617059360931) (lf 100617059360931)) (lf 8523341855) (lf 6778806307)) (node (node (lf 12013756563) (lf 3178801) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 12214517814) (lf 11611234469) (lf 11611234469)) (lf 12027664488512300269574) (lf 1621361843598311464)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834773) (lf 1728595) (lf 139104127639725)) (node (node (lf 10805813401) (lf 1106053) (lf 10805813401) (lf 10805813401)) (lf 833265998702641304) (lf 122610245066907) (lf 16712130743))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 15435874321) (lf 57727649128485) (lf 57727649128485)) (lf 1144019321196298414) (lf 1876069)) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 136904835899561)) (node (node (lf 6241361947) (lf 3211625) (lf 6241361947) (lf 6241361947)) (lf 30239992635415) (lf 1744981) (lf 69826438291503)) (node (node (lf 12013854883) (lf 704517) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 12839492372788570325020) (lf 140754200363192)))) (node (node (node (node (lf 548899) (lf 14093889002892771967038) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 69825364451415)) (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 61029942616163)) (node (node (lf 819742003801809030) (lf 3490115) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702701) (lf 138553095848026) (lf 11879702701) (lf 11879702701)) (lf 1053962173398212802) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 3825655861) (lf 6376054867) (lf 16040960233))) (node (node (node (lf 565253) (lf 17249067261) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 15435874311) (lf 56628003266595) (lf 56628003266595)) (lf 1135011022429913260) (lf 17248805025)) (node (node (lf 5570207763) (lf 3227943) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 102266661453876) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747289283) (lf 9076870068535266394310)) (node (node (lf 101715631349897) (lf 3359063) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550840499) (lf 139654889193596) (lf 12550840499) (lf 12550840499)) (lf 6375989323) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3506557) (lf 12819095707) (lf 12819095707)) (lf 8120639513) (lf 51133398278219) (lf 811059))) (node (node (node (lf 9740061023700435124228) (lf 3326211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 12214255633) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 7181459523)) (node (node (lf 29138736029715) (lf 3309873) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 128655075131446) (lf 12685025453) (lf 12685025453)) (lf 15503843527) (lf 15638257893)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (lf 11363446580124630417428) (lf 5704933395) (lf 16980484301)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 1116994424494424216) (lf 999920078253801626) (lf 1144050661371723958))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 16643981329) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4228358193) (lf 59930430971941)) (node (node (lf 6641530511650192507012) (lf 3506487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 1908905)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835849238) (lf 51132995624981) (lf 17114718443)) (node (node (lf 8338730055520019054755) (lf 15301640197) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911211163) (lf 14832853149) (lf 1711438235534458972)))) (node (node (node (node (lf 1597573) (lf 141304358756543) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 8389107757) (lf 69825364418639)) (node (node (lf 1695919) (lf 3522845) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 100066832859176) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 61029808365607)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 136354743648356) (lf 1466419) (lf 1466419)) (lf 6241755205) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 3825655849) (lf 52232641470535) (lf 16040927409))) (node (node (node (lf 1613957) (lf 2105599) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 16643981319) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 140752388325536)) (node (node (lf 5570256915) (lf 3457321) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 15369609413) (lf 9076870068535266164902)) (node (node (lf 828750302635278472) (lf 3490135) (lf 828750302635278472) (lf 828750302635278472)) (lf 12282388643) (lf 7449862223) (lf 15906726117)) (node (node (lf 14966841503) (lf 3408255) (lf 14966841503) (lf 14966841503)) (lf 136901614297269) (lf 12765570287955625001034) (lf 2023635))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 14227767313) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 15369789635)) (node (node (lf 46732801187861) (lf 3277107) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 13356277897) (lf 15638257833)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 51133398294605) (lf 1693423836756508728))) (node (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 17046683665) (lf 101716705222821) (lf 101716705222821)) (lf 11806492702015303909408) (lf 13134550210374361710628)) (node (node (lf 47830836387863) (lf 3440955) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (lf 12175328519692063703115) (lf 61030211084363)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (lf 135802505339063) (lf 5704818709) (lf 16040911055)) (node (node (lf 55528894275619) (lf 15704342533) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 139103053766861) (lf 14020102025498287898684)))) (node (node (node (node (lf 1335443) (lf 1153061708849987774) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 17114587355)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 13208337187768711561254)) (node (node (lf 3825410069) (lf 3162443) (lf 3825410069) (lf 3825410069)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 66524279136281) (lf 12617996332616565440534) (lf 17248886961))) (node (node (node (lf 319495) (lf 2105593) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 17046683655) (lf 127004935774371) (lf 127004935774371)) (lf 4228309039) (lf 1859683)) (node (node (lf 14161191059) (lf 3260715) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 57731273498665)) (node (node (lf 50029859659795) (lf 3440987) (lf 50029859659795) (lf 50029859659795)) (lf 1482805) (lf 14966972615) (lf 139104127639781)) (node (node (lf 2214830105) (lf 3539327) (lf 2214830105) (lf 2214830105)) (lf 101716973658265) (lf 12765570287405265141786) (lf 1728691))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 57727112241189) (lf 14630469649) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866527) (lf 15504007331)) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (lf 127556637982856) (lf 16712016101)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 14295916691) (lf 61030076833839)) (node (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (lf 11584825526706189451290) (lf 68725718605853) (lf 140754200477928))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 100065759117336) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 128108474179749)) (node (node (lf 47832447049751) (lf 3375425) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 15704342614) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 59930564976683)) (node (node (lf 10805813397) (lf 3309935) (lf 10805813397) (lf 10805813397)) (lf 135802505322663) (lf 117112149942421) (lf 140203773485287)) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 4094124085) (lf 14832803997) (lf 140754468700348))))) (node (node (node (node (node (lf 286725) (lf 1720445434923434078) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 9298154428528259072156)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 1062975421309026468)) (node (node (lf 100615985504407) (lf 3391811) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719401) (lf 126458467762266) (lf 3288719401) (lf 3288719401)) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 14832607389) (lf 3424627) (lf 14832607389) (lf 14832607389)) (lf 9076653869361651826838) (lf 117112082825364) (lf 140203773452495))) (node (node (node (lf 73733) (lf 8658083965) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 14630838362) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3260709) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 13758931139) (lf 135805726941383)) (node (node (lf 88520954912905) (lf 3391829) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 1062970472097464516) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 189121772027928) (lf 140753462165680))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 11275477032) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148527) (lf 7181492323)) (node (node (lf 14161240211) (lf 3211569) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 119858981978166) (lf 12684992683) (lf 12684992683)) (lf 12027736546106338197510) (lf 1621361843598295080)) (node (node (lf 87421711769747) (lf 3277151) (lf 87421711769747) (lf 87421711769747)) (lf 29140480991253) (lf 5839167571) (lf 16980484325)) (node (node (lf 725166411895472272) (lf 1187845) (lf 725166411895472272) (lf 725166411895472272)) (lf 1116994424628740264) (lf 122610245001371) (lf 17114783975))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 15436226662) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1144019321196298398) (lf 59930430972003)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 14227783764) (lf 7449468971) (lf 7449468971)) (lf 58829979623499) (lf 15638241449)) (node (node (lf 2214830101) (lf 3228009) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835947558) (lf 6241820755) (lf 13503516619794991923246)) (node (node (lf 15235080355) (lf 1089622) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 14832853205) (lf 2072701)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 4094074925) (lf 52232909938719)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 57731273482279)) (node (node (lf 819742003734659206) (lf 3178821) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879702697) (lf 139652607492186) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 131407411962059)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 31339772813353) (lf 6376054855) (lf 17248936173))) (node (node (node (lf 1122437) (lf 17249067261) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 15436144742) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429913244) (lf 17248788641)) (node (node (lf 1812127763) (lf 3309863) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 9076870068535266394278)) (node (node (lf 720660063086346376) (lf 3408215) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 7449731147) (lf 13429720636300764741676)) (node (node (lf 14966579355) (lf 3539325) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 51133398278171) (lf 679987))) (node (node (node (lf 11342651529) (lf 3350935) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 12215001142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 7181459491)) (node (node (lf 46732801122323) (lf 3162419) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 136351656640566) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (lf 11363464594523139899412) (lf 6107619411) (lf 16980484269)) (node (node (lf 3422855203) (lf 10201636888) (lf 3422855203) (lf 3422855203)) (lf 1531963) (lf 990912328639266970) (lf 2039929))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 16644186232) (lf 101716168335525) (lf 101716168335525)) (lf 8657559613) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 16712016041)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (lf 11437260579116744491030) (lf 46734814781461) (lf 16040943823)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 7010609527555859234970) (lf 121510733455565) (lf 1711438235534458940)))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8389107741) (lf 69825364418591)) (node (node (lf 927837191354318982) (lf 3490079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (lf 15235342531) (lf 61029808136231)) (node (node (lf 2214797335) (lf 3211591) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 138553766936676) (lf 3691421747) (lf 3691421747)) (lf 7315497029) (lf 1071986469458690218)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 3825655833) (lf 52232641470487) (lf 17248936113))) (node (node (node (lf 1105927) (lf 17249050873) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228341815) (lf 140752388325536)) (node (node (lf 10134659219) (lf 3522857) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 15369674949) (lf 9076870067985174806694)) (node (node (lf 828750302635262088) (lf 3178841) (lf 828750302635262088) (lf 828750302635262088)) (lf 12282388627) (lf 13893198023) (lf 16980484331)) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107875993) (lf 12765570287955625000986) (lf 2023603))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 14228267092) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 15369789603)) (node (node (lf 83417800140907063963435012) (lf 3309875) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 12482953274) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637979273) (lf 16712016103)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 6107586579) (lf 1957999)) (node (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 11584834534455804051498) (lf 68725718605909) (lf 141303956300009))) (node (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 17046839422) (lf 128104984289445) (lf 128104984289445)) (lf 11806492702015303843872) (lf 13134568224772871192612)) (node (node (lf 47832447000599) (lf 3506491) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 14630469718) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (lf 101717107859607) (lf 51132995510293) (lf 16040911023)) (node (node (lf 29140078370853) (lf 15704563818) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 139103053766813) (lf 141304224653501)))) (node (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 14228185172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 14967070879)) (node (node (lf 1187977) (lf 3277089) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 13208364209916567142438)) (node (node (lf 84626873552489231146975240) (lf 3195211) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (lf 15906480331) (lf 1941613)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 3825639465) (lf 8120885333) (lf 140753462198504))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 17046757502) (lf 100617059377319) (lf 100617059377319)) (lf 4228309023) (lf 6913040483)) (node (node (lf 10403111059) (lf 3309867) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 56630151012419) (lf 66527500754985)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286643) (lf 16040714439) (lf 130307900350669)) (node (node (lf 10625473221738958618640) (lf 57349) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136901614280873) (lf 122610379350219) (lf 135255098540210))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 14630920282) (lf 26940786663433) (lf 26940786663433)) (lf 140200551833775) (lf 15772442819)) (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (lf 127556637982856) (lf 1908965)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 14698569923) (lf 69826438324303)) (node (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (lf 11584834533905444192282) (lf 68725718556749) (lf 1153058410315186360))) (node (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 130307497435301)) (node (node (lf 84022336846697872777953286) (lf 3408193) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 16643981398) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3342703) (lf 12684894365) (lf 12684894365)) (lf 7010591510958326464662) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094124077) (lf 16980353229) (lf 139104060407996))))) (node (node (node (node (node (lf 286739) (lf 1720445434923434046) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 1826911)) (node (node (lf 1695889) (lf 3490073) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 126454038577176) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 1062977070777794724)) (node (node (lf 100615985488019) (lf 3424579) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288703017) (lf 128657491050586) (lf 3288703017) (lf 3288703017)) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 8117414157133615939732) (lf 3473779) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653868811560468630) (lf 990909030104334484) (lf 140203773452463))) (node (node (node (lf 172037) (lf 8658083961) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 15301640199) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 1144036915530023070)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295802051) (lf 131407143297191)) (node (node (lf 101715631349909) (lf 3424597) (lf 101715631349909) (lf 101715631349909)) (node (lf 92484965266054652776169490) (lf 138555109113976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1695823) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (lf 3825541145) (lf 1794139) (lf 140753327947952))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 12080021521) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148511) (lf 6913024067)) (node (node (lf 7748434236364146507923) (lf 3244337) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 125356540198966) (lf 15906218155) (lf 15906218155)) (lf 13893165251) (lf 15638257893)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 11363464596172608782372) (lf 6107603027) (lf 15906676941)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 1116994424628740248) (lf 999920078253867210) (lf 17114783927))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 15704342545) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1144019321196232862) (lf 57731139264549)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 50033081278531) (lf 2040041)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835947542) (lf 5704933397) (lf 13503584176538449985582)) (node (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 14832853197) (lf 70926889492573)))) (node (node (node (node (lf 1204357) (lf 141304358953183) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 4094074909) (lf 69825364451407)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161584323) (lf 61029942616103)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 126459138850916) (lf 11879686313) (lf 11879686313)) (lf 6241755211) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 31339772813337) (lf 6376054807) (lf 16040960177))) (node (node (node (lf 1220741) (lf 17249067257) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022429847708) (lf 17181688028)) (node (node (lf 3422740499) (lf 3375401) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 12080300084) (lf 3020251173) (lf 3020251173)) (lf 125908377182403) (lf 8781695141208057757862)) (node (node (lf 828750302635278484) (lf 3424599) (lf 828750302635278484) (lf 828750302635278484)) (lf 12148170899) (lf 6375989319) (lf 13429788191944845393964)) (node (node (lf 12819095703) (lf 3359103) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 52232909905995) (lf 203416228479026))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 12482723857) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672815) (lf 15504023779)) (node (node (lf 29139004497941) (lf 3195187) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 138550679928886) (lf 12684992677) (lf 12684992677)) (lf 1035941177349128326) (lf 16712016103)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608667668) (lf 5839151171) (lf 139104127590605)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 34638710399027) (lf 999919527894007962) (lf 8658034745))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 16912449553) (lf 97318121824393) (lf 97318121824393)) (lf 11806195463340117327904) (lf 13134568226422340206660)) (node (node (lf 7822230220957683957892) (lf 3359035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 6241624093) (lf 3178861) (lf 6241624093) (lf 6241624093)) (lf 105015777091751) (lf 6241820741) (lf 16040943791)) (node (node (lf 29139809902627) (lf 15435874309) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221098) (lf 139103053766869) (lf 1711438235534327868)))) (node (node (node (node (lf 1335431) (lf 1153061708850118878) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 12913148743045081579550)) (node (node (lf 139273) (lf 3522847) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 14161633475) (lf 13208364209916567371846)) (node (node (lf 18143619751945) (lf 3227975) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 139653278580836) (lf 3959857203) (lf 3959857203)) (lf 7315628109) (lf 1071986469458493610)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 8120639543) (lf 47834326425623) (lf 17248919785))) (node (node (node (lf 73735) (lf 17249050873) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 16912449543) (lf 96218610196643) (lf 96218610196643)) (lf 4228341791) (lf 17181687968)) (node (node (lf 10403094675) (lf 3162411) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 128654940913716) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 1908841)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (lf 12550824099) (lf 14966972619) (lf 15906726093)) (node (node (lf 1318945) (lf 3473791) (lf 1318945) (lf 1318945)) (lf 136901614297257) (lf 12765570287955624935450) (lf 1859795))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 704529) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 15772475619)) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 15570878660) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 14698586323) (lf 69826438324327)) (node (node (lf 3422904355) (lf 12214255621) (lf 3422904355) (lf 3422904355)) (lf 11584834534455804051482) (lf 51133398294557) (lf 141303956299961))) (node (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 128105521160357) (lf 92369177608216) (lf 128105521160357) (lf 128105521160357)) (lf 11806492702015035408416) (lf 13134568226422339960868)) (node (node (lf 47830836371475) (lf 3522875) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 15301640278) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 12684861595) (lf 3162479) (lf 12684861595) (lf 12684861595)) (lf 105015642841239) (lf 12544200348022960848916) (lf 17114718415)) (node (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 14832804045) (lf 140754468831452)))) (node (node (node (node (lf 1597603) (lf 1148553160883421374) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 704519) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 17114587343)) (node (node (lf 1319057) (lf 3178789) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 13208364209366475784230)) (node (node (lf 88520954929301) (lf 3293515) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 139653412798566) (lf 3691405347) (lf 3691405347)) (lf 14832738501) (lf 68726792478821)) (node (node (lf 86441664369572614550798358) (lf 3219847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 3825639449) (lf 5839167513) (lf 1153052362330144944))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 10200743953) (lf 127005338443943) (lf 127005338443943)) (lf 8523341879) (lf 7181475939)) (node (node (lf 12013723795) (lf 3326251) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238059478307651620) (lf 102266795671606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 66527500738601)) (node (node (lf 50031738707987) (lf 3539291) (lf 50031738707987) (lf 50031738707987)) (lf 31339638579237) (lf 16040845519) (lf 130307900350637)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 136901614280857) (lf 122610379350171) (lf 17114800375))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 15301640209) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833759) (lf 15772442787)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 15570878600) (lf 15638241449)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 1499191) (lf 14698569875) (lf 69826438324271)) (node (node (lf 12013838499) (lf 14227767301) (lf 12013838499) (lf 12013838499)) (lf 105016045559979) (lf 68725718556701) (lf 140754200477880))) (node (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 1062977070778040516)) (node (node (lf 84023517438318590189256710) (lf 3440961) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 16912449622) (lf 16040583343) (lf 16040583343)) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 14832378013) (lf 3482023) (lf 14832378013) (lf 14832378013)) (lf 9076653869361651925158) (lf 120960574963908) (lf 131407411994799)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094124061) (lf 16980353181) (lf 1153060608667254972))))) (node (node (node (node (node (lf 548883) (lf 1720445434923302974) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 52232909938767)) (node (node (lf 1302663) (lf 3162395) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 128653061865496) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 1892455)) (node (node (lf 711652314142883974) (lf 3457347) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11215841098488869093392) (lf 136354072559706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 1302559) (lf 3506547) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 120960574849172) (lf 9372022478413690945710))) (node (node (node (lf 303109) (lf 8658067577) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (lf 851282596235411612) (lf 17248805085)) (node (node (lf 3422724115) (lf 3162407) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 100067638165556) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15369543875) (lf 135805189808295)) (node (node (lf 101715094446217) (lf 3490133) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282405043) (lf 139654620758136) (lf 12282405043) (lf 12282405043)) (lf 5302214727) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3473789) (lf 10671579287) (lf 10671579287)) (lf 8120639529) (lf 52233044189259) (lf 811091))) (node (node (node (lf 9739988966106397196292) (lf 3293443) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 12080783412) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 6913024035)) (node (node (lf 1220629) (lf 3260721) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 126456051843126) (lf 11879686309) (lf 11879686309)) (lf 15503777987) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608782356) (lf 5704933443) (lf 15906676909)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 1116994424628641944) (lf 999920078253867162) (lf 16577781943))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 15704662122) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1144019320927797406) (lf 59930162520101)) (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (lf 58829174300739) (lf 16712016041)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (lf 11437233557518980268054) (lf 51132995625029) (lf 16040943847)) (node (node (lf 15235113123) (lf 14630821978) (lf 15235113123) (lf 15235113123)) (lf 105015911276699) (lf 16980353243) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 8389107765) (lf 69825364451359)) (node (node (lf 1695903) (lf 3440925) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 57731273252903)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (node (lf 797232803100295312) (lf 128658162139236) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315497035) (lf 129207851638955)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 66524279136309) (lf 5839052823) (lf 17248936169))) (node (node (node (lf 1351813) (lf 17249067257) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 15704580202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135011022027194524) (lf 14899970208)) (node (node (lf 3422773267) (lf 3408169) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 14295867589) (lf 9076843046387410583718)) (node (node (lf 828746454143238280) (lf 3473751) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550856883) (lf 7449731143) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 52232909905947) (lf 2023651))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 12483436602) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672799) (lf 15772459235)) (node (node (lf 46732801155093) (lf 3227955) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 139650191573046) (lf 15906218149) (lf 15906218149)) (lf 15637995717) (lf 1908967)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 5839151123) (lf 139104127590573)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 34638710399019) (lf 1810525) (lf 8121032761))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 101716168335497) (lf 16912621692) (lf 101716168335497) (lf 101716168335497)) (lf 11806492702015303909424) (lf 13134568226422340206628)) (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 61030211084387)) (node (node (lf 85837127663781805736280084) (lf 3195245) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015777091735) (lf 6241820693) (lf 17114718439)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221082) (lf 121510733455517) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 1153061708850118846) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 12483354682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 14967070927)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 11274993704) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 13208364209916567371814)) (node (node (lf 2214797333) (lf 3342663) (lf 2214797333) (lf 2214797333)) (node (lf 3557187619) (lf 128658296356966) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 4228112407) (lf 3506553) (lf 4228112407) (lf 4228112407)) (lf 66524279136297) (lf 52232641372183) (lf 17248919729))) (node (node (node (lf 188423) (lf 2105597) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 16912539772) (lf 100616656707747) (lf 100616656707747)) (lf 8523341883) (lf 17181671584)) (node (node (lf 12013707411) (lf 3195179) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 66527500755045)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 16040714443) (lf 15906726061)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 136901614297241) (lf 12765561280206010400794) (lf 1859763))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 31338833174565) (lf 1187926) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 15504007363)) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (lf 13289160840) (lf 15638257833)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 14295916739) (lf 61030076833871)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 11584834534455803985946) (lf 68725718605901) (lf 136905775456441))) (node (node (node (lf 647175) (lf 3178773) (lf 647175) (lf 647175)) (node (lf 101716705222793) (lf 98966247473176) (lf 101716705222793) (lf 101716705222793)) (lf 11806492700915523780640) (lf 128108474425541)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 15435874390) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 121510330785989) (lf 17114718383)) (node (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 16980353237) (lf 140754468831420)))) (node (node (node (node (lf 873787397950718084) (lf 2105473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 1106006) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021037) (lf 17114587295)) (node (node (lf 1450129) (lf 3195173) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 11953868503918561476612) (lf 131407143526599)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (lf 15906480325) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3375485) (lf 10805829787) (lf 10805829787)) (lf 8120639541) (lf 8120885273) (lf 130857723297968))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 10201735192) (lf 127005875314855) (lf 127005875314855)) (lf 8523341871) (lf 6778806339)) (node (node (lf 14161207443) (lf 3457325) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 1621353597059760168)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834789) (lf 1071978770998051014) (lf 139104127639757)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 136901614182553) (lf 121510733373595) (lf 16712130791))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 57728185999399) (lf 15302008932) (lf 57728185999399) (lf 57728185999399)) (lf 860289795624386718) (lf 8634112179769926238370)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 15570862216) (lf 16712016101)) (node (node (lf 1946378261) (lf 3178857) (lf 1946378261) (lf 1946378261)) (lf 34638307680295) (lf 981901281160872082) (lf 69826438291535)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 12839352759550854397980) (lf 136905708339384))) (node (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 10201251864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 1062977070778040484)) (node (node (lf 87421443301523) (lf 3522881) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 17046683734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461699) (lf 61030076604459)) (node (node (lf 12684861589) (lf 3359091) (lf 12684861589) (lf 12684861589)) (lf 9076653869361651925142) (lf 990909030104334484) (lf 140203773485263)) (node (node (lf 95119098552483) (lf 17046741118) (lf 95119098552483) (lf 95119098552483)) (lf 8389107771) (lf 139103053717709) (lf 2089087))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324c603c7c1180d32562ce8a3e9927166c5354c918ea61e7a647cb710cdd323612286b2991709143574c898bce1fe2643c9b911ff11c442ac85511fd32163aa869499070c6c1b24b37966e253a640c7550d2d31fe3a9869698fb153441d4c7b81e631e6219836498ef209c63ac71d0fd531ce1138698917b18f438f849d0cd920fe4ce883e90c3218403f484b917a13b4425891e98e30c4c1b24c6f8e0e1c0c28784ec93931d544e44c6d87f211c2635c39f062a0fe41a24c698dae1aa242fc85f00b520f621883ec907720f441d4c67881e209c3f64c65819e0d1a631c07f0ec621cc4a2897898c30a1c14585b30b6204dc09e84eb09c62d2262fcbbb0cdd24664cd89188857122c28b84b6885310ac033842898bb15542e34c5b8ff21fdc3008c1e98b308fc1404c578ee6090c3554c558a4201b42fe875098a7147425b4c518ee61e8a5acc05f00c21d443d249658c9a1a022f9c5f316b116b63f7899f10ae25944bf87010b5a1eb2627c7750f45313626486a898971b3c3554c35932a1f4246fc8df186a1f42600c17d0a423002624c30b0f45311e3d282f10f35304e2cd89dc97d727742cd89e097d312cc2c34be18ede1aaa5e5c9f10e3a27a25cbc2cd00d9272621e8804937b18e410e86aa90a30ef43ee47d393ea21443e986e5070e1f823e9c85113ea1f4c4de87c1071227524dec9bd07362fa24e1c9510fd126f61c387de92a32edc4cf47d390a20e1c4fa8c13139227444a887b10f821efc3de87d3138627544fe89dd13c2150c40f83871826272407789bd005200941c8858d139a30a44d6804b106a215c09889f9124218ac5cb857492a327d4428838711af1b943ef485193ea311c5f089d118262724013802511ae2f2c3e087bf13aa27b4189834911b621444a887e10d6a2ecc36f89e89797304c4e48be113a21f7446bc027004a0edc1df89d5139a0c4c1a488d7109a22bc5f587d90f7e1ef44f689fd044e10f45e54beb804e008c35a8bea988f20e44fa4c4597760d32614c43d100d2fc64c9892c925326bc4944be19826272441c83bd0fba1f843e087bf13aa27b43758bf117c12fae5f58264972f174c4f281310c52171426e84df091614cc26649c38f66270c01080e5172e0d54166835697c31ad436f86d318522f82621cc4313d930a64f68c2913d1310e5d989e898831ebc61fc20f0dba19fa61ec74b1877108c3fb4c398c9e1eea61bc20f0dba193c398867e986b21544cc4947928e21d603f884b10e930ce20283d4986330944014c2f8f6e1c4a616c75f1005304e60989e0985710743fd4c29981e2eca613c74500d922ce42a88b2984b2edc4a54c23983a1fb25d9c029004e2eca610c4b30cf9307e3a48c00983b2cdc46c4c1b8c761a5260cc63b0d31305e11f86aa982b0cbc22a83ee982703cc4ea859f13ea304641c87c117f9303e4a688ae981b1e0c40a4c0b85f2024a604c6d90fb11b3636687d8980f0ec43ee4c05980623ea5f0c02700461ad43758be09807268c46b494d93462532600c74b00d92ffe3a088ac910b25244424bf397e61f425fec6e50fb12fee259868097f31d5434e4bf78bea2fd6257857c91c323844d788f8909f213c4c848879336221a5f9c991132623f25f8c22713992fbe0d8846697db201c2988804911326744444beb844e1b344f64be98dce27325f3cbb9100d2f9642b89ad100d2f8e20e83ee97c309944e64bdf896a01b25eec3ff0fd922c642888b097b71eb446a89af12fd2f66254857c97af1d3c0364bd58ede205a5e9c7ed17a3263c5e7c9a313412f3641687d89797009c012831306920d8c5e4c74111a92f1e426895697632ec44584bc38aaa2f0a5e2c3f907a52f0e2f185c69783215446f4bbf931e268c46b8348977b0c9c1d68380924f214c49349239346248a5ddcb6311b52ee64c68bb7935e26b25dacb9913192ece31d8670976325f44ca48a9931622a2476c85711d92ebe013802506912eb636d8bab8966137a5d4c7390fed24564c58914974f190c3d64b6f96de235a5d2c54513b92e8e41c87d8974312fc32187570d292e7e44688b992ee22e25cec315080a0d125cdc8210fa12e664d78954972f1ecc3d885810b060d540c1851d00d92e5631d866e96f314645bc4b938d0219fc28f874700d92e0629d8b8097231e1429d8092971f0a8438c4b8d83d60d625c5c82110092e2631e871d0e012e1e31e871d16fa1c045c2c99f170726bc4b24b8185fa024a5bfc7bd105a20525bec40f10461faa5bdc63d0e0d2de628d87f487c71ee41f185c696ef20a440c4b7590522dce3ba881496e325345b7c9a3131d2db61b1869716d7239c4adc97d12b52da6115822d16772cec0054b679052205a5b2c1550b8d2d8e428895096c303cc1b24b5f844e0d8a5aec3ef0f66205a5adc84d11ae0d1a5acc5f100d92d5e389871905a2146c0364b5590521fda5a9c7330ff52d4610e81eb03d121b641487f490c321b4420c05b1082218241dc83b00152d3e32d85030e2d2d3632d865d003d2d2e0688b498016016c41d899b10bd2d1e1b18b45931a1d064d788e08e7f1d0439f806c9687140431085c496831edc3d98b32967f111c4024b3d881e1faa59dc07f107e26744364b3990da01fa59bc84f13492cd6247848b0e212cce11f86ae966303942c14b2f874e2a42596c4b30af92cae1ca839f154d) (q (ReplayFast.packedGroup 6 0x1c426bec04b09b935ee1c68b6092d725f44b54d79809604ca6bbc34511b3264c46c49679346259a6bac7c3102d35ce14882fe9ae312c43424d6f83560fba6b6c54b15c530063fb8c010ff135ae39a873700d921ae435807e9ad30b141524d67882e1fb26b2c2e905ce0d8a6b1c16b068d219e02d894510cd35860c0862e9abb357453e4d5f8c762b9a6aec59f15c520fe41f800a985f30bc1f6490f9316243a6adc2db05b20d8a6acc29f07d9355e1fb83ec9aab031c1a3490d933a24326a9c6eb0fc103b605a817301d9354625c84dc83c307840ef83ec9a9f012c26f4d4d85820fb26a5c7531039352611586470d2d351e3aa88029a8b0a841f64d4386520fb26a0c4a70cf934fe2a58ae49a7b1cd43884d3b896219f269cc3f507da05d45ab4c278e8e309a69bc66f0cea18fc24f4d35847e0df2699c31b088e0f52698c2450709118e2aa85ed0ff23174230c5c505a205d45bc806c8707118c046846086f70e0c3d9837a982f1f1c60b4d2f889e34b63098806991719643e38c8a9a57114c5c04d2996de0d122ffc6010bfe01b2693c5fb0bfa01b2692c06900d6109a691c1b108c9348635b87d1176a1a6268fc35706a605fc0754d1d87fe2b6a68dc3911a330c6c21983629a2f26043d64d15840619fa605c0411815344e3bb8457102d344618587770f45343e01680310b05343636c86849a17117440c4d098592109a683c31506262af25ddc1f71776328a682c7bd15f5340e2e385c9092a141a680c63b0c7a2c5a435c99b10d52eee5dd834499ff122c2834cfd805a05fc60f4cfb805a00c42c24cd199a229ac52b8cf987a2178c67bc59b14a525d64cd897499eb0c541a24cf388aa0e125e6c7bd179933c638e87e899a302f4668492593262492677c7791029253e4c9894e99db10f4675c313193e0e246724ce98db21f7a5a6c08300be271c5018b4c99cf190c3aa8c9a99cb2694472836491d724044754ce3906218d2670c70f07e92d360f38b4d05490306060815699bf020402e832f0666055a66ec3270f75336e3a9871287a302f404e805d00c20f44665860299b320a466bc76f0f862052657cbb91005328637d880687a317dc1e846cd8f7e1b32496c9ad10050f4605e809d0c6a0f44084c83914d60e7c08443d1817a027431a883914d60f4435a80bd013a18d440f8a5b14de328452f809b0b9e32bc35b857b14c6137441884b914e6295c304854b13421fa44d28993125a16642cf80ef025628fa4d0c09f0e361c743cf876714cd0f4605e809d0c6a207c52d8a6f0b9e295c41c8a6b0fa2263c4d18831134229cc3f487ed0e360fdc1e84cd584721aaa669cbd10fa1334604e8ccf907218d2650cccf00c2017430186db1989327e20787ec932310c421e843719411bee5dc87d087a318242a5898f132226344d18993135e24dc4d986fb0b66201c188813508620f4464f41098212291a667c0bd013a332a666c6db1841332e41b8634999310dc402455f803200742af4cc18db61e9265fc63d0cdd21be437807e997b1b1433e4cbb8e862d5264cc3f707e52e16063858296b32e14381485787ee1fb2426c4050fd904261ca83a90212292c51f810101ca326205ec627197a32fc65d80bd0b9e215c525884d14d61b943e287d8909b29bc04f884d0ed2299c6608b58998b026c5d54cc1998a3302426c7c5013e1e8c660898f109a26843f683ff149e331e22a881699831ad43e883a7198d215e2e780bd197632fc65e8a6f013e215c5358cc10f461e84664871b131e21344d087e8998329bc3b48a6719823324662c98f109a268466287e89983027c5acc09b17562d6242bca6f0f7a332c3a9876f0ed233045318a6710ae290c4aac6e70fb1215e11387d90d6a1b6434b8a5f12aa1c7442b899f0fd1332e04f86e50f45332635a87d1072e331e3748a42997b32fc5378cbd104e29aa662c71d0db6297a661c59f147d33063b7876914c6190c5334cbd99761ef465e4cbf8bee02f265ec81f17f932ee05e80850102178c3124c738c7631ca65ccb99133d32de19483ee996b026c35a86bd09be12cc52f4cb392a21fb2658c951100532be04d8cad8d6a137a655c313068932a609a85b2994b031c6524ca7878603941e34ca5892e160a651c1f7172932865278a4b065e0fba64fc3ef149d327638d866c9937089c34b4bc7844e1eb434b8bc71301325e1b18c95936623964c988e4935b26cc4acc99312b11bee49a897f135a16c43d6880309c218e437d87530e22299a649c3270c9a1eea084c09d01360e1c1d48131147d02f65298a571926294c04d80bd013a04240988a3f0b3a295a084c0bd14ae294c04e809b010a280c02e89c70c4e04242ce8a3f025603b400d8c950fb21efc26684dc992b026c0428a0300c2271c36f84b70da6133426b485383ee0d32084c3bd192902f65298a571926294c30286270212295c64a8a47013a026c02e89c7017a04041db80ed026502f60778a5314ae150c04e809b0102280c03089c71496042c1898019003602cc05d80bd02660e1c1df8a43192e23a442989310b3212e426e86df096e135a64bc08300be0d9c1b28227086210f42198a6314e6293c3df881707ea1de41524109813a026c0408a03192e326c5358c0702120ef40994c9b8b36295a64cc09d01360204501810702160ebc0994c9794ae020450180b30216) (ReplayFast.packedGroup 6 0x1fd423085c68e7f1cfc3fb4cfb8a6a33fa231c5ed0ff21fd4168855519f6118c705817f00da2de42e580b51b35382e2aa85ed0b0138263b386a89c0f1d0c33f440187420c54200456b86921e9c2b586709c0b2f244ed4e038d8e2592700c5470a9220ea6ffc5531085328621b83a7194137f6396805b12e537ee5308a2910c132960fb894d180619c465283489bf319246fbc551121137d61128221167537ce3aa8caf995e1f426f8c6810cfa0b3c1094401880237be0f98344846709a413381c7046537b648c885e9bd723c449c8c6107a537a642a89b89bcf1b6433f4de590f6222a6f1c44706c937863218755121226c44014ddf8e863776362864d1841376e225844910c137663db837e9baf0c6c25042bd83ea0fec18282870579375609e8b489ba71ccc3fa4dd190f6218a6e7c9790ec5296e52d80170026005449d4dcd8f7a2ff26e5c3151211370e6e1813e857b1c8415e4dc98662092a48bcd8d094324244d8400b8076149c250800b122d371e31d89089b8b242431d8af69b87222459c4dc1874e0e7c5474dbf9b7e0e5c1d08aa69b7f2a3c1c78a9093b70fe44ed4dbd86360d8a6ddc2930e2936e629c84dc9b6f10cc1ff846e9b6b0a8469c439987322a441d58a7887330e641cb8a749b672b2438e8ac49b6306ac0ac4daf962a1af45524dad984e01b425a86829b570bdc17d81e88487090c3594da9854235ac3894da79ad61c426d2c0910a6a1c644e082a29b471b3c3544da18a721332640c643190136466c88d9f886e201a6cccd991b3b2c8c38e8b149b3706ac0ab4d999646363c58a4d979a02365638e866c9b270ffc63a4d9198522af26c7c63d0cd9363622388069b172b64563831b088e0f4a639cb15154a2c746398ace9b0f00bc01683569a63197419587ba9a2f1e3c3ca87109777155c32d87ba947706bc0834a37895e135a519c1af021528be32b86a8945728ac548839314e928ae1d2839114f1289e5628a01154d288e54080f31585287e2c181810af9286e15f8712942f01a40ab4a13808601043594a0f8c76282e11389090d32281e2ca8366935f076c4d74a0394ee0edc5534a0183ee2e724fdcac5076e2a0a4f3c35706aa0b3410a46d38da61f7a4edc315073607dc1a249c18e220b1438c49af8582084a4d1c1f5172926761898d8693371ae45dd401f93c6007a4c5c9df131526264eb8988930f27ec4c3498593ee26124c1c9ff130525fe4f9897e92fb274c4be4977939625da4b7c9ef12dd258e4f589629293273c4a4494593b6251249dc9e71275264e3e38d308127271c0494937938e24da47bc9c511ed00f6015803c806726fc019404d80560132011c0950045012604a8048804700d40114049806a0122049c9c10125005e00b8092802b005404940138026024a00fca1f003d262e50d801e9313284c00f4987946e007a4c2ca33003d260e51d801e92ff28bc00f497d941e007a4bbca07003d25be515801e92c7289c00f49499416007a4a2ca17003d24ee511801e926f280c00f48f79402007a044c089003d021e043801e8087010c00f40418082007a01ec03d003d00ce019801e8117022c00f403f807e007a02dc8f700b5002e47b800a80ff251403f4847928a211a48ec945123921964bb8864909325dc424484592ee2112463c977118d228e4bb88a2911f262c44748439316210a49ac98b12c522864c588a090f7262c43d485d93162172449c99d112524c64ce896e9237267448d48b7933a22da44fc99d113d21e64ce88789123266c44848b5933622d2453c99b114d21fe4cd887e91a3264c46848bf932622fa484c9a31a2d232e4d188ca920f268c49b48ef934623ba467c9af119d24064d78934833b24040ce416f920205ba47ac90111e922564a4889490e325244384905929224ea481c9491261121e4be8486857b25f415e47ad93121eb2469c9870f5923464c187ac919f25fc3d648cd930a1eb2243c907090d232e4818486917f241424348959212121a192c8d10649224e46683249123232c192488f919e0c92439c8d306490af645f82bc833b22540ce4871912606720b7c89102dd21a6447816e80ff21cc03f486590e201fa02dc86900b5218e431805a9093219402d400b9092002a423c84700152116422800a9087210c0054b8f8cba2e3a5b4c03916d1300604e8c009a4318ec69049c9904a27225fcc64317f136161df8d5297ab1f0c5ea4d2b808634aa698c3311a6134d63e38d8499471f1c69a4be386522f8a649c7c71925315e35c8ca29723196462b44c380862e4207ec03701f90c1e04c83068377025c0dd40d5804a03520fdc02703f507f601381fc81f700dc07d4231807208c2117c039045d08ce01c8232898300ec26044a18076130a24fc0290941011e014849e8047008c023404980460122069c02501a5314e0188c52899b010c26640e9805a03a2075c02d01d50c3e04f830e838702740e1404d807a01325c0c0431701041e01f8106849f0104127424980820922085c03f0215086e017821a849b0104126425180820942125c041049512de01884b6843300bc10c4215805e085210bc02f042d084e017821281db00b40764cff8a2e33fa215c0310855362637087de9b0f1ea418e81fb0cdd36161978d349b0701ac2174ba78dd21e924c0c9a313022e9a6c0c53d0f4535fe28086550ef6))) (q (ReplayFast.packedGroup 6 0x1efc57f84db092e3a941df8a8d01e60c4c207834711aa1d041b2843b1dca23644d288dd110a1f5c3ea8a71147227f442e811b036a26a438d872710d126a620787d51e0e18da44ac1f903e203cc207863b062629c451c89fd018e033c06680c915e2160444a89a911d225747838ee506ca1c9c334843b10c621044218b390a9a12f434a852b0a62121c4978598912b03cc31d8a71147227f444a8f07134a3abc585854b11a13c1e2e787ee912b240c31d872710c6217c421854d097a166444a85291df2231648488e28fcb2bfc0798b29081e094c58e863b092e0c4c1c38a71147227f41a288db11aa237460188d916c61d0444288fb0ce63b941b2871b0e521c9c218843308762b843f2804910ba21a64208b390a4a2bfc2ce8af1094a1e94266827709b9217606681b902351f96207833910b6217442088c502b603340dc83071e1611dc09a87e510d13a9658e863b0cc22b3c1898a7114722a9411381f70d72396c4a5895317321d044598c730d2e0d9c13284bf1aca03e40798ea489b71f04567831306721efc58e87d70faa1ecc3d7838709b62ca478483bf154a089c783840f068a236c46a88b112b61d041b1843108662b847868b150c76266c35c871b04c61a5c1808f0f8ea61e72786c6811be2081c4d783ed07ea3c0e0ba842e89b71f0456783130f7e2c743eb87d50f5e0e1c7818aa51e1a2b8426d871b0e862c541fc899a89b72a947838b1d159e089c18987f70cfa0fdc58a83450d72236c458895b09b53c363ea8a7313fe3c343fb87f5083e349a786cf03154a1f0456783130f7e2c741c38a7313fe1c6c78683f70842266c5eb8b149e1b3c0c3d787d70f7e1f543e087b3070e3c343fc4f038f822b3c57f87d50f661ec41c383bf1e053c3638d8acf06722c7453989ff154a089c7838f0d162a1ae462b894b12a62e6445984db98e6136c1324f0d8d022f5c4d7817707e53c1e0f581f71e193c0e189833914e627fc54680f31e063c3c5708f1111c60d942188f071e253c465468f03067229cc4ff8c03068e0fdc3fb87f91e223c4e2ce8af09e23160c2ff8e73058a0fca787c31308660fe41b28b5b96b6238a786c68116293c263d88a8d1e062bfc3e08acf01e60c4c19c838716523c2446a859d0e822bc41b28583143e10c47398f0b08662b82785c7b307de0fd4161842e9e131f045678313070e103c1a344db8972011426d4f078b0615f473985ff1e0b0fbc16183f49e07031c067858315e13c0616f81cf051935a665b83f305ea35a277fc20f0cfd3bf6207839b03ee3bda77dc6390f6a3b443364ce5887a0c4c6728b7c9df30d94772843b10d53bde4a788d91deb19bc779c7a906893bc60d281c29d5b3ab43364eef8c820c5c4684e098caa3822776c4150e521faa775c641062e2422774c03b10823b9e296819b16713b961b282e506cd3b8e0648319068d2f7e2c0858303062f7a770c6bd0fa13b7e302862c9dbb005400b803e975b1b6c5d684b30056161c34285f9184d3b6e3068c2c91bf0e8446f4ed98ece1aaa76bc59f15e93b5601680310b0d3b4e3e387ba9da3125c2be4ecf896a32f2766c60d10053b2e41b87f49d9315142d94ec796123b163048afc9d87263c3e84ec1906e1fe275fc5f70bc62c2275ecebb07a52dbe5b783469d770724156828e9d7307340fe4e419c822ce275bc1611cad3ad63088afa9d67267c48085b09d6323d44d54c65873a3192757c5550bc616024a3c9470c293ab65b188cc9d5700d401c8a2503ee09925ebc74d17ad3a9e71681f714b902f605e8ea69d5300b401889df0bee161a05ec09d017a18da753c09d0c693a96435885900453a662f18e989d470b7417382669d430ae43f54e9f86460f5274ec2271b793a6e32382210d2d386e3d78e1a9d3315545964e75818e1612726ce750375075e0eb8e4c9d2f23641a34e4183ee390471e4e958a2e172a749cbcf11c53a4660e884c9d1f1f0446b4e8d983a0d1a745c7c1076e235a744cbf10b313a1e0638e5c8da71efc3694e859b36172a741c5330a0d39de73b85c49d031cc433e4e7f90f60352703c6c50c9a381a73ecb1f0c7a2c4273dc28507a539e62d9850d0b7139de0d585ca9ceb219444d4e7382e602d40744e718d76089c3e88b451b79100e18a84029cdf1ce43fd44038806358a736c515108139ae14287129cd3101c3f582af07a5399e39489a29bc70c6c6f14e658db619fa731ca470026005c00a897c9cc312cc4b24e5f92a2201a055c1910156050272ec5cf0b01396e31d86b90ce1383618a8e0c9cb322240a04e578bbe212449f4e55802a2522729c015130937466e880d49ca31d5458c4e4f8f8233a2726c6f7051d392e25986849c932bb4723c5550b0139160f68b489c8712b42be4e4181960d2a71fc63d156938f6320863f107d38ee2a38549107d38e6327867e9c6f077c1514e358a862bfa719c433159d38c65b1866e9c5f0cc419989829c5b025404c82689c5704d42e34e2985ba0b9c1314481890224225cfc141173e0a3a713c63d15f1389636689ee9c471d0c4f54e218a8e19244684e1f980a0d1a70ec65d1c370a5c38948c7814a050444688c7060d386618a840301a20d1a70bc01700260102709c64d0e62384a70ac64d1c271b1433f4e118c7a1c7c38148df83ee1af446f8cf49c1f07dc33a4e0d868e031c2c044618ff2) (q (ReplayFast.packedGroup 6 0x3da641c86cc9ecf03bc7b34def881637ba7b1c40b068a0ac6158846e9ec31b443554f59853e0fd27abc52d0d293ca6794847080570044007800d0056007a772c8a90461390617e84669c4b275c78580630022003c00684310866206440b89450c3a187c30c8f589c470a7c22b83f480573da401589ff1b9b20bc6e6402b9c460044007800d1eae272c7b48f61077e252477289df0a86275c189838906720194031843d1c4a261c21788231eaa20145f68d2f1c8200ac1b14e41938a26fc59c89311046103c01088e3179e300c4848b7d0fda0d143778e410572176c395402b8022003c0068f5713963d841df894913ae089c10f89c5137e208c21e8f5517da34bc03f8979167220142078313071200b4015802106ca3d8c07b812b107e06d423888fd1c421d8a7aac40f087a0c4c1c489b313723c0e46c88e510aa0d141b182551ed9397e41185d30c12397c64f4e2593ae10f4008800f001a3d5c4e58f691ec20efc4a48ee513be150c1898389005e20d4366896f044e0d8c47189090c7218ec78189ea9c470044007800d1eae272c7b48f61077e25244eb8313071210e4181822306c6238c4728c0311fa3dac4ff8f6d130e20d4712893b0bce3d543fa834503ee388a712c00d001e00444eb838908723d5c4e58f61077e2524189822306c623944d9860910161d847124f6d881e208c2374f6b93ae10e41c483130022003c0068f5713963da47b083bf1292088c1b188e511fa0c0c16a802d00561ef44178f6b0256042c51981ad10313dae41787bd1e1601940318011001e00340da81bf08da024c1fb840f07f218744c38945102a32243bf8159054a0fca7b4cee513be0044007800d0b362612722c1f31c893d9e0da812a98db0e242198c6c9ecb23041834f6393ae0c4c1c48f0b0022003c00680ef0216069c1b281ad08660fbc4a24f5f806200ac37484de9dcb0044007800d0ac23aa44c38ed50bc624ec2a58ee51a1d3cde33287d09dcb3d5c4e58f611daa173c20789d706260e240188011001e003401787b51e6e27dc7af8345077e25240fb8ee513d53d86016802b001a04bc09981a102153d7e0188011001e003401788d511b2233c4d287ed0fde207c38d86830d9a27ac31d896e9e6f1ed42078031005e209c63389a511b2213c46883450fa21ad43328f369ebb201c5f689469eaf0044007800d1eae26140068011001e3d6e2cf801e9eb336c404982f707e93d5e4f18f570b3a3aa27abc00d001e00444c3806500c60ce421789d713c603cc0868f0b006200b47ab85cf0b3a262c2c18eaf0f623d646758431086610f44a289ff07de20bc6d888189eb3207c3eec7dd0fb21b9c1e04f5793c600c401685870b3a277a7aac011001e00341fb840f130e20d43fc4f538f622ff27a1c6e51e853d463408f4f8f5e1f627a6ce8d0fd53d2e3ad886a9e7700c401786b50d763cea41ec2851079113e22783650332201a7a4c7271c1e3d1e28887e89e8b029409f4f43806200ac26f4f418aaa1612656c031005632b279fc47d09d93cc63d88f3113c53cf63d888149e7725944f74f398022003c00687af0f863ce44b74f31806200b4008800f001a166c7984f39806200bc35a86b71e6f1a044f5485790ae0d625b6c22716da3c2c1c3838b1b0e274a0b2c47502ca11ba79ac75310113cce1f082a29acb07e42058344889b11346b288049e63160c4c54f2f853e1c4a78bc827130e3c5c7544f2d92ee3cae079801e9e5306d4077802d0056044c09589ca9e3710f41b14f0b8022003c00687b91e163c6a647c6bd03ee323c3e84f2783560fc2792c61d16e93c8e30f80929e433c4c40a4f0b8022003c0068f0b1e3f261478ec59b003d3c6e687898a9e3321944a1859b0c293c5e2cd89e29e2b167c4bb4f138eee1dd40494f118d521abc3b982489e1b18fc320883a9e171ecc41c8bfc9e1316744f14f039c46379a772c6d90d013a9624e849b169132fe467899e972f14d42e549278352117a3f8c72908221fc246ec1f9197d225639e873b00d9217607283548faf01a403387508fab1b9426f44db897a12fc59d40498846109403640458f7e1f0457f87d70faa1ebc1c38a7313fe136c24b804500922a341df8ea5162a12c43a187e58fee1fd433f8183172d012602284db0f7e2c743e08acf15fe1f541c380f306261f947898b150c7629cc4ff80491616152c42c8ae118b6118e20f842108c5216621988c506c9118e2ff806d0a3e1fd2024c4630bda1fe43fa841f0842147c036404589b62bfc0228b1500922a343f2c59d09662bc2024c7af008a2c543eb80490e3619fc0f58b290f822b3c18983390f7e2c743d98387077e2a944d78227081e0d1446a874106c610c42198ae107ea0fb41668f0280932bfc26d8045162a12cc5788543094e2ca424b87c1159e0c4c3df8b1d0fae1f543d78387081e1674546804910b207ac3f2834490b329cc4ff867f17261cc4591864311a226943f785cf038218da3f2c8d9134a15bc3f74049870e2bfc2ce8a8d0a860d1c46e89270aea173c31b862d0252368426e40459652136c24b87c1159e0c4c3df8b1d15fe1f5c3ea87b1070e29c451c8ea5077e2a3420780f30fca07e444a834711aa1d0442e8049008a216477c8525135321a426e4049870e1f043df8aff09b6125c752825300922172434c489099921763e08acf070e) (ReplayFast.packedGroup 6 0x28fc00a8017002625da76ec31307120d8a76ac7b90f620df41c081ad020d3a7657b8e9d15a5118e1fb8476801b00342314049801a0122754c00d1db92f5e0068bd6912b003444a473f801a1cfa3f2c00d0fc92f7e0068bde88c300342304e17801a385a6d6c00d1b5936a60068da89b6b00346da4089801a02226d3c00d1b4d021e0068086807f003401f408b801a022a020c00d0081010e0068042942700345094c01801a30022ffc00d0bfd309e0068c269a4f00346934d39801a34e26b5c00d1ad5347e0068d1e98b7003462d4c55801a315260fc00d183d17ce00685f2972700345c9406d801a01b25abc00d16ad3a4630488029c4b145c2824e0385863cca6c3c17502ad354e2fb8eca9a530b041514d0f82ee0562679c38f062634a43e849eb8caa1f1c35949d38caa1f0c35949cf8caa1d9c356402d8c76024c01683b1139d00b65ca89a30059273e6fa8b3904c60ad442043b1844a38a434b409383ea00b60f78b4880430034020803f06220c4c18a8989128a1f14679401183e20c5c1a4400f876a354a006c011001e003400f8011001e00347a189850042166c7548827130d00860108011001e003401689d301260ec41d78f2b1309024e049802d805a0e6c4e7402d8022003c006802d1e863c7a016c02d139f3d7c4e7418f9d222e72016c00d0022003c4c58ed5005a27ac68789850d7a1f444c78bcf031d343e0068011001e262c41c8d0e999f19543be8f2e98ff18246504bad834e041a5b6c1a702b127fe3688c1693ef102c0fc834c831f0044007800d0b9e17dc0c749f38b9e327a0cec13b086a06724f1c30503ea098a4cdc3f9062a266a4efc4130bb21fb24ebc60f100d272e3088c2c8127024c4e949c78eaa201242bc3010f3d21462208860907b1824403418f98ce261a049cf0b1b0d018e2e2853d0e2100c60c6818f100d00be40e878f103100b6008800f001a00b44288984805b018c01087c1005a207c0188011001e00340178d0d0db21d0c34087db130e0ed441189ff10ae116c22e8f231e4100b6018802f10a227dc01687431a19019617c824a80c700c40178e02805b024c4ff800d001e00444c3885113ee00b44be8f0b00ca018c018802f1a1a1b64217871b0e621a044b28b7d13e618e44b789a7133e1d544b58bb719921c0c402883d1289024e010885113ee1f040328031005e20b436c87db0d0225941da885708b6117418780931e2636045bf402d80423c2c016802f07620d5a4e2c7eb137f2f3c47d493b8632242242bc7af00423c2c007881710323c4c3bb81af04960e12428c9c7005a0044007800d005e278c2cd8bad13150b6617282d8905f07440e3834485b30b64237435f81462d22015c61d1029008601589d313ae0044007800d13960c6c4a28b6d130e0084411881f104e27fc4fb87bd1a263c8c40a881908b23c4a010c02b13a63c2c016802f06b20fdc4eb835f13fe10f4006800f0022272c18d894516da261c7a880210fda26944cf89ab109e2edc42a8f2d100e11c44fb8605036a333a010c02b13a63c2c016802f06b20fdc1ab89d706be27fc21e800d001e00447a885cf004227dc1dd83bd10721b344a4897712de089c31686051852278c4d980f311ca0da2010c00d001e004401589d313ae272c18d894516da261c2e78ed513be176c2ee835f13fe10f47a889c5137e0084796898f131a26645e78bb710aa1fac4028bed100e11c423782dd031e0ad4430435f801a003c008802b13a6275c4e5831b128a2db44c387a91ea2018c42b85cf1daa277c2e9893b0c323c5c1fb882f130a3cb44ca899912b62154784843106be20c45ea8e25103625bc79c8c7e905f1ef44178851103218c422c81c29e1318647844f178056274c785802d005e0d62784cf5108e206d4418863096db3c2c016802f083a0d624f7c0f306d1215e01589d31e1600b401788571ea200ac4e989d71e1600b401789a51356239442788551e5a27dc5b6835913de0fdc7948368995b170c38a49cb93ae272c21e89ff10620044007800d13962db44c289d7087a27fc7988e2496db275c21e89ff0f7a20bc71249cb9ea200ac4e989d71e160194031802d0022003c006802f1396207c1ab83591e2e27dc1dd89491e12261c216882313fe1b3479d8cad0f7a344c4b789eb0c762db43a98b7f1e4718747914f099e2e27dc754802b13a63c2c016802f002200340078357077a3c244bb4f179ea2272c008800f001a3c5a7a8c02b13a63c2c1c38d86939700ac4e98f0b005a0044007800d005e272c47188e711ca23ac4a6892312b623f44cc8f2d13ee0d5c1ac83bb077a0fdc4a4897708e211bc1818305036e06e44f78839195a1b344b78f3b13d618ec7a88d0f13153d464e289bf00421a6434b852f1672210424e8e5b0cda07bc28a8e3b022e15d279dc031005e1b647a84d0f9ea6343a796cf0b005a00bc01589d306ae0044007800d0fa23cec4e783b91e573d6c4bb49cb93ae0044007800d06ca3dac47e884f1e5a261401589d31e1600b4008800f001a00bc1ab8f2b13960ee44a487d11e771af479d89ea9e57275c008800f001a3caa796c9d706ca00ac4e98f0b005a0044007800d005e0d5c1de8f2c9edf174c3f64f6b93ae0d9401589d31e1600b4017835907ee3ca24f7c02b13a6275c785802d0022003c006802f06ae0eec4a4822713de)))) (q (q (ReplayFast.packedGroup 6 0x40664128adca02f01743a18d3b0fc9148602e84b3165a19f43408a1f0a420b3c03650158a6612442825013803a13fc152501180ba13ec03685e9028e171a7e6c1a71f99403e0f582d2a01b05e40e1500b8ba61fa2804c6c90d55401e177879ea00b1d5455a4fbf8dd23efa801c30102c92276453889ca003089c11581fa9e8b16dc2d881951e893ffe30e8b729ffb06fc31a49a993523fee02e8277009903fe07f80869ff31fa44a88c289fef0afc1874ff5815e04fa7f9c2850e053fc6664895116653fbe11c827e9fdb091c3554feb888e3fa64848fe79362202a658ccb119e13f960ea828e9fc7217c45a828c9fb33f642ba41978c26201c0cb85989fc32ccc7efc9511b3d3f763aa8e0a9fb72edc4808807100616c4174852b18c53f662ce80d29b2b18f46ca4fd78912314a7eac6e509a93f4e554831b154d31e61c48c789fa332fc3f44a27944e2a427e7c38907362a427e6c0bb02ad3aa602e80131d513f2e26885229f9308ec1be4fc782fe10ba3c0c45b0f013f163bf88148f031e0440b4fc380ba005400b8013130d3f060d68b809f7f012c1404fbd85f6385e02e8e169f771c743b48af89ee7010401f8384941f1ae45074a5f8726297a6cbc6ed1b2d237639088dc8d5b01740b9806c821304243564093804e024a63fc82518fd136e01d84da9beb00e46fa4ce587123392647c3a1191d37ee4f68dfa93370e6c4cd4def873637ba767c7451d9d268e35c89a28017120c0054da58a7a3692642c6431909399e35c8e669e531dcc7944ee780763b9a71bc823193d090e32c824293a719747b947798ef2274a022c7bd0089075e15781d69c070bcc71b41e583ca380a694c1db1a51313602e80150026005c4b74a13989a284a5d6c0bb1759284e02e8013002e00545094fb9835e0e127dbcaa1047e2c62605c05d1815385e00a8e169f6b1f041db8ce89f67111c6de4fb1881e32ae1c48caa9f5f07643404f4d880a3d327d6c0cf071a0d1a7d5c0e507720d5a7d4c4050fd53e9e21e8edc9f4b1b1c3df87de9f47076c10a4fa185421c4a7cfc0e506b13bf62078efd1f3b26943f54c3596c630d27cdc23706f9320e2198c829f330ee40728d789deb25346018ef49f2f11c423b82db060d3e56252857c9f270c4c1b34f918c82071c3374f8f8f861dbc6254f8d90d63e2e3b08b8b05ca3e027c4c94d0cd935ee1898d7a9f0f150c4674f85996620124d4c9a90fa93e0e15a82bb08ed0ace15983069f0318ec34b4f7f8e3a18f463a866f07ee07ac1a94f7d83b208527bdc3a71dc1382e21e863b0d72089c04286969b930a0c14081d9043129ce0b3847094d7103c1898346817b104c02fc5dd0fd9017602f8a73017a01745354cf9892e15d267bc3b70fbd337e1ca836899a30dfc6e4837a998b077c1fa4b5b8726033c207831316b6297a661c0cf06992d962ae8b64996b08241ac4b4d9366200a05ec83901792cce1ff87ea94df10442374a6383d62e5252fc43d16c1295e28185c494a71b2c5994a4b97722012249c4930999291e15a846e948720ac3fc4a3f82aa0fca519c71d0cdd017602e8a5693430fdc1a6409f937e11c204ec48f096d026e0aa85ca810b26b440240839212238c5b040818a96128441e405f906202f202ec09d010202143ff8f7b00be298c2cd859f14a628fc05e8a4714be334402e862f0d6a1f3c65a8625148620dc53789a10106026c51980b31d5d026e04f809b047e0ecc1404083813a026c0418081010a04c409583b90766031c7318a4b0626103c7a64a478d923312192c84506491ac62ab8e4287a304cc09880b3021504263d786b080bf1ffc04e8081010a166c529805f14be3a6431283d10c5d017e02f80bc80bb1ffc0428081013a18bc3128f7b0212166c2cf8a53147e155402e8a47126f03942c0405d8ffe0214040809d0c5e18942aa898f180625347bd809f01360e7c02e8a6f1c1615f406380d9092e129449b8a6703d607dc52186d7047209f2533c6710f520d22084c09d0136020c04080850fa20e1c2cd859f14a628fc09980e500c30e7c731405f80be042467b405f99f226345db8f7b0ffe017c523809d0102021431786050c4a200c3a9875514ce1a1c04d808500c2293e26e886909bd01863438661013602140308795149e135c59a84b70aaa16040728cc2949f1334249899189221c4202fc05d106e29ba02ec339131a2edc4c78bcf0ffe0274040805f00ba02143f1840f16fa327c63a842f0e36173c533862f0c0a18946148803100e292c3a98431086e26445278cdf0b860fb40aa8b4d0e2104267bd86b70fa2042405e4f7b903e02f27bcc329064e3dde1ff8abc9a8710746a14a078f56281a7bac85508dd01961c0806506fd3dce15087169eb70d5c1a9817f1eb53dc619483531ed7106420d806c9ebf0cac329835706a619fc340817f0a3e3d6e168806c9ea720743d787129ea31ecc1f783f503060b0c0364f4387760ef40264f3b920a26da79cc6530d0537fe290818300d915462a88dfe9e6705c40ac4f319e5a17f46938c1f083e1fda6e1c5b90b62064c0b08dc29e5b1fe43fa8421183d3cae4a788d91de619c2794c6d1047a1aaa791ca4b002a004c00b89889e4320145f6803105ba2ce278fc827104a2ca278bc029004e19d2789c05b12e61caa785c6671de52e5e2aa8b9718b928ee05f8a3a9e13) (q (ReplayFast.packedGroup 6 0x76c14a8dac96a310c4402875316a20fcc0d481588d672bfc2ac8557003e1ee43d887b500ce1acc2188805100e1d4c302902516a20fcc0b8862e96a30a840ef8af9138e3eea359c5590aae007c3dc87b10f6a0fb41f781e105360a840bb814502e22be400a862f0a7a181429c88030d661d5457b477f80562bd42ac8557003e15543dc87b116da1dfc82d806d16a20fb41f7829b028a00543ba861d10392d460158af516da1ee42aa85590aae007c3bf905b00da3f2c4c78c03131a10c422a845908ae2b0400a877516a207ac1049047155a4164655840f15f92d463a085590aae007c3dc87b10a821ed45a882a103be2be46a58aad0626233c3218fbba0122bda6a5c7b901ce0d625a8c3f303d205cc10e905e8eff00ac57a8b6d1f9626343a0898f180615642ab801f0f721ed41fb8f6b155a1dfc218845507ba2b046558b511db91dfe0158af516da3f2c4ca895b0ab2155c2aa87b90f621ed43bf818302f620c431b477f803e309c036877f040e0b0c57c867f1c2a07a41fa86b515ee08746d886431a961a5a5b6c5590aae007c2aa87b90f621ed4034806b1d9e36b457b81eb03b2076c10490571f762ab41fb8cf3158211541c28b6d07e9417e1ac8edd1559416e03382951f770fb41f9845902b11dfe150871313a61dfc2824f8d8d92284a687c421083e01b2625c4e310c100ae0158aff0aaa2bcc6258fcb131a2edc4ca895b131e2f3c2ac87b90f6a3cc457e8f8d07ee343c1f983ed035210c479988070c0a18ba7c6ca55143a278463a87eb0fda2be438d87290e4e1764389885f0ea61d9c402880315ee066c30686b71f1900ae0158afd1052355e82c8c5b083e17fa015cc4b1f96263c5e785590aae007c2aa87b900561dd43bb8fbb002a1fac22c8d5680571ee43d887b500562be43898735171e141429a88311e7900ae63a83f707e60fb40d48457106200ac00a4c4b9f96263c4b385590aae007c3d8828505360a8457c863d18962bfc82d8afd0e3a1c0c3a98831102e205422c861d0029416e6258aff0ab2155c00f82950bfe41664148f2ca0ab0d4c653835898973f2c4c7896720aa1ed43a985590aae007c0ef87b105422be43aa8c4b15ed41562ac8557003e0a8457c863d050a1c0c38e8afd1e6320dc7984fcb9daa15642ab801f0aaa1ee43d885410f6a415435a905715ee416c5608bfb0d561abc82f853b20c22bd47708a971e521d9c00a8af90a1218f483181e9050a0a547e583ef1ade067c82c4fcb8ea60fdc5ac8afd0842307c2ff806d1f96419625784de96b318f463a871d16b1418e0f581db04020fb455683f70626233c46a8344a0c3415435a905715ee1ed45fd855720be156400f87b90966377434081db07da0fd40ba8c2697f7415c57b86b50ab2155c00f87b503b208e454b86bd17f5417e218905b1582415482b8af70d6a15642ab801f0f721ec43da86ab0d5e1d4c5c0845903522bfc40289b3136223644b3905f03d20a14150829515f241845fdcbfb15e941862a0863d11a21c0c189871b0e3a2ab457e85ff1855417e0f581db07e60fdc6558aad0402082482eca970d7a2bd282dd05520ae2bdc35a85590aae007c3d887b5048a322c3558d2b20aa1ad42ac8557003e415c57b8c8b0f6a09143d886ab0a7615543dc899320b6076c1f683f502ea2db282dc7b90f6a07a46d582951d5206bc0d09059a04a18ba82bc6b50ab2155c00f87b50d761adc54b8af504062fea82ac7d11dab3b541ca8ac09dab3b541cf8aac9dab0e1c2ac8557003e1ee43d8905707023b54072903920a9415e11b9055874e2a5a829c8370bee18da631c80517da318a523c2bb148d0ac615b82b0a0a30e4418e821f1e35413e3b5876d00254136826865b0cba2522826c7110e2e0bdc3b58e54a09703642c05049a0922a6c35d8b0ca0931adc35e8a9c9bff2c4c35e8aa280bb01746ff4f4380ba3d0a7a8c05d1ea13d6e02e8f5a9ee301747b84f3180ba3cc2796c05d1e593d7e02e8f5e801b0174006404980ba01225ebc05d17ad225602e88948e7f017439f47e580ba1f925efc05d17bd118602e84609b5b01746d64da980ba36a26dac05d1b69369e02e8da6802b017400a401380ba004a00bc05d002d17fe02e85fe984f01746134d2b80ba34aa693c05d1a4d34e602e8d389ad701746b54cfd80ba33f262dc05d18b5315602e8c54983f017460f45f380ba17ca261c05d09852e4e02e8b92809b01740264b8180ba2e02036c05d00d92d5e02e8b569a1f0fcc68783eca08f00640ed83f31a1f06a46874b478d76089c5a387d0a08b1adc0fc8b9505760d12821c6cf0ee241062648108a07f2c2441e8b28a07b18ec35b866ca07701742f785eb00d940e63dc85570ab20d5c100803e946718f45195037873a3b8a81ac2cf06b1394e02e80171ca540ce41f8841062e37ba818c05d041e3bfc340851f1eb540be3d787b10a413dae02e8f6aa05b0b340c1842ca0570b44167835a937f26fc599487990f2226272ac05d002e39527e0c05d0f8e0e043578fc10d5535be0d88d6ea0530e2c11386b90c7607dc338894b12a61d044598bc106c6098c2348344a04f1ecc3db86af145e0bec124502580ba17d42fc806ca0471c5c38882f70545408602e80150026005c4a2501d8e22407438a501f8f5e204c388501d8cba0bd4151501b904a2c7a78fcf1f1649) (ReplayFast.packedGroup 6 0xcd485d8b970aaa0fa47dd86530cf21b7436281e90f760de41274fbb8dca3eea86acd0121a719c46cb8ab503ee2a7a7ddc6171f7543366df87d0a1932c7c5888d9516493eee85d8b9707be1fec864814d07d2155421884970d6a1714279850100da1b3c374862d103e3eec0f58205218b34048688c251b8243145898b21219a2c6a862cd011736263c4c6894d176e19c486590c4a1a32c9c5528b2316522c5455d871d191d3c7e8538f1e984b2c7c5888b19164a271c6128d96a19f2dc46cc50cd8ce230944e34e519ca22c7a865cb0f0eaa2c32864c621218f20c431650bb8db6185c21590bb0f1e18b2862d0a7100940a65898b1b15462b3455c8313205134066808b0f0c862c32861cafd15de167454550c1900e309433650bf8b920f7c3fd50bd86262d1a606c7c3181942ee267853ea173178c757900d0c5d42de5b48362a16b01b427d8da6a16706b40d383f4a1632c6c2e98b02976b1adc7c08bb50fa1295e2cd8afe888b156c52b44438886111459c50af844a42b63ac8696a10f005484350ab8aaa2e5c67f85caa1531e843cd82eb057e1b7418750a7904e208c5934fef84023fba852c6dd2061428e3db8356a143082c1ad509f8c9a1b2c3554dd5826e375284ec71b0e2636ca7c6c64d1f19426e08083c8a13319343648520a12f3ac41ea4b678eee2d9a84ac6d7098e2d02847c3b3211d424e313857ca1232f4459950418f064102847c45d211b040c1bd4f618ede3d82845c40f08e1294e3268a52a11313842d850878026005c4c150858a7a06c417e8014a1071dc43b98ea8a1031e8c3cd82cb061d41fe4508862a0fb309c3cf507b8a06408a7f9cff307d93dd67ba89aaa0f30c9c1d68ca2a0ef05ec0e15075802e004c00a801ea0e70c9c1d69046a0e3209c58d4e2b97ba0f542e78e2aa0df013426e4fc9864e0eb47e4506d80da12d42be506b8cb2195c01f50698d56091c5095067a04a1602831c20906ad41865e88bdca0bf091c82dc45b06f9207622a881ca023186c80850578eda2276185879e85bf071c16f82ad11393d2e3ae8f4aa0a703841aa5047847e1f1c1c04fcb8b362bd27ddc06d1e6f1e643ca82d29dab3b542e34ef18aaa317476ac5c5029a13ec0364e6d881e0b6423783451ec6095444ec231113a07f21afc823087a1a44322835e856b103c41188fd134a26cc7b6847116fa327c15a8f2102ce39b24e0c7b50e3227047014dc588de36c66028344948717dc5214dad8dd60ed43ef4d93875a0c9c7ad4d5787520e5453c4bfb8c6e3bc4316435f881e0e241898805136626c44dc88d911ca2f3c42a836306ca327c59e8f63068e20bc0b5851506bd2d461018680925b1d544968c808eff1fe43fa874900910a9e4ed863b17b500ae76a8b51133221544c68bb7131e2f3c3bf8aff104a0a9c57e802b15a615545798a55143a27841ff843717ba2ccc238846f0bae176452388411e412d463bf8aff104a0a9c57e802b15a61ec43da8ed517361ad482b8bfb15ee1aac3a98b5117c3267c5db8cc896a31dfc57f82a715fa3b545cd87b10d6a415c57b87b517f61aac3b38af9104a00ac5698b511b262bd25a8d05715ee1ed435a85570efe2bfc41282a715fa00ac5698559003e3774259871b0d023ea41048aac8eff20c41538afd104e00ac56983ff0efe1c6c3f589a5109e3b541538afd104e1f443d887b50d6a415c5fd8be115ed1dfe1538afd104e00ac56983ff0aaa2bcc2ac8557003e071452a8a1d13c215043bf8af916a2173c3f6899f1202355c302861d0c3e16cc2d88015027604f427484eb05aa2cea6abc7b50a8200ac56982a715fa209c2ac8557003e1dfc57c8b510aee0ffc2e787ed133e26944278d570f62206440a82fd08ba1dd400a4d5795820e5418d87d1119e1ad431e867d15e92d463d88d571032205417e877516a200526abc61d0c3e005462fc777102e2db617787a096a3068c318477f8ed21ed479e87130c3a187c14ec29d00291ace2fb886c854f0a9c4128aff103e316c2fb886d183e05ec82942a79aa61d2460f8601054e2ab40248ec0854f1acc57a8d530e662be431e874b0e3600ac56985590aae007c2a0831516a22fec35e82a7152e2f6c3bf4b5195a60fe41cf8af90c7a15045b682a703d6317c63542a795a60fe418a87b90a821ed40f48285054e36ac17a8d4b15fe10dc5a888f107a5352e3d88b6696db0c5446f87d1152e263c11c8dc496a3213c46c8315073e31ac79b88d08eff07ac1008c6b15591ace2ac8557003e1acc10385ff0efd1ace35987430f6a1fec2bb86828d671acc0c1877f8e863b2a359c7b517ae1a0c2bb8eca805700ac4128aff103e209c6ab8afc805715545798a55143a27843da8fcb131e26345e78bb700562bd43bf8aff0d660fdc5a8843107ba20145f688071e621d4c3078afd0fd61fb438d85150bb21c4c57c87250eba21825a8cfcb131e26345db802b15ea1dfc57f86b307ee26544ad8bcf0ab2155c00f8a5513c21ee43da8b5102b610840ba8afd07ea1fac3f682a103b61c6c28a8af90cfe385439286b50dba2bdc4208a970eaa320464289c7100608947734b519f96263c4c68bb700562bd43bf86b307ee15545e785590aae007c3dc8b5107ea3cc40ac8db115fa067c3f685cf0c5d2d463da8b6c8d672bfc2ac8557003e15543dc87b10f6a1acc5a883ed16db))) (q (ReplayFast.packedGroup 6 0x1842158c53003609d42ad85cc9a3f2bac59ac59b15f11e465778afd0b362c9213ac1770352055a121c79105a5018636d806081773dac1ac406184ea40742aa80610ff6107c21083df1d2a01b2030cb35203a433c13a8ef10176447412184310d6a129400f86e51306261c04586050aaa394c87588071366213c5cd859f12ee24dc0304b358c323bc205dcef10c0a40742aa82750176090c218849705fa115c17a845121ba333c59a8d1f0f6e055427d83f320963dac2c080dd00da107c5fd86e5103e1ad4374902922462c9c55b8aa115963d546145123a1c626345db8807221b2bfc78ac59f15193bc680e90cf0aaa09d405d8243088a2d947788c5d0112022c14c83df003e1b943748e530c5a3cdc10b89371e2943ee1ca87d0a03b09d405d82430856436c04d8a17166a347c29e80170dca3c7268fc7110e2a1ed41f485ca966b0bf459a8088942f17142e487b507d21c5a13ac6db04ea090c05d8a17219e119412180bb142e433c30c86eb8aaa43ec2e34275848602ec50b90cf0aaa0bf417a82ef21ba448c59a87af0f6e13ec044904b0b0204cc06f80dd18ba186413a86eb042e2fec41a910c84eb15542c08ecb070602cc06f82ef05ea0be41c0910d04ea0f2250bc42b21b6448c50b8d1f0b8a369429e809d00d6407250bc42b142e005c2e584b70f6a01ac811512385fa36ec80e5121935a271a88fcb652206171288ec0130a6a026e2ae809a9e3b261478e898aa23720bc736511996422b3458d8ce7154543ae30b9087002e004c8758fc2a22f185c00b8013222b41d42cd898a81771b6c05d51138c2e005a74ecac11d3a2a5a888cdc10fa1443e56e8ab7062a0f52886c0df01ba10a4169806ca2172b4c884c59f14f5441e18a83f907a9441657890c195fe166c5934e478122117a05dc0bb0aaa391c12190ab02aa440c2e283df0ff6433c35a90c1220a119c2528088a20b155430c85c4a1831814218849708a2115430b9087002e3f0c4bf896310464302881ccff0916022a880c32706ad40168028ab2a18318f438e90c0a1ff42ac0998eaea1fb2c843aa8b1aa1f704cc2c050c987720d52723c0bb215606a40998e4681773b2c05d5085842e0b4a05dc243017643243729084a1d720844c25085a10a10ac86d84311e3e125c35a90eb0c0a185c0098e530dd22e5c1d38e54a1d710ac5b285c50ab6347c4c589850b3641d2872cb711b2d421621590db210a005c009898b20ea166c3728e52a19302ec215824308620bf422b82f505de43ec2e585c502aa0f7c0a680890ff6432286fc39f07122b2a864c497094601b416981eb0dca1b3c8754b97a1be43d440389b3109e1f4486440bb848602ec21590db08ca10ac8428a17172d421631085c51a3f156c2ae808a972f18642e44a17802e004c50b84b68c53361c3fd40bb81760bbc17e88370f4102ee215824321f6172c05d85c4826702d45cb40bb811a134c17782fd092e1e8436786e90dca1ad42188811103e439c3028383210a42fc8728327100e18a40f589b3109e1f441c380bb0262279c05a8d1e817702ec0838b97026543ee2ad855d011143e657790f78b362bf287acd99165142168738d011b8243443e8898f131a25346018bb7100a432c86a8fbb95be2ae44ed8aa29d0b3f2c5734be58b362baa1bcc06900d610b2121c3790486433c00a8fbb1d0a42145f24e858ca619e47424be58dca2f92862c40f1561403e10282d297cb3eec12190ab07be1fec2aa837919fe1714302814d219e0054228845705de0bd421884970d6a3c7c36790e717ca24dc35a84971e3e12bc374806d201e43125f2cf1f17ca43d45944be59aae438c86f898d17ca366287acbe721c53eee1bc8243219e3eec00a50cf836206a462e4fbb9f76421632e90dc9f770234121855500323eec85542438db6090a742c33505f20a6e14d81e884873a141bc801d092e12dc215806b099e090c36786e50362005422882ef08ae0a6c6058335210a30ac86781e90dd2086a879cafb0b3a2a22871cd570fa1433e3da87fb07be172a842c6e90d6a10c44e98f1f21ce4214302833521ca07ac0f487b50b960f7c85f88071366213c86687d1070e0d4a85fcb29162a433c86c424393a60cd421890bf0b9217140a983e90f6a1ec400a8c0b05fa115c0f4824303d61b9487150f195362c345878ac5138e26b467350e38d6a1ba4870cf1f21ce3404871867112962d8c5db8b99132a436440390ef21c2162c5758c8515d143be7bd8a96a1b33dec5524e85803a006486c87b50cee12dc21580691d0a171286cc6db21b143b62d08a7aa1bb0bf417a8712a1b30de4267801d092e12dc21590db00d2436400c801502ae0bf42e4871121ba172c3d882430dca3b2c17782fd03d610c4875c6b521d6207c3d050eb9a02439c87186050ce2252c5db880721d3295c57850e7984a2c9a872cd010c0a1ad43d0881f21c619c44a58b63176e26544038aa51ef62c9a871cae715ea2c54870c59b1849437e4a58b63176e265440387d1164d437600c81570b92005417782fd10221e8286cd0d921b706c40d485c8a1b3006400a8c0b02ae0bd42e587b903d13eee2c08b9782e6055a1bccfbb06f2023c00c8b9702ae05cc7234c33862a30ca7ddc6db1f75435e3218696a1772b4c2a18ad09f770de4047842b0032007425b806902ae185c2e443798122) (q (ReplayFast.packedGroup 6 0x2a744ed8ab29d273a4c5ee516d88662b1a7efcfdf17b92f865f08bdca2d71fb41ff8ae11c6e2aa2830d061228945a656891658b362b4a68dc2271a3545761ff840f1551454e0818ea8a2a3269442791458fa244b61d39125952e166c54a411f86fa047c1c250f382ce11da870c80722921d5485450cd8482385a719ce3315c142a621b8ad8834f06bc0d385c89c6b38d4578509ba1521c4a827c06d2067038c83340638a02018a7e9c39f15753f368108d9f210d3bc619383ad06a53a7603680e720cd380e28086170b8936368798d5da24a3572147c3d907aa0b841474d07975e2742653d033167132865698ac108663a72060c6db0181317683f81fa96df0c6c5654a2b96de1f42059c0b3007d289e5568a078b3e29da387c71105ee1c5a385cad91b1a2b1a11ac23503d11bae0ff81e889a714dc67f40c1940e03048a282a3906e374a14ec43d1579030650380c10f6a155462984b7085601ac38887171a2e408c3b58d070539093620283d882a3197414e8712818344fc37480c0828f39dc27d811d0c36317208ec14702a2438403640e9870a0df484d803e8183450450386cf09a60474060824d1cee10ac3858581194e186c2e38173016a3f340cf81310f9244b4074424d8182281c12684af19421602126c42b1ced030608e8a070d9e450478f80c10ea61db4827876b002a39546268e531e46258c1d382271769030650386cf22823c7c08e8e7109a6018435a80c1095e160437591550c0a14048ae82a30cba1c3c7e99153049a01b418482fe81833c7c73884b7085601a42e285cb22aa1c44302813501823f3431c865d219a44141e18c311b2204bc4d989b11456234451390ba823b281c0308e03095e160408e8ca10f1e341e30d862c99a337046574ca18c3645425b8cb711cb5047650391411e3e1b3c77880611c0616048aa8501095e1ad437586051942457415184290f5e19743878d07042e01b479b82d30c6e2fec184811d024a3342650cf1f0eda413c8438e552042328472942a39e3e1c4c8ae829d05460a4c8a98fc2854701b415180dd0111457678f80e701be01b470e8983129225146508984a2ab171489d85ca9c0712dc215806900d617142e581ab1b3603047e68019209e408c38a87af1c060e128a9c0131caa40847298e6312c60ffc46f51518b8e1bac35680b521c3387404350cd896e10ac03583790b96085409983589fa701a425b858101c6039c06e8a2b186225bc4a48945130a26242198b469de30c9c198833312fa261c4a48963128a0ffc46f89849a0f01a425b858101c6039c06e83c922cd30c66838fd2940f018424b86b5228230c42a087b10f7215542ae8c53096e10ac36786e91d96281a51dc7b90f620e141be83af1475281e680806922ca18148ae8a0715ba2c4458f8b2515961c747784a079e3e281c8aa9153219a0e1c1bc8e711b220d4c4d981eb129e4544870515d8c0a42fc30d861722ce452c1c38f1f22b9459e1bf837d007e090475451658b92055c0cf862e986330c48a28ecaa2c7111c55f513b835604ca618d1410d6a44ec36786e91861281e6808b1515c22c9c57f8b2921ea367458e8aa5159e0c6c4a58227072e3ab45cc8741140e1a62618cf1f1861458657e90ff8b3e2a2a618c497217e181487f8b11163e2c9458c8d970eaa30c287fd13f0c3643fc24b913f0c36185c85f8cff096e172c03580690c0a366c0998019042a0de48afd15d070e0d6c6e050bf9e3e42fc5935153972e1f448a9898f129a45428aecb970fa2263c4c6894d176e200c86591490eaa365c58d515b872a437c5535155931e26344a68bb722aa4544403515395be111c5665151a2a2111c8a951598b2624228abcb1516462ca487a8b3719e1455656f8b1b16422b343aa8b3ea2a7454c56b5151a2a22b128a9cd9515b545465648db31b1d44ee89f85c5227610aa513c8ef1806289c1ff8d32a26f10dc56b50b9926e171489b90b8a29f10dc56f514d8eaa33228a5cf1f15ba10dc8735149886e2b6a8a3c1f7157145162f68c52a287004c0ab51418c3220c4316913f8bc6314a738cadf164a2a8c5668397086639c289dc5c50dd644de0478cfe9a3b433c3f68cf11a3914fe30b853e80c31b940305133865244ea030c061094e44da80ecae715ea166c5884e95958a0e3c5584061a03a01821efc32f1da509d614c871680c309d42f3806084eb01843678275226e122c244913f0dd2123c2ad801b0b9e125c35a8e950b9a17a41f48b4f07bd0f9e29f801687bf0f9c1ef87bb08623c7c87387c921c244cc0f591289d2b44dc74a8060a27f115c22c80170c4244f63ba853e9c4f389c57a50bd962e2a7c85e8ac8a2770cd410b51398e2e1c4c28087531716421a89bc0610bc644da05dc329017544de03091358db6314a899cdc10fa2263c4c68bcf176e449c2cd8aff155a38dc57e5131835a3aa2758c3ff1d622132897c397168d44b63dd8d31065a021a895c5e900d9449e575912715e144a61ac8353075e03aa893c9c715d106060c0818306b144061d6910084eb1b6c13a51258b42166c53f50f3a1e62bb2891c3af22013ac675883d29ce32b7c5668b1b164a39c455150cf97ba2b5a825c09108c92db617e8b6ca03b178c0304f5583d619c213ac0610bc6018462982751d2b06c474a91129de30c6c7564e9585de0bf431387a084eb) (ReplayFast.packedGroup 6 0x128c00e806d0522129488b42438dd2129c00e8217094601b479b82912225069e36781a683c70e5459741a78066122c2ad85cb1cee053403081e30652128c0368f6b07da0a4415f81a7002d078e019848b0ab6172c73b848f00c6129c0a6860500c2125c35a84a3094a1ba4036910503c6007410b8243002e0a4418482d2848718140d382bf230a0fb41978c2483cf0c3403641a78a7a1e820a3c29522fe456c3e88b97195e26348818755176e047e6148ac88183166c57840638ab639dc031870f002d00ce3728033023e17040608061028e069c2e3917907ca079c78f41a780c203042e0811f0066051c40f8243034e0f8404d85cb1cee02241f287150fea1da487543e1903e10ac00681e58c323c7a0d3c0610182170408f8033028e207c3fa81e51e3d051e40f896f0ffa051c5b28ed5130a261c14c882103ce260a0a3c96f028e026c73b80890c3243aa0a3c96f103e170c1f783f1066e0a7c386808716ba43aa019c6e9101a0184060811f0066090c36d86cf0b82069c35a81468487274c2e183e2828f0fdc0a387af0f6e090c04d898512fa010401f894912c60e140fb8cf31311090e3db85c319c1051e24b86770856090c33b85c30c0a0f841fa829f0e1a19e40a3911c901b047c060806112de1ba4406496f866a3512406c033023e0304030880d0f6e0fb41f78d6f05320a7c0aa814d130a01b42579116901b1b3c36d8033023e170406081a700c21ad424b880d0487090c33c480d8c0a125c40685c307de0cdc33c480d813639dc388904d130a25f44c1875322e50f8619b832f07c226144c18dbf1be61c4a33bc5cb07ca1c5a0f2c5c10cee018c06087690c46090c38981510112079461c880d21350f8e19a89768487188c19b81551c464472019c6e90066069c08f80c10b823b5414c85c702a6171428086cf00c2125c35a83e307da30bc899824287c72d941f182cd0cf219746da8dab002919e64c2897d12c625bc4a4911103ee2dc20f3c7691ea500ce36e80c1023e170476a82990cee1c4c33c8243023e03042e085c50a02171c0a98ed5053219dc3898fbd0cf2069c8bc82ab16ca1b3c35a83e3226a26144c39111131e26345e78bb712de022447b8033034e25f44c286770e261d4c33086ed0ed2260c89c843f1c6e2df4401819b0a2a1cac4b6886b1396007a08fc11f103e1fd408f91411e3d047e37481e70182170408f8cfb0b96053436791410db6069c35a87fb0c0a125c1fb841f00da12bc8828241156e2c7c5508b11169a2c62120d111131e25346808cd10482401433881f706f72a743aa8a9e83cf1ba40f34295962a2c8c51d8b2883cf450436d81a70182170408f8cfb1cee1b3c1bd833500c21ad414a83ed03c226bc0f3861705350a5668090d10c0a125c0f1c3f70482461458f8a3b1649047e367914101820dec19a86db1a0217040d38061092e1ad42e285c722f61ba4270842b02a6053414a83ed07ee107c16690d10c5e070c8c09183222246140f1821d226a1ebc08f5185a222263c4a68d010482434c8a38670a3072adc58f8b2516222c643aa8b8683c73404868898f132a25344ad81e319021a642c58af883c72c6c86a8b0c823f1eec2c081e3023d460687890291476459a8a0c6db228145fe58f8b2514762c428bdc5c50b8e145c0a6806ca23f10f4564437b8d9e170406081a700c21ad488f860519f6026c73b898512fa02244b7897f06f618644c18755195e207c3fa90ea86f700fc0208387071e0dec4c451798b82030476a841f0ff545ce1d08caea2cf2c7c5878ab5153e2b240fb8cf2a26b0a540f445c18dca030479885c0969b07dc1cd87551e562d322e0c06101821b6c2aa84b700d6069c374821b00d2133c21585c12269451e8a38aa2a26b15542ae8f1ca20710f456345c1885e45e43dc87b507de07842e0829b0c5a1e3c29f4d4d92ce1c0a4bbc2a107e9069e06080610652069c4bb851d0af640ec7b58d4d017543c6562843d21e125de37289769be71d4c6574977834e030461580610d9e15542c080df01ce24dc19486b5095e1ba48638f6b00da0fb465b829905220a540a9898512fe447c4bb896f1292260c30290eb075637ca0d3d1350dca069a80ec1eb0ce9069e36781a69477365c59b8c748cbf2c945518b1b0eaa45ca120cb111536432c8b941a78db612dc03580c118560184881809b0652125c35a91790dd2431c8bd8a3b04821ebc3da865f0b8a078c78f901d217e185c8bf9167070a0ebc0d34a3b9a020ca40f582151efa076c1f683f7069e3c7c80e90bf0ce2252c5b18bb7132a269c51d85c50c0a200c7b9875518ea2c6a7b9cb1f1ef62a7a51dc7b106fa45fa120c497018201848818c2b01361b6c25b86e922f601a426790c722f2026c19486b51e3e407485f8a3b0b8a185c78e8015053609048bf4a3b8d6a431c85f809b203a3c7c19487b122fe44a451d8f72a2ff30948bed0cd0b363f7657b8a9715f23f7456050cd95d22a545758fdd157d30966128cc5887a2b2a51dc329219a17046628a3aa19b45e42e4862d07ca1e3c0f4853f219945ee4e98f1ca2f3054c30d85c8a2ef2ba48bac59b15ed0a6e14d8014a2e70e9c65750c78c32431a85ac7692169440e194851708563dac33c83ed196e02ec0aa86ad05320a5488141a7834e041a8b8c24706f9030637280c08267023c099516f961a))))) (q (q (q (ReplayFast.packedGroup 6 0x290454a886b00fe10f445e885f11560344008822e8acf2374172852d1d4e10dc64781f70acd2dee78087069097178c316465f973626345db899512b632bc34a8b8b1dce11ec48680468c5307dc519448f9536326c56242418db6340435a85a5091e44444c78995129a259c4ad824114da2c6c5898b21229e2a8c32f90fd157232046429147079610fc46e8c8f0a5a159e77386710e3e22dc48d847b1e0213b45bd42418d6a1b6c888898f18062f3c4a68dc11a0209042aa8567161e2ad454f862921a6103c0fb85cf092e39d41a6456784821ad436d9111132a256c4c78bcf18261d546428cd10972181414a44a992ce2f3c6788d8717110a562aa8bc30bc618b43178795033e05c404e81c309ae048c2bf42418d6a1b6c888898d176e263c6018bcf129a370486a8c130eaa332436d86b52222263c5e78dc1129a300c86a8c130b4a12a42478241179e2534188832f1302347414a856715a1090636d86b52222263c5e78dc1129a300c86a8c130b4a12a44ca895b091e10c4680884b04823204642821d09720df41c283c90242135a425c7b1109543566808b0f156a2a7c575862921a6103c0fb85738ae60d32425d111131e2f3c4258c1395662c345aec40f18ed212e888899512b6263c4b38bcf0b4a1d546408c8519a20b94296860503363d4c60985911212074442585cf0b8a13845c48a5d15620c6426d484b8fda33c486242418db61ad424b803316ba09043ca85cf1dbd12a6888898d176e26544ad898f12ce2f3c4a6848f1a0243c42548437223e440c88c90d31f1628cc400871d190232146788c7508f6144415b81c717121c0c296884b051943462be8af0a17f364c1bc8ef0a17b0e9c1d48a74a0472b643aa8ada9cdf408c10885f31cdd408e16687390c9e082402484fb204541865de8651016541366648ad09a07023c30d8d02a05325ac4da4fdd8e86179c7654f87820200fa7a9ca55143a251a79bc6450d292cc62aa8b309e5f05dc2e64f1d91e226cc1e9880519b70a1466d4ed5880a0c541e94e778aaa178c49b4e23926e2a12384c54315f5026e1f987090136172c3dc855b0aaa0fcc1508f1c9c1f3b542e487b90e120fca6f9c9670e0133166628b26968f116422a8457002610c422b84591e4631347298e551cc63f0c1cb8313168d36fe4728edc96e718845b94b47904e2d1a6cdc4e10e0d12a66e084a9223e366a51fc337147d36ae61582110be5366e85e8ab49b2b43740d88d449387270c4024d878b9e13842e24d7382aa2d947828c249ab330943184d458026394a679cc251da933863b68f2e987343746ac4c258bca44aa5cbc5010ed61c425c1c5e30aaa15f24bbc555013a178c2be494989fa005a0c0c1812251123e6e09111131a213c5db848e899f32dc1f982f50549123e402900507ce271c5308a2913da0ad458d43e794ca28b44f882b51641079658c8c85163d055e2ad801702a6173204ec6cf00650186560859b157d00ce01985e70dca252436d80330a3a12dc2ad801b085607942e685e9013a01840ab819f19c5018603080330a3a252436d84b70ab60794267809d085617340a9913d1062005c13ac77710350276019851d12921b6c25b855b03ca17a421585cd003602742e7849704ea055c0cf86351a2e1ad440f91570dd225dc8a54275929200cc28e86db0dd2027421584b70ab607942f4806d04ea17340a9801d0036133c2e78061092e1ad478f90bf16ba3dac19483ed0582123c1f3878f0c6a070c5c18b97075e0df25cbcc2522fa43c25c1d1290f912d763c88b5d22fe2dc62078ab696bb44444c7894d179e435471b8ab0969b2b4c597c59d14f5123e247824a931310dc719497d8fda1e424bbc79120c245a2406c01522291c3654a8227157d18a65918e3715690f9e2ad85cd02a60f9c29f8d73002d16ee2cd8ae887cf0c241f341a781760ca416081a689470b0c38b41e58dca0792247c2f30945079601985e70c3200cc28e85e900da189c406870d1292123c2e784970d6a0c243d087530b76079478f86190c0a1e448ab880313622f3c68e41e5929200cc28e85bb0dd2203438686270bd201b418487a10ee60bdc24786190b7a173c03084970d6a3c140f283f1083218a48ab45bb894e2032247c80d091e00cc2dd870f0e192526252880d806614742f186db096d1c3630b861b002d19e633c8d8f156919e66c78e0f153d00ce37280328c533404188832f205243c486990cd1fba3e1c4a5414790061d5408f40338066122c2ad81470b890a5689b8d95229d051e019848b0ab6006c0a382950b9639dc314429583ca186414a467788662b5a14ac033028e122c2478063094e156c2e5801b1b36019c73b8d8722aa181400e84970d6a1b3c3748295042a457c8a5429595c22ca41ff82948b87438440145c1955607dc54a41479e62051a254c7d1131a2edc65788070eaa440a0a3c1e50c32051a251c2ed05a5069e7b583ec828f00cc245848f00c6156c73b85cb034e1b3c0a3424398522b120a3c14d04860f94253814709463daa0a3c6b5092e0fdc3cc878f00c20a548bf8605230a051c30b801707c308ec17f424380c2125c35a84a704860ca41f683e1164e43d45b189950fa243a41c384a906a60b0403643e186520fb414284a71a02125c35a83e1164a2c7c58c8b111b2e1c743aa894b17061c0a1f0c32907da) (q (ReplayFast.packedGroup 6 0x2f3c49d8590803f0164151801f22ed23de39a809d121922161208840803f007c89241998b362a5a016c72908221faa00fcb311ef61b6c598863b0c0a01644c78995133225344588855006600b419c8199003e43e22b3c2250ec23e021d5c431229e0ca47b583ed12de0fbc14c82150d5a0d6212dc99910aa263c4a6856684af1454336401f921a1ad400f825683330e9c0c0c099012a1ad4133822714920c9c04c809711ee11d200fc98f127626345db86b5132a256c7c5863b17c6169453a880517da1d4c2cd8f1900620e9c3028199131e1ad431d899512b62f8c4cc8855132e22144c687410b4a060400f411b853201b200fc94d1cce1ad431d8be317662f3c05e847508e2210442f83ff12260eac70089091122029c050800709821a6412a825b0cde046c38d8ad314fe007c612806d128f0704317401f853238745a7801e921b1cd427d85e50a4523de04c8097086210dc23b8a4d07ee0fb44b783ef05320554612844511ed095e4c7893b131a2edc4ca895b1f1625347338bb30c76169412b83a7131a2edc5f68a51132a256c5f18ae30c262ce442085c1933221544c78bcf082629cc3f6425794a218ec4ca895b17c6263c4a6880103363e0434a852d1dce251c48684bd008e396c12b85c092772f3c4a687271e8e40f22e0ca51131e25347338bb3133221545e78ee9008e104c72d897d04aa43ca016c6b50c7626544ad8be3131e25345d988b118061bb432f85c115722bbc8a383a11bea323c1d886710ebe144c24d802d0c262bf22e0c6b50c7626544ad8be3127617025f1c03b00721a6249dc98d176e169453a8bed0b362ab431d898f129a09047338bb3132a256c5e781f700be19c4420885f10c6126c48983ab1c0224ec4214a758c7626345db899512b63e2c400819b1f021a5401c8a748cbf29141d08ea68b8326345db86b5132a256c7c5898f129a2ecc5e7884f0c762aac50c85c114a20e847a486710cbe200415a4b318db63a12151c5e7054529be1828a6e94eb14b478c405f882e017a428c62d0e6e309202cc6db1a0201645878d1f1ee6263c4a68b8300671ad424b8c9d0065165e1608fa28b2302f44284567948e268a1d5c0090442130434c4241893a1c9c3364181844e1a641b485970332251a02cc2410db61ad402c8a9d161a159c2c883ab163606044d0c8071366213c7bd4591931e3dea1d5c9ed145229844a68bcf1466365c6788c7503ea125c288816d0b2226cc42787d10ada0eac5748b311509164642f8803100e11047a54567961a340435a85a50b22263c2b38b1b122b179c41b877e830310c488190a9064e10746a18be302aa053460f8c2b0be617b416081808b231f441d58a851cee45da2b3c71d13da29844a68bcf12ce28cc6cb8cf118ea0adc0f7851102da219c02d88bb123e07445c487050eba0ffc14641d18a523cfa02cc2410db6340435a85a50eaa159c02c89cd148207444018caf136625644278c85090a2a8c1d4891514e9121640189b112ce2f3c4d9894f196228cc6cb8c751712144415b816d0a4e37b479f41d1948228242c881d1075229d42428915a28a15542f68936890b1d544c68bb719923cc454941d18eaa1f445da898f132a26344ad8bb7190a271c4e4852d087e066c03f886f11562454117848503a224222c8c605148227343aa8aa30b221f441c389a112ae32142c58a9693430f343dc84a88b23263c4ca898d129a2f3c4ad8bb71466365c6788c75190a3e2c4e382b70a2205b477440599a020e9c02c43cd929a2f3c7bf40598eaa0ce42d287d1176a32bc4c78995131a256c5db8c85079a01646648f31149901664e3819b0a5a259c1108227044a00e43aa8ee710de22dc48a8cc9090a016448443cd8fa226345db89c7132a256c642898f133221543aa8bb50442089c1128caf067238ec4d085550c0a16941e684a914d90f360cd852d12ce2f3c01c8ee710de22dc48a848512120f3402cc89300b20a3470844858a5a164424284c09c77271c0cd852d129a2ecc1108227044a1d5445e843112ce00e419c85a51c762ce404b8099149229b423b832719921c741fb8ff3149938ee4b38bcf007238ec4848893079b0f2c1e68c75229d224e48d88b7112526863e8898f179e25343aa8aef14a2365c67885110cbd159e36d8a9b0eaa090435a8e85074e155465786050bc642e42be42418db6340435a82410fc6159c5328a2d13e22c3c58b8ab5153e323c0fb83a10e361f4404e898f180626845758e7583ee0e843e8898f129a19c424d8c8f0a2626544ad88b10762266442a898d176e300c6fa875f005a110473a402d874221ac4b6872d00aa411418c802c9ceb291c396896d12e221ac4338031081a11c26fac1f707421f444c7894d0ce2126c4ca895b11620ec41d087d1132a256c74d86950d2e26345db898f195e2014296819b1dce37d471d893a8acf1b6c12086b50ace2acc54e83a10fa2263c601916f1e622b624d0c5ed1e821fec06389a09b0f067c0b881c299a320dc31645678eaa090436d86b519a218142b385550bda11843ca809d0af9159e888899512b632044c68bb7138e0b943aa8cd1190a14b401c88b1131e259c601894d1b8234042d28e851766159c5228a8f15563b9c6738e9b086e22f445b891b1c762424449c893000e13b438087070e423c022b3c2e5033614b401c88dd0ace) (ReplayFast.packedGroup 6 0x3cf440d901f21ba1c4c281811d1cea171a08ec11d07d2117a73acc25057e1e8272ac18b0375321e64389c69ca739cc8554e3b85e6077c1284e1d81c63aba708caab1c1f166c5564df5873e2aca6f6c43707f20c5478e4dbb877203840e08d789b6b0e3c6384d95854207a26b9c65d03d12d3e1cf8a76806705e40bd8354803f007c5938033106e179c5a790e899fb33f43fa40338dd21b6c00f8b15163a18ec5938f1f21b2263c4a68033170644123cacc2b0f2a3cb26acc21d17692cc619a9134886b001419081c907a60f6421a814094eb12f4465491583923f8a0f2c33507e5007e36d801f14ea2c645888b3103ca181440f85e7122a2adc6ac8add086e374c80d8755101626cc46c89db19131ba455041e599122cc400f881f0bce1fd40f28c1e9ab3179c7964c899662007c40f8c889a870bd41f74cad862a233a653c2cf1eb5327614883ec9767238c1b145ed8bda2d3e62d8dd30fea307c67e817521563d02598cf1f003d29d6412801e935b35ac3b68dba8ad72534601856b121125f600c80ea8e131c24468497787f20e7c237489395a60c5455645bf82ce3e5a2b9c3311f3512766cf8aa8803f1ba400f44859f020b94402409b8e6e026a222c41904160ca41a944078e52101c3f542a39dda217a0a8c65d172e054400a4295803a196c83d41518eda05420f2c17b0c65026e20c830d0532082c169401f81360a543a585f30e661e5400f86db1e5a111204dc2950f2a007c36d8b110d6a1694592809b090a1814425849c8137007c04d8add164a1b6c14a871b16222c646b58fe102b62a843028573164a2bb456e8a6913ea285c59985bf133e176c5db88411661026e00f8b250db62c4435a85a503ca007c59282950f2a1c6c55086db16222c6439b8d6b0e6a026c53a8893156d026e36d8b1916222a84151814d0d6a309404d8ab703ee25f4592409b86523dac04d42a38c0a05346128d5902f6383a14ac01f0db60a541518977088b2b745508b1116322c7c3aa8cc9136623644ed844492ef3cc414a42a385460a52222c915156d0a5600f86db16221ad42d28b25088a0796242849d0aaa169435a84850c0a2c7c58c87550952255c0f284b90529121658c8b1f0eaa29a44fa8485100626b40f2449d95da2a8436d8b11164a2c7c38e8b190eaa3fc456e849d1127315c442cb3716f9127636d86b50b4a0f2c57d8b1916222c7c3aa8e0b164a285c31d8a69146227d430886130a86127421f8b39116e22141468e9b03aa26044ab48858e3a1c0c5ac89690826253c442449d96322c7c3aa8b110c7629a451890e7138e12744d989b112b223444b38c81215e3a6c4498b38888b25dc2224b4b8cba0cd46da4445888a1b6c00f8b19169e1b6c00f8aa116222adc0fb8b2516321ad44becb710736285c5768b250c7629a451889f515f6150c4be863b169626cc6168996969723647958eef11a20d3424d831916952d9619b8d72969f2a845888aed156e2c9431d8a69146227d435a8b7107362bec30886130a862d3c4bec5db04822cdc4be4b4f942e07dc31d899711b2256479588d1069a159c24d831901a2329a4cbc9a5056a164621f8590888b02745c18444917f1d7c25f8694888b007c36d8b1116322bb43768b250c762a845348a3113ea1ad42d28a17132e111456e8fe11b3e3f7c39389b3136217744ac805b10c6247c57d88bf09e2149c3af8694917f18ec2a1890906460c84421849b097a22fa32fc45308a23512222c8f71ed6197c222861b0c2e35146ca829f0cba196c51f8984932f23dc5928aed0c0a285c3768a69146227d435a844515ba10dc1ff85bf0bba176c4208b31136626c44ac85671d6a265a598c43714d228c45f688050ec22ce43098afa942f399c59b802c932f25344778e6710ce210445d8b39032a0f5c7f283d48b7f2b741ff86ed0c7629a451889f50d6a16943f68be1134a267c2988761129e090457d86130a862ce4467891b06460c84278883f09b6126c45f44459ed6197c19485bf16ca111450b89850a0219741508ce107e6054c72945bf984a0a645a78a3f07e626142df89d292df1f444c78bcf1679016614b900e803f016400f896f0e6e1e546b5903b132d29d681d855501ce16024cbc63702f23aba4b7c977003d15fe04b809908e915ce2aa85e3178618b43178e03088a1e543c78171033e027414a81c302a215fc06c8042803f007c8bb425b8ae619c200fc0590546007a0c0c0131ca9007e36d8e85224a0e9c02c86db11ee007c35a818104b6243652883ab8b36295212dc7d1131a2edc6cf899512b6159c31d8be3131e25345d9825b15de2b8c568893b1cce272c657880718521d4c2188441157e2ce4197884102b635ac0368299195a3c1212dc7d10c7626544ad8be3131e25345d9898d176e1bb4403890d1cce0eaa0c0c6db0d6a1f444cc8855132a22c402c801f0302096a32fcf6b06520fbc1f6814d0235060635a81810cbd096e35a87d1131a2edc6cf899512b6159c31d8be3131e25345d988f704b62bbc568893b1cce32bc616880718521d4c2188441157e2ce4197884102b635ac0368e1d1e0a0a640aa8b4f1315096e35a863b0fa226544ad8be3131e25345d988f70dda25bc73383ab04b525be35a87d111ee24364ca895b0ace18ec5f1898f129a2ecc4c68bb70dda30b4403890d07570eac73a8ab8921b))) (q (ReplayFast.packedGroup 6 0x13747eb84de8b23208c2c850178e62426a49dc8211275323636d9016805b208c0164c3d8f8e32323bfc837187a349c3bf50b786ca03e407b90b6932f208c4cb435f80720d7a88cc6bd1df93c8604c8f209a6f3c5c69b4eb1862a3ac284dc64f2135267678b899c942f208c50b44cf8652133a5f0c82317c13f7e4118fde9fc3208c7f04ff990463fe27c5c6b71f1535a61948d6896eb20a45ba45678d72159a0d3c06b034d0a6e19a829aa15f190c8575027803a409a7a6c3151e9931e61898c78935b019c4d650638f8e45c2126c31504993d863e18f60991b1964646505f8f8a417a804c64d201136a632e8da893130f2c4c4474f8ca61d3a0e8c50b03a1294e3e38a52a0270cac8314dad8f8236b279fc09120253cce2858f3e9d9f1934767419f833e3cca712c48b1c490176168805ca1af025c04c84769c731ce471c47598eb208b486b51178e861fd25a3c731168d444e052828e9e9f2bfc5708a8d1c6a2b3c18d88c518f517c67a785f0969b2d345685105868e32b446a45f18be21d0c3f24c7d8a9e31f27afc2091ebd44062ce8a76a1eb1d544c089b1100943ae7af828304fe0c2c1284f0f886e208c1ff88fd134a26cc2378b33100a0c0438d8f0ea03f0ef43f04fe59fca00bc80f90d2a1cf0efc3f050e18e8e19f27f8c4371fe143561c4839314ed434e41c87d90fc218d431687af135207046128b93184e42e616387a48e1f1c3c6948716a1570ef46745097877e33a283dc8390fc2425c4d44ff187fe0c547f84c7b86360e4c63d4fe59fca00bc83d9097907218d431681290faa1374244913ea0f700bc5e689a9907218d4316817d184a070c047808d135241163d287a30e6e1e1a7f2c8391fc940ee41c87e09d6f39a475b83d4a03f00bc5e6500f8636231468d4ff391a20ad27f8c39d019e3a5e74b82b482e7150c6cf8dcb136103ae05a817301d533de3e08cf69fcb00bc3f04fe3859e1fda2f9c833187a17cc3bf4c958166279a5e3c2c705920d62017c6e5005d2e5e64a83689687208c7f848f7a2c62b42428d005157520768658b148e9b2bac3aa8af08d2f068c31a402f803e0474017881f0ed23cf440a87af1686206c42888f721ba309440e45f18e9a17c43fa402f8d2e047440f884b023a00bc41390f886d7166c568402f823a207c58f884b0dd22a8400f811d103e2bec58c8643164a2b7435a8aed0a861b6c588836b0ea61dd40178acb06362f1a1b5c71d0c8629a44fa8b9710362b2c218831b044e260446688e312ae2d8c1b590af18322e5407c80f703de136a7d1c8f107a93e6e18d83ff166610cc84b474f8e9e081c3414f7f98d62ad2797cb171592346c54f4f1d841e4402723c08f1c8d3ad60ba806c9ce3398c6359020973f11bc23882d703122e7a12bc51104ad32e6558863b1565203600b8013101932263218cac982732e47c04b5796ae0b0c216411d8db604725cbc7c50f2a205a507ca0f163100be3e28b97005e11746a24b978f8a116c0174b478c9e2e5a40ec5c70c66067c0b8914289e713cc036478995a21c346de8abe823b007c3c4881d023912a628f857c823b007c30c811d003e2c9458c8b11168e20c42544b47823a007c3c48455164a2c44218845708b235143ba8eb516e63cf457d87af16862c7c5a38acb163218ec35a8cf1134a23944ac86e915420e441138b558d32163c1b44b478b9e431a5a1c50116aa3cbc5a14789803e2d1c30c8697803e20a43c444a9805e1ec431d881b0d2e1da4254895696ab35ac5cb4b47823a2c9456e8b19162218ec00f861910622bec7bf8aed0a862d1c40d8697005e1da44ab87b1095312a458f4b4787fe10c43ca8acb0636234447889a507aa31d45ee8135163e173c3b48f3d0b8d24564188914941f346c56546978d6a206c01787530f8a1a5c565822719111e563e2845d08b62dcc6a244a989521d4c40d448f8742280208ecf7f1d0a047400f8e711d6a123c3ca8f7f0d6a1ba486385cf21f24544678411d9efe047468f4795987a17cc3ca49158c32212a247c01f0c32123c00f8e71023a1ad43748915218e173c68f8f9b08ab115478e4915803e207682c85f30e96107c5aa448f803e186435a86e9222226544ad801f1d6a17b42aa8e7107960474680881d0ea61dd45a3802f0f8a3f8c48a848f1619282e39089a2903b20747f19111131a1d044ca895b131e37041e58d010aaa24545868a9b15ea2ac45628313141524567cd9111131a1d044ca895b131e370450785cf0b8a1384888898f12ce2f3c4a68d0121a6304c63a871d146612a47d180290a2205b438282b70eb2291448a4f9ba22226343a0899512b6263c5e78dc11f362f3c6788a0f96362ae457e8acd15460c4c5074fe396422ad4207916686c31a641b088ce9f47103c63a481d8f8a20727cdcb13193e2ac2738c01f1d6a39c430c87898bce1e225bacb750f8a3d0604780910eea117c40d47898f121ec42304789902a1e244364e719d6a047400f86b50c323dfc37490c70b9e3e6c73887c516e63d027cdd1511a393dfe00f86191d6a212a7a3c45b102d3d063e28815005e1ddc22e8fc29e3b1f140174f199536346c56247818f8a1e02031c65b0a06018a73ace750c653ad6418801e91ef1da430c8831102a1e843d78a1a823b007c30c883111ee214408e4e7582e2171a08ec8310ed2186440a87c50f5e) (q (ReplayFast.packedGroup 6 0x55c0a8901f0c2e26a213bcd510c361a5a0abc1570dca20e43ec87c10f661ebc3f08f31168e41ec30b861b149e16f43728d8504ee2d6c3d187a505ee1f5c75883ec968f1b9441c90d30c2e186c75b8747184e30940a6863702f60fba0abc6e510721f643e087af02ae2d1c83d861b1aa339048438466968f1b94869861b168d055e37288390fb21f043d787e11e62055c5a3907b0c2e293c89a85bd9aa204a431b85e50b7a3d4289ac6e51b0a09dc5ad876d0f452d1e5a387311d6d2526321870289430c4c250453f898a252429f41578c36055a899c28505fd44ae40389510fd544a63d987af053e34e2890c82321e1447e21e8db2a23b0c3c15f82c907d943ae1678218a18f1ec47a885c6808b011455d4ced904633b2843c2ef0f452d6e7e190750be2421c7918f0916b6398a44ac64f0532225438b50bb91aa32aa7d6c3131f592d96018847082af055c0a98b6507c6021a0abc08d011e055a3a6c74d15d1426e4f88a2d14ca2182810c9e9144a2974430423b861608ec1404d439a860fca7f9c7a50f360bc41874fe58e3a2ad20a3c1471faf440c4034fcd887a0d927a7d12119093cde1c48391151d31c61c48c709e1f0b3410d4e1788a2114c70b83809d630b442174c97992e2012746ce8d0fd928fe18f8842842b165c10a82cd147d34ee3a28d3a9d03019c1088b928dc31b841dd90309baf0ca47b58f7106aa0844070806c9b57193c39c8dab013b1a0c04e867e9b133c141524cdb897a3cda603c7c1076a36221afc31307120d7c1564b2f8c46245e22c881891470c4c46845f390aa11d20abc50302ad1526403880308621d4c5a542ad862610f41c48ff280c7018c5548fe50c2e1b940a84063922e018c7f286170db2054641c87e11e86293a031c917055a018c2f98b1a80c72ba45868fe50c322c7457b85430c36185c6268a6113da28a43028fdf1fc2208c2e785db0bba1c6c38e872910be2c5c41c815100c6022460380a11e1a1522156c9170be63f9430c86170c3618144518aff15fa2bd483a8fe11046367c38d871d136620e457c88e50eda0ab46038a971a362b02451cfe50c322cbc30288a30f5218ec3218b13162a29744f48fdf1fc210dc4118d9f0bb617744d88bcf11de39a478948a3965e3f9430c86170c36181441c8c071072150c66d88a310462b3418d859d12122a2c471901f1a361b9c55148a38a8620d479188a31599336e41c8acf1e9e0c6c80f89090dce238c68d8aa4965f17cc7f2861b0c2e17c430c8af10c0a228c57749179fca186455d861b0c2e398c30288a3165e2ae2451ccdb1fc120d618d89168e17083c87545958c9e3a022a4cad9158e375c38544cd8db21f8214ac5950d3105ce14a861b0c2e05cc2668ad9204218ec3218ad70a922b6a266c8a30bce20d426689fb9ba63402451c7a90c32185c30d86050b4a228c4fd89ed14c2313458e8b1b05aa42a47ef8fe11046201c2ed85dd13622f3c4778e691daa219c45d81d693f7169430286191146185c30d86430c7618e419c88390dca1f8475889fb1d6e1c6c3988fe116413ade41c86e50fc2311c3d2867f002a0b1c138821293f70e1c31d87a91626297451289e91fe23c3c4fd88e506bf0d7c78d4eb1a10e2c5459185498e62311a0b9c2950c32185c30d817315a642ec8108ae115a20ce42a48b2f8bce20d43fa87f905a2109c0bd88350c6d152656f83391072311c372871b0fc22df44d288d118620edc59741738a9205ca6f6cded0fb135463ec87e10f820f022a4c8350bce1fe419c87f505a2109c2a3c17b0c6d05ce14a861b0c2e186430283150b4a228c0b98a5515fe278450e8afd1fbe10dc1fc88230bb617746cf89b3136223644688bcf11de15242a385691cd20f4c1a588630392210a0b9c54302e6207c6a88eb116522c4c21b8dcb1362202c3a9901721f93ac640f8823162a1b946048ded808a1f826a8c81f0a860c546a88ded119e23544ed8d85154537b640f8543062a233c46a882313b636145524d518a860c546a88a8b07f22f6c6324d518a860c5420288cf11aa208c6328a8c82e7150c18a8173119e24244cf89b116663f3466dc71b188f20e43728c4693170bc43d242ad86160ab2451c31514a227745788aef07f2208c7ef84371fc2367c28a89b1179e23bc75b45f18026005c00a898a82e72bf40b98b28899b20cc36c85f0855b1b9c3ce4295852a179c66842959fca2c6401782ad0c76190c5888b1f052a228c78f42959fca2c641568643163e18ec58886470c8a18e45928add07f20c545768a3114d227d4017873111460a545938ded11b213342ed85dd18f1133621b8be119b63ac214ac7311fca2b7401788a3164e37b446c8aed14d227d45188ff115122d1c18a82ab1bde0a5455084cd1af931e642f886310762284065834706960e6c0fe48a38e6210d641887690f350ab67f28add164a0fe418a8afb15da150c58c8a6913ea00bc2d288cf0f5a23344cf88d511ea256c6328a89055a1fac5ee80bd0a2a15bc1a3834b070e0e6c0f582b915422124431804b111a228413f8435043a07f43348d510d310ab65768315164a150c3d688f511d6233c46a83f91632169440f8f1f1fae1e5456590df141e10cc6558c791dba08ac76a8c33055a07f44518e19111a02aa3cac7c50f2a20627ebcaed062a0fe46328a890cc2276c550804b218e) (ReplayFast.packedGroup 6 0x1ad48dec015002e004c021803d09b946ee00a80170026010c01e91b98d9e13728dbc74310d9468e2a68649121140c60c186029e870c9c81849bf937e36da77cc04d09bd13364d9880a8873293c0478db9038718b431a817d038505463df86df1072054426680911e86420429d84dc8447217c77c843906260c741b4822318b9467e01585808eaf13a43ab870097a72f4c3e844a380ba060c32d84a2a33301740c1865b0d06128e28e848b094601b28a0c557095a161402e8682a1f329640178a709f3b3bdc7ce50db976e30a2863c28907a50fee1fe83faa16b09143554f779c121d9c80a87109e23410c7544e418cae12247884e3598522b02719ce35005e262269fcf7715992cbe1f983ed035239024c4cd3f165e2b8a14ece3313120a72843c82315bd36ce6d98acc9b3b36745944fc7900a202c3048e969f7b2c04584871d16093cf65118af29e0710f45614d3f965e34fa74bc82315f939d64c48dbc9c9b3ef462843eb88360faa70fc67304b20da2679c31319e535767828fc707dd3416614843d227226ca679c3f91c3e31b2677ccc9053a201266bc21100d9107e3fb87f5083e349a65ec64b12112f962078e96976712bc2c34b7f8caa1b548a0417382e6141a5b9c4c7094e136200fc02f003d2cbe2a2854315e5292e100823704fd042e00d810a91bb253451981f111ba2f3c31e8cf118ea095c19f84171212286e43185511cad26163268cbc930714f431a49158aae15644c1480d8dbe40ba3cac30f05d60bbc1f6462186520d547b880e7059e01b230ccd9112a245aa2f8c40f087a38dc15a8f03135514fe1ce843d14be0e4e47282b4831b10f452590fa831706340c5836485830a34382402f922a18640178b7f00c502761c98a88805f02744188619049e0b040178769102a3cf43d78461184a39d485a44618e6e286c3ce42c18c321da440a8f3d0f5e360c6794275842219fa127c7c319dd085677f8a44823b1b2c77f409d8c32047423088310eea1e5440d8e4710621864230811d0eea206c218891515da2dcc68285430f2a2b2c3d887af0c422c640478b1f04ea0b0404e85f1049e2a8411383910a7e188c1898ab7101a081410a8984901b01ac59880bb1ee2468c4c2462393022eca2f8c83108c22dcc3ba87b105820c3437487a289e706240ae8e4c88c3047413a8d4510622cbc56e862315960c6c48a8aed15f6150c58f84f316322604471861918f63ff4544411d823a186441884611e821f145b9446188c22be448a8be488c3118408e8831122a09d427985f10c4620322f8c619104e17c45698af715820ffc18d84331aba26042a08cd69abb0e5441388fb08e206d431a4cd78c32467a2f8c9150c32166c2f88ffd1ab913ce4188cd685831864160411d84ea11844188cd7165e209c8cc8619023a2dcc3ba879b0f461ec41658c250c6617142e3817109e5342e391872510c5335e30c8cd692ff005c009801512fd340e37b83d2813b1d1c04e82c70f4111864188461122a43e2160cc250b8a0b042e34b2f8c3211640a98b2f218e1ec42f285c688c3340c2308275122a3c944064d038c32118440c85e70352436c5bc8d02937b082433f4785921226f41b142758c3220c413a8785005e1ddc843881a8f0b1f0c3c2881484eb20c430c827488c31ec430c85e708c102763d7809c8c471f143118d0aa36b1ddc7a351b391b232aa6f2cde501a546c63a3879ea35f193436286a88493077c12451ad844e099a8d5c14107b146a632c89e68583053427942a585820a928b8c32722e1469e11f909ea2e3040c8b851a58b36287233bc6771589468e06b83c6a3432ba455f8ae70d6e43ea8cfcbcf11de38ae1ff8e2aa33b012c385519b9726083403643fb87f621028ccd075122a166c2f84f478f8a3d1a8cbca95232b0fe446f4b698a9e1eac1ca8b69216d44ce1809132a2a31b5c8a85193860211da8c8c79705d61c4a8c7d0490fa1410611f9040a31b08f48c5c04b04f946261d9804b04753a9e5228ea714810f8618583e0a30f3c6456b51858096293a81ac05d2069460e5898c1b163546061e2827aa2ff437c5958ab696a31b8c5a850e18d9219348704f3984123ce264ec457193945f63d78818a2f72c8431e8b12a2f31b5c13d517396362b647cd8ac6a2e30ebc1bf4b6988762da213ac45704e90a0e186820b050545be32982070cfd459e1868283059e1e7a8b1c3b92061457e5898ab9191e2a8a7ddcc03179e34747dd8b1289971f0c32b84caa2b72c7c588871d1649455e11e909ea2ab131c26a5151847a0422842c3290176106416083f296ff1dbc5bf42a9855242127b3c0c71ecd3bee4a68bcf1df6173c678514b8c9e14828a2c36511c2422a8a1d16f15b118863108c0ca28308fc1da913f9f82328a89ec77d0e31132e3c184cb0d5144e64728c70a05340a43834d89811a021c19b8d88a26b2e4400a4cb39966200a869c71b1c2941ee21e8acca04f14e429e86a89b1336241fa4fbd85e20bb43554eb785e60bdc3554eb19ed2018a6bdcab115ea2b146bd8a829b070a6439b87129aa301a46c14b818ab615745a3427784ee302c5c086aa96b71c048148804968f010402186ae93532ac41898ac48b7b131c81342778d5e3ef435441738a6e14cc35440639b9a018a0abc8391b09018e3e5815702e6018a0abc8390dca1f843ec87c104ee)))) (q (q (ReplayFast.packedGroup 6 0xfe082803e84e31fdc3a582710e6631523fbc8330fea17ec41987f50fee060c03682c90f491f6e61888d91a8a450a138c8330db21d0c8fb8f090f5e1f6c3fa87f703060b24036851d1a1a09c47f94f098e861b644198f089d533aa43fa51f78e8620cc36c87a4a19f0bec176879c923b14a414688bb123a01fc30781d09eeb2b5c89b90cf07fe3dd269dc6db1a7547d654f871d153547ce2568682a3e31d4c7c251ef8c12367a769c6551da523ce1ed88f30b6d47b679d85b0a3d712ac03651e9858e0c3a8f3c30f0f3d0cb6195832d010d478607091e0a3cb20dc7f951e39a4e21b28f0c3af06a91cbe4b9872e81b7036c04351df8c3a477a66bccd706a5379e32787311bcd477e30f801291e724144794337866e021a8eec5391c5f06bc0094101a3ba38bc080906b076a2c9c1d9910ca107152c57f506b847e1b446519047035a3f048418659047e1b448218013061645e4875879e82034774717823f0da20eb483990790da63f04593906b020244328eec6d10f8e08fc32b84c70d5d42361d9908c9bdb20e46f651db90d647664608f96a3af1e3c31b81a50c591db63b5876d002547564fb834900220d3418c840d1d4906860d181a10709474e75987e88d5b023c3564a23944633945614499907e126442051d18dd244528e7c32907e5473618d88c51b79472e5e78b7ca38f152c57e51c58e2614dc38b451b8e261c6428d85048943128461451c38362004a661c40f198543463da8f6b06a2160428e85829eb311447ac506d81c6060c2c0504b811e412a5a0cb41208d06a61f983ed0352119a81fc45908ae004a06ec0dd010d03b60768d5ca02b2c745678aa51a362b82808c64d12ca19fc28f8f5a83cb0a840f24fff8ec211244024df78c8a37da5a8c8310f623ffa4bfc5590aae021c3da84b316a11bae0ff897f0dd53dde26384a509a939ee5928b2717c22b725c0c6c9170139d6812906c9cc306843174b819b1a2e0484c44b58cfe19f410884b500d935fe07385f90b012e062ac8557010e082473049159e2e27a23cbc7b306a5157611c81e88ab715742ad80868d4f1ee42be44d9931e26345e78bb70fd240fc57e4041964e470c5c086d109b23b6411c8041122a43a2020c6d1008214d439b8d6b04da2bfa29ac7670f3d136657f87b1164e470c5c080410da21d9c3cf8d6b0e6e09b62cd859f15e240cc5464041906e1e5c18680410c5609b403681c122190a9e2cf8afe84db1d9c32a826d0f621c4426c8afe84db1b443b3865504da3b62020c30d0ece1954020806d0da20a9c35587b10e222bfc28c84d98a2e166c86842a7861a1d9c32a804100da1b44136c26d0e22145c26f4041861a4704567839516521b443b3865500d2010404785350e261c4415082a704da1a9c70487b12022389426c42a78da21d9c32a82a70d561ec48e24535861a0c048e08acf15c20a7418d83ff1b6e39d447d821d11de39ec8e3404186160c048e08acf072a2ca4009804115c239d410e904280830c2c0098d7f2382119c03486d10ece19545a58f770e22405429a84ff054e01040a48f510c5d2e063688767164e2e0418691c900da2bfc2cf91cb03822a328e5c59b15e2409431b51c98e6a1e6a73acdb711c239d25c0c6d10ece1e8a353c6a71701471e36887670caa0a9c35587b1238a1c628e1d1c31e3d2e0632a9015170247168089014a387207c32a87670da211846938dd2a3831f1c11f86d11db146fe57685d3160d46f63b98771002546ee2648da292f72ce443a884112f624ec3b14ed98caa3b628c3c6551b4d46065928cb3164d44568c59180a1cb2b4c18d8ac0a0eb26044d85041809614fa673c0e503012e362a28fd096d7339c5b58b8c9ba307c40028011068a05a46e84b4788b6117482080128e170ee402586e3041e458c7af870b12ca1ecc19684a7168d3f1601b80391f262842174c80305d2201a2fec0130c3a3f12210c41f17ae17f421087f89f872b3c7488ac09e47193c39c8f098fea19f4754c51d0fc939c622e80128e7f1fe42fe873e9cc72a644ed8b009a8b2394468863b230d345e72388170a7a2062356c09108cd022e0488504811315f42c0851f0d59021e0458089010e004a314c6bd0c51313639284150fd52f962ed87230fd12e361cb82271f65273e2db850f0fd1261e1cf82b492ff0afc13e453f8dd21372153c6d1139d010e4028de91ed900f618a82a680430c4c29f4017887a0e241898be4802b203467440138042005400b8013008600f44b1c6e509b9251607181c10255067e52185f705a221b20c0c5f70b0100866a28015002e004c88a91bb237a351400f8015002e004c021803d09ae0084784859f20e90086712849714b631348df8017002a004c01e8ea9171a00843da8579025604bc36d86e9095e07040cf838712c60604036897f0c4a25148e08827130e307c4364945802e0054009898f131a25343a08e5b03ee398c1d790851e46346c4a2497f802e005400986db12c618b4668881f1a2e3f0c3e890e512fd2e3624b91bf002a005c009803d1d52173c2fb857b0dd23f0c0978181070e41d42a586db104e258c3e88bd30c76263c1fb840f129a24247318e5b06222e32010c497002e005400989371cc61b6c374896303020e840fb8e5b12a62d8c5e089952382207c3168625004239c41a2840f20b2261a8e0c7d1237f) (q (ReplayFast.packedGroup 6 0xedc123842922b6004c41381bf09aa13740938fbb131e166c7709231020e12bc06281ab028618d4317806d1062173c1548d9d06023dd27ddd15d0fc62f3c7dd85cf0c5e186c0d58fbd018a3dbc08392309c2f46f460581088d43037c3e386a11c2e0dfa350c6cf1916037c3e386a1070a091c6c480128d430db4229920087e3037c83792330fc60ed474791f50d9e1f1c38d924d1822456c35083af1fca11744c983850142091c35280130f361e7c4188301061e367415f82c9200e053c1f85007904e103c803871d241b237c56d5007881e2c3c51289e914ba2b5c89b8f750e460ad418a8f6d11b2371447d84032346391222ec7e31822456c1da86cf0e36401c2298431104e3f9420787e31d1e47d40df81b108ba18bc6ce85cf22d62f4c7c2899f0d7a23b45878ad70de63b52350c7e301be30448ad906f076a3a3c8fa86cf0f8e1c6c1bf83810d4a09143508c0b241a209c3cf8277037e114c6ce83010c5e04b42e780d71eea457435e8bd2a49b48bc91987e3249946e62cf915aa0df48cc3f186cf20de132426391b9245e49362cf8f6922b5492e629862ca3731f1c08191351f0d41be1da906f020601348dc506f8d9e322c1da87c7237a28bc7c3906e876b48cc3f1871b19460ed48ad83b30b3e48ba924c59f2465328e11f904302b21b3c6519047035a401e00991bd200d491e586871d162d44863e58e8b02ae47d43f1915b161a36cc8908227077a3f949228dcd1b3949163f18db314ba27a4512911f0725490e2a58af4a4831bc42d851218fc6456c3f186d311ae1f043de8d9d1072055c3f086b5224132f618e8cbca47f46f43cf523da4762c3c394909aa4771c9438e9020a47348cc91bc59b246148d638e872914ca218458b523395f21c7457a523195d61c745734e8f870e48c47478aa2a46347d41c38e8f874e0e448ad8e8f1b653f967f28ab0a45f2a1c38e8a82a45b477c40d522b8d9e1e6a6ecc7af1bb148a61868ba6a4371d1c6664f57985a1d7c7ab52199f820df2902c6cb003d42ae1c78313089d358e189838f082e358c5e95087887a261a5dccbb9107940663078441100d3d7e2078f6e98230edc3694c0988762dfe0db8474803306b400c46df9a62021a0a8cf6902a1084e0ec82128c330fdc23944a182b22dfa0a8c4a10dbe30240318ad515a209c490d8adf0ba630447da8dcd157a2b849028ff90c321c6c8558c4102a1304653d8c0920311b6636c8ba2981320e4250880d18112e5e7a18f1d1ebe2d363288086894337345708271210e304455e8ad304e22b7c57089d9149a285441c84a10dce055c3f08a7b0776008455444a195ae2a4c6088ad3169a26cc41c84a118222b4c570829d1b2220f490c4b4d95b22af411386b912b230642c5858f15b22af41138ae1053a36441c88b96894312845a6501995a2167456944a195a612847458abc89432b6456b8ad100c62b546e68ae10c1240642a2863b09422aa4913c3bd244b1b9481d521183e2484477552238dd23442910c1a31995487e4158f258e661da46e98d271e4a1cfa90ec23f0f8e05641c245318a620b74435521b8dca2b4c5e6860915c120ce3e2883297cb02f45f2885f0b223d2c402521995aa181442551d982ce476290bc7612429218649d8f8b10c134b62208d2ca42b10fc40252138632032c1a452118f4e1eac2b5520fa3be2062902d019179a2b82863ccd90da234448ef5019a10e09c480c483f915608c2059c6570cb202ca221c31b108620fc4378443218d478673a916f01b1464601f814301891ac62c086b101b12d260128b4887270e241c94b698a9a2da28a2c313228903a606f80e899e70e246794e41803a390264ac32d19292dae35d8b6a99870e7466147578c861d5a8c3c2f1232136260a78d88a12b0cac9024f59864e4782668c767230d15662fb8cd087d70ca41f54333865e3d620acd09501bd041e2ab815881bf0cc4083408781be021a0a4c149010d050e0a18086829f053c04340d981b2021a06bc0d7010d05560aa8086816f02dc04340c38186021a05cc0b9010d05662ac8086816b02d404341078666021a05fc0bf010d028605080868037006c0ac40198032041a906c45d181529f653e8a811ede2a2a905c1b50c5d48264bf8b2c97d3038c2fc8be8a29725fc8a5520782f605c40f2507ba0f62ca27f1cfe3154d245e48b80128bfb1e0422e85fca40b08240f450b1a1622ba20a5c14b010d08d61018234866f0cd419b5155894e455273cc5b91cf213ba901c0e522453a2674489b2994b0c4c31d838b0d7232921c9c3931db93ac61c883131d612d262d985b102be11f45a450bb8b1a44aa03dc07900f61d8a758c1f71aed394e18981f7119e42ea611cc23068935de15a840f1aed09de0d88276877f1b9c41c87e11d620efc1dd8e52a40346f408450d5a1aa29e41ce8aa69fc710f455d4e539d5e2e0c2f18e528be30c4c1cd85f09e1f086c7878fe2a3ff174c0c751fd828a0fd2625c4e9189547ee21991cca3f32c0c2a28ae884e31b9413848f791ee2bc28fbcd0112113c9616487a09e132aec58a8ae1154a00f458e4cfd95ce2b4454a8ae9007a2aaa62dcc5b0bee33f40c04e3f811e02343c348339e4a34348da8e708fef10dc56a42718fee307c41982711a8b151c3fc40c5818a021a624d1bd1892004a686cb6723be2dda082ce3f1561) (ReplayFast.packedGroup 6 0x47d23c2c7e30316456c1f89227245d1a863728cf71b65134e3f1818b18110fc63f1818b22b620e41f3c7e30316456c08680750e36098e37287a50fc2079e7fd84388317492491792390fc601d441381e71496266442a898f179e3a3c03b8d9d0e3620c40c58fe5081e327c2e7862d0c6e477c0da877707ce11da0c5c7e300ee3674418871b0316173c49b862d0f62317c8ef418b81ca1f8c03b8d9d106201d441381e7149626544ad88b1131e2f3c8248e8f23ea062c680871b17a634741fb832906b230440f58db31936089c3a9826307cf0c043d041e78dd21f8c03b8d9d0e3620c468892290f36477c3ba8465002648c43f180771b3a20c42d08635037e48ba03bc8270f96062c03a8d010fc6079c4c78995131a2f3c4ad8bb700ee1ad400f86e91eae3ef48fa901913be1e1203bc1e7133221544c68bb7132a256c4c78827031601d4680871b0fc601dc8fa8e8f20920f9c7ab8785088200c45c584750ea6215a1f3c07500ee41243f18e8f03ce266442a899512b6263c5e788270316340438d8413017a1fb491885cf0bb2059c7de855508ee0c043cf8753195e1a5430284b90b8a134c26a407780ee0ea450d922e80ef062c41381e7131a2edc90b899512b6263c4b380751a022f2c1f883e70d6e2c3c52e90cb0e4a271c6a38cc9088201dc42f923d1dd222d42948b7b17f101de0c583e70d6e2c3c41381e7131a2edc4c78bcf1a8e18143f18413017a1fb491885cf0bb218bc7de8555178601dc6c343e784a6062c41381e7131a2edc90b899910aa26544ad80751a020fc45f18f570d4211041f3923d245e015402784130372476a350c18b104e079c4c68bb7242e266442a8bcb07e215fc2e08a47108248f446180310d410f9e1f38253187a3f9422e911e987b079c4c68bb7104e26544ad80751a02062c7ab8be3242e266442a898f179e213c5e583f1081e327c86b8987088248f4435805523b10f9e0f3898d176e213c0c587e307660ee46d9911f1fca27241f34a4b9d1e463a0f3c1e72471286e3f18387072a0e7c6d98fe508bb012c5258d7d09be122406b8f87025d079e61e807520921ad438d845d0056155c2cf922f009635f426f8a4f1b4212bc2bb853b0c5e1e7c0e081e688bb1f3c0c586b700ea412435a845d00ef2c3c2b088270096137c25284af1ace431403b83b31eea038c06c806d046e0c347df4077a18a3f94587872500ea432c52e8a25104e062c6808bcb07e21f8c6d9911f248a0ab47c280770456286a7bacd7d00961ffc0c580751af206d40e08c8700da447c8b391890a761e1a6b3c0e507720a0c8334c3d8fc62e6c1c38e8f07520e7c374922f1fca012c0728283025e409481c893685cf1a64173869496cb11045b24c11875e217204fc09f0fd930266e6915a97b7036409749f38e4a351c4e38ee919091e1603a8d0103162f8c5e583f1247a48d48578b0e88cb409431642a98bb2359a0c5c075248d05961898bdb1f5901d63f1807522b620e43f180750d9a456a03ac7e3055236cc03a8d9d0ede1f0c47f846508661f8c03a8d9d0ede1f0c47f846507fe0aa46d9831b005e3ef4413839502ca23f447d88e5109e2f3c47790fb1a3a0f5435a85ab0f09059638d88310fc600bc7de816511fe1194413839517960fc42bf8a47108222640c586b50fa2263c4c68bcf0e8234743f38c8308e23954079923291ff20c4453cd130463477c40a418b90621c6c3cd4165904e0e542e084130bb243ec3f686b513561e7442a900280eb209c3f182a91b660e5438d911f00ea170487d86b5249248bc919859b246201dc3a9879f0602059447e88f911ca2edc614883d0b1a3ef46388e771fc901de209882717163e144dc816711fd01d6154911f104e1f8c6d98075136626e4427885521f61ad403b924900f22f2c41387e3055236cc1ca857f07e2291c42088990e3648bc0dd847521160c041818fe50f3e47d41dc8d7d0d4a3efa03bc077030e46f45e588270552447c3f18db3072a01d44dc88550afe0fc452388411132217c45389b3109e43ec35a88e50d0e1c6c3cf8301181211d46db846f1caa062c23283f719be0c4418e821d0462410c129801306121e5203bcbcb104e0aa488f87e31b660e5403a89b910aa15fc1f88a471082230c44c885f1366213c4d8890711ca48f403b92330b36167c3089231245e06ec23a847121160c1c3f38fe51dc2414473b8b0f18fa3ef462585b08d430c1c23a40758552447c41383f117da01d40378071247901d6154911f104e2fb41f88075247a34b491940758552447c5c587e31b66209c5e5807505ce0e4c7f292330b36167c41e9231245e39dc7de446595b61c7456b43f18e4e1c8c58743b58da208fc08442a98f8e1c6c3f186cf076a48cc83782a9011e02443b8922b2376132461e8a2f103e1ed43cf83f122b620c418782c708ca26c45e7859b0b3e48c491780d9240616044f98fe488cb1f8c6ce830101421edc74791f50d4211948038dd91fca167c1d7922e8d430c3c16482bf223a0fcc2188155107a3ef21f8c2a909920ed435042a9876a0aa426383f10d43258c608804c87e31f8c8ad86cf24663ddc91b42a987e20ed4154804d245e48cc3f1896323711176924922e85531b3c64580df076a0aa406b83af13cd0aa683786a10d9e322c06f92330fc60ed474791f50f8e1c6c22e837f070a))) (q (ReplayFast.packedGroup 6 0x101418a856118ca3dbc53e8063173b19545a64a7d98062f3c20287e31cc6055c53e46d5979e38dc4778437186605845be85150e360c544118e69019e300c20287e30daa2ebc5ce834710ce07ac4b8872b0dda0fc470a8dad0ac215a403190f5216136b65e78b7d062a23bc21b88231cd238dc28a80cf1866058460186d5175e219c4b8872b1daa1bdc02d8941180f2f3c71b88ef086e30cc0b08b7d0a2a0c5448485ab0bbd1b561c3839b0daa3f3c7278a9a8dab0e741c4815714f2301c54140cf8daa29a472180cf14a21b545348099012e300c5e7840510462df421b871b08e623e45db8de7148239740638cf31b5a292272eca55107a3abc52c4de7886e208c039807100de014c04b804f00a210144ed839b14ba2e740f58de71c2a426c6438dfa9c87373453846d59806101418a86d5018e0e7c1a34e1d8c761f362d589088dab300c029804f00e201cc028806f0daa40842478a41062a387452c87cd071e292452a854b121218ec31e8a61238229923e6cbcf1c3a29646018053009e01c4039805100de1b548108315173a1f3442689088f9b199c3e64e1d819e29445e784050b4a155487c88211cba1fb236acbcf080a1b5487c88210fda173c7d4871b019e294452c85550f963a2c1d083a3148228f49028e431c3a47847574e8b819e294436a8a59179e101487c88210fda173c2aa8e0d9806383236ac6d5109b152c52a46d5979e1b543e6c8271f511b5618a89090c721c6c0678ccd14a1033e5e78405062a033c3f7884d0daa29a441090f90a8a24243e68a5d1d161b6c52e47cd98061f347854e8b8daa29a418a8bcf019e213441090f90a8a242431c84050fde1c6c601867f03d61f3467a46d5979e033c6e68e3714e112862ce8a54819f158460185d314b20eac53480630f7e12840678a3d0daa1b6452e46d59806055c4ed8a4089431584031807300e201bc0298097009e01442028315068e0d2c1c38e8b147a3e9481081f714820efc36a84a121ce292440f8cf29d17101418a8c649ce7199c75c4d5d9aba319a240c47f090136ce2ec8bd29b4b334c3f4404582520eec0224d8587fe2f4a6c0c3af01d535be0948aa507422c9a6aec5cf0b0d130626085270a5a16c2694c6410642233a62fc7c720c6454c1bf4b7b81b2160a4f9c72313e5159e21e883c810b159c3b0843f010909063938b7b0481311e4a8900a987b174c3048fde97fb12c426f470f8c9e38e439c870f0cfa389425884a7012234a42494b2f866e1eea2dec3270b7a0cb250dc74f0e25260e103806c8fb7039450d47d58ea628ba3c6c5f517f51336194865d21a2021c1ac44938e261c5c29b850485f30fb459781a905f21aaa21cc3ed08a60ede228801282531b9441c8493025201ac28f8ff28253124c3c684390dca20e43f083b70c6e18b409481bf038236e44b180130912311c61384b6876f124c3c686e510721f8421c83b7203e09c46e68f6917fa018c3d787b32062180c03381c11fe618d4266873119ee42044c18786899b019c7f984b70fae133400e8da501223604356911c899b18144c48625011a35bc8408f090ea61332249cfd510721b943f084390faa04a431a85390c0a18dc3c683b7203e37347b48bfd00c6368424987b3008a2624312801d011a06c40d58df121021d4c3c384cd187a1cd47a844cd853a1f6c266478d88721b9441c87e117fa1ec43c68583024e1f523c6c83917fa1ec43d786e51ed210e43f08dcd094a12bc62f8963024e04a475790670c6a1e3467bc091011a18923c6d0811306141482287870f1a0afc38b4c5f90d2024429d9080887320e4372804d1ed210e261ec839188e44743d24c09968e41e25f1c64d1dfd2f7e043835497af1edc32c8657010e46a25e6c13501892f2e32b8659010d2f0e22081b721150676078819c96f72cdc3f44b4d8ece1c4a181c4151d423bca021c39b060610fc3ae8042949740644358f4b1d99288e7398d5c943718041088bdf0b060d54256832c8c030d5c300835a922f0354002911291cf181c305886e91af07ac72d474f9d6e3fdc3cf46018f6e450419644238bfe108c30046838ca62d32300c6010bfe2f5c108868306b21edc8f9832c8d0717fc108860117ae15ec341874f16991b3632c87ba8783477c48b401587821b4c556801522022aaa00aca8f154e2acc113804d078229dc79b801515621ae446b87bd1fc62ab4079836911ce256c3668c1894070fe45e088eb10aa0d1c6418f6708d9277e2ec886291871ddc8ef48579586174c55f484b85fa44c23c2c54b01051a8640a8f4723bd134e7f6922c877b089c8fd41ef958a2b241de83f109a61a84548804d03de208c6e68ace83df1b947b48ac70c7a28445248bcd159e1d5450b8b430f0a255c4ad894d12ce26d4519866d0e0225246a389c703de0b8448e4785990a1b3625c89628d4348942698a1113aa29245648ac50ac21b9c1dd8aa71ed20efc6f68ac715862f34411875511ba26c47e144d389a61ad481d44d3877a2b1426983bb154e0fc46e68acf10462df44cf8bb710721b3456081470c0a18244258a2289a72a4435c8f69158d0ef61f88e8b158a1b946e68acf104620e40868d850fc21b3454883bd158e1ae477e8a0287e31f8c0c5915b07e248bc35087e30316456c2698d9d00ea0fc491791210e3a29945168bcb087a1e147f28eb102ae) (q (ReplayFast.packedGroup 6 0x2c41d18bcf080a1b540e690a70fda300c19c8dc103ae0d2a058c3a3179e101436a81cd214e1fb4601825301620e7c20140b1979e1b540e690a71f5210143f685150232009c067831514fa242421b8bcf080a1fb408c88ef1daa30cc0e485ab01610e8e5e786d5039a429c7d484050fda145408c82b9004e033c4778315146210dc76a8c3303920584433884910be25c449f83a31212380460343a38572199c37b872a832704640138bcf1f5210143f685150572033c42f8315060624247008e56816304645e78fa9057210143f68515019e009c43388bb10c62284424888d11de0c540fe8c75051e02c40a08079032628021a5c403049b0c540678119004e2f3c20287ed1f52145453e89090a820ae460183470ad2395c12684431431075e08c8bcf10423ea415c84050fda145401380cf11de300c18a848f086e0e84619834708063c4c322856903ad093608c8bcf1f520ae420287ed0a2a009c067824d13bd04660e686d5214e0462157c10720cd075e2d58e568233300c18a84050696009467a80cf11de2f3c7d487ed0a2a05ac08c866103ae0abc4248f13111a21f422483a312121bdc1e983d90326029426981408893033c5e784050fda3ea428a8c03062a0d2c01281190cc205ac1578f1303ae073436a88ef164e191c5658909088e1122323c1cd0daa2c9c0678bcf080a1fb47d4851518060c541a58025023219840b582af1e26075c38d8cf5070e10dc1cd90f51542328c58c4645979e3ea44778315121210dc224c6f71da90abe6018315080a0d2c5e787ed0ade300c63586d515da2f3c7d4871b02321b543928b1f0547193c66641d798060c54202834b179e1fb40b585cf1f52031c67a86d5019e23bc2b480a903ae0abc73483d9032616ac0a0888b10f603541d18e49160d075e05485690a8205ac2e78515018e0094424887d01aa0e8c2c08aec8233300c18a840506962f3c3f6816b004a33d40eb856901520a8c08c80d485472f3c20287ed1f5214540e680cf11de0c5443b887d110e212477682af1cd22c541ec844b0b5605020ebcc03062a10141a58bcf0fda05ac7d48515004a33d436a80cf1212075c1d180c914622c4478682a283af0c544848bcf1f520fc43768c03080a0d2c3f6816b0a2a009467a81cd0daa033c477833908922c445128b151e263a541578e691b8247041ec8b0d014a191c3228845108e223443e88bb03ae134e7b780d488932f3c20287ed02d63ea428a8025019e23bc18a8eed1dd62124433888d10fa22ec48b828f0ba62f3c02f84050fda3ea447783150ad2032c48481410326134a0ebc4490896075c8d544d39daa30cc3e681d6849b2f3c20287ed0bb23ea428a80cf11de0c5412684d294033aec76a44d394fa2422181c0cf179e10147d487ed0bb20c0c6854443979e10143f685cf1c190c0e28a80cf11de101418a8c65049a24220e6cbcf14023ea438d802f0daa0c540e6830307e22c7c392844309a61dbc5d144d390621a82221c6d5019e23bc6018405062a2b2c655843303d63b546198e150516110a181c1cd1aaa2f3c5008fa90e3620c43b48dac839b35545e7840514021fb47d485151062033c4778c03062a0e7c6358909175e0d1c20183031e16073431c88631e261bb44c086490dee0fc41e983d9086210cc0528843145228443e1876f0d8a134a632c64b0e4a31926aacbcf080a28043f68fa90a2a00bc36a80cf11de300c18a8d55237e0e7c6358baf068e100c15c85691cae218c50c824c9aab28042b0802f0daa35545e784050fda3ea428a80cf11de300c18a839f18d62ebc20182b91cae218c2a58a1d0499280601786d5140238ac2a58e1c9bcf209c5184d55960e152c57d4a019aaa209c5004c0d8c762bd2500c3150daa2f3c202871b0fde379c418802f0fbe30343e18a010c3e2052606cb1917462c7c48487310c762c42500c831140218746064a018f8620c436a80131e522a8472686d518061b14588839b1401379e2e788310ed21dbc3ba877723be004c31981bd184e47da6aac02f0daa0c546aa8de70ede209c5d1cba3160d2cee51889f5167538ae4138b068887259c4778a3113ea2c1c5658b191bf204ec09e8dd508861c8c3ab4e1d904e2bea6f3cd5510621b5418a83cb0d42379a6f6c1eb1cc9379e413802f160e2bec2a5898112122c6431e87c317aa2c4440a8d170362302c8044d55906200bc36a8d550ed2209c5838afb0a9636b66d686a18f8a1a826d6c6d511de0c545658909086618e47358ed49aab209c58f4ba396322e8c57d4c6591de37e437b8c64849b16ac2a881c9049931966ea83d89747152c4c04a7d857241fc73946d58daa04a43738dec84ef409c13b47df8c7224223e6c07902811b564778bcf062a208c5be84371c6e1c6c76a8c33050a1b5433083f114fa2e743ef8ae900c618ec3e68ae48fbf0c545e78e3716fa1c6c47784371daa0a1436a866107e2208c53e8c0313b630cc0b085151cd2033c5d185a50fbe273472b47df904610dc4778bcf16fa1b5433083f117460c542aa8e2b1c6e173c38d8ed5050a300c20286e718ca1f7c2c083871aa931963d787130c361db25d1cbcf1c6e2df438d88ef086e3b5414286d50cc20fc45ce85cf186631945d187af0f621c4c38b876b1c4a15f2632c66118060c5419c83cb1cc638748a14ba38dce2e8a53ecc03179e) (ReplayFast.packedGroup 6 0x15ae52a87c314e2134c3d9808914920abc04a8a41012e08642cf859b147a2944798834914da2914845914511f2163486d426784ce43ea269c089149210f4201c7b3011229241578095148201cc038806f00a6013c0288a7121f21f0c52a8dfb0b3e166c2a58a3d14a20d240eb8a4506260e5c81086b70c76100c53689090847263c41387d08807343c52143978dc640ba10cc8211e6229b210bc14900d9022610b82af012a290452a859f0b3628f452883b301121ed43d887b9020e08dc2b984310afe23f442787d10d6a0e5c7e08a60842f207c412882714e220cc536408994aa166c5288217148a0abc04c80970432266442a90d708ea0d5c1fb83f9086229b452685f70ff60cbc1f683ef058a022210cc095148229542cf8a3d00960ecc2cd8a51042e0abc3e886b5072e298411f909918b209fc16382190cb2056489f43978d6a02545208a550b3e28f4025859b14a21adc5d58a5c842f085c1cb8a3c842f0c9c04a821714810d261a4838b9f560804083434981ca3eac1059066855f025452083a9072a0e7c51e8a49148a0c9c10bca550b36100c5288fab0402082c15741dd81be12943534095842e29a41d38095084628f204ac349042e29a41c58a6d104201bc038805100e6013c02981dd1bf61aec5cd809504cf025c04c85f313310256037807100a201cc027805303ba37ec04c8095042e29a435d8349071629b45cd89951162099c1138a49043a266442a882109a607ac218843721ae0d5c52683f7148a0ca41d7879706f9108e10b842287170e2c3bf8a448ad31aec3e8438b80de01c40288073009e014c0ee8dfb042e29a435d825306720e2c4ca88b11d4e3cc45268fdd14b20d24037807100a201cc027805303ba37ec10b8a690d7631fc52a438b842e29a41a4806f00e20144039804f00a607746fd86bb104a1f421a4c21714d215a45228a71071629b4414806f00e20144039804f00a607746fd86bb10663cc45248a4d06922ffc68d45698daa0e2e10b8a69104e0e2a211ca69072f167c52a438b842e29a4037807100a201cc027805303ba37ec35d838b074e1f421c5c21714d20e9c1c58a45133221544ca88b114e201bc038805100e6013c02981dd1bf6085c53486bb0132025404b8267043a089c52483270f8a435c23a83f707fe10c4526837d070a30541d78bac8717266442a821714d20e841abc40f21ad0d26037807100a201cc027805303ba37ec04c8095071646b210bc253025107763338569148a0e5c10b81dd06923854536871b081e209c36341dd8ad229141cb8357062207ac0ee8a6d081e209c6d890d683bb15a4129835703ba085c36287b71be219ec41b8ea8842f15a4522835700a201cc0298071009e01bc211909b04a640843148a6d0692077410b456986ae094c36785bc872f0d5c1cb86d314d10e5e1d08397148a0c9c52443578ad629b4028805300de01c4039804f0ad240847b48a690d7a0d5c0f582530f9a29141d084d3103e3c3a3e6c5691ed229a41ab81eb0e1e0144029806f00e201cc02790210d7a0e9c269456b80a2014c037807100e6013c2b490211ed229a435e835703d6108c84d8a3312a622cc1d38e2c8ad3199c4868a551bba309c2cf8be914790d5e028807300a601c4027806f0846426c1ab8a450ad229a42b58a6d0c521f3452e4629874207dc35e8629181e38b23e6c56914d21b144b284b3121915ae1ab8a450ad229a41a4c3a100a201cc0298071009e01bc2118e07204207dc35e8e2d115e22b4798805100e6014c038804f00de426c31e894d0ce2125c6018a4d062a32b42b583490a822e1452845698ad21e761388a6c8ad30d5c2118a4500a201cc0298071009e01bc84d85690f391b4e1c386d28f3b103c1cd86c70e73208c72146c7938a435a2b4c07300e201bc029804f0e3648ec32686c70cfd110e1388a6886af199c2b4838708860d5a2b4c4430ad21c3e41386d58efe29b22b4c7cb013215a435a86bd14ba19345c090110cfe34ec1d7871b0e8602ec5248a6d137e29322b4c35907ee2fcc86b44238caa3da4534842314ba1cc4666890c89a715a43e8442381323da453483a7012a1af436784230daa3dec4ca88b104ce087476c84d30f8629c236aca6d104e199e7b48a688c8f0e844108ee08c8b1cc45ce4569976238b2211c56914ba1b3c39c827114d219143238c2b08462432323ce390e1e36ac737464584a61b3c2b48a5d0caa1ce471c89af169915a6367825304e229a435e8461103e20a453884d3874e1b3c04c8095012e1f444ca8999116221541338475043a10f476c87c71491118632a87670e661c4c3ce846105d60c3a247c2c31a4d11b604c8097086611b2224c4a50b05110e52a84038b3e166c52880e5147910065108e9114390f6659490fd230509d63278274874702c41d08ec28607021c2c0424d85320fca0f6c1ed0bb2175c43341ed8fda1fa4209872710cd075e3d88bf6832701b48128bf482332bc48608045825220e437387d9008a1f82067cc270e8e40ca058c6d5039a02c459381d71806101418a8d6f068e046455281ed0802123c51c8027019e2f3c8538fa90fda14540b588491e2624fc18181930bbe192463c41d7839a1b540588b270672094c0eb90a71fa609321a5c4970b0d075e0e686d5214e073405886d5164e300c5e7840506721fb47e984028163)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15541338a31005e28e4410803900763a645128d210b3e281449b839f1419099e097868700c63abc06385e30aaa09c481d8839146a0e1c3ec87c11422094449b8a0d1f8a2f2453542519072018c2f18eaf0c6e05e45fd412f825e1b94518412f8d6a1a1c01c803700761f2c00f8a210a9604bc2cd8a190db6289460c895d12b6240c4ca85990c0a15643748a351bce4442097c6870f96007c510854b0d6a00e401b803b0b36167c50c8a050db6289460c895d12b6240c4ca85990c0a042c5048559146a379c7bd410b81ca3e641a4804b077206fc1968327021604ba118c6530ca22dea0a2c7b10f6a289426f867d0d0205140838a190b361b6451841458f6215045128209040628340268145146233a43988fb5070e28b45088fc50c860c4c46241458b36051450c4219943a166c2cf8a19140a08566ee814597d2309a04cc31d147d025e3d8902503ae160431b806d01c6403204ac6cf18a20bbc5ea4089839a209c47d898f0fa225dc35a83010f4501ce193823f20f20eb48398fc101660d52038c2a10532053c0a284f900d901be046808f087206a2028c271160d013e0278a691b9a29c40388095148201bc528883920761f6400783bb0f620142038c04f14d202543738a4080df12840278a69012a29040ab8a3c80a32924522805114da103c0378097071210f40388e87013d01c60288a6d081e01bc1c490d7180a29aa037c04f14d21e74027873914d1014e1c4914480a3110c027c3ab14da0144029806f00e201cc02782312042094435b8a610d6a022452482af0132209c133821514e220c41ab879b149a1c6c4df4215875629b44138215043a022452482af043210f447e88f911ca2edc1b48c290b1a29521d5cf3100a2014c037807100e6013c118902104a220dc04a8a410d6e298410a821d011229241578a4d218e346453888e5104a23f410c426780a2014c037807100e6013c118902104a21adc53087530ede29c4412856a84a3111c15787d104a2266442a821884a30abc3e8898f131a1d041d58403133221545388267086209441abc7c30781094610a82af21ae0fdc0f080891c7609441f687b306522d9c1ab440380a2014c037807100e6013c1189021213618f410a821d011229241578a4d06363ecc484884d21f10eae028805300de01c4039804f046240841578215043a0eac6fd8bb50ea6022471d87d1133221544c687411492346486b8267149a0fdc21883ed185e0ca43998357948a0d5c53643ab855e1f444cc8855131a1d0410a821d011229241d58d19043229341e08a7087571f0c10c8a708463022452482af012a290404c83ab14a2134c118871b0e861d146138a6d0d8e26fc2078a4d148a083c07380ba8463134c04a8a410dba085410e808914920abc04c8097080629c4118843108ea23f44728d191dba29345228c410781100e269809514821b740448a4900e601c40378053009e01442018219148a23e477f8be3176e193c6fd89c9213508c641890cf245a477c3b7917d04620942269c81f012a290436e8215011220944138a7114da1d0c86791e3218e45bc1284403842a08740448a49043210f46df88fc8463076433f4219811229241578099012e10f423a4215812a290410a8a610dae08648218231226a46f400990090d560c2c3da8a550f3e167c51e859b0096462c5288d6721d508c604a8a41042a298436b82191db208c4538844709a620dc536856b08061d4c47d90090d562f3c0c587b714aa166c59e859f14a229141a48a3c89a70254520821514c208641188a71088e134c3a9856b81122924157843d0afe37a440244d3812a290410c821514c21b5c76c90090f461e6c1658a5518aa167c51e846d837e18da118c6d7106208c2223c0951482085453086d70432207c4128a7104631dbc6888230842b086410a882521f229c440f808914920abc04a8a4100e601c40378053009e014437483c11a2229348ef870f104e291453683f90ab23c942368a51213623e42a28c88842b086404a8a410dd2022452482af042a29b441b844714e210f42bf826711f21adc5db8a5d13923c8c5324447812a2904374821514da20dc0448d0d1a220f0422f91df2441085615780951482100c47e88fb11f223944278bcf176e1f4410a8a71106234441e091df149a18b42e78bdc842b1adc52e808914920254520843d13922e2c532868d0e62193c76e8214878320c447f8d130eea0f02201c08914920abc04c809708ea36dc218843d149a29c44188d13241d0866039807100de014c02780510432100c6fd84d3088e43e45268a550a960224524831b055e10cc2bf88fd11ca213c68c87d10d162342223c219149a100c269806f00e20144039804f00a637ec0448a49055e111c2bf826711fa23e44728bb71a321a3459f44d380de01c40288073009e014c6fd80891492293418d87b3055e02545208099104a43e452a854b0b3e166c51e8a5100960e5c1a49021148a18ec3d684331405100e3e18a71104a02245248219149a1f0c538844714aa0abc2bf88fd11f223945db8de30b1a367a133c08914920abc1334219855e0264039807100de014c04b804f00a2134c2b58dfb080608642b988fd08e915ce04a8a410806086437487af01122924157809711b2213c3e886b714ba40bc52885a1147a3cc43858a6d148a103c535856f013d) (q (ReplayFast.packedGroup 6 0x346f54573801a210a2b5c00d107513e6006804f1671134e006804f10dd132e027800d10d51286006804f10e91126006804f10c901fe006804f00fd111e02788488887013c433405b809e016a200c04f10c50efe027884084a3013c42f41ef801a013c630406380c60efc09440638f7e018c0ab825080c710743df8063170610043d88e0310d201344b1419f8f82067c221880d088e1f0441c84430f6207bc6b585f90b0205e431b444790721efc131c41d04c5110e3e08ac1157e167453c841d82ae04a2201c53d0c4910062f180628757013c00689e1155a2a5c57e85f115810c9600683248433086458842af83c63612132c17d0c69086658c863b0317062c58c4019870200641be42158f8a1da43c085fd2459067e1388acc83172b74550900f159504be5b78adc81132c9c56e8b1916222b2c31d883480a745a456e403fa0a601b201dc1b10c4900e619687b901ca112201bc71b09c21c5201ac4311009003600682af146204bc5148035146a379c01d88eb13323dec10c8a24806b0abc518803514220e542018039006e00fc201800d055e28c40978a2911d626640298a39104a3dec6ef8a2480a7100c2fb805320b22852029c4030bee21b44718c03001a1dfc3a18a0d13b6289201fcfc519be320c506843d142a28e420e8a42801b0034504403b855e28c401a8a11072a04bc5148039006e337c641843d142a0d5c51c400d801a0abc518818b140900361578a31006a28441ca8403007200dc01d800d141a00fc51a8de7069224dc18883290b9e0d9c7498a14807f0034506803b19ce100a006c00d147200d4508843d055e28c441283951f8a23944d987410806287441e8053144228d441b85ec801b00ec1578a31006a28441ca8fc511c60c4c201812f14521dbc01f823d001a0d5c418922d146a28542188088807f04bc514802f14423d8431c89090a96287201dc2af146200d45088395080604bc514803700761ed42a087b90056041c2aa838b047228845068fc511d2240c2cc8609033d00d60978a29080600d408382450f6a00fc0cfcf8f147100d601f8a39025e28a43e38403055e28c42218a05006a0e1c1d3839f1412283411f832724062ef4847905f0402004c7c383ab099500d62218a05007e28e40978a290f8e100c157800d146a379c84c8035141208fc1d986d7168e05641be400d9056067c2fb8a4319ce15f4836800d084d00fe50e82af146200fc50483a7104a04bc51487c70806167c50282150ea600d432686c9213212cc8048faf020d00d620182af146200e401a8a251dc21af44ca88b11d56099450681eb240508561578a310b3e28141d38825080608545128ee10d7a26544c688b1176e3aac2008e77141908561578a310b3e2814201812f042a28a20c5c59f143900fe0978a29047e1b5c0ac803f0992131c0c58443140a0ecc62f8f870cb23f02221ca1d055e167c518418b943a04bc5148159055e28c40c59046807f28740978a290dae08fc1578a310f8e1abc64581090cae00fc5a0818b8766062a01fc12f145200fc8de4435a37a41a2201ca19055e469451843ab825e1b4451442af825e3da45144053809e208c21e8a1d11aa23e44cf80371376341471b8b7d06260e2420780530c12059c5238515068e15bc72b412f825e2872133c6810d0a1edc3298651184e036c1ac41458e8a35c2097c2af147205144168145055e28e43de812f0fb105161578a39028a099c510854b006e00ec51886b7144a20c42018747075616642cd860508ca28621d5c14514621adc512826714420abc51c86bb141220c42018731145a190c3a2854b125626041888435141a0c4c50887c5075510d6518820f1eb60ee40c54403828a1adc51286bb141204bc2cd8a191c9612cc4bf820d143e39d21d5c26714420eac51a82af1472152c01c803b125624bc48480b112b60c4c50a869d14221d4c66343ab828a1adc51286bb14120abc51c812f10521d0c3fa83ab1c9608342ff42af828a099c510854b007200dc01d86090b3224bc4ad8bf9145a0abc51886b7144a193c3988ccd07550abe01d803904ce28842a580370c121664497895b17f228b45f889b3025e10d434e84010c76100c40f82af144910d601d803904ce28842a580370c121664497895b17f228b40a2812f0d0e1d4c41c8435144a1ae4504815703cf1f840f387a2880700ec1338a210a9600dc304859917e226cc0a28689104610020a2c2671442152c0978039006e00ec0a28a3108061664497895b18321a6434d8a250c861d4c51684358e6220e43cd44038c1237340224145828a0eaa157cf23146905160a2881f04ce28842a58039006e00ec1578a390c1220842cc8a35125e17dc6e9895b17f228b2157c145103e099c510854b0d0e00e41578a350d6617dc3bf88330e863cc46e98a111656285468091fa855f209c0a2418b8b3e28120a2c2671442152c09780370076469450c859f140a0abc4ab895d12b6253448189950b3218143048a39028a289431d818b207a125c2018a35179e1f441c387eb12120fdc19d831110ba2832201c82b0bee18c42c3812309bd062e38d818b0d6628d20c5c71b086a062a0a2c12f0cc212cc0a282310a410abe09780390076306434c8a250c7212cc0a2852084cf099c51882af146a20dc2f683aa855f099c51882af0757166c50c42af8bc6) (ReplayFast.packedGroup 6 0x300c4a681f70b9e27b42078729068a3bcc1a68317063219c4063816b106a125c2c38ae884e3173c13882530672173c40f800f163241c44fd88db228527ee40f8f2d20e1236e58681f70b9e236c5b189fb0cdd09c658681f70736094c19c8a311dee269451a8c03131e1fac8888270946b07dc1cd8ef3191e3bf4138cb1904e22c6a518cb0d07ee103c58d82711632323c5a98d00945b1b6c259883909be083402648398db612cc81292091df1174607088c51725118e27185d10b61055e41b8637036a070460f87a10ffa0c0423141299c6e267c480880708820ba42078a0d09a622242a885b3142a3a3418c813e802b15240a3400f82520ce441c8157001e0052514c1b70882321a512c43d0725288680c8edb0995287e32c865701ae46a21b2cc471079028e05183648fbb1c4c7fb87a0826306fc0818130802b005441c87dc943b00a4012857486630cc424f4a199a8e2a1a50ac0a502be04fa0a0c141111213e2508c4eb09c60a1c2544a0da0320ba427c46e7846e1b9a3f9c7f3037523863538250907f1aac33847f38892226a0cfc313033e2d7a2f8cc270461019678e806485e731b44708c8284930bcc124424b83b2092a2abc651091619f2195c32b1969130e45b84f88197032c06884a8884f2ccc7cd89a50b5e23420bfc5f1107d048e4c7898d1bee1d043ce40998fe617dc0bf82d100da18dc31681a50a3e15f42ab809920ee18b40d2817f00da03940918427146e229c2618da09413173c2c7c0c7069508c62598ccd0f6a08c21b3c58f06cd0e861d081f7177e3b82502c7b50b01280e09581710189280622188c893e7132426e49df881e0d3477980c70ce2125c6ae49c580960ecc832806d09be12944e282371f0e2f6a4e2c27f058e0a024ddc6b715e9265e1d98d789313166c5794987903e2c1c7158825161220cc585445d8dd211724bdc6cf0ede02548404971a25248b24aac129107200544aa496589a622a41174963837e03fc095495d8a620942497c7490ff92196144828710c90cc602d891080330cc400c46cd86561b3248ec3271821245e1dc90a08fb703943ed9013020d0e2e3dc838a8c0303941dc820f0c010dce06f83730189243603391b1058e2e4a481c6dd075a2e5a47fc45b1ce123ae279847091d3037c3dd48e78db6392a24ec49d157523760718184918b194432980d691671f1c8d34145841e0eb40a28f70915f2a142cf8af6915b3b5c541480d9ed6350a3e9c5110f811f2e15b87c182da17f23dfd0491b490f0e1f887e884df04b4095826f07851ef65928c7516211b9e1508d728dcb04bc467441d8e4a1c8c12843bb8026302c17a909483cf00b405e8250833f3294471410f8ae6134a031cd5f15d101466068af6802b018c00a8989033e1ef402283bb00a2277421e827115de098c0878aaa80a3018c3e581e700a21ef402280630f823c0c4f283bb002a26240cf8b0904c6043c557426387120ad4472835e83cf067c3de8045087a09c400a81e7083a430a0f3c7bd0f7e174c131875310721b9420e81e684c7011441189c30e3620e413144a98ad609421ddc0150f7e2ba41dd841d15090eee3df859d15ed0e36265825083db06d423a4015901a0054087c1290dce0eec81d4015883a09c43de819f008a1efc00a89ed16362bdc5598021150900560f685cf021e09c40cf87bd008a1efc00a863b197227a45898021150500563e081ed204a173c3de8063033e01143df827110720e345578ab9002a18241868ff90e362e9a1c6c43d06260e340798f3d1516208c040438d887a33b4254410f84e21ef40cf804515fa2ab453f838d1d2e10f43478ced081e043c04f41ed8f7a018c0cf80450f821efc3d8857d0b02125c06382710d1e07b4763860913ca005c557468f93c22bf400b8aac83db10f413881ed0952208c4038d05136626c45578ab313a232e4558894f11ca2fc45e7854b005a166402788a50d1e107486a83688d1f1a3c800867089532c6c5898b09157218ec2a58313118a31c20f6c27101e607b4411841d151507b607987cb0fa610f41388807136607b400b841d14ed07b658d8b1316122ae431d854b114502663d89025095201b2006c00d0131013e02781ec90ef013c59d4875809e3c4a437c00d009e421a436c00d009e239a435c04f13e521a6006804f1eb9219e006804f14952196027800d189514c6027800d0a612186027800d10c1218e006804f1691217e027800d1d610e4e006804f07252176027800d1aed2136006804f17c92126006804f12390fee02783fa8933013c0068498908f013c6e84845809e00347224843809e00348ea4841801a013c4bd483b809e00344c34223801a013c1114835801a013c7524017801a013c00b482d809e003446e4021809e003401044f3801a013c27947e1809e31723ecc04f16d11f360278d0a8f3b013c85b4781801a31f239cc00d009e31e2387c04f1bf90ab6027800d05590d7e006804f06bd1b66006804f1fe11b56006804f132d1646006804f0b211b4e027800d18c51b1e006804f1ba90ad6027800d05691aae0068f0c8d4f00340278f4a8d3700340278fda8d1700340278dc28aa300342a84689801a3c82049c00d009e024a340c04f1dcd136e02784da8ccf00347004629801a38f22ffc04f001a376a2fec04f1cad17c600688468bdb0034422457f809e))) (q (ReplayFast.packedGroup 6 0x2c1c35e86b715320ed458143eb92aa2c1c4128be7046101d629e854f118601d454c8955160e0e9c41287530c0a200c65789b30d7a0bce427880e80eb2554583882500ea1d4c30282f315aa200c3fb89b910aa0fac5848a4b07fe2d0c237871b08070c045d343eb85e62b544aa8b07104a05043bf8aae85e7255458388250ea618141798ac31e0620244d9884f08060fac302875312aa2c1c41288091366213c59c876716050fae03a82f3158618143a98955160e209478188091366213c20186b5137221544d88967179e236429e8b0507d63cc45848b3b16023ef463b863d0e0646f41fb82851e4d2cee4aa8b070d0e0e5441289e50cc219341c98aaf17020ca48b14393881e0e4c189911a88072554583882521f50fae4aa8b07104a1ffc581878705e20bdc87d8955160e20943a986b716023cc45d38b090e36309c4e18b7d0b9e2abc31b817107d50bce4aa8b07104a1ffc3a98605065e292c4018caf1366213c1798b3b1c7e100a59dc23f0f8e3ee48de42f396722c0c3e382f2967325545838b2b8d6e203e1188b0080eb203c585881f0ea618144aa8b0713ca200c4d989b1109e2f3c4b388371612292c5cd8b2b16021adc0168b030ece01d458283c30fd62bcc5c4850d0b361f02595c81f0461153e17e91c28927153c484411b8236124a461c8c3161529f6189844c94f3066c1728f52842f1b6c3cd4071853e0a64038801309ea3cfc10b4a718b3e2a02536c955160e1aec35e8b030a422c02534c727077d29963bf8b0894c3111c44d4a5d81ca2eca525ca4b124e29545724a59820e2f641814a5592aa2c1c1d3839507522a645618a81064e0d22528c63b1eae2182525c955160e0e7c55749438dd22712493c95513122c1a385c6e3041e096c7a1870a846325545838af304622a641d3859b0fa22b9435d8521160508c64aa8b0715e6166c2cf892715ca2a043a38230924f25545838af30b362b948129208918f3e4418e83628efb095c3e0468987721b8c8ce46158dc6452a179c53d047e1df4717838482830fe41e58955160e0e7c1798b0b0fee0b5c6648d9f17da0504238846f00620b742248943118e1a2430a48c792aa2c1c1798b0b07961fdc16b8cc907f20e7c6cf8bed028211bc16e847100621f44463886911be1aec2cd8b0116061484572414187f20c5447e88fb11b223bc1a383d3220e0b8c0ca80a502be0502463c955160e0bcc58583cb0fee0b5c5f68d9f19920fe41cf8031118e23ec237853105ba225c4608869060e167c02a81ba918f0fe418a8c0311de0d1c1e99107022e0b8c27942d787f20c541cf89b3136226e446c884f11de215463583470fa20f4c88384711ec611bc130816305ae062446342f387962554583839f05e620c48ef8af30d121f4435a8a510616025454c86bb16050bce17981b519c50bce1fc83cb12aa2c1c1cf8a550fa21ad41798a4b161202c447d84770602294457942f392aa2c1c1cf8a550fa21ad41e58339158631b467982f311fa23ec06380ef11b223940588c6b1a322c240f5821d04b220a466c8a9916061adc58087430d0a32348e884a70f6a1edc329917d0616249c0624a558796263c4cc80b110aa2c246368a4b158529464aa8b070b3e20c45408c4f0f461ddc8ef8ffd002529362cd8ae48d1329345288955160e0e7c56a831507f2263c6018347133221544c68bb711de2c2c3fb861308de11c488381630d12029472c4a5195aa263c0588b09106e18144c6874112aa2c1c1cf8a4b19b23c945618b03160a320c32185931959293656a898f01622c244aa8b07073e0c541fc8c03068e31ac4cc8855131a1d045db89e51b3e2c2c41b8f2510662c1456191a31a32320c6368c7b038e03dc0b18e550bdb17b444d4833905220ca525c7c516ee2dd447f497f8db61a12370c955160e1f4487d839f07522b0c5578a81065e0d244c48ae484df0cd46ca40b78ede193436487c30a42427c35491571f1a08e426381ad034602dc3dc80b90dc225fc84b826e8dc3193437040b78f861b2432686a9098e02dc19686e18e161b845c040b78f86455c7c681a3035a1b2432686a9213e14844bf87c3212e131c11c864d0f7602dc137497f9b9a3632290c6c90c9a25fc2904a49a37a40224bfc97f09664384812858692ff25fc364864d184212cc61380e31df10dde1bb8fc0948b20f455641af835e3982520c6cf0ece19547bb8d830e260a8451fc1070afa160425780dd00d90c0e083830284fb012c13e918d0472004c51ec0d912c5259631d8c1905ce25924e7c5d7139d28e63e19008831f031c2c34129993e30742078c23031e0d343d583170b6616c4659815f0a5604a251bc3271da500de3d688d311a223d448289a507a616c43f78285006d15fe468857e946b38145074a318e86381c362821123c927ee576854513010cc63f587ef214e00bc8df4001800e000419849cf927226944e748db974a15423fdc64d0c8a1d9c3a7458f874e1aec11387d1168a337a138c41321e5096e46290a2801f096c0078b1884b7094c58683390b9e4124138871b04b6300c4c79111103e209483887fd163a0fdc01788330d6647e47928ac71a02394a12dc253209209c438d8b0d03ee0e6c19c85cf228627ec77088db131e2c6c4a6858f15d220dc3fe83f71de6096a2c7c7fb07ee3bcc1a6858f0ce1236e1cd8ee1131e) (q (ReplayFast.packedGroup 6 0x17d481287ed17ba1cdc1fb8ad506520a646c181a90e2a196c045414192aa00ec2ac8b091c560a5431781b508e20ffc56a92071b51046e0888b0b007615641188b08822300ec2ac8b0912aa38ac58388310c5a119431a85cf02221ddc3ba87690026068c0df917d1502486c1f38b010d6e3692088c03b106218d40da85cf12aa38ac40d84310346027c0e183ff081e2b54557832901ca2f1c81a87a08133041c7ca8a3e80ef01d45818ae512aa261c03b8b010db612cc26f809914da2a64904804b204a28b43a38e4a81331b6c2598595160a190c26a84b90076292c4aa8b070fa226544ad8695190a1d4c58588310dc2085c165846480ef00ec57285591612292c4aa8b07130e0d7403a8b0313ca1adc31d87d1131e26544c68999179e256c5db885500ee02643f58bd30e521c9c2e785fd0c5a17040b3827110620b6c5858f5708821fdc21b84d300fe243c4648f97022207dc12a8aaf1f020a5440085488223300c5e7894d13be19c40238007001221cc240409992aa261c01d8ae50ab22c24583807516061adc31d807714961f444c7894d06ba27941fb83ff082610442078ad5155e1df46d2871b0e4e094402d8911013219c40238007001222442404099865e304454086ed12aa2c1c01d85591612261c52586b70fa2266442a898d176e26544ad898f0c7627940f583531de20d6454c804d01ce026426f84d708aa12e45858c1b0d320b9c7ab8255108211045bf4099894a12bc266811a80ef25545838a4b0fa2263c5e7894d0cc2279458283c3146631d412b87ca80eb2b944aa8b070a422bcc03a86cf1eee037c03b859f1502042c1d9906a80ef00ec57285591612292c3678f7712aa01d44c387c70a422c045838a9902ae29b47708b0b131e25345e7802d00ee1d9c32a8ed9048a041c04c871b143502664aa8b0714963b844c78bcf16662cbc56a407792aa2c1c58089e5160a01dc1e18c750fa6363a03ac6cf01322b9401d85591eee2c240888075161620c43b7879b08ca0b2c3d1411192aa00ec5728559161238ac2188b0715860e542908b011532055c7708b0b0706263419b8bb703022e2c38d83f10ea6290432a8d83204902664aa8b0715860e54572852116022bcc34389e501322a645368141161238ac770898f132a26344cc884f179e22c45db874110aa3ddc0ab8b0b1e0621bc6978805005a17045f68aaf0ea60cb40c0871b0e4e1c743cf84470da60c0444d8e291d4611d40dd8111044506064aa8b0715322b0c1ca8b091c563b8442789e5161621bc557898f179e00b4781894d15ca29b426c87eb0f820fdc288901d20a9055e418897a828300ec2ac4099807602642ac8b08813301d458588310ede3444916407595863c0c03a8955160e2bcc4f2859f0b1a2a040858aaf227221ba03ac5211602255471587e3160e0e5457989e51852153c4d88bcf0b3e2a040858aaf062621743348b7c80772554583860500762bcc04c8b0b19ee20940a0815716061b3c0c08b0100ea166c2cf8f7b15ca2a0454c810b1afa012c557853923ba137c207921d128a38947818cd100ee44aa03ac60500ea0264585814102ae2c0c0c086cf12aa2c1c4128cf70076263c4c68bb71b3e30a456a8ac3065e1f1c4938ae51eee079c29c91dd0026264c1c2837f243a06ac1da810706e50ed606c80870791079e3e38b010d9e255458383b51c12368c58280771df506064aa8b0715e6148452641578282255458380991616209467b8af3007601d43028181046226345db8d9f1a5a351c6168ad505d22c14197815704a644740f38b010db61cc43cf41e792aa2c1c302814101322c2c4128231131a2edc6168af31a5a060417481570d76367c56a80750076351c5828b4b0996200c4c78c03179e253452589e5127600b40f3884115ca104c3f685cf052a2abc179c1f713bd0a560838f95060508c65258955160e20945958b9a8303292c3f18955160e20945618f031852153c4d986b705e5055e250894100fe23240ab8aaf153225545838af3075a11745384157953205045258955160e0264585882515e61814207859b15ca055c58082310c2a26345828bb71a8d055e41286b70fa22f4c4c78999179e24ec42a802d0bbe0c1c13841419612255458380991616209457980750c0a166c2cf8ae515023cc475f8ad51b3e05044dc8aaf10aa29540ab409983022b0c22d8aaf0626255458383951062477c579803b00ea488c04a8a991606089c35d8099132a26344ad87411a323e4c56a83c122522c143218295119d02664aa8b0723be20c404a8b0324462a6435d818115860e54579803b00ea1f44413859b16122b946a5809888b72554583818115860e5441891df007601d43bf8b091c56116c1f582310fa22c0435b80951605116e4938ae50c3e477c56a8329078220c40eb80971ed632721f5c99910aa26343a0898f11de10cc1f541819062477c03a8f468133290c359809903010fae18d83ff1a3236dc1e9821d226500ee1f582ef086201d44aa8b070076204422d845715862b5418d88091602488c04a87a115322c0c38d912f1336209c5328aae90130bbc370c6db0f4500ee1f580910075153e4aa8b0716122f9c5cd43eb836210c403a860512aa2c1c8ef8a5b1a462c2c2338539104a0fac58083b50a9e268454c454f92aa2c1c58588250c0a2f9c37043b592aa) (ReplayFast.packedGroup 6 0xcc23e9c9551ca11f264aa8a348f7b25544fd479792aa45fa3bcc9550f791b964aa86e4825f2554097476992aa21da044c9550111014e4aa80528e33255473e470992aa39ea355c955222901064aa80408d2f25548c0465f92aa456a314c9550cbd187e4aa8a0e8c0f2554384401f92aa007a2c7c9551989146e4aa8b708a33255486f44ff92aa443a27ac9551ee5115e4aa905481d32554074442792aa429a1f5c9551f6d0f764aa8f1e8793255480d43c792aa0f1a1e2c95507910ef64aa8aa085eb25544fa429392aa2c7a13cc955078909ce4aa8aca849f2554592421992aa2bea10ac95515d907364aa8ab6834b2554544419592aa1f220c5c955163105e64aa8b10824716c42db81951fe9025e8249110810725545928adf16264654551407792aa086201bc54b1fa100be3b487d3042a20c490f80370c3e2f5403b922d005e00ec04b808315be2bf45668b130a960e5431d83bd24462a8a041c097104e020a04bc9550ed21f4c10a8831243e00dc30f8bd500ee48b4017803b15f62c442a5863b2446062a041c9550ed21f4c10a8831243e00dc30f8bd500ee205c3d986ed01062b1456086b7012e263c2cd87d121c62afc8bf834903c5025e10a8769243e00dc30f8abd0fa620c440b87b10f5e48b40178bcf039a2f745998aa70b9e215c84e89371afe0a4c3c6806c810720c491682d5005e00ec3ff83950106263c4ca83eb129a2f3c4ad89d915ae18ec35b92231526089c64d8e671a4214bc3b2804f12f1020e1ca918f21f60c2c35a87a280ef2554418922d16322c6c5638ad920e20e541f59223231d00de4aa812308621da441882150fa600bc01b83c106ae11643d787b116322c6c5638af720e2360c03b8097131e020c5e783130fd22acc2e790b1126e22ba04bc95515ee2c642cd80972341020e4aa8b19072a2c6c4c7898d179e1d0459e87e916c22acc2e78e23216101de4aa802f0076048c3b48831006e0d5c57b854b07821ebc6c1903f163241c43e98b0d042a2b1c58d89ed08ae1c6c394872704621c4c38887a10fba1e6c1ee84ff09ea09e413986b5014201b43cb90fb02b62acc4c7825106261aac484403790620854723803723be1a5c009403792aa048c3b48831042a391c0bc8ad9158e0c6c58c90710fa62c3457b8b1b13da00bc01d82d5006e1814303860b102a13e43d790dd0e3645cc213813d0c5100de4aa81230ed220c410a8e4702f22c64563839515b22c6c1ff802f00762bdc2a5831b20e227b421881a50c721f7c3d688cf006e153c04188fb11ea267c2ec85d700ed06964aa82f5005e00ec091876915ee152c58c90711636437438c871b09c2474c45785cf102105e60178655049e06c48ef8c0b05ea1de489e84910a35048e4aa82150fa600bc01d8687024640fc0bc8acb025e2bec56e8b110a9618ec484818b11c631ec4008a8882f31da43e982151062048c81f8f2502f21ad435b879b0f462c4c56b8ac50e360c044138395137d05e63b487d3042a20c42188123207e3c94017803b034a276456f8ad3157a2b5c413854b072a18ec87d85c1131e26544c68bcf1212256c18e831f02f21fa43f8871b0e4e09443cd856b0dd212f454983610b1d05e6091903f034a20c45698f250fa608540bc41a5842a20c42188123207e3c940d28afd158243944138519225e173c54b862d2446477a0d2c7d3042a20c42188123207e3c94017803b0a9620240bcc5cf1022255404e802f0076152c21888310c6e18b45fd81a520ee477c0bc922316da0f1c38d88ad1036263c3fb894d14c60d6a40dc687231e209c87f4811906218dc31681c123be35ac5b648098d0e202418d8687072a203c589863b077a020c55188011515203e4138d8490132b3469f882717a60abc04e88018dd2461228ccafd104e0e546c24265826e094203bc3ff08e239a403b409d92aa355c04e8aca824720c430e862d0ed20854418861d1e8220543d78d831e624094132851880a3263c34383130246014448445198ed200bc30185191b4d1fde4c68741131e30c46e38d7a8fa720c43b49016842b20c410a47cb92aa2c9458f8b1116e228ea3c8cd01231e263c4b38703153e2c3c6478ab48efb25545928b1f16b22c42370c9551b191ace3e283c08c43125c7c440718e2601c4388461f906225c41e0451d92aa1e421f0c29f08a20f820bec04b0dd200bc8ef86350c5a137c0be851d1286180a30ac76f0d41177e4aa89f515ba2c7c09e813706e5156611f87c702b2193490c454f8636216229bc02f0075136638188650e01135e3db8a1e898704ec1eb42a583b60a92254c4c30519124e209890706e616c2240c1f106e509be32e826e88b73dac3104455865e3b4a1f3cedb14190ed618a813b11a23e8a1c1c025004e0d320a8c15115b901160228b2686e713ac27184a885b730e438b8713035214dc21c42a3873e359212ac731054508c632e8fa08447136c18c849283cf144c3874181845e073c0048c6e8147029c0514049875e0c9c0248f5919ad050636d879e80cb194c32687af118a3e1c1d7806482370c642b94111889a1b4a045c7531ab101de5308e54807725545838989007501d61d787da80772b9401d8955160e279403a8b0300ee2b0c1ca8559161238ac0888b0b1e06046c4c7898d1332213c5e78bb710aa20ec4e48b8b155e2c143a981410b9e)))) (q (q (ReplayFast.packedGroup 6 0x1dfc6208a3b0d0a1ed43db8651049e125c1ff89e50a6e20c468b85d30a8a15fc37288d10c0a2484478917d102a15d41ea884b13e52796149818b0c8610cc02283dd13ca271a10fc20f077a0824108812f02a228fc10a82930e36292c3628a31049e087c19683ff146a156c2e98ff3103e20c421286ef0e11292e13984330316187c321900f11ca15144d985370efe01141ee89c6946b083c1c88209042209cc0a88433025e28fc10a829305ea1934518824f0e4a1c8c1ff821f02ae34ec02283dd00da056c06d83bf113208642a18a4b01de03cc72a80c5013e174c0a5421f849e1c6c4c28391077a09cc21982f508f212ac51a806d04321f0c0ad8543008a0f7420e8a4b01ee03e42b586a7043e325a525cc830a9e239437789b3167d292624b898483fb07f445087cc948733fc29f4a418c12086251fc71b0e8e354c32f4a358c9a1b14720867c8ee70cdc00991351d6e28d2365c6cb0ee62272114c30d236106063218c811a9222fc11481809477194c68a44a985c212a2256c651095a19f251cc591138d28d60aa83f4945b0c4c0a886b304e51cbe02d872e943f13842e24a0f920249024fdd1cf1a860a924fac08d054a01ba4f9c0c71799279630389b293bf150c10c49a1825e3faa099c9a1026615f24d0c5c5227600ea099ccfb19fe04cc2e3499b8a96086228cc1cd070e14641cd87f7077916d61e983db07f6266a1c6c75b0eba1bc42da813b026e0e324cdc13b09f1130e37984c30d4d2626483898909d616c24c4c90712123b2419086c691cf20c4916461590522f5226bc83117aa23fc38d88ac8167196432b8327075e3e1c82380b280bb45c4370401f803e073402e882715720e5e421815680bb007c3e183c1155220c43b781570d9e210c30a879b0f462ae43cb8aa70e360c044df401f805e0734559839715621adc29b8ab5003e017455c84d7104e0fc43e88da5131e173c2e9894d15560f046cb87b11da101761cb8cb9156620a4798883315522a9c473900f151e1ba468891df199618b46008d2700ba48a2473c5370a8215144c48aaa803f07343cb8833003d15661b985b889af2ad40e68ab30d6e2ae400f882722ba334c63a439795660734017839709ae007c2ac8747155520e632182d921591d1e3a385f197d217c23a3ca2d10721d1c4734559957245740e68827155200bc55a86430a6e174c212880f18621aec54785a102fa29da26bc831155200bc55a86430a6e20cc3a18cbb23c62a9c6a982c9155615148078ba7151d0e5e79883970e36135c2ac8aaa912b241c65e8981063e0dcc091455987821ebc66644d79c1e07321cbc02f1566073400f84d70d762a3c70883970781135e0e68ab9104e14dc6d285cf0ba62aac1e087b1165910962a28cbf1edd0e460f1827307220ef21b7cc0b149106b618a91048167193426b40738d9e0c9c13e87c707020df4821836f035a193432b80b3002632541aa8451194601cc3a4837884fb1f1c32c8245243101ce1d691c10ab2328c815806d0ea2109403941ffa08213240258f77061a09f416781ff0f3e03644b191bc908f07042f4862e8ff727142f1894680070c5c00141238f56048a312c6c50ff50abe41382ae899b196c266426d80ce09b20cec1b70339109e411899a86eb109c8b54071846201c21b7c36f06e9019632880648c07019c44a45a58b4a18922e5c5a50c05006e2d2801a8abf16942af45058b4a1412284c5a50a1100ee2e5803a8b8b171401d45c78b8e00ea0aac1550075052e0a5803a89fb13f401d45eb8bd600ea2f7c5ef007505360a6803a82a7054c01d44f789ee00ea30dc61b0075185e30b803a8bd317a401d45e78bce00ea2f2c5e50075178e2f1803a8a03140401d45038a0600ea27dc4fb0075156e2ad803a8aab155401d4263887a098a001c003108d0d865cc8360871f0e3c53e47fb8e621fea421c831218d182e014884284db09b4022419d8c1606723c6c0690f19266e1ce8bc2931320dc62d4987a34208520c6c82503190f268af824e823f0f2408f497b8f9e31ca4b8cbeb05e9118e36e919a86ef1514231437586ea0dda065c0250195051636d814492ab037c8c84941904a485a22ec3af08b912660148498908b009c4224835805220d23f0c0270fc1249e0359084918b3dfc14948c3a1de086242cd0d900891b9e413911880cb0cb403240b790b202da19ac3350dcd22be36789f28777194c1dd46d78dae30221c4c38914d510e61978438915b1dc491548778c9a2f5a364c6c922a908d6329823490e71f1c7f648658ee246ea42cc6d7168d215e3648b728e170ee438548518ede28e2420c8ad02f1206e457818a80c30184139473d857239ca13ac73d04e9205e3299094808300bc020411d8c9a0472408d071031520266ff824e8f9f36bc02245cd8b360bd211dc7c520b504c60258131047517268de87f6847708fc025823a8a7f172401d423b82b21b5c823823b1e2105c62e6803a803f007c1d48a771b821e5c0b8817d10a105c655687df1bea37043cb803b075229dc4138171157605f63749189106205f20b8cab51d2226cc4ac804b02e212e429f41718f9e321200fc3a914ee37043cb8387155a007c0258d7d149e185c299853b22ce30942e4862f02e227142cd8aaa8fef1b4411f87c7213e305c3db906a8fbf2ae41cf824e8ccf08ac333433192aa) (q (ReplayFast.packedGroup 6 0x107416989b1120e16cc09a8cb685a70ba4433421f8c12208c124821f0fd90996304840f1c6e092410fca0f133d012633082150432150c2e7811d05260bd43f18833106e179c69385fb0842011415581510c1210dc02481cd07f20c5410f829b06ee1bdc49e88f507a5012602486e081a7076c10a82190a86173c08e829305ea197c0bc87191066179c693871f0e420114304829b1e62054421b8989062a0c8c19089b110161bcc3ae875b071a24e449e892511ea034c1eb84c304c9034e2a183fd07f6100441a84f910f615d40ce80d28537234449c85b30b6204d43788fe9086210dc0a8832f1e0908d640b823507890a3647f8818849318244118cb283fb17942f4806c83bf137429d8a4e83b717dc3a3865e824b185c319411d83fa0474798865e823b09cc0928797023a14dc2c78293008a07f451f82150cc2124c0e6831305ea1c94391851b056a289400b88d91c4220bc0688738824b047429b858f052601140fe8a3f042a09cc17a871b065212ec32f824f07ba04942e785e50bd23dac03682111c2a0d641a9818b0fa6031c1c38f8505a6104c3d5841d0cce325a092ca3f042a277c38d81fd023a12ec32f832903b6049406383590656084425589fa83b70a4c38d81fd023a12ec12787250cbe14dc1ee83290b1e01141e58a3f042a09cc17a83f71ed6077c25889851e72148c0ed818b0fa6156c27b90f51f0a055418e85dd07ea171c20e8bef03c322d416a828c83bf3dac29b8045050a0f940ed8517007614fc3da855b0c36185c10481df0535076e14989850a46062c3e984e10c8640a44e341258e3607f408e84bb049e197c29b83dd0b1e0a4c0228a3f042a09cc17a81db0bba1f341dd828503c2261479c818b0fa6156c32190f5138e00344d8847912ce049438384e10075078614984bb0a6e0f741dd83290b1e09240928d43196e1ab45f78a42824b0ca41f4814d02aa054c3298209065625f40f0829b06a6049430b862e849314dc022827305ea11e4328848d091612240068c3f007643d4124815303161b1490043bb865214dc2c7804504e60bd41f6806f07e61ab41dd815508f2003487a818b0d8a26142448e1683b71c6c0fe811d0976197c194853705a6076c1f6806f07e61ab41dd84ab829a055403684f70956148a0edc2d30e3607f408e84bb0cbe0ca414286f51c2a26140ed89fb029a47ac0aa46f5823a14dc1ee824f0b1e0a4c0228a3f042a09cc17a86f485a71c6c0fe811d0976093c29b83dd0cbe0ca42c78293008a28fc10a827305ea0d9c10882d31c2a0a1437ac18b0fa6190c87a89c71f0a0c7418f89b31362104c4928967083a15d438389190ad6139c79944bb8bce30aa08ec1fd023a124e798824e86cf0afc18481a8823b04741b38045147e08542e9829307e21f8c2a281fd07960bd438d858f07ba0e4424987d30de2261424b84bb083a02f420989a5013e24940b1857489771d7435388670c1e47b2249c7e307ba163c02285d30e4a151413982f50e36124c7c288050316104c4d989b1130a107449288e5120e32f424b88870aea028c1b98f44823b047410c4493808a1c943f1827305ea163c1ee8f85100a104c4d8841d110e225208ec3f10dba0d9c0228a3f042a174c14987250fc6151413982f50e36182437c811d0316190c25d81cd187e28ec328858f07ba02847f48fc71f0a0c7424989b08977151417a8262823b011430482150ba61514139871b023a073418984bb0b621bd42c78fe8897708542e987230e4a151438d8939124a3884468864b019612ea37cc367008a28fc10a85d307e2151414982730e361f4c37786f1023a16c40e688a312710d9e1f8871b10620d9c3a9821686cf07f41e087af106228fc1f8827305261c6c1b38313039a31041398313039a1c6c34ec6db1d023fca1b3c3570316190c1e08219042a151413987bd119e238c4ab88d50df2073462083bd0722089c1b3869c8df30f043d782731bda3ec2342c59d034912ee10a8a490ae91246052857485731244741421f8a8a1cbc2ea8137043e23c449c83db0df216da10fc5451c42234432586f70dea1b1c47941fd843e1e5c0e6827302a210cc51f821505260ae432f824f0cc202c447d89b1097614dc2a280b111c61c9433083f904e610cc17a8edd043a21440c5861f0c8608ac65681ad11aa03440fe8fb08977093c13982f5008a0f7415a89c711b20e4a15cc71b106e0ae416fc5e70fe90ae60a8821f039a0fe43cb8273086604bc51f821505260bd438d854510960b7c0c586430f7a1b941da81ad11a2153c8e6895711aa031c06888f101de08b41158cab09fe0f4c0f582b9026a1bcc342871f0cd2032c12886950976132a342c1790dba28ec33f87b50f6e194406242df9096094c51f82150a8a054410f81cd07f21e5c1398433025e0a4c17a8687108601144f28dcb195a23448e689b111aa23c465583d305720b7c38f868493cb054410f81cd07f209cc219812f05261c6437b8e0707a607ac8d988f0909728fc10a854502a2087c0e683f904e610cc0978293077a212c490818b1c0e07ac65588d511da340c65649218c86403a425c3bd042a15140a883f904e605e438c8e52843f087c3bf865e8d0b0f541e9813b026e1bcc144825110161834265421f84e60544219812f147e085414982f50e36087c70a818b1496190c1de86dd187e) (ReplayFast.packedGroup 6 0x10742b58cdb097a2fe412e825f08dd05160228219049e0bd438d8747042a150c0a281510e1210dc13585dd21ea12f420e8323064215aa0a2c6dd0432051428d82650b8a28ec2ab824684d71b7466489b3136225640588bf9039a087477f8f1d188228ec8304267808618b2132c5d30491091e0aa85c684271f1440c86a10eea23fa0a0cc3f0d390126024865e8243010c38d8ecb0cbe048438d87b51cca1c6c08e8043040e0a4c765824f0e4a1c8c1098091041a050402287d30a82062c1528247020e156c10a85d30432099438482490c123a440e683f71362473c4838ca8848f07ac1068045038a080c10483bd039a146c1cd824704971d1c10a42478a4a190c17a81b111b225641a68695019612f410c42138a4a024410681411d96093c02287d305261ed40c582f50d6a19fc33e81eb054a123410980bf22de28ec104830f039a1e7c29e87471a76085403681b111b2330c4a381a484271ed435a867f0122083402287b90f62084c12581d9043209ac61f81070ab60dfc0e68215043f10c472f42138f6a1ad433e848d0cfe083402287b90f620e141c08431209620144d88bcf04261d1c69d8215043e157c8b782090c2e01b442383c4843f1ee42ad80c319323dba109c7b5187e080c0e681070ab63d7c10a4141903e1fd41ee4121840e047410680450fa61c6c109881f106e093c09080130f0e087c36d8140846b06843174141849e083402287b90f621ed433f82a5028205444fa90b3059a091c13341418f6a33244d880b10282073210fc20d008a1ed42188629100a05444d880b1039a1b6c0a0cc3f1d02479a090c12105de0bf40a041218f721ec43da86db0cfa123410f879f05d60bb41c2837d017e08d40908a4e843f1ee43d882f705f60e141be80bf046a04840ef4213840e047438d82130db6262c10b4213841a1e1c10b420d8f6220c45a891b511fe483a103c2930092197c127864d0d8a0bfc1098e81041a081c28d82910a82041c2ad82150432174c10f815700890a46024865f0e360474148864d07762612148c0490cbe0bfc32686c50e360474184808f049e1f1c8d7876f008a0afc10a829b0522186a14dc71b023a010c024865f0d8a0bfc326830904263a0410687c7235e1dbc127829b011a0a941ee808f130a33fc15f8215077a07341cd81eb087217148ff8150857f19343e384ad11d1084e024865f0e8e1c6c024865f023a193436282ff06120e343b780450f8e010c10987b907ae1a940d082bf04ee18ba1ebc2150e360474024865f0c9a1b1417f8309011e093c64582910ab5084e38d811d0092197c32686c505fe26143e383bb14a61abc649821287771f1c24488e8871b19343628309011a27fc8f34309a37a27fc43991e90f3d0bfe02490d30cbd0a4614882188537012432f871b0536385215fc7c70d4a06bc1c2429b8092197c08e81db023a012432f8219059a1d1c10a824f011e023415282671926082426b855b008a0a462e982fe84cf023c214842f065e18a48fe4247869e0dfa0edc6c50c9a01ae3e3843480931c6c76580438e3601240218837115a010c2f385f7042a349c149806b008a173c0c587d31482190c15582f500ce03b6798815080cf151421b880b1362241c1bb89888087012408e871b0cbe010c04887710c9a1b14459879f121a0c3a021c06b0cbe0114024811d0fa6076c31582930316190c03580450fa6093c391872507ba197c02485250b9e047417a871b0e8e1b6c10a870903620cbc49280670bca07f412381cd0a361a5c7c28431088203b4021843f1ea6265c34240438a4a024417a871b077a010c88e8f5309961e7c2a1841d0a76034467c84d4848f173c108841904ce02ec10c8497018e150c2ba40678b9e1c2410a86db0a4a0244033854511a2091c0a2830f0f3e14ec26e84d5009a12c4146c3af1bad091e127804517c20f740e6851b1c6e0c6418b86971f0a269c307843f12d612a43b484eb0e0d076e12783dd008a02442e7871b0e8e1c2419782190db6085c3d2853b03b6019c1248ff3028a146a0edc6db0b9e07f491482bf0592447426a83f30862129c0aa8f850ca63a0428d41b1934a26cc51c406b8092047438d883110661dd410b865e8093076c024405d8d8a42e470a404980d6047414687c7009220cc8ef876f0cbe091c804404985260474035860505220a343e382150432150c2e780450b4a06c417f8d2700921c6414d8f3102a20c5402e81cc85ff0a4c10a811d071a093a148c5cf05210a3603586270c0a173c08e828d052314dc2f381fd05fe0112146c2930316190c10a82190a86181417a871b01a601142d287d31c7e1e6c36d865f02f21c7c3908f3102a210dc4c48fe681a7047438d883323be197c3bb821680d70474069804510621f14146406780d6019c2e540d383b6034c024824f043208542e7811d06ba0a4c411838d0bca07f41488e370fda2f740e683f71ef20544108862901760d4c6c08f0485230474149824f071a0bfc30886130ffe150c4d2899f124a0a440a887090dde1f4c656864d0d8a3a040e642918a860bd438d832f0c523c140a9801305aa0a442658439083a0b347b581cd01a215d424b897e85ff093c41187ff1fbe054419786291e0a054c0098291061210e41fb86970ea61f4c12382fe871b208c2a182f50c123f7c0a8862904ca073410f83f70826))) (q (ReplayFast.packedGroup 6 0x1a1c3b386550e260a140f6829d05e2263c601821700822c545708abb13b62a92178c8370fa2150435a8460842f263c4c6899911de2edc3a0885519de2fb46188797042e113c24682dd089a11bc55383f91579085e5688bc5155507b632a87670e6620dc6678d831a4e1ff468791c90da21f720a3c3fb21d220940f683fb028e43a20f6c77f0f2d051e1bf81471e620a743a188370db6085c3d287531c7e0c041788cef002626e429e885503da332a1bfc14700bb0fec3a188370dc2085c02e91bd1a4e11b20a3c14707f62094874414787f643a441b83fb0efe1e5c1bf8527131a051c5db85e71e623b7c2e141478f2e26345db814707fa182430689e115c62b0457b8545087a0142293c527130d0dfe1fd877f1e620a74618859d0a8e0dfc2e5859b0102177e575863d15cd172e4618af48b57361c2e345478bce20dc3fc87f50a8e307a2cec3fb0a831b3c41b86e10a82012c82091bd09be131c3cd8749096d0dfe4c7898d11de2edc1bf8d908aaf20dc2f387f90fea307c0bd81250c66186c6244553900a10f47e145418d9e1b840259041037e137c2638c530c6d14b60a9861b0b8d149e3e885178b3626ec8ba45018da214021bfcbb706fe0ff2280c5e705fe1ec4133855a89fb0e5456744f789d61da226bc4b109ad13b630685270b610ace23a82b308e113a672a847489cf125c7aa44d989b613e4057891b1cf1135e27d852289870e5468c43338666004a25fc61b0025113e25f8395089d12fe6968ac0889f166c872844e8977003426942478ab6091a255c7c3207e1e0c453449f886e0fe418a83451b8a23541808bb71e6a1e7a08dc317023512767eb8b1c85b30b640bf44938d161d6c380448d80fe373a245c4fb00760a4614881530ed911e63688239021110d61ea857c86ff18245698e2707f210dc65685af06fd10a65568609093910861d48b4e87f717dc1fd88370c6e070460f87f4825703bc0df812a883f04140408aac87fb3f8c52243fb8bee20dc6a28bfa87d30f542c243e594fe29ec8f78a8c87b729fc41e8a8c87af30d433a43bb8f720eec08343d5807633ec2e343c58f5616da08ec4fd02390eee1ac835504020f1a1c6cbbb0dbe0d6200cc7b1020e0e2c11b8018870b296403643819b3a2cf459442fb8dda000417a870114221c0a145c27313420542033c4371016019c4d8828712ce2522021c28b03161b3c37683810e320bec0a88d270e960aac2fb82150bce173c41b879b0ea60bd4021821887030a2c0c58d270e9617ec41b864d0d8a1f9217dcd270e9620dc20f428b8eaa190c2f385f7042a151469382ab0b9e1bb400082f50702234447889690e0225242758f3102a210dc033828b0c1e0bea1c0cd270e9620dc20f8d2702a20c5461d81cc86ff224c1ea8ad28613111c49f42ff8fea1fe416885c50b8e2de475a42fd8a021712034c01d1b522e3c034850485f7054414980010e060a2438082f509b213a42ef83fd1d3e1da217bc7050e061d6c276427b8dd209ea177c7b70cba196c5ef42ed89f61c5a175c8ef1bf2175c2a985ab080215cc14583da857f174c5c642a58066309a148c14d04d636a40aa426b8a06196c38842678cb23352101c203047209ba12fc5010c06274c0a241cf8caa1dec0e7424b8c0a171207cc7111b0613ec0364037806e086207bc0f901ee1da2103c04b0dc635e46dc8d60839f1404388414583fa156c090c501023b185c2e240d3829a00ea056c5e30aaa2cb203ecacd0d662b7a021c60900cd001603e86430a5a14a46428bf90e0e3c040e783ff086e08bc1d2825d08dd0006024824b0e36010c7658005008a0f740004005800a20c4069400184321c6c08e8043040e0124765824f0ac2001430282930e461c94330818b05ea1f4c15f8d4713622f3c05e87cd000224d41de86c3190a12e482086e0800308640c586db0cc20d7417a826b015a12e42ce8000815b05441298d47136626c45e780bd11b2150c6f087230e4a19841ae82f509aa1374258804d021a000425e828d039a146c1cd831701960c64422834c8003351c4d88bcf017a107443f89b317e2150c6f08599000202b422080fa800b081c149871b023a010c09080491d96062c1ae8267103e20c402287d3028a1d1c10a824f008a0ef4135815104321c8c39286610316190c17a871b0db6097c25c84bd097e13540d88497094e24943038291138e26c45e780bd0f9a21ec0028573063202840e6829b8ca626f2002c543038a001418b82470ba63f62148c151008a093c391872505ea10fc22085910996267c20e8bb705363a440e2824684bf0bd40c5824f0e4a1c8c10c8045057e150c3218bf9044a088412f81b10c0e000422082910549097e02282f5049e1c9439182bf17f208842a1861104be378405682a500010afe4ad8959136a272c0d842a5808a110421f8543049e1c9432182f50536107444884cb0ad6103c4e5861109ce26c4659856d11950a6e0228441049e177420980bd04921a5c4d3861112d617142548d9a8523150c3918725000e02b4053825f0362132c492890b083a127c2ee857484bf272c3088e8880031c8c39289c71e9e26cc4d889b9124a25645e7885517f202f412e825f044210747b6846f11221f9c05380010ae909ae10c818b0c860bd41ff8437199226cc4d889b912b22f3c42a8747042a181c05e83230642) (q (ReplayFast.packedGroup 6 0xa2600e8ae315de208457389dd0bbe0fc46478a9503da2afc207843d055a162489541ef803a166c707839f03de147457a8aff13c220841448a97238201843478313081e21bc2b78565184623443328bd28513208435e81f70c8e263c4a68bcf18064844776805f1e92484c1288835107d0a1e4378ac0845b1f1c3b386550d9e368c76c84c7048a037c2ad8ed283df1b84707801d0b36347c28e8af515fe389c38e8821191e2a5c59e89a5133e23945db81ed00c20c4c855838f087a0afc43441ed876604c20ccc01d16260fc459e41838572034a0bdc2fd0b8e054c00941658f660cdc2638c68819715146b6401d803a1dfc0658829197646dc3a181831e6234246604147827e16e2076c1f10689032e00e8833003a00bc00e877f003e03b413983130a6e0fec10a854502f2000414987190196062c467894b18ae0ef41fd86e11e62051c40040cb8efe1e5c1fd8215003a007c29b8615019610c40a883f904e60c4c2a282f50432153c0d6858d0ade15fa076c01d1066007401780ed1e621dfc6188d01003a007c1cf87ff07f638cc370890911c6051c4008cfd0b3632820a3c01d0c3a2dd2076c3970039032e41584ab0c2902a63e2861d23be23fc7e4406795d22afc0658b6b0e162a52014c9c91589009e0148025004e299c4e840518b9a2782021c58f100900761fd801d008a0854021814702f21184798877f039a054418a8437031618ec39988370432181c2a189b3007a0ef40f7837e80870fec00e8215008a20dc14980430152062c3e980511e62054476f806680a30fec10a805101d902a600e80450526010c1fd88370dc21b3c31b81bf038246f460f879a80cf15141498643086e000417a80671fd2202c2ea8321064626c44b382fa80a30a4c3e9804300021dfc0e683150316190c21b82190c0e150c47889691fd2441c3808605026a138429f401d87f643a4028801d015205942cd81470efe1ccc41b83fb104a05ec556839f05e105ee028801d01520594798837f104a1dfc376898f131a266460188ef176e215480c817b12823b6c27c88b703da459421b819883db20942144199862a0fe475e8c6a82f720948548ad915661b4c40282dd12ed0596230801c8153051c3bf86ed07f62aac412839f15ce059457480630d6e1f444c7898d1332300c4778bb710aa3cc45688437062a0fe46358dcb1b3e441c15880a882cb0fec0a38ae70efe2aac0f691c1232e2b420a3c733106e0592054c3d3068e07c405485af02be2e7a02ec49b106a15cc36385d510da3b2200ec01d07f643a200ec837003a1d0c16f805d1e6220940bd877f0a8a166c0a3889315ee41d457c417b904a007402e8f310e8620dc1fd8ad115d21d3421b904d136626e4427885501562a543bf8aab080625da055c3a70ad10076798801d01560fec412877f02f634042a28825028e26cc468859b112505ee5738ae915561d3435b839f0df641320bac45d0dc1051e2e1860915f22b4c8a68af6824b2bd440e8e90803b3cc43bf80ab07f62094065801d012e1b842cd904115ea2be45698af7097210dc35b8f4e803b20dc2f3877f028e26345db85c30c0a0bfc2ad8ecb1d82007460f817502f614fc0928506819720945688aab0e9a10dc16b904c815701443bf81991e6202ac1168dc1050e44dc21b80cb155108b6144822d050d0a261c3813108410a1e2a288250b362ab4713889315a60fe46e585a111a223ec4d888f112ee11c46648bed220e0b7427940ab87f62b4421b80aa845b10dc8b2421795ce2b445718a950d7a31fa0cccf31045a085c3bf85e7106e1fd4760871b07ee20947078fcb033218f49068a9e8333323c0cc422d8da2155a10bc8250efe20dc1fd8ae715a22aac21b83f905ae367c46f904d0c0a2a543a9850081972cd4412863d03321af40fb8ee1191e263c390871f129a300c90886710936032c30540fd870e10846e0904702061722055c82515ce2b8c41e89b3109e3dec2a08a9480a320dc02880450b1e02ac39980fd02cb1fd410b85e681fb09cc3bf81cd06261e5c39986ed07f6085441b817908c2062c31d8f3102a20fe43e483bd06fe151446887ad23f6153c0b283b511e226cc5e0822d09fe0f4c0f78cf5027a03f475d88b9110507be304880b0ea61ba43cd40ab80a2011441b82930086445c028829307f60854022871901561f4c7988219008620dc2a18edf051502ae02881790e320114149858f07f608543438f31043204bc0a882730a86242446787ad11a6238c46a88f5120a07bc3bf81cd0f2e0fe46388fa71c32276c88383d3105e02ac1448ee5111507be2a1812f02a20bd4304828b06ee1d6c3ae85b5050e1bfc0f785b90baa04ec47042178efe1ccc41b8f310c9e2ea43fa844f1a4a085c693422b904a2edc3a0811119de2fb480c89411f9a0d8c269822b0d261a4434688db06c1118639987670caa1c4c227c8371ba6123c39f4111904a2edc3a0901902210b0e31e8665118a2b6a0a3cd25125d014641b81470e661dfc0288f310c9e2ea43fa8d251a4e179c1618217859a471438b91990a0901461fd90e9104a051c3bf87970e6620dc1fd821705e23cc4874877f131e300c1fd87971862341c14e898d176e2fb41bf8429107a2b8c5608af70a8a01421bfc8370bce374a178d18f0fa21b8435a804b03be1e6a10bc1470efe1e5c39986ed07f6) (ReplayFast.packedGroup 6 0xb540018023155a281c082c5550da2012c0ff84df095e413a011c01d05aa008c5538abb1562274455c80031fc60bc417b8233136626c44dc88e517e22f3c483896710aa00b40278b33117623245548189020a1fa20c4c6d11eee0cdc32a87671b062ab42a586090b3e29dc0259041115e137c25c8069095e166408380d900da03bc5014105803a2ae42ec89d10bae10041288253156a041400686a70eba183c1598aad083e06242a5831f063a1562006c7030e023c04275800d1e350bde00e8ab100463f8c16a86d115762ae4001871b07e2198c3b38aad0102167c6188a770462333c02588af00263ddc51e42f195761f444c68bb707f90b5600e8ab1151e3b844c68bb7131e2f3c4a686bd00462a9c55d89d11572000c2b082f10aaa3f8c0168c29100a2fb42e086050ea60b546d287eb0b9e45742e3814d043e18e40828d6b00e10b563a980030aaa1d045db86870e360fc438e87270caa09444ba876305aa113461880f90bde05ea178cab1151e3b844c68bb7004608ce1fe8aba80472ac401186bd151e07b45134023803a2aec55889d115721f444c7898d129a2f3c4b3802d0046094c8e08ab5020a0fc41e18a3318ee095c0b682510fc2246400481cb0392233c17b85a90e09008e00e87d1132a22c44c78bcf129a263455d8ab113a22ae4001856105e236943f5915d0046155410f863907bd008e00e816d15722a3c01689d10bae013c1df88ab10b62edc1ae8687155a20f421f84690466167c01142f1803a2ae438d82f107e10bfe367874e85e31d9c32a82e58f8e09fe3678a1a843f05b43378257056e17f20bec71905ae233a098c01d21ed000e00e827f0f2e000c0bc8131031618ec10a81cd049e0bd410f851b07360e741de81a50dd205f402590410c0e200402283dd09be23c44d285251b72131429984250ef23bb471b8b7d18a614fc14985db0e3604d4148859109fd087e00e827f0f2e0e1c00181790262062c31d8215039a0c5419e833b02a20e6c1ce83bd034a1ba402590411002137c0ef8db9098a14cc24b916718a612dc316851f05e205f440f8045043e0b92178c01d049e19cc59b833085cb00740bc818b0c76093c3e5867113a62d8c0a289a71edd09fe098800302f209fc00e81cd005e0b5c000824f042a14dc2a2818b0c76146c65f833084ff04c40018179031618ec10a827f003a073412783dd0a360b941a38e8d11aa158c46742e58ade159465f8c9e85bf0d1c60e87ee84ff00740018131031605e413f86b9077a1ad40e6831304e60114127821f0dc2012c82083b31002137c0ef8db9098a459c62983dd0a360cc46e4862f05be26aa10fc01d03161ae41de86b5062609cc18a8151042a093c38d80010dc2012c82083b3043220040ef84c50a6608c48b387111f0e051410f8dd884ff00740e68045049e09fc24b82e50dc20f7477e83bd0dd2353a172c01d062e0c6410a856d0ae2093c394866b106a105c1a688d9134a38da13fc01d039a01140c5863b049e09fc442866c84ff00740e68215031618ec172831304e6093c39487270dc2146c13f8c450ce109fe00e8045031618ec12782f503d607dc1de86e9009641041d9827f100212e410e85250d32256436a42e5803a093c2b7834306823cac4d283dd0fd90b5e18a8a2c8483176c12040d1882e17740688e8c857f10540fc8f9c832f1d842424063990a32044e382e509b5000e00e82bf155604c403182f115ce2ba40018af115de00bc1f888310d6e0bfc2e7862d23be209c77e92231529000e00e86b715de27744108b9b131e2f3c601893b1dda065c3d582d704a22b8c2cf80030f01065e00e86b715de2e6c4c68bb7104226544ad8f57131e24241898319003a1adc5778b9b131e3bac41089dd132a256c4c68bb71f162f3c77689291276300c57181971c6e27742fe87c102d6214c69684db12c9065e7758f8b10422f3c776893b0162241c30482a9107a0944430868b0ad6120c0cb42f1873e2aaa16bc41717a605ac51542bf803a0bc458982d70a6e00bc1f881311a020c8441382be8643007c4d483150d662b5a178c13105e20b5c15c85370ba60bfe01783f1003e0e7c17ec8271b490bee0a68d6b05210b5e7e58e0f073e04c415c82d705e31adc8ba42df836a21548c942d794ae20845cd898f132a2634427894d179e256c5db8c431dda45d431d893b1eae1b5215cc01d0a390a2e2b6866c82630a2409841ef803a09cc022824f05ea0a2a098c1ef008a08540e681790dc208642a186cf026209cc16b86550ece0ae400e8273008a093c17a828b07790b5e00e824f05ea1c641564131803a07bc10a82190d9e150c022824f0d0e1f1c09886ed0caa1d9c11688730ba61824509818707ba146c7b7869b133d04c600e81ef039a05e437081ed077a07dc10a824f00021c64098851b066226944a788d90ce615c4429428b8b1e217a098c38702620e6c1de4035803a0ecc11f85c90fee0f748468753006907be0f7828990621dbc01786cf012a1e8c3cd91df0596315431641ef83de2aac1cf8af115ce1b8408686cf051219543b3828b0573012c82084df098e10ac69e84b68517007457788211556277454a86bd0c8e0e8c4c7884f15a225345e78c031e920a2c158c86f157d0a2e00e8aef1dda1d9c32a89dd0f8e08b44328da3055201a42638401081e028443d80d510a5))))) (q (q (q (ReplayFast.packedGroup 6 0x10458a8b2900462a9403886e68083010401280dd01f6020e00185550bc614b48de86d1020a040430b8013047a0c2c8a88c51010609e414084d1212503ee001915d0da2041407d829d0202181430d86172256004c38d905707e104062f185550b5618ba07dc6d11eee178c2aa87c7047e470406f80fb237a27fc0998a0481f7186c11a40dd804a0104001801d020a4582041d1c10da23ddc2aa85e30a5a46f43e3826702aa10d2020c01d004a008c3438003008227a45898a9b01062cf44d289ab11b2213c42a87d10d6a03ec06e8ac5004f15547bb8455004d037621e8392804f0cdc2f185550f8e037401340fb95ae44dc4bb826118d5020e00e80711625010601280230006010403880fb0d7a2a5c041840f152210f485d8ce481f71f448e5898e8107178c2aa86cf1eee0774013822d092e1f1c04180dd87aa054c0aa91bd0cb242d2041d15d0fd626944cf894f11b2213c5db86790c8e230c1618a93195a16246cf40718e360fc402bc6550ece1c4c367922b0f3e461c7fb4041803a000c2f1802310122a8c8a38afd00820f241eb87a9031d010600e88090fa226345db87410046020c4c780030bc61c6c02b917b00822b3483d8313185245646da4041803a1c6c40487d1131e2534041914700060cbc02040578ece073c1358ccf046212fc1234041803a1f1c4048027092e19c431c917b0ece09fa013c6cf1eee0b542c3804d024e09f406c40258046009c0128b15003a2c4c8628af50a96182402087d11082007458989e904a61a1c35f896103da227c56289a9087a0ab4895873d10b901064c7898d179e2edc0cc91c10485009600e802700460094020810116462b3c31e83130702269484188d0804b00943e886b501f6009c1298023000615847bb840f028e2cf44d2899f1356253c46c8bb710aa062480c8057021e47043b380710e6e35ac81285530d0e03747b682dd0da5037632a868708620a7421f8165169605242468d39020e03740628525053e06bc009410f95f218242cf811f03da2a1a02bcb3d133e2edc80c840f134a23641c189ab10aa24044d3896b0c7a043c44b88c102be3e5c02b84e303762e2438281170eba1d6c7a68011060e12a47b6414781f6008c01287d10d6a009c20780031eee158438d83f10e3a1ca4393866923821d9c29a830100e2267c47c88d5055211dc1c18345069a100418c81171cfd01c63438bb70e824064038883d0da60e3c5604071803a19543438431053a10f421f816500e23f0c24683ef0e2214946a88504804b03ec0138023131e263442780b1120e300c5e78003167a0fc438e91c1028e00941c489d4828f1b4477682a9176e3ddc59e868707e21c9c8e08443088e25e444681470c120a1a0a3c80305d2364471a854900f61d8c2a580a10a56051a07dc0270046000c00e86d115fa18242cf8a8b03da012c0ff8acd05aa341425780ef128a01b2013c01d0046000c0138b13162a2a6c0b190c5003a2c4c5be89a5109e1f4435a899f176e40644d5885512022fc446c86870ac23ddc57a854b0c12167c0ae80fb0bae474c271869a82bb01540f983051bde0d3423b8319037621e406a40fb803a1f4458989e90a96182441e859f226e03ec2ec81290b6609840ae847681f7007474887530c120ba4614854b20322c4c4f483bf04a24084440810f0a4a14bc587806901f5058e00e8b1313d21a1c38d83f10dda058c35a8af50a9618248628233043614542878eb318cd08ce29a8a9b055607cc187849f199e2b5a10dc6090a9621d439582a90bb225b44cf824912ea01ec34d4163803a2c4c1f887670caa1c6c4f487d1109e1c4c4378ac50f8e0bfa013c0230006009c3e78162831f125c0c783a082c700745948aa51dc2263c074cbcf129a300c17940278046000c2b0802701d225bc35a86bd139a3ddc2078b7d134a267c4d5894f11b22fc44278bb71202215480c8163112e23040c48f9702be015c0dd859f0b95062615581f913ee409477980c7069619ca0b1d0190d0e21fc4ba810f09ea1d9c54b854b0c123a4441e859f1fc230a4174876308622a4c2978b4b01f7166405080fa82bf230449982511f2e17640dc815d0b46152c30485b2821f406443386a7087e2e2a074c01d004e008c001856113f22024551914707921f441eb87a70f52263c1d0894d1806241c77a816901d20a8c200890f1a6d03a600e85110a160bc2013c0230e3603a41f88655004e1af43318767139a2a5c2a582ad05ca2a42013c7270e521f444c7898d1332213c4a68bcf1806241c0588bb710aa0aa40138443077e09444648899110e103c15a9019087e13e43068caf0a56043c7cb81bb1dc604fc2dc854b152d043e0fb8853068a28543d585b881d3007401180030ac227e44048aa3228e1f44041898f132a26641e5894d1806241c4588855021e029c00e8a4701d241ea087c0570a261454287867114ce1e9c320863f1e8a16dc44580a50ae503a600e87c71546202438d82ab0e42291c4f1821b164210c410e826f0caa1d9c4f5899101d1029e00e87d1131a2edc80c899910aa263c4838c03129a27e40c48233081a3c2c42983450ce2029c0af81630f560c5c1e284710b6611f421f860d021d08ce00e901913f21c3c12886a7242a219a0c4c01d13f208cc0c442f19d8a16c216ac6cf09bd08ce0b5816d0699062618485e08047) (q (ReplayFast.packedGroup 6 0x10dc47d89b1100e3db4402885d16ca14c416e81f703f23d92117ce31119900f624b803c845b1a1c12986c0844b21246a3401d803a1f7a111c01d0f95088600e877c8437007451141ff803a1a3a0f9c01d0755079e00e902c83bb007483d41cf803a1c220cfc01d0d2d066e00e917a833300744084197803a2d5a0c7c01d217d060600e90fc82d300748a74165803a0de20b1c01d07b9057e00e87d6828f00745904133803a2b32093c01d049d049600e8a8a823f00745774117803a2c6a087c01d1651041600e842e81f3007421640ef803a1d42074c01d1625037600e8aa2812f007456f407b9a8e24b44d88f011a99008e3948a68801f0074011800f15622c4c03d8537005e0c8468083f1104e2cf44d2924311a101ee00e8023001e2c345588b1300062c54410807b103a340458783f10332269c4cf896b176e1c040928d4709c215542f1824a80f700740078af516262c544108023000601ec495898f1362025c42090410096200425c85390a660364304854b048616644a180ef128903662aa85e30b8901ee00e86ed001e2bd45898b151042008c5868ab100062f3c0588c6716fa2b5c2e7871b00aa2e6c04b86b510824104025880103be131429982310e2203645024055979e319c5be8515104226344cc8bb710aa272c696894109f2132c49888970e5601547c1859f037501064108b9b195e36944c785a71be500f62be85830b9e031c16f40118bd61cd4245400f8006008c007801f002200bc01e83f1005e1adc00f8537084618ec35b894d179e2e5402089090a962d7457c4041867e209c3f5403d801e000c011801f002200f400e883115fa167c54586e90096488c0ef87a323be0c34232403d803a14dc8e3801d154618ec35b801f008200f48888adf07821acc3d88acd033e11ac7294011803a2c6c2b0802f10620fc44088b3d01ba269442787d10d6a488c8ef84650c6a0c346278013037e206a007c01d0022003c01180030ac20f7403d86b70c761f444c7894d179e300c62180a701d22aec0588381167a327c57087270b9e03e42aa82fb0bfa14b42e38d630eda185c56783e1002503e635b87d1131e2f3c59e87270c76253405382530552013c20088ab15fe1adc3e8899512b6263c31d854b1dd62424189811b097a3484173822e81d3094c018c6b70fa226345db899512b6065c4c7893b0c7625345e780a71332215407480310882170450082b281d31adc31d8f57032e294403f8413119216fc5e9407b803a0f74008800f0046000c5598b1d00f623ec4c787d10d6a03a42f1881b1002185c3fd862f220606d484540e9803a008c1ee8011163a01ec4c787d10d6a26c40078003003a2c741ee8af7103618240258801093a27146dc85f9128d01ee0118ab3081e27b40018561179e02c463a8eed16fa38dc56c8b170e361c9c2e7807b0aaa17f429682fb0916056c0b5876d0b8e03e403680170c2e1edc78283b7158d01ee0118ab313da000c2b08af7179e3bb45be87270552111c43e888d009e25e420083bf1806103c7858c750162241c304854b12120c6408d807b0cd20d342cf80d480f71f44657898d00f62edc09f8a0d09ca16e2053c7290fd60adc337407d8d6e2e6c4c68bb7132a256c4c7882100fa10246d9407d979e208420386b70c763d5c49d88610bfe275a008c01d07ba00740118b1b0c761adc5948ab9001e094c3e88995131a256c5db819700fa007437686b70fa2263c601894d157227e40088afd0c761adc3e8898d176e26544ad8f57032e34b40534011803a18ec35b89f9062e07c400882a3068a2e54338816903cd029e35b87d1131a1d044ca895b131e18ec1118d2112ca0c4c3ec890880fb007458d8b290fa226345db899512b6263c4fc90fd16420f64657880503361a0448d8afd1eae134c45489671d220604111400f803a0f74053807d00464124001918f131e25345e78c03001e0bcc552400f80fa029c011918f131e2f3c824894d1886266442a898d176e26544ad8003001e18ec7ab819701d22f3c7768a971a5a38dc43084cb1eca09c2007ca9d001e38da053c0a700fa008c824800319722acc082810f155904565cd898d176e20845108251082636ca087caa9157620845cd899512b626345db8f57151e263c4a68e6713a234b4430815b082617046b58bd308623f8c2e785d9065e1554148848b1e0a01b2082c3cb00fa008c5598a8f20922aec5cd898f129a399c4cc8855131a2edc49d8bcf10422744001856122d64574214843714e617f2053c01d00fa008c0018561014e0f7406e40fb84a20dcc45a82c081bb0fc46809049231e323c4c789cd105a2a7a053c3f10046412455d8ab3156a2a3c802882117362ed46578791131e26341128221129a2f3c4b38bb7207a268c3f58b89100a0f3c424407d803a0f7400e8023163618ec594914715462ae482480030ac2463c1e4898f132a26344cc894d180622c44ad8bb710aa01f400e86ed16362a8c8a38e5b0a2618ec7ab8197157215840538d2d15f9029e25089730e5a102c1828f8313ee057408a826880fb007458d894d1cb6144c31d8b291eae065c4fc90fd07b22c8465788051d36282c0cd8223014e3d4a011c289003a0f740114041803a0102011c289004501064c7898d121232b4189807c804b007457e4023800600940208aff0046041478a4023803a) (ReplayFast.packedGroup 6 0x215c69d8027121a01b40a680d3019a171a076d1bd01da004c36591510e62309c3a2818281db410c30b811d0472091a051c0a3037e054c30d808f0d8a1b24423862f066e309c2f281fd1e0a114c06785350a0e05c48b7855a81c71ec489a855a81a324340fe40cf85920d9a051d1bd0d8a193436480c901461ec469d890d004e07f4036884701a6033630b85068147193443280a2819346f4362864d182e410402584c909be004c11e86cb061619ec35540a38d8a19341b7877280ab001400780a315fe167c2cd8a8d00aa2bc2031c00f00bf148437040559d9e15542f180cf0b02385435880e313050016007803d01920f2c002812705ea0734022818b042a058c10c854304c609cc1978055052600043e98643167a26944d3899f0c0e25ac5db8317129234b44e5880509520a1421882ab07da0fd40a6810480ab0cbc327873105f6097c670862900263c141f181fd0ab614b2028cbcf12ce1fa438085cf143d001601e90e9007a384401e800f02c601548bb82b900c6001406a80cd0dc10016207898f132a26344cc884f179e259c4ad8bb710aa014402f8b3d193e25045b2886f0a2a347c3aa8c4d1a8e21ac3e6841d0362110c22386bb115222d4464889b000a06ec7cb406393ba2b8c575806301561b8454a80cd8db62004820804b0c2e14ec5fe8847045201b2031c40f131e26544c68999179e300c4ad8bb710aa2cf464f8c4d13962504696851500fe17f4464816b02ce0d1c7cb831706321aec0314055807a45dc00780c902c600f415c86610dda1cc412f80550c9e338406880cd01a90156571805501561b844008a94819b1cc412f80130c36033206acb9b0b361aec54b40d18e62097c40086e0819b0bec4c7884f179e014441d8c9f0862173c1f1855b02f5015602a898e819300f408c803d014607340c5821502a2049c05889b111f6101418a82f502c6034436c843719922d942388bed0ec21fca051c03d001e1b6c0b180a3018b04c408f40a39c2245740079169016223ec4d886e1086e367c664846f0c0a1d4c180884720f9020e56c80ab152500f63a3800e806b2bdc6408af8804f19144d78e12802f047c0588ad0801f005c144800f024e146c00b802f00921c6414981cd05ae20c429b817905ea000c0c58027077a00d435a922323be18b431a84650b9e0aac18687a3189e1d4c00980a3037e069201ac00f024e146c00b802f00921c640e682d70a6e05e4001803502a20f0410c87b10a9600f47564035801e049c28d8017005e012438c81cd05ae14dc0bc80030432152c0be8ead035a267c24b80c71e0e161a013c2d70a6e07dc35c899b045d005e0b18035002e1ad40078045039a05e409382f50006146c0fc8151018a020c10c83bd03ee009c30480c900021c6459e89a5133e253c46c8bb7120219cc4298a09025103263e386550ece3b646c18245204a0262062c2f5024e05e402281f902a209cc2c7831304460ad4000871911a2339489585930431020e00782f5024e05e40e6851b03f205448e0808300020a4c10c8b3d0c12267c5db82d312be08b201ac1630069028e3f782df134a269c06480cd11b225ac1a28481171100d6007818b002e01140e68179024e0bd401a82730626163c512885d0d1a19a44028951167900de2e78036806b000c007801702f2062c35c8045039a049c01a851b0146000414987d304422cf45c389a5133e26ac4a788d9176e21540c48b651006271c29484a9062e03b2051c1270a36073402283bd006a05440c5863b05ea089410c854b0c12067c12581a5018a2cf489589a5133e26ac21f8441129e23645f88eef176e21545108189206e230426d8f970226166201ac12705ea10140fc401782c6003c093851b008a07340bc82f5000615840fc815101aa1a1c01a82730b1e07bc1898a25002e0ad41de885d129e239436881f10146088c00082930e3219b441682ad11f611fc16c422385ea049c00b80c7144a087432a87671db2360c3d89066806b0354007812702f207340b18035077a3bf410dc71b00ae000201ac00f00060bd40938179039a011428d816303f2054406a82190ac2470400082930e322cf47ce882d134a269c4cf81f111f626c446c896b12022d9401a81a5206e020c304854b107a3a44174875b09ee124a06ac00f008a07340bc812705ea062c31d821901aa09cc2c7831304c60ad42a688e512b222fc3ce40d5801e01140b182f5024e05e40e6851b03f2088c10c818b0c7605440018561044a18242a5819f04360ef40fb8efd010a285c39382490bb2008c20083e710f626cc4dc88d912b2234442a8853117e0c6406a842709f1067e0a88045024e173c81287ed033e1cdc14c89a5133e1d4c3af87610e2a23445db890109c20c6434588068437003c10c800305ea049c0bc81cd0a3607e40a88223044a1824197818b0c76093c0628b3d22562694218894f04360d2c33640c5844a0cbc38d8269011e114c0d7821b0b0e1294257850513a6041c0a780c484d31ba438d876d04621e7c1868098849f000c125c6e9009620044e28db9128d09263f68c23134a267c18b831911b23cac4808863069908d632d8504844b15542f182328447003c0c581270a3607340bc82f50006158400082930fa6088c15f8f9d105a2e1c11081f111f6255c4d88839044908ce29682fb02420cca0fcc3150162))) (q (ReplayFast.packedGroup 6 0x263c4cc8105179e21547b78b3317ba277406440c180ce058c4ec8ad101062a4c2e98545131e263442786bb17a636944918bb70822104c76d90191282045422489cf0a262234248813e815b095403e4067815a43a405691770006036c14e80ad02c601f406080d90d7603b44c686e11a3e03f438580d500cd036606c80c18006036c0ca80ad02c601f461b81130ea633bc4d988e5109e0354060411380061cc4327826b065a1eec2ad82091cc903f60018ad1152616843448a7a81db2edc3a08cef138e1a3481184c31591036e056917701b61aec056912501bf05d400140db80fa003c06ccb9b131a2edc4ca895b02c601f433080df01b2170c01ec58b1909003e00186db0c9e1cc401e859504ea050433f84a700da082406d855b028a25540099187001d037e0b1807d0cc22e6c4ca898d12b62edc2e180d90c8632044e38f5714f103668a48adb13e2037a056c0ad00f9030e3a3807c81832ba447b878880fb058c03e8117012e043c07486b70fa226345db8d9f1992030c302875303020ae400185550bc6036428184fb1d3a160439b86df1c36021a03ec07d15fe030403e8b1502c62c7435b87d1131e2534570880f131a1d042e780ec80b3000c49b80e30326197402c8bfb149e1e3c0cb40ed80062c7435b863b15fe167c546810b01ca40542c384e7224501f6001816300fa2c3456b8af513d244dc06f90490b3621040858ae681bf2e6c407898f131a26640828bcf176e215459989c70193291c28a887480fb058c03e89ed15b242a457b80c9209216ec06f800281932e6c40780c9131e26340828bcf176e101c599883d0e4e17f203ec1630c761adc5cd898f132a26344cc894d179e256c5db88551886029c7c580ed00fa45a2076c1630d6e2e6c4c68bb70c7626544ad8f8b131e25345e780a71886266442a80ed00fb01f407e8d2d14a2041621b85c081fb0ffc21b8b6510d103b600181630d6e2e6c4c68bb70c7626544ad8f8b131e25345e780a7188624ec5698d2d022a29442aa841317a6173c49b910881c70a5400140df8216206a069c7c10fd503261ff87d1101e263c4c689990b82176c5e78bb710aa101c6cf8cc916ca257423740b98006082c1009025070902de19c800280c7175c2ec82510d8e22d4147403d8bca1cec26b401f8896275a00ec005002f0a640fe40058a5a04840094003800a1e5c0018687003a005c0e6851907360e743a987670ede46f41de83eb034a0004022908d08a62d0c0a84017800a1e5c00180fd02b23702001c005002e0734001839d0349000e00b81cd000a1e5c1cd83bd00c6005c0e680050736000c1de4017803e005c513401f800a1e5c6e08063000a3704001c79700061ba44e285f90495005e1cf8004801f1cc43b6879e800b00140078021002e049c28d8005005e0004149801f05ae14dc007818b0c8608642a588cf133e1d1c1984017802e0014010800e804f20c43b787c317aa09dc40a40218ede20c40ab80b71ae9005e00780170e8e0ae200bc03d0dc2001429b802f003e00f40138021001e005c1e087af01710086413840f0196018468f83130042263c5e789811ede2ba205ccd3b10622004231861d038218d200bc027007a0014418801f005e14dc00b88010c3a3d02013c03d000a007c0178537001e1acc0318017904e457400b898f01060c54010cd1f22ee190c05584251529005e5e78f6f002d001601e8119017200f40028021024e073410a82190b1e397a010c163017200f40138005018a1b84343800f0cc200842e980610b3610f40ff8aad03e633ac06380c9009604aa010c0cb15562b8c4ee8abf00420c4c3048a25055a10f446c8c2903a637a473640d1801616c205cc03d0dc202e4013800f0d8a03443e3864d0c4a1b24035810308a6264c6c440d18c9a305c52983b31a5634d205cc03d01721b82061c169017f20f401240b9800a00f401381ed01a2003c36480df0f8e058c362864d0f76157c05c80bf018637c40ed81bf12c604b426886af0d520db43a981b30c0a200c08c40d193622f3c00b82b90ba60dd200bc0171555009e002800f004e049c0e6804502c6146c068864f0e620864304854b0e8e08542e982651ebe1d4c4cf871112024222068c18b05ea049c14980010fa6190c59e89a7133e25ac5db89490eae1c0480c8d47138e0b8427585a709a6046c2d640b1988e200a051c643131e26345e78967176e1fa438085a71a8d009e002800f0e8e38443a3816321d21d1c15c874722ee1d1c05180271ebe2f4406a402795c6167c01340a38e8e032c0518f5f134a1b842cd88e500c627841af8ac081471d1c06589dd04c62afc37080638db62004820804b076614ec5fe916700da07041034055822a13e4289850f11123d142ba402793ba2a5420786bb01562f4c4c7898d1332175c6018bb710aa250480c815d022900864ee82b0800b003c0028055024e0bd40e6804500c6028c0138219034a023c0a9802104e60cbc3148f0503fa0342031c055039a003c002812702a202c447d80450d8a018c2e781fd039e10dc7b68753060246c2031c127016226c447d804502c610dc6cf908b0c0a482a02ac00f000a0154051806281a3054c30d86c50c9a14b429f87b10ab6125469d81730e62080c02b4027814646f4362864d019a034401340cd8f6221940714027a37a1b1432680ed009a) (q (ReplayFast.packedGroup 6 0x192432581bb12e217b20a1c0611a3e45a41ff831b17ba26944cf88d111da340a048c0030382035c317808d061e1e7c8de80ff028604b41a78184811b024404685a4828b07f42ad814b07a904a614e816307e204a4098c0db1a3a04ae6d289a5133e1f3c4278bb7107a172a094c3f102c607f4029c01f00c2014c31781bf237a1e7c18089bf22d1014e30d91bd0f3e0c044df80528233040c00f86cf023204a437080ef80061c2c1dc804b0506137c28f80ee8253000c08c81031ad636ec37041198206007c370801380061b3c1dc804b20823fbc45784c70026035c4b141038006032400f86cf0a423ddc1968103020a04640af8129009a0f1c16a84af194e03ba094c00302360b3c1688f9e8237000c8128a5d00d90466001801f0192040c08281170a420fc43678f77065a0a740b180c3009a0f1c16a84dd10ee12bc08c879f0d461eec015857907760fdc3f5859f133e2edc1f2411980061b3c7bb832d0232000c367902502363a72061c0030d9e3ddc196852102c604743cf8753237a06fc09581290b9e030a094c00302c6038c31782050c0a04a47cf412b800606fc0b1902514ba18bc036860503562374094c3f70fd644ac08fc9a5162a213c42c411d800603943678f77065a2f1c812906702370c3c07187b11721045e00186cf1eee0cb42aa85e31afe038c49b857d032608141e38101095e115c7ad861b059248fa082c105022e015a08cc2c9058e115a08bc0030ece19543678f770e6a35ac6bf87b11db2219428289c0820b000c2aa8d7f1ad6015a081c003003e1b3c7bb832d0a42032414e8163069203b41f880fd02060f6c082875302224094105830d0f3e0b1481a8bcb0aba021a088c0030d9e3ddc19680e30cb208e423c82670f62075c2be8e9d09a21baa082c16319de0a9a081c9b1179e2ccc8854013a37a227400940fd80061b3c7bb832d069215542f181010b0235fc071861b179602e40c98239237a07a418682c50f3d03b600186cf1eee0cb43b380ed01c6021c8128bc7206a14d2076c0030caa0cb411c826704021ec40eb81e9052e3a72064c01f0072032437040db8ba6085c57840c98006007c03983270f8e058c36780b3075e01ac13e808d037e45c408184311a4604b431780d70b9e131c3648e09145e0fc43a980c39b4a270c3e74039800601cc19387c70d9e00e402682d509ba22bc05690250aee15ec5e390350f761a7c3cf40ad80060c9c3e386cf01c619641229135034206bc3178277132502ae3168bfb0c6e06f42d24073800608fc1d680728107000c3678f77064e1f1c32a8ed900d609140718107010e25548128d6b178e14d201cc0030a420c9c36781ed01ca0ebc13e89e6803f00e40338039022e020c06e801f005e051c32180970a6e02ac099900f0a960092055c0c10571020e01c806700061c2c00f807d80060ee441886e92082012c91184df09120a0c8ef8465249500e603e80030072020c385874722ee1aec8924083810601f2054c003106202a410940a3a14a000a041c0030072007c01785370e1620c43a3803f01062b6457485d3055d020e00f85370196347c030882721f6263c4c090e506360daa01fc0030db60c9c03283af028234ec74082a51eb600fc0f3863680fb00e43a386e08073000c00f802f07e220c401c86b5209234448ef807d0d6e066456c8b3307fe26ac42a8635036a11c48b6845d103501f60018831005e0fc456b882716660ffc4d588550c6a06d4238867708ba210201cc01f005e0fc401c819915b242443e8403980721b842118039003e00bc68083f10a6e2f3c03e80cb12124394056836a80fb000c5e783f1064e0ebc05680aa8073020c0648003010600e403e83c7131e26343a0801f005e340429b8ca10a96242418880c31e5e028c78c407d8072007c01783f1000608344188d7f00fa2fea01cc08300720326413918e8073000c4c78bcf003e00bc060808307e200e405680c380062f3c4a683f115ae2b6c5ca8c7703d60fdc22b40c1800603941069203123a0b348334083803e00bc1f88082815b209c59940ab80062b5c56d80a3904e0f32041c8312446477c316807d8b9e0bf2033c1250b3e009200fc01f01860ae200fc00300ce058c03e801f163a2b841ff8083159e0a7418d912f154a30dc5918643084a1d1c57840838e8e2bc42e9880f0d6a1aec0828aa4803f019c0b1807d01460a7400f8ad9158e0ffc18d874715d2174c7b7842517c2267c47681110dfa362a00fc0a3053a019c0b1807d010602b41ff80ab003e2e6c076899f11f23dbc5998bdd13ba2afc5759127148e176418d89b105d643d2055c00307fe19843768c37019202ac5488a9506363dbc115899e815b01f405180830182094c07e40838006028c14e806702c601f40418255003e2e6c35a80ed133e2ccc5ee871b0b9e12b414d83028107000c03e80ad0106180488540a380fa028c3a391768147019c0b1807d01b6030c051801f173602ac35a810506f62a542e98be0820b000c1078f1d0ba21b82051c00300fa030c56880c1041e3c7436e85d121d9007e21b898f131a26640828bcf176e21545998bdd1db6271c00f8fff148e145484d408380ce058c4ec902315b6020c549899501461aec4ad87250e4642bc08a40db8006019c0b1807d0cc21bb461b80ad0182032405580d981aa2a52064c43707fe) (ReplayFast.packedGroup 6 0xcac267401b8006019469d828c802b005415c8163002a03a406d809701ba3b844c68bb7021e0064081801d03ba02fa00bc0030bc6155449b401581b6058c00c83cb002e02340f18015003627f458a87cf10b22bc44c789950a8a174c2cd8bcf120e256c3f88da5017a01c43938023163a25ec22389130c76223426089090906048a00dc1e3003e006c03880f91b49006e0f185d3152a2b9c55f8ae31dc210f45dc40158006036c04681e3002e058c00c80e5003641248c78015131e26544fe8b15154a2b3c58e894d179e22c44ad863b1cce326c4bd804f0a5e25e403785cf0bea33c405d876503d60ec2037c00301ca29742c380bb092e235a00dc00301ca036c04681e300320ca4367811d1eee006c81285f5206a02ec02b879f0f4a08141f891bd0c56189c061814f01fe10c40d9401b800603941948a5d126e28147b580bb0f62165c17c40158006078c0b180190652463c4c7898d179e2edc00a85cf204a17e42fa83c308320a641f681a900de0fcc35689ad0036141200ac01901c6467c3048014811b005c06d81630032042c00e90e9003f007c824912d22ee25c48c78da517a6104c4c78995131a0aec4ad8bb720322944742401fa092174c2eb89dd152a2b9c0468ae9142e021408a401d8006480c48e82cd0836046a002c0030652001200bc0190206036c0b1801721d2078c00c8103003a1b3c03080f9003e01c46d240f981f2166c82e40f9952a1af4573401f8b9e0064081843d1736263c4c68999129a2f3c4b38bb70e82215461488050c0a1d4c3178847036a11c423a87e706021e7c6b58d1f01f204947e5401d8006078c00c83292092463c4c7894d179e04a43f683c307ee0bec00f8d43239e156c00e412980060ca42e78129000b0bec00f8004825343c41f88d010516433200bc0190206036c0b1912d0216005c874410b8216000a00bc003003241248c7898f132a26344a68bcf12b62edc09587ed07860fdc17d8129002e473a095cc4322ee00642e7812907e2340468f87eb1eae271c07c841108822132094c01f0ab608ca085c6cf0f8e02cc08541258c7a1fa40b6801907963c5c6c78257014e016c221891f117610f4614818d03a2231c3ae82c0821701ac22991708207000c0728555126e160c2f785eb094a01b405d820502aa249a06dc00300320ca41a480c500060064194834902c6036c874800300320ca41a486e90096137c820848918a6000c37483b900960a0c6dd806d09be147c82084890026117400c8329069204a46d0806103be2e6c317843d0f3e26640da83010be503e648a8ae70bbe087a01dc0030652026c17d801f03fa00162ad803b000a13ec40640db8006004c00c83290692145c092401f80060bec00f40338006080419a401f8542079432e8f6b0e6a0bb200cc0330dc2000c00f8033013a42f41c3801901b60284418878d0172064c6c992288067007c07c912d0006007c085803281f3000c0198601003e0e1c08181288067007c095912d000604ac00f81e3064e036c1c380e5240624744f382051efa079c07c823b0066477c317412b80fa036a092cae90d6e2b9a085c3870fb5036e00f810b01b6058c14e84fd03c6027409286d10252000c1a480e5071624dc3d9832d20ce160c2e7891709120fdc8f88a2e8027000c3688dbb002635ac077411f8006035c07f812c8217007c1c380db00e6047a06dc01f01b6042c00f8129872a0182085c003013a042c0f14125872a04ca06dc01f070e036c08fd0bd00ea44b206fc605108d02361d38a9480eb000c19380e5123a480c03a89e702ca0b340f381d920ce01b43d8855503820df4317808d1a45036e001801f01b60ea422e812481b7036c06f411988ba000a081c003064e019405140db80060c9c00f83491206036c08186b7020b0ea454141038006007c193834901b6000c00f838712060064193834902c6210405080cd01721ba40c985cf06a6063c18683f704f61e7c3f6821d0ea6304a06dc3a915090336001801901420a540c980b9046e0c3413d4097874e0372029c617097d009636d8d4080431dac3cf401f804a007c0108288804b058c0298025003e148415c4025803e0a2401240918aaa0242012c01f004a014c29080c4804b014c06280cd00a6043c0b48097003e00e4099831b004a02040cd80ed0209033602982b9003e00e4064c0fd022d02866bf8002812b000c3e38cdc812328dc00140538006007c3678053005e1dbc41881570042025491587a30dae477c47382cb08be068c62a863080a7040c37080530e36046408180c9053a058c05080910196007c34380611a3e45a4599831b137e3e6c4d2899f119e04f4472884f0c92192c4b88dbd1ab61f4412e817e812303240818119003e1b3c029871b0122193461388470c0a186c06691691fc209b457f409182c601848b4809116662694472884f190616342e540a18e360a740b187310142036c09587e8814335ac398871b108e1814048c16322d22ccc7f0811e80a7040c370801f0232015c08180c9053a058c3678091013e0fc40988052813f000c3268e8080a70a740b183f100c2014c8b485cf101e26fc3e783011922270a048c003003e043408c80570206032414e81630d9e04a43268d3b130a3854364806d0412056c0508145019602442e780611a3e45a40a183ff06363e6c04f8fd10276)))) (q (q (ReplayFast.packedGroup 6 0x6406e82d5115e125c0568d99026203540f583d6811700ac1f88015007642f46d285cf000e006408b806f8aaa1f1c04a817d02fe195c0aa83e8807700ac1f8800700761b4400a801901ba01cc04e90e31eee36944c785cf179e044407187eb0ee202fc11c865907ee0106055850901fe2cc43c580e7032601b42bc8522807703f4003402b802a1b8400c8007002a00a4015804d006b19543b38d83204a038c4578068805703b40034029803200ec0084007904e001c29b8029002a006401786b3073200ac065806e8057001c01783f10052005400c86b30732463c4c78bcf0fd60fdc4a68d0101ba04c40f5866f1081001e0188035000e34041f88029002a42f40b1804102ee00ac40d859f151a00540bb8b9b005626342cf8609176e286201ac0310aaa001c68083f10052005485e816302ee2102003c0150dc2006400a8029009a001c1e380350b9e022c39a8152800f0064014801102c6005485e918f131e2534483804d01ba001c3df8bd30e360fdc045902505320b6c21c83f30c721ed432d865d0312059c3b58135016a07ac38a858309c2125c2db86712485001e1ae8019005200440b18015217a463c0c7898f129a310c003408b81c608c43b691d703bd001e2ec85d70b9e2f3c4a68561002a00641e5884101c618ec0e280a70802243c2a88909024a001c023903d0ce21c6c0f58231011609ba008c0dd0aaa004417d812d02ae0fbc2cb813102360dc40c64035805200541e38163217a006406e87bf17a61c6c1fb8189187206a42cb8130805300a4018c0150dc100a641380290a6e04a41298015003200c468086b3013a438c6d2898f131a25345e78967108217642eb866f014e053c0e581c9119e152c2d4870515f100c601780298252094c01881411a02058c2b08015013a438c6d2898f132a26344a68bcf12b62edc62187eb02da00a412b80a70cde053c0e381cb119e087c2a5803515fd00a658680291629050600c80a502860502018c1630252094c00a803b02ea02748718da5131e26342eb85d9129a2f3c5db818f18861fac0188411162a2bfc56784010c76152c450899d121104161fb811a8083340400a8b15161e432c082804082ef36943e885cf131e18842be402980522c3a094c3f1025200bc0b1412987e200bc1f880150032026c094838702820272094c12904a600543e8898f131a25345db8c43031e05dc8868031806203520c7c015103505de1f881758032026c0528141a04a0332094c3f1007700ec00c40d595ea182412140bb8bd617bc05d80d500d9019606e85550f75005600c8065002a00bc41880e187821ebc0a08d3b184e04b407081c102ea18dc0bb812880073ce400141418282000a0c6c38d000506261778002816702cc0014185986e000a0c1c70b000506062e8800282ff2f2c001417d8d9a000a0bdc917000505d6195800282e70d2400140b7816e0c920b8c275000505ae1c5800282d31a0c0014167899a000a0b2c91d0005057e2de8002810f021c00140d781ae000a0aec32d0005056625a800282af473c001415388b6000a0a7c0b70fc1052e5e38002829340d40014147924e000a0a2cdbb0005026e04d800282871114001413d834e000a09dd0c9000504ce49b8002817702ec001413188ae000a096cf6b000504ae7b88002825335a40014125816e223a091cd310005047665b800281cf039c00140e581ca000a070c0e10005046e1a98002822b0d44001410f816e07ea07fc359000503e61ad800281d30d5400140dd8652000a06dc4190005036620d800281ab084400140cf840a000a062c2090005030e1078002817f080400140a5875a000a051c3af000502361dc800280cb006400a8055057200543ff801900aa38cc1ab802f0d6614dc03281e3104e01be82483f11a02463c3df898f132a174c2eb85d9129a24244ad8a9515ce2afc5748aeb0e1a28cc6cb831f183211ec049406580fa005202ac00307821ec4418832901ca24dc8339035034e2f1c40987a0802b005402a85f10189018600183b9041e096c0514055802a17c48748003003200540378065003617c4385866102c6018402a406f80061b6c385864d013e1b2469d8f6b00da0384195814900de1d9c267406f8006193469d8f6b0db6027c04b84ce80c3078c0868061011a166c03780d515ed025e00187310c9e338413a91e680df02dc2e9854500320f2c4c7898d109e248c5e78907176e28748058f6f017a406415d806e811b10f488186bb1521018654a86bb15d101560018065002a1c2c00c801b03c617c433081630fa2263c4c68bcf176e25c4046900b1ede0154030871b057610f480c805717da213468f408d957e159c5714055816e1f444c68bb7131e241c5e78923109e043400c83cb0a8a174c50e900b1ede0aec80c80bd00aa01be5f6884d10ea273c289850f0aea3d140528de480ab1f444c78bcf017a26345db901920163dbc15d85450ba6248c50e890700320f2c21f91031db60152032c0150be243a4001806f0032005400f870b0036078c36d85f100ca45dc35d80d8803f1b6c326809f003e00160fe800480df000c00c80150e16006c0f186db0be2058c3e880658006266442a898d176e00640f1801502c60ca4030843d185220143028753108e309c3cf8301019e11bc1fb8794803f000c36d8d3b1d023dac036814d01c2) (q (ReplayFast.packedGroup 6 0x91a008c00f00121b6c25980670075003e0038009008a05440b1802b030a0ef40088753199226cc472800f0c3d0046003815100560024089800f032900260038015003201140c581790c76058c02c83cb043200442a58609006608542e980290dda00841de86b9142e02141208089001226cc4d88bf1179e241c80580bd1d9216c4011805b09f2247c0c884ef097a1662004c0150032001c2e982190c12152c0c58c291a5a20f41f384d30b22246c4d2899f0c0e240476485b1015e13bc00481248043005400c8007006605e40b18219008a004430482150ba600a40c58059079618ec374802104ca3a4405883f70822104c4d989b10e361c9c2238607120e415c4468ec9026a02bc08e813f030e1b8408c8466804300cc3a986e1002a001c10c8045002218240bc8033042a174c37481630052016406e808d02322004820804b028a09cc2c7808f1a9e12246b58da918520f4401080d7137206d4180813b10aa1862019c007002a006410c8045002218242a580590796058c0c581790c761584019829300021f4c0148d471bc217642eb89b31362253c5e78967005a013c381870100b6229445d81d509d6244403d80470d72043c33940338032001c10c80450c12152c1e5816302f218ec3768033077a1ae4042803d1d22382c4d989b1136e09cc4ac88d1120e3a6c66d8695117e02dc26c801d027203d422081a5036e21c201ec00702f2086402286090a96058c3a98041007a173c81280db0e6e0a640ab8c2f026a10c42d98f3b1079010606e80e5008240942fa80db0292360c14c813d02ca021a020c133020e2d2c034801d0d5900ce003821901ba058c022809b02e640940d2803d1d2226cc47280e3006602fc1378273013a163c10e89ee807b0054049802d0ea61d7c3b08041007a1fa2020c015003217642eb803d077e0102049c007043218244cf8bb70a92038a020c007002a069410c860909f2283422081b701e226dc895887107ee04d40f280e2807b1c6c11880e28023001c00a821900b20f2c0b1818b02f218ec0228011042a001414980010fa601041de86b9142e0214120809300520f0c4d289590079024e00a80190bba01fc22188bb012a01ea020c01100821b8203fc0150032176c2ee83be8083001c02c8011000a01143e986e902c603740468119100241040258d4f01de163c021808f0c2e14ec2448c530f3e26e41e88247060221540da80bf020a11ca008c015000e006402c82190796058c0c581790c7601142b08103034a01041de80110d72285c04283a5052600043e981010c0a351c03f89b31452253c10f802880ff351c03d89b3117625645d0807e8083001c00a80190ac201640b1818b02f218ec02280050bc60a4c00087d30082163c02189c316b626c42868bcf005a034a044cedb0ebe26cc4d88959120e13b434a40878e2a1ab411a4059800e005400c8163031605e431d804502a210dc04383bd0d72285c0428089034a086402c8609107a3f847ef89b313721c9c2ec8959033a0efc45f84f880b3001c0438089009a0ef40a8802b02f2024c10a85550bc6048452780a11ad62fec3cc80588113001c00a8087077a05440b18179008a043404480a3043201d410a8c3d0127005400c80070432150c0c586b90c76058c0228241010a054401586ed0126073c7ef8bdd0ebe184c4d289a7133e12843038d29123e0c8c26d876909e2126c2434093800e005400c818b0d7218ec02282410432021450b85dd077e024c04ac6130c2213e2049c019002a001c0c586b90c7601141208a170bba094448c82190a8600ac3768d9f136626c42b6894f12b2181c72d88bf0646024c2788a7481130054003818b077a021421b83ff04e60e4430f8e0b11c623943af88ef11fa23ac6994087810e1b8400380150032021c10a804502a210dc1ff8163031605e431d82190a86046409786e50112181c4cf86130c2223c44d98b33017a0f4c677802305c613e2043c015000e05440228163010e08642a586091fbe02242e78040810f001c0a8802b0aaa178c0718123032a010605280cc806b03940b581730266419c0ae8583094605ea018c5cf026500ae0038015008a00043e98b428053001c00a804505261f4c6584019800e0bd200ac127000f00ac018801500be00c400c8357002a1b840208007002a013401886b50032037401483c705aa3ddc257812d025603a40738579010e033c0c940298082005401483f1000e1f3c410804d0062006406e82d5115e125c25780ad025a173c2bd87e901fe269442081eb129e213c27a863d0ce500a600a86e1008200c400a804d003200d40144041803200c41ab801500821b82045cd2d0d4d01060458031000e1ad400c80dd012a3ddc04c80410bf2409405c80ff02fe021c11c8b308083026400386b500623ddc00a801901ba038c0888659017e08e43b88040813300c400a8019025a036c06c84af0f1a17d405c85870132044408a82390f2645e204ac0ed0061022e07e8031802a00c437040258ca20092018c747006100ee2aa803a80cf039c0b48c2702b100c6003801510821adc40d400780621d1c003403b81761612002c00501b6037417d824d0009001e003802b802a019a003c02b000e0d5c00c402b82c60054370808b00560fc400a803b217a1f444c78bcf0fd60fdc4c68bb7129a36942e7804d000e) (ReplayFast.packedGroup 5 0x2ccc0168bdd1a6620f439381610bf9003601c80028013002414480028013001c00a801902f201140b18009077a005c00783cb003a09cc2c783910432159c4d989b111ca2f3c4b39051005a013c45d80110526000438c83c3010217642eb831f0802094407d800d00f21a9a008c00f002e000c3b38040801f001c00a8019002e058c022817902a20ffc21b800f04e604bc10c86090102159c7ef8fe10c7a18fc32089b10e5223bc031400f8012028c03a4009800e00540b1816b002e00d40b9813300021c6418880368007003c37080070012000c29b82190a9620c40c5802f052600441398021077a248407081508043001c00a800f042a00240c58003005e0a4c321800100c21b74061808d0622060407c860707ee269419840118012000c41886b3007d003e3a38009800e000c10c802f02f20024007807d0dc1003e00a8007003214dc10a85d30a96062c149864300020ef435c800f02a21acc1398391044e00444d2894f11ca25644688d8f0eb22e8434c831f063a126c07b84db08760da2008c007002a08540c586430fd20cc4208841308d6188c18f831d106a365c4a58b990e822d52007c01500321ae42e9854b0c860ffc3f789a5134e267c4a7895911a20af44808d291b1e22f4857832300b9002600380030a6e08642a5818b005e0a4c3218009034a003c139809d01e6153c0a8800307821ec406e88310022075c812812d193a477c0e1863508b2361c782400f802a001c00481a502f2000c29b82190a96062c01782930c860004359820d02a20ffc01087ef134a269c4cf89ab129e2564468896b1a5206741918757001e0ef435c82bd1b1e42bc24b84f90b0612640638137037205ba010c003041a00242e78011800620c40508bfa801f02a40014009800e005400185370432152c0c5802f0526190c00080c100aa1b9403b8151133e05ac1ff80310fdd000e0038015008a00240018011001e08540b182190c12008400a8019030a193c37686090ba6151433086db1a7605c404b806d0ea6056c1328e91016210444d88875120e143c2d8402180021f4c0584011800e0054001804502a2003c10a85d314823f7a007c7470011000e0038045031608640078011042a150c002829300021f4c0018007002a00643218163042a03741e5804504e6163c02189c321ea26c42ed85dd063a2f3c4b383310e060fdc208828504a207840d44003800e005400486db001e00440b180050526000402287d30316190c00d8003004210c4228880516b6270c02989b109c2173c028853f0f6a156c0a680c517250086096811d029a03ac09e806c80071b6c3a285e50962009400184d51b42))) (q (ReplayFast.packedGroup 4 0xa4c2c782730432058c0228179001a0f0c7fc89a50b1a253c4728e1f0cd9003600380150032163c139821902c608542ed85dd001a19b4339825903ea098403f82511132003c4d989b911ca21542748368801f001c0b180450116010a006c007002a163c10c8163008a252c4a98bb710aa010c5f68d2d14de1d7403f84f8800b001c00a8003002614dc022800500ae05446b580df1fc1002e003801500061b3c009815f0f8e028c059810b04fa01ac0a881bf023e2d0c26387d48013000c2908007001a09cc005802f0e32000c29b8009034a02741ab8151025e10cc3c282188017006400a8007001206940bc80030d0e01140b18011001e09cc04e858f002e071410c86090a9603cc2b389b3136223945f889670d9e297c1b48599063e087425c800b02121d4c3b38b890525005e0038019001e09cc0088163008a00240d280030d0e0864304854b01e6159c4d989b111ca2fc448380e314be16642e7831f063a0342007c007002a00440b1800f01ba0114004817900061b3c0398083009a086445784df0526182405685cf204a15ec658814b02923242008c00f000603243e38555012201940be806f02fe195c2f585ef02aa051c036400f800e005400c8045001206940bc856102a2058c1ff8437001a09cc10c8c7b11c623945e788ef1366) (q (ReplayFast.packedGroup 3 0x19343628027002a001c00482150016174c02282190c123f7c0a88163000a003400083650b1e006c370400b800a000c005805e801b00140018731030a015a005c015000e001400186c5013e193469d806d008a007c0c1884702a2181410d8fe0800b000c1448007002a002400186e10016001410a804502c6163c10c8365002601c2005c007001a002400186e10512002c022400d802a001c0018049238201c2002c0090dc2005400380090a6e0434022800300260ef4038800b07220014003801500321c64149858f04e6085410c854302c601140bc800d093615b44e18ff91fa21d743ad86130975003600380150e32) (ReplayFast.packedGroup 0 0x3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h96 h100 h107 h112 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3231,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,Z3941,Z873,Z873⟩,Z1486,Z2374⟩,⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,(R u1 Z1650 1),(R Z2591 u122 122)⟩,⟨⟨Z503,Z3620,Z503,Z503⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,Z1892,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3835,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1372,(R (R Z2166 u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨Z35,Z3265,Z35,Z35⟩,⟨Z902,Z3961,Z902,Z902⟩,Z1517,Z2422⟩,⟨⟨Z368,Z3491,Z368,Z368⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,(R Z1716 u36 36),Z2636⟩,⟨⟨Z561,Z3707,Z561,Z561⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1951 70),Z2760⟩,⟨⟨(R u71 Z717 71),Z3874,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R u44 Z2239 44),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3981,Z935,Z935⟩,(R u32 Z1544 32),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z411 65),Z3545,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),(R Z4067 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1768 u36 36),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1275,Z2064,Z2788⟩,⟨⟨(R u112 Z778 112),Z3898,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1422 u96 96),Z2315,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z4003,Z964,Z964⟩,(R Z1582 u96 96),Z2541⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2688⟩,⟨⟨(R u6 Z642 6),Z3794,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1336,Z2117,Z2824⟩,⟨⟨(R u65 Z832 65),(R Z3919 u107 107),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R Z2355 u48 48),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3236 u59 59),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3945,Z880,Z880⟩,Z1491,Z2394⟩,⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,(R u65 Z1670 65),Z2595⟩,⟨⟨(R Z525 u107 107),Z3629,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u120 Z1193 120),Z4138,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1904 u69 69),Z2736⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1376 32),(R u44 Z2171 44),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3967,Z911,Z911⟩,(R Z1529 u96 96),(R u112 Z2471 112)⟩,⟨⟨(R u1 Z377 1),Z3501,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z4049,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1724,Z2641⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,⟨(R u121 Z1249 121),Z4167,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1973 7),Z2771⟩,⟨⟨(R u71 Z726 71),Z3878,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1394 32),Z2281,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3327,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z945,Z3985,Z945,Z945⟩,Z1549,(R u57 Z2505 57)⟩,⟨⟨Z424,Z3550,Z424,Z424⟩,⟨(R u70 Z1097 70),Z4072,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1778 100),(R u100 Z2676 100)⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,(R Z1293 u58 58),(R u57 Z2074 57),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1427 u96 96),(R Z2326 u125 125),(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z4009,Z977,Z977⟩,(R u32 Z1589 32),Z2554⟩,⟨⟨Z468,Z3578,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1347 u59 59),Z2124,(R u120 Z2834 120)⟩,⟨⟨Z840,Z3925,Z840,Z840⟩,Z1468,(R u112 Z2359 112),(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3247,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3949,Z889,Z889⟩,(R u32 Z1496 32),Z2399⟩,⟨⟨(R u71 Z313 71),Z3458,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4033,Z1032,Z1032⟩,(R u65 Z1679 65),Z2607⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,⟨Z1216,Z4150,Z1216,Z1216⟩,(R u6 Z1923 6),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1380 32),Z2181,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 (R u112 Z3298 112) 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3973,Z921,Z921⟩,Z1534,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u1 Z386 1),Z3512,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1731 100),Z2645⟩,⟨⟨(R Z578 u108 108),Z3722,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1257 121),(R u7 Z1978 7),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z732 71),Z3882,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1405,(R Z2297 u61 61),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3993,Z950,Z950⟩,Z1571,(R u121 Z2522 121)⟩,⟨⟨Z440,Z3559,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1829 100),(R u120 Z2680 120)⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,Z1307,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,Z2334,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4013,Z988,Z988⟩,(R u32 Z1610 32),(R Z2565 u58 58)⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4122,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1876 u5 5),Z2703⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1355,(R u44 Z2132 44),(R u120 Z2838 120)⟩,⟨⟨Z854,Z3929,Z854,Z854⟩,(R Z1478 u125 125),Z2363,(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3260 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3957,Z896,Z896⟩,Z1512,(R u112 Z2411 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1699,(R Z2618 u59 59)⟩,⟨⟨(R u44 Z543 44),Z3661,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1226 57),Z4155,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1385,(R Z2196 u59 59),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 (R u112 Z3307 112) 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3977,Z928,Z928⟩,(R u32 Z1539 32),Z2488⟩,⟨⟨(R u65 Z403 65),Z3522,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2651⟩,⟨⟨Z593,Z3737,Z593,Z593⟩,Z1269,(R u71 Z2002 71),Z2784⟩,⟨⟨(R u32 Z751 32),Z3886,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1415,(R Z2302 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z955,Z3997,Z955,Z955⟩,Z1576,(R u121 Z2529 121)⟩,⟨⟨Z451,Z3566,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4084,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1848 100) u104 104),(R u120 Z2684 120)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u121 Z2100 121),Z2819⟩,⟨⟨(R u65 Z821 65),Z3911,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u61 61),Z2339,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z4017,Z995,Z995⟩,Z1640,Z2583⟩,⟨⟨Z493,Z3614,Z493,Z493⟩,⟨(R u71 Z1153 71),(R Z4127 u107 107),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2710⟩,⟨⟨(R u70 Z670 70),Z3824,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1366,Z2152,Z2843⟩,⟨⟨Z863,Z3935,Z863,Z863⟩,(R u32 Z1482 32),(R u112 Z2368 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3232 u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z3942,Z875,Z875⟩,Z1487,Z2380⟩,⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,(R u1 Z1653 1),(R Z2592 u122 122)⟩,⟨⟨Z506,Z3623,Z506,Z506⟩,⟨(R u32 Z1168 32),Z4134,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1895,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3837,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1373,(R (R Z2167 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z3268 32),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3962,Z903,Z903⟩,Z1525,Z2424⟩,⟨⟨(R u1 Z370 1),Z3493,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1720 100),Z2637⟩,⟨⟨Z564,Z3708,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1952 u104 104),Z2761⟩,⟨⟨(R u71 Z720 71),Z3875,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3982,Z937,Z937⟩,Z1545,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z412 65),Z3546,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z4068,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u36 36),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨Z607,Z3754,Z607,Z607⟩,Z1277,(R u57 Z2067 57),(R u120 Z2790 120)⟩,⟨⟨(R Z786 u96 96),Z3900,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1423 u96 96),Z2317,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z4004,Z973,Z973⟩,(R Z1583 u96 96),Z2542⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,⟨(R u7 Z1126 7),(R Z4113 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1860,(R u100 Z2689 100)⟩,⟨⟨(R u6 Z644 6),Z3795,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1344 u59 59),(R u44 Z2118 44),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z834 65),(R Z3920 u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R u112 Z2356 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3237 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3946,Z882,Z882⟩,(R u32 Z1492 32),Z2395⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,(R u65 Z1673 65),Z2598⟩,⟨⟨(R Z526 u107 107),Z3632,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u120 Z1196 120),Z4139,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1912 6),Z2738⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1377,(R u44 Z2175 44),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u112 Z3293 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3968,Z913,Z913⟩,(R Z1530 u96 96),(R u112 Z2477 112)⟩,⟨⟨(R u1 Z379 1),Z3505,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,Z1725,Z2642⟩,⟨⟨(R Z575 u108 108),Z3718,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1251 121),(R u7 Z1974 7),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3879,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,Z2283,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3328,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z3986,Z947,Z947⟩,Z1550,(R u57 Z2506 57)⟩,⟨⟨Z431,Z3553,Z431,Z431⟩,⟨(R u70 Z1099 70),Z4074,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,Z2677⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,(R Z1294 u58 58),(R u57 Z2076 57),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z800 1),Z3904,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1428,(R Z2327 u125 125),Z3052⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4010,Z979,Z979⟩,(R u32 Z1591 32),Z2560⟩,⟨⟨Z469,Z3579,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,(R u100 Z2693 100)⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1348 u59 59),Z2126,(R u120 Z2835 120)⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,Z1475,Z2360,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3950,Z892,Z892⟩,(R u32 Z1497 32),Z2401⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3465,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4034,Z1034,Z1034⟩,(R u65 Z1682 65),Z2613⟩,⟨⟨(R u44 Z534 44),Z3644,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1220 57),Z4151,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1924 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1381 32),Z2183,(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z88,(R u120 Z3301 120),Z88,Z88⟩,⟨Z924,Z3974,Z924,Z924⟩,(R u32 Z1535 32),(R u112 (R Z2485 u104 104) 112)⟩,⟨⟨(R u65 Z396 65),Z3515,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1733 100),Z2646⟩,⟨⟨(R Z579 u108 108),Z3725,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1258 121),(R u71 Z1997 71),(R u120 Z2781 120)⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,Z1409,(R Z2299 u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3994,Z951,Z951⟩,Z1572,(R u121 Z2523 121)⟩,⟨⟨Z442,Z3560,Z442,Z442⟩,⟨Z1105,(R Z4080 u107 107),Z1105,Z1105⟩,(R u100 Z1841 100),(R u100 Z2681 100)⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,(R Z1317 u122 122),(R u57 Z2083 57),Z2806⟩,⟨⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1450 u61 61),Z2335,Z3083⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z4014,Z990,Z990⟩,(R u32 Z1611 32),(R Z2566 u58 58)⟩,⟨⟨Z484,Z3595,Z484,Z484⟩,⟨(R u71 Z1148 71),(R Z4123 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2704⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1356,Z2135,(R u120 Z2839 120)⟩,⟨⟨Z856,Z3930,Z856,Z856⟩,(R Z1479 u125 125),Z2365,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3261 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3958,Z897,Z897⟩,Z1513,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3472,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1701,(R Z2619 u59 59)⟩,⟨⟨Z548,Z3663,Z548,Z548⟩,⟨(R u57 Z1229 57),Z4156,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1941 70),Z2753⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1386 32),(R u44 Z2226 44),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3978,Z929,Z929⟩,(R u32 Z1540 32),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3524,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1758,Z2656⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,Z1270,(R u71 Z2003 71),Z2785⟩,⟨⟨(R Z761 u48 48),Z3895,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1416,Z2304,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3998,Z957,Z957⟩,Z1578,(R u121 Z2531 121)⟩,⟨⟨Z453,Z3568,Z453,Z453⟩,⟨(R u7 Z1118 7),Z4085,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R u100 Z1849 100) u108 108),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2820⟩,⟨⟨(R u65 Z824 65),Z3912,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u61 61),Z2346,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4018,Z999,Z999⟩,(R u1 Z1644 1),Z2586⟩,⟨⟨Z495,Z3615,Z495,Z495⟩,⟨(R u71 Z1155 71),(R Z4129 u107 107),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2712⟩,⟨⟨(R u70 Z673 70),Z3825,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1369,Z2161,Z2844⟩,⟨⟨Z866,Z3936,Z866,Z866⟩,(R u32 Z1483 32),(R u112 Z2369 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3233 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3943,Z876,Z876⟩,Z1488,Z2382⟩,⟨⟨(R u71 Z303 71),Z3437,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4026,Z1004,Z1004⟩,(R u1 Z1655 1),(R Z2593 u122 122)⟩,⟨⟨Z512,Z3625,Z512,Z512⟩,⟨(R u32 Z1174 32),Z4135,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z682,Z3839,Z682,Z682⟩,Z1374,(R Z2168 u122 122),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z3271 32),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3965,Z905,Z905⟩,Z1526,(R Z2434 u107 107)⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1721 100),Z2639⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,⟨Z1237,Z4165,Z1237,Z1237⟩,Z1958,Z2762⟩,⟨⟨(R u71 Z721 71),Z3876,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1392 32),Z2276,(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,⟨Z939,Z3983,Z939,Z939⟩,Z1546,(R u57 Z2502 57)⟩,⟨⟨Z417,Z3547,Z417,Z417⟩,⟨(R u70 Z1093 70),Z4070,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1773 100),(R u120 Z2674 120)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,(R Z1291 u58 58),(R u57 Z2070 57),(R u120 Z2791 120)⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,(R Z1424 u96 96),(R Z2323 u125 125),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z4005,Z975,Z975⟩,(R Z1584 u96 96),Z2545⟩,⟨⟨Z463,Z3575,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1863,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1345 u59 59),(R u44 Z2121 44),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z835 65),Z3921,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R u112 Z2357 112),Z3172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3947,Z884,Z884⟩,(R u32 Z1493 32),Z2396⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1675 65),Z2601⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,⟨(R u120 Z1202 120),Z4147,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1378,(R u44 Z2177 44),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3295 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3969,Z916,Z916⟩,(R Z1531 u96 96),(R u112 (R (R Z2482 u104 104) u108 108) 112)⟩,⟨⟨(R u1 Z382 1),Z3508,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),(R Z4053 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1727,Z2643⟩,⟨⟨(R Z576 u108 108),Z3719,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1252 121),(R u7 Z1976 7),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z729 71),Z3880,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1403,Z2287,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3331,Z188,Z188⟩,⟨Z948,Z3987,Z948,Z948⟩,Z1552,(R u121 Z2516 121)⟩,⟨⟨Z433,Z3555,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4075,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1798 u107 107),(R u120 Z2678 120)⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,(R Z1295 u58 58),(R u57 Z2078 57),Z2796⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1429,(R Z2328 u125 125),(R u44 Z3071 44)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z4011,Z983,Z983⟩,(R u32 Z1608 32),(R Z2562 u58 58)⟩,⟨⟨Z472,Z3589,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),Z2700⟩,⟨⟨(R u6 Z653 6),Z3810,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1353,(R u44 Z2128 44),(R u120 Z2836 120)⟩,⟨⟨Z847,Z3927,Z847,Z847⟩,(R Z1476 u125 125),Z2361,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3258 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3951,Z894,Z894⟩,Z1499,(R Z2404 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3467,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,(R u65 Z1684 65),(R Z2615 u59 59)⟩,⟨⟨Z538,Z3645,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4152,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1925 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1382 32),Z2185,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 Z3302 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3975,Z925,Z925⟩,(R u32 Z1537 32),(R u112 (R (R Z2486 u104 104) u108 108) 112)⟩,⟨⟨(R u65 Z399 65),Z3517,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4058,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,Z2647⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,(R u121 Z1260 121),(R u71 Z1999 71),(R u120 Z2782 120)⟩,⟨⟨Z739,Z3884,Z739,Z739⟩,Z1410,(R Z2300 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,(R Z3995 u107 107),Z952,Z952⟩,Z1573,(R u121 Z2525 121)⟩,⟨⟨Z443,Z3563,Z443,Z443⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,(R (R (R u100 Z1846 100) u104 104) u108 108),Z2682⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R Z1318 u122 122),(R u121 Z2096 121),Z2817⟩,⟨⟨(R u1 Z809 1),Z3909,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1451 u61 61),Z2336,Z3085⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z992,Z4015,Z992,Z992⟩,(R u32 Z1612 32),(R Z2567 u58 58)⟩,⟨⟨Z487,Z3596,Z487,Z487⟩,⟨(R u71 Z1150 71),(R Z4125 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2706⟩,⟨⟨(R u70 Z667 70),Z3818,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1360,(R Z2142 u58 58),(R u120 Z2840 120)⟩,⟨⟨Z858,Z3933,Z858,Z858⟩,(R Z1480 u125 125),(R u112 Z2366 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3263 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,(R Z3959 u107 107),Z898,Z898⟩,Z1514,(R u112 Z2416 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3488,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,Z1710,(R Z2620 u59 59)⟩,⟨⟨Z554,Z3668,Z554,Z554⟩,⟨(R u57 Z1231 57),Z4157,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1949 70),Z2758⟩,⟨⟨Z709,Z3868,Z709,Z709⟩,(R u32 Z1387 32),(R u44 Z2227 44),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3979,Z931,Z931⟩,(R u32 Z1541 32),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z408 65),Z3525,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1079,Z4063,Z1079,Z1079⟩,Z1760,Z2662⟩,⟨⟨Z599,Z3741,Z599,Z599⟩,Z1271,(R u71 Z2004 71),Z2786⟩,⟨⟨(R u112 Z769 112),Z3896,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1417,Z2306,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z4001,Z958,Z958⟩,Z1579,(R u121 Z2532 121)⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R (R u100 Z1850 100) u104 104) u108 108),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1322,(R u121 Z2109 121),Z2821⟩,⟨⟨(R u65 Z826 65),Z3917,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1456,Z2348,(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4021,Z1000,Z1000⟩,(R u1 Z1647 1),(R Z2588 u122 122)⟩,⟨⟨Z496,Z3616,Z496,Z496⟩,⟨(R u71 Z1156 71),(R Z4130 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1889,Z2713⟩,⟨⟨(R u70 Z674 70),Z3830,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1370,(R (R Z2164 u108 108) u122 122),Z2845⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,(R u32 Z1484 32),(R u112 Z2371 112),(R Z3210 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3234 u59 59) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3944,Z878,Z878⟩,Z1490,Z2393⟩,⟨⟨(R u71 Z308 71),Z3441,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z4027,Z1013,Z1013⟩,Z1661,Z2594⟩,⟨⟨(R Z522 u107 107),Z3627,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R Z1186 u56 56),Z4137,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z686,Z3840,Z686,Z686⟩,Z1375,(R (R Z2169 u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z3277 32),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3966,Z907,Z907⟩,(R Z1528 u96 96),(R u112 Z2464 112)⟩,⟨⟨(R u1 Z376 1),Z3498,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4048,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1722 100),Z2640⟩,⟨⟨Z567,Z3713,Z567,Z567⟩,⟨(R u121 Z1246 121),Z4166,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1971 7),Z2770⟩,⟨⟨(R u71 Z723 71),Z3877,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1393 32),Z2278,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3325,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z3984,Z942,Z942⟩,Z1547,(R u57 Z2503 57)⟩,⟨⟨Z421,Z3548,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4071,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1775 100),Z2675⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,(R Z1292 u58 58),(R u57 Z2072 57),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1426 u96 96),(R Z2325 u125 125),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z4006,Z976,Z976⟩,(R Z1585 u96 96),Z2548⟩,⟨⟨Z466,Z3577,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4116,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1864,(R u120 Z2691 120)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1346 u59 59),Z2122,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z837 65),Z3922,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1466,(R u112 Z2358 112),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3948,Z886,Z886⟩,(R u32 Z1494 32),Z2398⟩,⟨⟨(R u71 Z312 71),Z3454,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),Z2604⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,⟨(R Z1210 u96 96),Z4148,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1915 6),Z2745⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1379,(R u44 Z2179 44),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3296 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3970,Z919,Z919⟩,(R Z1533 u96 96),(R u112 (R (R Z2483 u104 104) u108 108) 112)⟩,⟨⟨(R u1 Z385 1),Z3509,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1730 100),Z2644⟩,⟨⟨(R Z577 u108 108),Z3721,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1255 121),(R u7 Z1977 7),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3881,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1404,Z2289,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3988,Z949,Z949⟩,Z1553,(R u121 Z2519 121)⟩,⟨⟨Z437,Z3557,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4076,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1828 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,Z1306,(R u57 Z2080 57),Z2797⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1430,Z2329,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z985,Z4012,Z985,Z985⟩,(R u32 Z1609 32),(R Z2563 u58 58)⟩,⟨⟨Z474,Z3591,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),Z2701⟩,⟨⟨Z656,Z3811,Z656,Z656⟩,Z1354,(R u44 Z2130 44),(R u120 Z2837 120)⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,(R Z1477 u125 125),Z2362,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3259 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3952,Z895,Z895⟩,Z1500,(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,(R Z4038 u107 107),Z1037,Z1037⟩,Z1693,(R Z2616 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3651,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1225 57),Z4153,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3863,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1384,Z2188,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 (R u112 Z3304 112) 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3976,Z926,Z926⟩,(R u32 Z1538 32),(R u112 (R (R Z2487 u104 104) u108 108) 112)⟩,⟨⟨(R u65 Z402 65),Z3519,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,Z2649⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,(R u121 Z1261 121),(R u71 Z2000 71),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z745 32),Z3885,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1411,(R Z2301 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z953,(R Z3996 u107 107),Z953,Z953⟩,Z1575,(R u121 Z2528 121)⟩,⟨⟨Z450,Z3564,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4083,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R (R u100 Z1847 100) u104 104) u108 108),(R u100 Z2683 100)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u121 Z2098 121),Z2818⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1452 u61 61),Z2337,Z3087⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3412,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z994,Z4016,Z994,Z994⟩,(R u32 Z1613 32),Z2570⟩,⟨⟨Z490,Z3613,Z490,Z490⟩,⟨(R u71 Z1152 71),(R Z4126 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2707⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,Z2148,(R u120 Z2841 120)⟩,⟨⟨Z860,Z3934,Z860,Z860⟩,Z1481,(R u112 Z2367 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3264,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,(R Z3960 u107 107),Z900,Z900⟩,Z1516,(R u112 Z2418 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3489,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,(R Z1715 u36 36),Z2632⟩,⟨⟨Z556,Z3670,Z556,Z556⟩,⟨(R u57 Z1232 57),Z4159,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1950 70),Z2759⟩,⟨⟨(R u71 Z714 71),Z3873,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1388 32),(R u44 Z2233 44),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3980,Z933,Z933⟩,(R u32 Z1543 32),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z409 65),Z3531,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z4066,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1274,(R Z2005 u104 104),Z2787⟩,⟨⟨(R u112 Z772 112),Z3897,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1421,Z2311,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z960,Z4002,Z960,Z960⟩,(R Z1581 u96 96),Z2537⟩,⟨⟨Z457,Z3570,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R (R u100 Z1851 100) u104 104) u108 108),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z638 6),Z3793,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1333,(R Z2112 u107 107),Z2823⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R Z2351 u48 48),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,(R Z4022 u107 107),Z1001,Z1001⟩,(R u1 Z1649 1),(R Z2589 u122 122)⟩,⟨⟨Z501,Z3619,Z501,Z501⟩,⟨Z1158,(R Z4131 u107 107),Z1158,Z1158⟩,Z1890,Z2716⟩,⟨⟨(R u70 Z676 70),Z3833,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1371,(R Z2165 u108 108),Z2846⟩,⟨⟨Z872,Z3938,Z872,Z872⟩,(R u32 Z1485 32),Z2372,Z3211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
