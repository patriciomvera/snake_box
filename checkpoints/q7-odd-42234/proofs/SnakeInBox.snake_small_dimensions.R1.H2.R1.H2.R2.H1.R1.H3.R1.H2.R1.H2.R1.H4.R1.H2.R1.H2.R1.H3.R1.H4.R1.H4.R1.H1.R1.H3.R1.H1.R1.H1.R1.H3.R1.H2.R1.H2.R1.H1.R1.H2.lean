import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792429613) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 16040714439)) (node (node (lf 385031) (lf 17248690353) (lf 385031) (lf 385031)) (node (lf 31338833174537) (lf 12215001142) (lf 31338833174537) (lf 31338833174537)) (lf 105015911309487) (lf 1117015867454455960)) (node (node (lf 100615985504407) (lf 17249018049) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906218155) (lf 16644472952) (lf 15906218155) (lf 15906218155)) (lf 6778560579) (lf 105785658223678075989245982)) (node (node (lf 4093911069) (lf 3277107) (lf 4093911069) (lf 4093911069)) (node (lf 279253966913945638) (lf 138553498501216) (lf 279253966913945638) (lf 279253966913945638)) (lf 8560226109437932765320) (lf 131407277777063))) (node (node (node (lf 73733) (lf 16980484269) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 15704342533) (lf 55528357437477) (lf 55528357437477)) (lf 11658630518499585654812) (lf 8265082710607389065360)) (node (node (lf 139273) (lf 1876149) (lf 139273) (lf 139273)) (node (lf 101716705222821) (lf 15436226662) (lf 101716705222821) (lf 101716705222821)) (lf 35738222010401) (lf 14698496154)) (node (node (lf 31337759285257) (lf 3178765) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 139654889193596) (lf 35737953558553) (lf 35737953558553)) (lf 120410282221763) (lf 66527500738633))) (node (node (node (lf 1630343) (lf 16040943791) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1474695) (lf 1368103) (lf 1368103)) (lf 7084401006900703232156) (lf 5503483924)) (node (node (lf 3422773267) (lf 68726725247036) (lf 3422773267) (lf 3422773267)) (node (lf 58827831861283) (lf 119856968712216) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 8389369933)) (node (node (lf 6789122479188201341064) (lf 3162391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 1876069)) (node (node (lf 10671579287) (lf 3277151) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 6241787981) (lf 128108474212521))) (node (node (node (lf 630813) (lf 16040960209) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 15436144742) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705591) (lf 118761685827734)) (node (node (lf 810733705035423876) (lf 17181958334) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1053944579064422562) (lf 125355600674856) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 102814874558611) (lf 3227941) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 468418346611163144) (lf 15906676901)) (node (node (lf 106113677910173) (lf 57349) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405299277976) (lf 1695823) (lf 495454789460115498)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980484331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 13422362629) (lf 3422871587) (lf 3422871587)) (lf 104466222637210) (lf 53331750395977)) (node (node (lf 9961593105864873607174) (lf 1153052362329948336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 2066251531580122365960) (lf 12886089792) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551866527) (lf 52233044189211)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (lf 6778626117) (lf 53332689952801)) (node (node (lf 6241624093) (lf 3309881) (lf 6241624093) (lf 6241624093)) (node (lf 279253416822489110) (lf 136354743648356) (lf 279253416822489110) (lf 279253416822489110)) (lf 1663051) (lf 130857454854310))) (node (node (node (lf 1122437) (lf 61030076833871) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 679955)) (node (node (lf 1187977) (lf 17249018073) (lf 1187977) (lf 1187977)) (node (lf 128104447385737) (lf 16644186232) (lf 128104447385737) (lf 128104447385737)) (lf 292768064666533920) (lf 68725987057755)) (node (node (lf 252219172996677640) (lf 3293453) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 11879702695) (lf 125356808634426) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 1153045214430625952)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 129206509461699) (lf 15638257893))) (node (node (node (lf 79791760533807327459983364) (lf 17114718415) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003282983) (lf 12885426183) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 52232641470535)) (node (node (lf 84672462880915) (lf 16980484285) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 7969822190145161576584) (lf 3162395) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (lf 7896134315035445444742) (lf 55531981545509)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (lf 106115288703145) (lf 7315628109) (lf 9150634525732254580904))) (node (node (node (lf 1417361) (lf 16040927409) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 16644104312) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672799) (lf 123709622509721)) (node (node (lf 30238650343447) (lf 17249067261) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009387) (lf 138549740404776) (lf 4094009387) (lf 4094009387)) (lf 5033746499) (lf 53332690001951)) (node (node (lf 120407194820755) (lf 3227943) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622757) (lf 139652339056726) (lf 12416622757) (lf 12416622757)) (lf 128106595147973) (lf 1892455)) (node (node (lf 123708011454623) (lf 139269) (lf 123708011454623) (lf 123708011454623)) (lf 34638710399003) (lf 7449747535) (lf 130857723322570)))) (node (node (node (node (lf 1204359) (lf 130307900350669) (lf 1204359) (lf 1204359)) (node (lf 3615787041520735256611) (lf 14630469637) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1548349) (lf 14027448525)) (node (node (lf 1302663) (lf 811059) (lf 1302663) (lf 1302663)) (node (lf 3837174995301750308872) (lf 14362484822) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588751548590) (lf 423388948615217178)) (node (node (lf 7895918115861830975622) (lf 3260675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 436900847076114464)) (node (node (lf 12684861595) (lf 3309887) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 136354877866086) (lf 105015642742935) (lf 105015642742935)) (lf 58829979639883) (lf 130857387475110))) (node (node (node (lf 1105927) (lf 69826438291535) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 139271) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 6107586627)) (node (node (lf 1204243) (lf 141303956185273) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 6241869853)) (node (node (lf 119307280507029) (lf 3244303) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226795) (lf 138550948364346) (lf 12819226795) (lf 12819226795)) (lf 98531217785703672605851654) (lf 7181475939)) (node (node (lf 6375596059) (lf 3211601) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 1053955576194228418) (lf 15638257865))) (node (node (node (lf 7379382255801213173892) (lf 131407411994799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540203047) (lf 14362001415) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 51682885648406)) (node (node (lf 1946361877) (lf 69826438225983) (lf 1946361877) (lf 1946361877)) (node (lf 129205167038635) (lf 12080971816) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695665) (lf 139103322218701)) (node (node (lf 50031738740763) (lf 3178785) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766697) (lf 126457259802696) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 486445941139456068)) (node (node (lf 35736342732825) (lf 3162479) (lf 35736342732825) (lf 35736342732825)) (lf 106115288604825) (lf 15906480331) (lf 61030211084331))) (node (node (node (lf 1679493) (lf 15906709713) (lf 1679493) (lf 1679493)) (node (lf 8486322024707362447494) (lf 17046757502) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691405487) (lf 136904298930377)) (node (node (lf 47832446984211) (lf 17249067233) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315267629) (lf 12886376512) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 69825364451415)) (node (node (lf 981871590655615122) (lf 3260715) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 128657491050586) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906183) (lf 61029808365607)) (node (node (lf 123708011454617) (lf 10200743941) (lf 123708011454617) (lf 123708011454617)) (lf 34638576115739) (lf 6375989319) (lf 130857655943338)))) (node (node (node (node (lf 1597587) (lf 16980484325) (lf 1597587) (lf 1597587)) (node (lf 93469629776035) (lf 15301640197) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860077) (lf 123709085556937)) (node (node (lf 1695903) (lf 2040037) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 15033573472) (lf 128104447402149) (lf 128104447402149)) (lf 9371806279240076607646) (lf 14765744330)) (node (node (lf 13745439023113) (lf 3178761) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (lf 1026932878448541828) (lf 141302345474265)) (node (node (lf 14832378013) (lf 3227973) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 138554169589866) (lf 855785096552431766) (lf 855785096552431766)) (lf 12175328519692063703115) (lf 57731273498665))) (node (node (node (lf 581639) (lf 13503584176538181550126) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 10201653272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 5570600981)) (node (node (lf 5570207763) (lf 8389492828) (lf 5570207763) (lf 5570207763)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 8389402717)) (node (node (lf 119309428007063) (lf 3178773) (lf 119309428007063) (lf 119309428007063)) (node (lf 16040583343) (lf 119859653066816) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 6913024067)) (node (node (lf 3468267126628559306774) (lf 3342685) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107974297) (lf 5167996997) (lf 128108608430249))) (node (node (node (lf 630801) (lf 140203773452463) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 15033491552) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956079) (lf 14497276102)) (node (node (lf 99516339626131) (lf 69826371108926) (lf 99516339626131) (lf 99516339626131)) (node (lf 129205167022243) (lf 109962437656616) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 1135028616763637916)) (node (node (lf 10404369013426366930962) (lf 3293473) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 7084346957107568115856) (lf 139651399532616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120437257) (lf 486445941139210276)) (node (node (lf 87045020344130017658339344) (lf 3342703) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9150449853405433594024) (lf 14832738501) (lf 495455339820105802))) (node (node (node (lf 918828892453732484) (lf 15906513073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174565) (lf 11275477032) (lf 31338833174565) (lf 31338833174565)) (lf 106115691372703) (lf 1117015867454570696)) (node (node (lf 84023517546408279781031942) (lf 17249050849) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3984766962290204688420) (lf 15033860192) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 1613893) (lf 69825364418639)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680295) (lf 125359358771296) (lf 34638307680295) (lf 34638307680295)) (lf 128107668906181) (lf 495453140528414758)) (node (node (lf 8265006124671624741008) (lf 1474565) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 279256166205571098) (lf 14027448519) (lf 59930565189677))))) (node (node (node (node (node (lf 286739) (lf 13429720636300764741676) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 1071971074416656582)) (node (node (lf 647175) (lf 1153052362330144976) (lf 647175) (lf 647175)) (node (lf 26940786647049) (lf 12482723857) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309471) (lf 1794139)) (node (node (lf 118208171548823) (lf 17248821441) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686309) (lf 16912908412) (lf 11879686309) (lf 11879686309)) (lf 5167980613) (lf 1843297)) (node (node (lf 6241394717) (lf 3309875) (lf 6241394717) (lf 6241394717)) (node (lf 279253966913945622) (lf 139653010145376) (lf 279253966913945622) (lf 279253966913945622)) (lf 8560262138234951729288) (lf 128108608413863))) (node (node (node (lf 172037) (lf 9298226494919463764140) (lf 172037) (lf 172037)) (node (lf 10773096719422698307588) (lf 15704563818) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11658900734477227884572) (lf 712787)) (node (node (lf 270353) (lf 138555109966004) (lf 270353) (lf 270353)) (node (lf 97318121808009) (lf 15704342545) (lf 97318121808009) (lf 97318121808009)) (lf 35738221944865) (lf 1810525)) (node (node (lf 252219172996694036) (lf 3195149) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 7449468967) (lf 117660227125306) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 1153045214430691536)) (node (node (lf 1302559) (lf 3260743) (lf 1302559) (lf 1302559)) (lf 66524816023607) (lf 129206375243971) (lf 66527500738601))) (node (node (node (lf 1122313) (lf 17114718439) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 12214919222) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401632412) (lf 50583038361620)) (node (node (lf 10134659219) (lf 17249050861) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 123155503644696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 8389369885)) (node (node (lf 7969714099905612644488) (lf 3211543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11215841098488869093392) (lf 136352327729216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127007486173379) (lf 59930430972003)) (node (node (lf 12819095707) (lf 3293535) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 7315529805) (lf 16712016073))) (node (node (node (lf 630829) (lf 16040960177) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 15704342535) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705583) (lf 14430027926)) (node (node (lf 1237015) (lf 140754603065534) (lf 1237015) (lf 1237015)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 53332690034719)) (node (node (lf 120407060603027) (lf 3309861) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 468418346611146760) (lf 130307497435301)) (node (node (lf 123705863954589) (lf 1105925) (lf 123705863954589) (lf 123705863954589)) (lf 1531963) (lf 5436465227) (lf 131407546245323)))) (node (node (node (node (lf 1204357) (lf 15906726093) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 13422862408) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 12396576851988690042896)) (node (node (lf 1302673) (lf 1153052362061512880) (lf 1302673) (lf 1302673)) (node (lf 3837174995301750325284) (lf 13422362641) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200551833775) (lf 51133398278171)) (node (node (lf 118209782145171) (lf 3195139) (lf 118209782145171) (lf 118209782145171)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (lf 97926681079912863791333380) (lf 53332555735073)) (node (node (lf 3394471143134332141588) (lf 3178813) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 105015777091751) (lf 138553766936676) (lf 105015777091751) (lf 105015777091751)) (lf 50032947060803) (lf 1071984270166769830))) (node (node (node (lf 1220741) (lf 61030076833839) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187741) (lf 6107619411)) (node (node (lf 1319057) (lf 17249018041) (lf 1319057) (lf 1319057)) (node (lf 101716705222793) (lf 16912449553) (lf 101716705222793) (lf 101716705222793)) (lf 292768064666468384) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 1153045214162190496)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 129207314800843) (lf 128108608659657))) (node (node (node (lf 79791760605864921497911300) (lf 17114718383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 12886007872) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 47834326425623)) (node (node (lf 1220629) (lf 16980353213) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 136349643374616) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 7969822190145161560200) (lf 3195163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783081) (lf 119860189937736) (lf 106114751783081) (lf 106114751783081)) (lf 8486430125394151096454) (lf 59930430971973)) (node (node (lf 35736342749209) (lf 3195245) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703129) (lf 14027432139) (lf 1925227))) (node (node (node (lf 1679505) (lf 17248936145) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 16912449543) (lf 127005875364007) (lf 127005875364007)) (lf 96111964126363120197550110) (lf 136903762043081)) (node (node (lf 47830836387863) (lf 141304359002337) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 5570617411) (lf 69825498701903)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 123159932829786) (lf 103915996881045) (lf 103915996881045)) (lf 119311039013063) (lf 61029942616135)) (node (node (lf 106113677893785) (lf 1187845) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487979) (lf 5302214727) (lf 130857723322538)))) (node (node (node (node (lf 1335431) (lf 130307900350637) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 123709085573321)) (node (node (lf 1433735) (lf 679987) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 14630469649) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548574) (lf 414381199000682522)) (node (node (lf 7896026205551422750854) (lf 3293443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (lf 918844288368394372) (lf 53332622835744)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168998) (lf 138553901154406) (lf 104465954168998) (lf 104465954168998)) (lf 58829979607107) (lf 1908841))) (node (node (node (lf 73735) (lf 69826438291503) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 1187847) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 6107586579)) (node (node (lf 1543675923) (lf 1153058409375531192) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 68725718605901)) (node (node (lf 88520954929289) (lf 3260687) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 98531217821735768159698950) (lf 6778806339)) (node (node (lf 4228112407) (lf 3244369) (lf 4228112407) (lf 4228112407)) (lf 11511056563710617518104) (lf 1053962173398221003) (lf 15638257833))) (node (node (node (lf 7379454313395251101828) (lf 140203773485263) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 14362402902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211759) (lf 47834259308566)) (node (node (lf 10182728842672787832836) (lf 8523726942) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816082649251) (lf 100066832859176) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 139103322218653)) (node (node (lf 50031738707987) (lf 3211553) (lf 50031738707987) (lf 50031738707987)) (node (lf 11879686313) (lf 128656283091016) (lf 11879686313) (lf 11879686313)) (lf 1646665) (lf 486445941139456036)) (node (node (lf 53328528777241) (lf 3211631) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184553) (lf 14027432133) (lf 59930565173323))) (node (node (node (lf 1417373) (lf 15906709681) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 10200743953) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 47832447049751) (lf 17249067201) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009381) (lf 13423247432) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 981886983952629915) (lf 3309867) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1499191) (lf 136354072559706) (lf 1499191) (lf 1499191)) (lf 119310502125705) (lf 56631493189671)) (node (node (lf 7084274890716363292816) (lf 10201636888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 2287666513556575436826) (lf 7449731143) (lf 1941613)))) (node (node (node (node (lf 1597603) (lf 15906676941) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 14027432137)) (node (node (lf 1695919) (lf 2039989) (lf 1695919) (lf 1695919)) (node (lf 101716705222823) (lf 15301640209) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 120960977551514)) (node (node (lf 31337759301653) (lf 3211529) (lf 31337759301653) (lf 31337759301653)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (lf 1026932878649892996) (lf 123709890961569)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (node (lf 104465886920854) (lf 139653681234026) (lf 104465886920854) (lf 104465886920854)) (lf 113813212455107) (lf 66527500755017))) (node (node (node (lf 1122439) (lf 16040943847) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 11274616839) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472885) (lf 6241689621)) (node (node (lf 1812127763) (lf 8389492796) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 6510321693)) (node (node (lf 88520954912905) (lf 3195157) (lf 88520954912905) (lf 88520954912905)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 6913024035)) (node (node (lf 10805829787) (lf 3162463) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 6241755211) (lf 16712016101))) (node (node (node (lf 237573) (lf 9372022478413690945710) (lf 237573) (lf 237573)) (node (lf 100616656707747) (lf 15301640199) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 118761685827734)) (node (node (lf 99516339658901) (lf 141304358887615) (lf 99516339658901) (lf 99516339658901)) (node (lf 837765199746654370) (lf 117659019165736) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 1135030266232406172)) (node (node (lf 87421711769747) (lf 3326241) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (lf 468418346611163204) (lf 15906709733)) (node (node (lf 87046200935750735069642768) (lf 3252619) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405433594008) (lf 15906480325) (lf 495455339820105770))) (node (node (node (lf 253969) (lf 17248886993) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 1474577) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117047) (lf 1117015867454570648)) (node (node (lf 87421443301523) (lf 17249050817) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686315) (lf 15302295652) (lf 11879686315) (lf 11879686315)) (lf 4899512387) (lf 69825364418591)) (node (node (lf 4093878299) (lf 3162419) (lf 4093878299) (lf 4093878299)) (node (lf 34638307680279) (lf 126458870415456) (lf 34638307680279) (lf 34638307680279)) (lf 128107668971721) (lf 468430992672604198)) (node (node (lf 8265006124671490523280) (lf 1474693) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 270248416591036442) (lf 16040730831) (lf 68726792478797))))) (node (node (node (node (node (lf 548883) (lf 13429788191944845393964) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 12885426181) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 1712209)) (node (node (lf 385055) (lf 1153052362330144944) (lf 385055) (lf 385055)) (node (lf 31338833158153) (lf 12483436602) (lf 31338833158153) (lf 31338833158153)) (lf 140200551866551) (lf 52233044189267)) (node (node (lf 118209782161559) (lf 9482770506747171569856) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685025453) (lf 17047126142) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 53332690051153)) (node (node (lf 4093878293) (lf 3178809) (lf 4093878293) (lf 4093878293)) (node (lf 252231819058266134) (lf 126459138850916) (lf 252231819058266134) (lf 252231819058266134)) (lf 8560262142083443769480) (lf 131407143297191))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 10773348923200854310916) (lf 16643981317) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 11658900736126696652828) (lf 745555)) (node (node (lf 401425) (lf 2039929) (lf 401425) (lf 401425)) (node (lf 128104984289445) (lf 15704662122) (lf 128104984289445) (lf 128104984289445)) (lf 2398355985748246003744) (lf 6510321755)) (node (node (lf 252215324504653832) (lf 3244301) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 7449600047) (lf 119859250413626) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 1013430876934635680)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 129207314784459) (lf 57731139051561))) (node (node (node (lf 40134926082057) (lf 16040911055) (lf 40134926082057) (lf 40134926082057)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 6174572564)) (node (node (lf 10403094675) (lf 141304224653533) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 125354526933016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 105181121531399715726917660)) (node (node (lf 7969822190145161576596) (lf 3227927) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215908654132681342992) (lf 138551351017536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127008023044291) (lf 59930162520133)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 136901614297257) (lf 6241755205) (lf 16712016041))) (node (node (node (lf 9887797121271134814212) (lf 17248936169) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 15704580202) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 123709622509769)) (node (node (lf 30238247673875) (lf 140754603065534) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288703019) (lf 128654135607336) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 53332690001999)) (node (node (lf 120409073885339) (lf 3162407) (lf 120409073885339) (lf 120409073885339)) (node (lf 11289668611578869858322) (lf 136353804124246) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 114912455614661) (lf 15369543845)) (node (node (lf 106113677910169) (lf 1089543) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399027) (lf 5436465223) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 15906726061) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 14362001413) (lf 3422904355) (lf 3422904355)) (lf 103366643761306) (lf 12396644407632502292496)) (node (node (lf 1433745) (lf 1153051262549885104) (lf 1433745) (lf 1433745)) (node (lf 3837174991453258285064) (lf 13422960712) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200551833759) (lf 423388948615282762)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 15906349229) (lf 117659958689846) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 53332622934096)) (node (node (lf 10805813403) (lf 3277117) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 139653278580836) (lf 105015777091735) (lf 105015777091735)) (lf 58829979623499) (lf 127558852591782))) (node (node (node (lf 1351813) (lf 69826438324303) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472891) (lf 5839151171)) (node (node (lf 1450129) (lf 16712016089) (lf 1450129) (lf 1450129)) (node (lf 128105521225897) (lf 16912621692) (lf 128105521225897) (lf 128105521225897)) (lf 292768064398032928) (lf 6241869901)) (node (node (lf 84122774184073) (lf 3162383) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040468655) (lf 128655343566906) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (lf 66524816023593) (lf 129207314768067) (lf 128108608659625))) (node (node (node (lf 110512261243017) (lf 140203773485287) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724199971) (lf 13422362631) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244527) (lf 52232641372183)) (node (node (lf 1677893651) (lf 1153060608667254972) (lf 1677893651) (lf 1677893651)) (node (lf 102815948431523) (lf 138548666662936) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 1269787) (lf 3244315) (lf 1269787) (lf 1269787)) (node (lf 11879702697) (lf 123158724870216) (lf 11879702697) (lf 11879702697)) (lf 8486466154191170060422) (lf 59930430971941)) (node (node (lf 53328528793625) (lf 3309933) (lf 53328528793625) (lf 53328528793625)) (lf 136902151184565) (lf 13758980293) (lf 61030211084387))) (node (node (node (lf 1286277) (lf 16040730801) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 16912539772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96114251527134608856825886) (lf 119311441666201)) (node (node (lf 47832447000599) (lf 141304359002305) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288703013) (lf 12215287862) (lf 3288703013) (lf 3288703013)) (lf 5570650179) (lf 69825498701855)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058197) (lf 125358956118106) (lf 12685058197) (lf 12685058197)) (lf 128107132035271) (lf 61029942616103)) (node (node (lf 123705863938201) (lf 1089553) (lf 123705863938201) (lf 123705863938201)) (lf 33539064487963) (lf 6375989323) (lf 1071986469458493610)))) (node (node (node (node (lf 1597575) (lf 139104127639757) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 15033171973) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 14027448521)) (node (node (lf 1695879) (lf 6577340466) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 14630920282) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751483038) (lf 423388398255423514)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 53332488618016)) (node (node (lf 10805813397) (lf 3178821) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168982) (lf 139653412798566) (lf 104465954168982) (lf 104465954168982)) (lf 12175256455500821782594) (lf 66527500755045))) (node (node (node (lf 188423) (lf 13503516619794991923246) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 1105937) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 6241804357)) (node (node (lf 1812111379) (lf 2072701) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 12080840728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 68725718605853)) (node (node (lf 101715631349911) (lf 3293455) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819226791) (lf 109964048269376) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 1053962173263995074) (lf 136904835915977))) (node (node (node (lf 237585) (lf 140203773485231) (lf 237585) (lf 237585)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211743) (lf 51682885550102)) (node (node (lf 86321931657363) (lf 8523726910) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204361715875) (lf 102265856147496) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 1135030266232520908)) (node (node (lf 10404224882845128286226) (lf 3244321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953460909) (lf 136352864600136) (lf 12953460909) (lf 12953460909)) (lf 57729796874311) (lf 468429893160960036)) (node (node (lf 53330676293661) (lf 3285391) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184537) (lf 14832771277) (lf 59930564976683))) (node (node (node (lf 1679517) (lf 17248919761) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 140200686117051) (lf 136904298930329)) (node (node (lf 84022336846697872777953286) (lf 141304358772929) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7315234853) (lf 14362771542) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 1286173) (lf 3178801) (lf 1286173) (lf 1286173)) (node (lf 34638441930791) (lf 138553095848026) (lf 34638441930791) (lf 34638441930791)) (lf 119311039013061) (lf 61029808136231)) (node (node (lf 8264866511433774596240) (lf 11274616837) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 279256166205636650) (lf 7449862223) (lf 68726792478821)))) (node (node (node (node (lf 873787397950718084) (lf 15906676909) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 15435874309) (lf 24741763391523) (lf 24741763391523)) (lf 68723839311917) (lf 15101206733)) (node (node (lf 927837191354318982) (lf 2072805) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121824393) (lf 15302008932) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260897) (lf 14765744282)) (node (node (lf 18143619768329) (lf 3227913) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228243499) (lf 139650191573046) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 141302345474257)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 120410416455883) (lf 66527500754985))) (node (node (node (lf 1237127) (lf 17114718443) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 11275395112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472877) (lf 6174687300)) (node (node (lf 3422740499) (lf 8389361724) (lf 3422740499) (lf 3422740499)) (node (lf 58827831877675) (lf 109961363914776) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 119307817394325) (lf 3227925) (lf 119307817394325) (lf 119307817394325)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 7181459523)) (node (node (lf 10805829783) (lf 3211615) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 7315497035) (lf 15638241481))) (node (node (node (lf 630789) (lf 16040960233) (lf 630789) (lf 630789)) (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148527) (lf 14497276054)) (node (node (lf 702645114753925252) (lf 17181958382) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1053937981860438178) (lf 119858042454056) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 53332690034775)) (node (node (lf 102815008792731) (lf 3178789) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405347) (lf 123159664394326) (lf 3691405347) (lf 3691405347)) (lf 360328107062231048) (lf 15638241477)) (node (node (lf 87046201075363972919820304) (lf 3187075) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 9150418326558640242840) (lf 15906611405) (lf 495455339819909162))) (node (node (node (lf 385041) (lf 17248886961) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 1474705) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117039) (lf 1117012018962432152)) (node (node (lf 100615582834835) (lf 141304224555201) (lf 100615582834835) (lf 100615582834835)) (node (lf 11611234469) (lf 15436513382) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 105784551419033653416149022)) (node (node (lf 6241361947) (lf 3195187) (lf 6241361947) (lf 6241361947)) (node (lf 30239992635415) (lf 128657893703776) (lf 30239992635415) (lf 30239992635415)) (lf 8560262142083443769540) (lf 495453140528185382)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 279255615845777434) (lf 13893198023) (lf 68726792478765))))) (node (node (node (node (node (lf 548899) (lf 15906726117) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 12885991488) (lf 2886000675) (lf 2886000675)) (lf 104466222637226) (lf 53331750412361)) (node (node (lf 647199) (lf 1071986469257216176) (lf 647199) (lf 647199)) (node (lf 57727649128457) (lf 12885426193) (lf 57727649128457) (lf 57727649128457)) (lf 140200551866543) (lf 52233044189259)) (node (node (lf 100615985488019) (lf 3162371) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906250925) (lf 102266795671606) (lf 15906250925) (lf 15906250925)) (lf 6778593349) (lf 53332690051105)) (node (node (lf 6241361941) (lf 3211577) (lf 6241361941) (lf 6241361941)) (node (lf 279253966913847318) (lf 128658162139236) (lf 279253966913847318) (lf 279253966913847318)) (lf 8560262142083443753096) (lf 130857454854342))) (node (node (node (lf 565253) (lf 69826438324327) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 680003)) (node (node (lf 663569) (lf 17249018089) (lf 663569) (lf 663569)) (node (lf 128105521160357) (lf 16643981329) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533936) (lf 53332555817037)) (node (node (lf 252219172996694024) (lf 3260685) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 11879702699) (lf 123157785346106) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 1153045214430691488)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 120410416439491) (lf 66527500509225))) (node (node (node (lf 79790579942186610048679940) (lf 16040911023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 12483354682) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808193998979228) (lf 1761367)) (node (node (lf 10403111059) (lf 16980484317) (lf 10403111059) (lf 10403111059)) (node (lf 10994736881380318609451) (lf 126454038577176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171361) (lf 123709890977997)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 59930162520101)) (node (node (lf 855771900802187414) (lf 3342687) (lf 855771900802187414) (lf 855771900802187414)) (lf 136901614297241) (lf 7315497029) (lf 15638012073))) (node (node (node (lf 1286289) (lf 16040927441) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 16643981319) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672815) (lf 136904298930391)) (node (node (lf 47830433718291) (lf 17114710206) (lf 47830433718291) (lf 47830433718291)) (node (lf 3020251173) (lf 136350717116456) (lf 3020251173) (lf 3020251173)) (lf 6644342851) (lf 69825498701911)) (node (node (lf 102815008776339) (lf 3211559) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685090997) (lf 138552827412566) (lf 12685090997) (lf 12685090997)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 123705863954585) (lf 1106053) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399019) (lf 6376005711) (lf 131407411765419)))) (node (node (node (node (lf 1597573) (lf 139104127639781) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 14362386518) (lf 6644129827) (lf 6644129827)) (lf 104466155389082) (lf 114912858317001)) (node (node (lf 1695889) (lf 811091) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325256) (lf 14362001425) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7084410014100092207262) (lf 423388948615282714)) (node (node (lf 6715326495144419672198) (lf 3227907) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8707709976289488486564) (lf 119858981978166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 53332622934048)) (node (node (lf 10537361557) (lf 3277119) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 128658296356966) (lf 101717107859607) (lf 101717107859607)) (lf 50033081278531) (lf 1071984270166769830))) (node (node (node (lf 1613957) (lf 69826438324271) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 17046741118) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 5839151123)) (node (node (lf 1712273) (lf 16711884985) (lf 1712273) (lf 1712273)) (node (lf 6789194545579406164104) (lf 17046683665) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292766964886405152) (lf 8389369947)) (node (node (lf 101715094462613) (lf 3211535) (lf 101715094462613) (lf 101715094462613)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 6913040483)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (lf 66524816023577) (lf 981897982156300482) (lf 16712016103))) (node (node (node (lf 6198790635083801870468) (lf 131407411994831) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 51682885648454)) (node (node (lf 1946329107) (lf 2089087) (lf 1946329107) (lf 1946329107)) (node (lf 129204227498147) (lf 139648178307096) (lf 129204227498147) (lf 129204227498147)) (lf 106115288670369) (lf 139103053766813)) (node (node (lf 50031738724379) (lf 3277083) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953460911) (lf 125357748158536) (lf 12953460911) (lf 12953460911)) (lf 8486466157489772093574) (lf 59930162274341)) (node (node (lf 53330676293663) (lf 3342701) (lf 53330676293663) (lf 53330676293663)) (lf 101716973658265) (lf 14832738507) (lf 61030211084363))) (node (node (node (lf 1417349) (lf 17248919785) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405495) (lf 136903762043033)) (node (node (lf 30238650327059) (lf 17249067257) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094042157) (lf 12483723322) (lf 4094042157) (lf 4094042157)) (lf 3615931174303144902723) (lf 52232909938767)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148056213) (lf 126458467762266) (lf 12148056213) (lf 12148056213)) (lf 114912455614601) (lf 61029808365639)) (node (node (lf 123708011454621) (lf 1187973) (lf 123708011454621) (lf 123708011454621)) (lf 34638576115755) (lf 7449731147) (lf 129758144315562)))) (node (node (node (node (lf 1335443) (lf 139104127639725) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 15033475168) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 15101206735)) (node (node (lf 1433759) (lf 2072825) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 15033171985) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588483047582) (lf 121510733373595)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (lf 1026930679425286276) (lf 123709890961617)) (node (node (lf 12684894365) (lf 3195205) (lf 12684894365) (lf 12684894365)) (node (lf 101167352037526) (lf 136355146301546) (lf 101167352037526) (lf 101167352037526)) (lf 12175328513094859710530) (lf 57731273498697))) (node (node (node (lf 319495) (lf 13503584176538449985582) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 6241804309)) (node (node (lf 3422724115) (lf 68726792364093) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 100065759117336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 6510321741)) (node (node (lf 119307817394327) (lf 3326223) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040452263) (lf 117660629778496) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 7181492323)) (node (node (lf 6375858207) (lf 3195229) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 1679437) (lf 136904835915945))) (node (node (node (lf 368657) (lf 140203773452495) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 15033171975) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956087) (lf 119311441649815)) (node (node (lf 99516071190675) (lf 8523595838) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167055019) (lf 105564391079976) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 1135030266232520860)) (node (node (lf 10404368998033204142098) (lf 3277089) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953460905) (lf 138551887888456) (lf 12953460905) (lf 12953460905)) (lf 44535120453641) (lf 486444291670442020)) (node (node (lf 53330676293657) (lf 3309935) (lf 53330676293657) (lf 53330676293657)) (lf 136901614182553) (lf 15906513101) (lf 61030076801067))) (node (node (node (lf 1679533) (lf 17248919729) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 106115691372719) (lf 136903761928345)) (node (node (lf 84023517438318590189256710) (lf 17249050873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7315365933) (lf 14631207002) (lf 7315365933) (lf 7315365933)) (lf 111063963566275) (lf 69825364451359)) (node (node (lf 2214830107) (lf 3211569) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930775) (lf 139652607492186) (lf 34638441930775) (lf 34638441930775)) (lf 128107132035269) (lf 495453140528414790)) (node (node (lf 8265006124671624773776) (lf 11275378728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 279256166205636634) (lf 14027448523) (lf 59930565189709)))) (node (node (node (node (lf 1089541) (lf 16980484301) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 15101206729)) (node (node (lf 1187857) (lf 2072757) (lf 1187857) (lf 1187857)) (node (lf 128105521160359) (lf 15435874321) (lf 128105521160359) (lf 128105521160359)) (lf 35738356162593) (lf 120960977551514)) (node (node (lf 18143619751945) (lf 3326217) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449468971) (lf 105565599039546) (lf 7449468971) (lf 7449468971)) (lf 47833655337027) (lf 123709890896033)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 139654620758136) (lf 35737953558569) (lf 35737953558569)) (lf 129206509478091) (lf 57731273269289))) (node (node (node (lf 1368199) (lf 16040943823) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 1474567) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 6174687252)) (node (node (lf 5570224147) (lf 68726725247036) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 117657945423896) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 68725987057693)) (node (node (lf 119309428007061) (lf 3277077) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416622121) (lf 126456722931776) (lf 35737416622121) (lf 35737416622121)) (lf 127008023060679) (lf 7181459491)) (node (node (lf 12819112095) (lf 3244383) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 5436448837) (lf 15638241449))) (node (node (node (lf 368669) (lf 17248936173) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 15435874311) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148511) (lf 118761685827734)) (node (node (lf 810733704834072708) (lf 140754603065534) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1053944579064430763) (lf 123156577386536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 53332690034767)) (node (node (lf 120407194837147) (lf 3195173) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691405331) (lf 125358687682646) (lf 3691405331) (lf 3691405331)) (lf 468414498119122952) (lf 15638241445)) (node (node (lf 88521357631641) (lf 3219847) (lf 88521357631641) (lf 88521357631641)) (lf 9150449853405433495704) (lf 8707854109071898132676) (lf 486447590205374506))) (node (node (node (lf 647185) (lf 15638077617) (lf 647185) (lf 647185)) (node (lf 57727649128487) (lf 12214255633) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117023) (lf 9150593986187843141784)) (node (node (lf 118207768879251) (lf 17249018081) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992683) (lf 15704948842) (lf 12684992683) (lf 12684992683)) (lf 5167947843) (lf 105785658228184424664121374)) (node (node (lf 2214830101) (lf 3227955) (lf 2214830101) (lf 2214830101)) (node (lf 34638307581975) (lf 136354475212896) (lf 34638307581975) (lf 34638307581975)) (lf 7969930299079227113608) (lf 495452590436827174)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 16040714443) (lf 68726792429645))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d42673c089106a24d44e289d699cb0af4160868f0d1a053c0a985930b1a2f0a4d3c9dd134d338e27985cd0a31324630e8c9099c30ef466fc263056d30de21f8c3699bb211c133878899b70ef41c94cd983de1b4c3934ca98a8e32a266bc5dd00f21b4c4114cd58bb2144a669c54519a61e1c3318847108a043404e4cd3803615143c3878d108e09b2668c5d90a31333e423888a999b02ac0578a911532199c3954ccb80d201ac0578823111933260228128998f331c5a887a515c5331e3cb879915b1331635086990cc6031c367816e998719742b58662998306f40e284d8979f1b3c5e74cbf8bfe17dc4454cbd88fa239642588e4997711ec4704cb98ce61caa65bc53d0f0d32d63d8878899670d5c26a4cb1845232be12c82b4995b096c1cb4cab8a761982616cc2d13f132a64228786994709043c84ca184d20e5a63ec6dd0e1d30ee28e8790985b30ec44f8a29181200044f88669185931c62308c7e98d728843fa8a1898ab0c642564c3b981230e6071865c9863115c46a4c2f84820e5a616cc4b142930266298a0c93c320f45fa498f8dce157622b88d6851328746158a1880bb0224235893313aa263a02dc5270eed00066298c09144a0a244fe805d140a038c4fc83b5072e00041d889f504c6287461d8c2e80030a244fe805d140a038c4fc8c3f08f628b4224805b13d2008c010800113c2235c09481b5194603e40ee894113ba254202ec05d181228941d78a0d01c631aa02ecc09144a0ebc011802100ba28b409481d711e2285202ecc09144a0ebc1448a0d01c601744f480270046008400089e10252069c0eb80f9142a250448489af0cba199450486630a3a15743068c0f8bce31c2144c0e3181228944fc80e918aa0a245168c7d194228141d48a0d00b627a40118021025207246258a1503ba2544484892d186a28746168c0f13ea1124614c3c918ad303e61483a9185a27d44f489e10702197461882510cca303c044428993f2315414449bb879230e2144c0210046302451283a901c603a46508a050252072402d89e90512235446b85f5194607744a889091376304437e4289804a0084224837f08c2280421384d909ae0cf41e48288994b27744dd4ca187522834635c0270046008409481c903ae285432e86650c8a282435186630e521474302855c98ab28346508a0518aa23cc5164c4b804e008c6254c29912230a2616c24b185931564fc8a0518d600840118c09144a0ea409481c9004a328c46b88d308920dfc23088251402109c65389f5185a0a346528c54994f0f241ab84d2994b00940108c2d051a28743d3853f1411328e01380230e0e1912650cc0901d228941d480270046008409481d7142a19046088893194223c45164ca193d2278422b88d511ae0e042fa86fd064624de4e389178112245c49b4c9f82da1a8264ec4f10a95326e41888d2993314743314c97903601e264ac807110d324e40f888c9923206c4464c6d903e31b2647c47b187d3236397889499171cbc3bb4c898a4e321e397877a990b11bc1ca4c8384c61e22640c485081131fe37388d698fb227c5144c7b90ae237263cc53f0f0d31de41988d498eb0cd404e4c738dd61c4c638c5e911a531be332865c98c7318c4fc4c6d904201e2635c903142931a629f866098cf10442044c65904e1dfa4a4c9dd1291318e44d8a2498c3199c32e4c5f91ae17d446a494b93be252a62ec64f18b717cc4694c598de2235a62bc35709b531563c9878714390a2614489f498a7009c01186230c81314620b88bc989f16ac3504c4d885a1022625c6b90c89312642188de988f15143314c4584c60e5a621c4751779310637088d6987f0ed41ca4c3d8c3e1caa616c79d004a00841464c29985a1e546144c3b8f2a30b261cc35709b930d642188dc98631e4c120876d0f2a1e6c50c8a09186a28141ab8c3113f130de21e8078986b07240eb8a150cca187c39588f111aa28b2619c3b7072d30c61e48233056130be6158c2d91422862615c72f1853009c0128754984f1aa445e4c258a4a1dda611c449073525a64ed896898431ec460fc8430f1d3076296864f0bea1dda60dc51d0c9d306629f878c9343276c4d04c178e6e225260ac62b0dde14b43274c138a3a1dda608c027004618943204c0f980e2822606c8431115302e332872a9813226c4fc4c07804e00842af85e50ac525c64a789d512e13016283875498071cbc3a94c018c4a22525ffc31305852fde3008bf697fb0b643f84bfb90761fc25fcc7310fea1f625fbc33901392fd647788dc97e716b416c801c97e31cc43f04bef8bfe1a625f6c84917d723a446e4be981e603c45f3c24f04a22ece5d9800897cb05742044be38912239a5f0c16d0d392f7e239840897bb14043a84bdb81da0e0a5ecc5070c792f5e125838097ab17743f44bd3907a237a5e8c90b00112f3e3668078979b121c2074bcb8fd61fc418685d100f12f2619a8218924701940ed892313be254a497c92f178f01944868922920f241c0044bc58b5a1fba5e1c00900ca241c4ee8920978324b44ee89ae902f1dec5bd4815902e205403c4bbf8b561a625dec42708112eee23088d4977314fc32c4bb78a0e2d325dac5a709ed2ece044890b13be24ba5d8c92f01112ebe27987e8975b041432f4bab8a7e2ea6131878c974f2c241d68ad2974b2bb45d1c3a315e1) (ReplayFast.packedGroup 6 0x365e54e8d971b8a2ac26e8c0e30ca5371639787950ed2188c3238a33015e02a404f808b00ce28dc4f5808f0c7a13e428385011ae62a342bf8c1d0ef6194c2a8824101c62fa400c84f515021a840b78dc3890a0e6a6cbc6230dce18f427c8d730c9d361e120877a9ae702bc054851d0a4e365a692c89b14f9325605780ad10763252676c84d11b93336326856097e72fcc554889717e62aa46e8870311fe33325f9ca911a222ab46b98d8700ce01ac36d8ced0d4622e445e82f70fe636844f78a370e32240c32e86591512042c0828c5114ea2a1453e8bf30a8a14fc450801d151a2a740fe85070ffe18f4692864497e714745508bf30f2a359a5f9caa11b862ac44f78a371b8a1ddc4138aa50fd22fcc3f54dc5954220943bb8dc38e5e359a6b9cced15622ab46d080af015a02ac046806713de28dc047806b0d4622e445e87f31b8a1044444888d1542216c412879311aa112426c8a8918a235cc5428a7d0d2e05b420382d91142007454e86db0e5e1cac3bb86650a3a146c27b4d8799da2ac455686a31502370c05780ad015622e445e87f30822222441288d50892115c6c34dc5815e02b43f98889111a20ec3d48ddd1549370e5408ced15622ab405780ad00ce01ac3518ddf1b861b6c38c89030cba196454480e30a7e115c54688b911aa0e0c3f988251126221c31e87a91b8937763fa8a9c9b872a046768ab100ce01ac6e184571bb9378e0c0870e9bc31cdc4138d769bbf019c03583a31bbb340c36d4dc39b86038c033806b0cba1c6436d4dc399da2ab4452808d01161a8c6ee8a89092e241438c865d15020e8c6288a85117a104453e8dc3070e2a8405680ab015209041258a79079e0abc1b7814a9bbb019c03589030db534ee55888fb1a763772651c825194537765508ab11b7623526edc83b07d5376622488d499db33b44748d611ad636f446e8aa1104a36443bb851d1baf0fac32c4dd58a3a374e071866299db2ab46e880af01561a8c478872b11ba199441e8ced15193746033806b0db5373e53a81051501373600c8545021e198a6accd590fd1372e3f98dc9904a1faa6e3c3d109a537162838a9c9b87022c51b810f1b83031c2044dbf83ae1c526dec8e9186936ee05780ad104a209c4448809154934ee05680ab1a7536e605780ad0fe61fd4443883b154936de12e87889b6b209446a4db391fe2aa26b9c44908a235ca6d8c45111a936be3de888c9b5b0dfc3be4dab87062fa41c04931926202226d4c5270ca5369e41288431b222a843cd805a9b4b112446c4da381c605026d0cd1100ce01ac36c4d9f8e7e22526b5c0af015a1e4c6b54d9d8f7e29e26cdc825111134261d88d0914f136664768cba9a9700640b68d4a9b2f15fc5464d958c56358a6c9caa5107a22226c8c843107a2a8439b8aa49b1f1ec43de8aa10e5e2a72696c72f1a59363645e84490822134a6c5c44911ad0f1e05580a9020a0f1c0a44d898e6e1dda6c3c4d91511361641288de9b0712743874d81815e02b447b8d7f8f5e222a6bec7f30ea135ee05780a90a7e1ed433585849af31cbc6bbc24b0ef135d608283bf029135ce2048a849ae3188c67b4d6f815e02a40478a3700d627bc2a885190b0135b605580a9073a0ebc0a48a749ad7222c446884310322a843ca8a9c9ad3075c3874d6791422a726b2c6230ca1358e07686509ac302bc056883d101222226afc825110d357635187289ab7188c31e4d59904a1dda6abc0ad01520f1466f4d558a3a16026a9c82511b93546311863e9a1302b4054839d075234226a7c2690f213536134878c9a9716c43504d4988a231026a3c8270eed351637388d29a87188c35c863e9a830d6c1c14d3f815a02a41e282b89a7b149c3bd4d3b8892118426c842d150934e641387789a6f0ed426e4d358a0a1d42699c4fd0a3e157a698c62d120d34be3fa88ba9a5b092c3bd4d2b8c4e18a45e14d298e621fdc28487509a4f0a0c0944d258c4e348e51989eb013e03340688bc29a430d6c44a4bd1904a1e1a485c9df12152436486850117a1347e0ea892f925e022268ec51d0ca5346e0768652981b02bc056806b00d2210c6068823110d346617982ed095d345e3f087db0b7a165268ac8271861344e0e7845509590fae1f58d11913e29f2606c0af015a23a46064d0f8c461b9c3274d0d8f721e1a490c92100c90fae67783ea9a17104445e4d09856e098c54043eb955a2a9454e87f507d6341e54c8cfb8d7222e21f5caad154a33ec4548aa907d62a443328a8d19de2a7439887f519e71e84674490991e22ac21f5ccef07d61e4c67d8cf3154a2ab405780ad00d601a454e882311e2221c558882517f2234c2c486f10d322a521f5ccf3154a2ab44f5809f0c4629f44508a9d0e621fd43a88753112a22e445d850905e6080c35786c3152a019434c89210b1224245fc87df12da0fac682c31f0585340e4818a889a0311242034cff904a234a483c909120d33f6224841109b133ee6798cf9815e02ac3944cf78a4e193a67ac7f5117133ce5528aad146627ac04f806b00ce1a8c36d871919da2a343328673152229d43118cf314fa228454e87310fea18f431f85090a02034406688950ea622fc10182f3178533ce55680af015a33ca676c0af015a33b4679c793111a33c63f988b899db2a946768a9d19df228453e4ced8e6233ae3fa8ce98a0e)) (q (ReplayFast.packedGroup 6 0x290400e49dd947200724edca610039275652e801c939728f400e49c5948e00724e1ca55003926de51b801c935328d400e409381260072048c09100390106020801c807f00fc00e403b80760072018c0310039264e4f1801c812b025400e403d807a0072032c99300c900264c9800892b7264c4ad491f9326247a044c9c50111244e4e2891292b327144ac49a3938a270a493c9d5124d24564ea891492232754488498393aa268a499c9db1265243e4ed890e92c3276c4b0494593b6251249ec9db127924764ed891c92f7277c4bd498193be272a4bfc9df136d25f64ef89a892df277c4b7495f93be257a49dc9df127524d64ee893492db27744b6496593ba25924a0c9dd12810d964c0836492f725f41b2493592f60d92499c97f06c924ae4c18364811324d4044492792660222032c92b00c924964928064922b249c0324009922a0022489c913001124464888008921f243c0044ea587523a92754c731180137c63cb8df099a700546694be7806e2f9a6ffc0411bfd373600a8dcc9bf31cbc6fc4ccb815a332a632c73718c937f60208dfc9c830efc6fb4d6b91d235aa65ec8f31979336647e8cd881ef00d407b4345814a0d121a1c0a50685076605181d883bb028c0ee41db8146076a112c0250449088e012822281f300d407c40f5806a03d212ac03704a9094e01b825284af00dc12b452f807214ba299c0390a6514c601c85308a17009c285404980420122023c021008d1836053860c8c17029c305404b8042012a069c02301a537ce17e8e409aaf02bc6f943c78cde0f1a64ac7a9192932760208c9c99ab00bc66a47b78f6e355a668c02f19a1154602085508a9301042a4454d808215322a7c0410a9d152e020854a8a2f00bc28b40538076014a310c0af0c41037601580dc81bf00ac06f4359815a0d620f9c0ab03e507e605581f8809f00ec02741fb815607ea028c03b00a12ffe1728bfe83eb02ac0fa4bf780822fda087c03d021d044601e811084e300fc138426d807e09b2089c03d0225144e017851281c300ac070423f805a08fa0fbc0ab03ed09ce01f827284df00fc1374519805e146228ac02f0a29146e017851a847b00b411e4239805a08e211dc02d047508de01682369c5b02ac7164e438056390a6cbc5cd1b2d338e0178ce29d4f199c32c4ea581da0e1c1c182411126347668e878e9d4708a411782dc9d43067c36d8077088d3a7e02681489d3b151c3c84e9b8e521c8c0f8867c9d33149c72d4e978b561fa274ac1eb09b93a4e44285fb11193a462d5884f0fd13a3e02685849d1b16ac3014e8b8a7e198a744c6650cb13a1e23388d49d0b01340a54e838c02198a740c231057139fe0b584089cfb0a4c3c44e7b831a135a73cc5f90f0d39de164833a9ceb143c27b4e7383761022738c61d0e5139be405880d00f139b61688406925b24b40444e6b8b3e1fa2734c30105b938662938e189b13149c6c44e679a16134a732c7311069398e1928323070139862348e5f8dda235a72ec893070924a603289c51251396e378862b0c9d396644787509caf067439245d7910a175c4454e558a3a1962729c1ef09b1242e48580089ca31a8c34c4e4f9baa1df2726c0e30a3a1982725c72f0eee2254275852e9333276c4cc4e49862e0c541c04e4785ae101a722c411080d265e4ef89969c8703140c780de9c83085411e4e3f809a050271ec217080d38ee28e87869c7320944734e37849e1cec3bc4e35904e234a719c60b17832f040444e318dc2234a717c2d9080d389e28e8e269c5b06ec0c681f49c5707a40b581c69c5306342044e199c321dda713c6050afd389620888ba9c47150432c4e21900e387e40488a29c3b1aa445c4e1b8b5213da70cc88f0ca5385e481861f11153856207840703222f2a709c42709a5325e40e8c96933b27744ce4e1184c60e4a707c26319b538361ad846107ed382e5dd88d51c131144584449384d20e6a248c493012e1242703c5270ca9381607686549bc71afc6f188bc9c0711a4700c6fb11ad37fe2a485f90c02221a6fec48317ed1b4e36886d300f137ee35286e11ad1110603a8077088137e63ca877a9bef11e408083949beb2cb420b8b409be7175c3104df18e5e33a26f7c39f1bdb0d6c6f5c44b070131d601f8c749bd3212c24388de9bcf0d34425888a9bcb18945ec4ddf891a23826eec1c50cc537163978731171d24b64ee892c9b2f13cc2d84d3b95422fa45568a9d17e61a8c311863d0a0e2a3445c87b11b7127464ee89d097d32a745f48d251b421b245508bf30c46191c05780a90d4618f469d84f90a0e19ec54687b10b0d34ee5508bf31b42188c3648a990d4618f428385010c7e34ec3738dbd156134ee08a8a3313d6193c328870d0e1e02cc2f2817f0a6237144cf4be997e6368431186471a4a1b2454c8aa9153a28cc04f89eb0d461e543978d970cf6045469d863d0a0218fc3bb8c1d0ef6194c327832317d202cc3748d61811203d449989d5128d34ee5f98da11a4a191c36486a315522a646cb86790cf62a743118d3b151218f4284863f1bba2ac44748d609bbb14b408a86e70ca21c3438780b303aa154c04f89eb0c1626c46e2c9df1276034a69dcda11a4a2fcc32386c90d462aa454c8d970cf61da431180ab0152371455886e70ca2038c31f80cb02820efc69d8a809b8b23b46b0cd6107d5) (ReplayFast.packedGroup 6 0x27ec3758c0f11a61c34412882d0d462bfc40487e90b4a30dc4664fb5925a2ec47a38fb31f4a18fa7d9c0d1019a3ebe49084ff1215392e4be8bb0884b2c0c2288af1113a2bec3d1846115da118c232844914f628fc4fc8683084a3ea455a8faf1c96234c4128fb30c82141c5798f91193617cc57e864f0f6231e457a4f919762022448689d706c63e427d9c88f0c461d547d886351ee9392e231846108ca29ec51f89f90dd61b9c4688bb1122e2bd44d28fb10c7e190448687070a0e0d8c0918af31c96038c7458afc9f6324c44a28bb11296223c44986290ea603e409181d31ef2055c17583fa9f5f1e8c53d8a3f13f2033431c890d17621bac6398c0f1936234c08b811f15fa20942f98651051a158457a824115e63eb629f8790921b3eac44a875506c224327d5c7350e66242a7d4c3bf1f520e52212c7a308a22bc42308aed08c611942248b0314f628fc4fc841107ca3eac55a8f8d084a3eb431f88950d461cc4466880915fd3eb644787530eaa0bdc31a870f0e1a06046078f78884b03440668639112a1cd4399890b120e259c4c5825784ae10927c6c7a30dd61b9c4968bb1011224c44c5896b128a095c2128f47030206147c6863e84af0bbc17b828b0ea6300c39a82569f570efc26a833d051609041cc8fa981c604147cd8af49f4f209c5be4fa58c4e18a44854fa3925a2ec4498890f12423d1c27f4fa1842e0b6a7bfc38111ae235473082430dd63dfa7cfc62316d13e765a3844b16393e6e3738d649f333e543314f978cda31a27cac2690a8e3da27c7c7a51f1e30127c9c5070c813e4644a8f8f8e621cbc41a4f8d8c5203e40914f8b829a1a727c4c5070f4a3e1e31e888f18093e1618c832305153e0e44e8a9a9f03139c44a4f7f9222243c4a7893102ae0c7c1fe4f7d8c7e19147a2850912413dee466869d1eef10447bb4f79925a2ec44908f470a12191227fc62709fe18f27bbc14d07ed3bee1c18e631df603da7bacc0f0e190f1e5408a75078e2a427b9c5070eb125c60ab897105893dc63988b629edf141c3224f6d859e1faa7b5c1cf09513da600a8011007d3d9e022828e9ecb047c1474f638fb616f43f04f618c123d7e02285629ebb1cc43fb87da9dd32c1457c89f9147e29ec5818af71dd23d6e44e8afa9dd31a9431286e10d1e235c0a8846307e23ba27acc50715e53d5e4d7860a9eab1ce439d8bb29ea720bc46a4f518d5a3bca7a7c53f0f623d3641d87869e9722745c64f498b7e1c527a3c6bb0d6e2f1a31cc88f0c721d527a2c6270c52241a7a1c6b71e453d063d28c049e7f18cc4874f3d88a2235a79dc931128a03e279cc80500ca273a79bc4e10a653cd654f8a5f125d3cce3d38b4e9e6301140eb81269e5f041432e4f2d8e7a3cae31888949e53076438a4f27849209145d94f258d4e3c8e304870c9e4320644414f1f877e3c7608283949e370a4414781ff04ad3c6619f892e9e2f11841c14f158c021522789c5f90c413c462328463125d3c3e39888949dfb08842098341057a3bf2786c0e30729054e0a98bc29e1724f44924f098b922482783c9d710693c1605380a30e253c0e5bc8b5f0dba2db254aca95002a004400989c299cb33943ed4eeb9dd60552780c1a7017605dc0aa4eff8a0214c277ec7f905f13bee4a289309df3076448a89569def00e42f585310012269277ac6b71de7142431e4ef18dba2c8a777caf70dba2bd2776c72f16dd3bae4a58bb09dd31a9444a863f0d1e1a3439987350e1a02d42f18bb29dcf18943284ee595e20eb45684ee395a20e9c5764ee187d21a3a76fcedf1dc22dac3788b5c9dc31b843738b5a9dbf2e0c5b486dd16ed3b761ad83809db72dfc3548b729db3112c76bc417094d3b5616c8e148aeb15d42bc88869da727546978a129da33b4456983b1156d3b461d483a715653b3e279869e9d9b2c5c3fa8b129d970ec402282909d932e343d18aea9d8f0ccc19b82189d8b099c3c84ec385b239bc3f54ec19cde1fa275fc7b10f0d3af6020803d0cbd34e639b8d389d672df43548b709c1338247594ebb88a211845844e0991ae3ab47044eb79d6e3ae65cd87f517193ade5cd8eaf17193ad66e287f50ea13ace58f855d160d3ac650989d51d5f1cc43a84ead88c2235a696cb8d15d62e546968b1c9d57219443787e880a702a40294df396f21aa45b64c4d802e0cbc16d8069002129c656080ed161d29b6085839494d30bec3f54a65808200fc3c84a618e5e092c52ec8950ef6192e325838494b3085c1c94a4b842a292a52ac5ad09ed294e3f483010fe1293e0eb83ab095d292e17e8236948f08846014a438f2a30aa00eca0f003929065038a46947b27fc5214a2b9456290251cca17147928de5138a38946b28bc51b4a13944628d24f1ca0b13c5277e4fd89de93bb27cc4ee49db943e276a4eaca1b13a9272e4fb89ca938b280c4e249c39426270a4f7c46f189902764f7809c936f27bc4db49a993da26a201dc029007500c64f280309327007c4c949e7805a37ca029c02900a5013e014804e80a300a4028404981420122023c0a1008d012e050804a809300cc02440478066011a025c033009502764f3809c802b005404e401380260272008c01101390076529801c948f292c00e4a4394860072520ca6d003928f652c801c947329a400e4a3794e2007251aca650039278e527801c93bf))) (q (q (ReplayFast.packedGroup 6 0x141c4868f910abe1c2414184aca09b11440eb8feb095a1054209833f17623d1c5e386090e293fde0828ff72093151c3314ff7877e3c7423c8ff6a08f11242308f1f15d9083e5808b0304ae41245798af916062c1412b820f156a411c7bf4fb78cda3cba7bfcc7f1f6e2bd2107caf9160a29ec51f89f915a2095c8268af108a237ec0eb8feb11ae317c46a8c7f095a105420986ed067e3ed45d889171262000c0038361129626944ec894502ae3dfc29783fd01f20b041078207024e20d4143877aa09b23ec581504b8e7609143bc504991f63b927f5c4511fd5411e22888fb15e14116293855aa087247449250418c4a18f281fc51f206d40f60ea81870e1d40ee05980f6a0730c5c147501fa03e076a81bc62d0c9d40d63ff903390022f1a818c6230c9d40be3da8c78a05b3e944cf852ea05717f42d850278d56409a814cb970e622e22813c14f0d1d409634785bb0d29408e022855ea043076480fc92712ad407638985c10e1d400e3d380452005406e1358790a03316243f4501784ca0e4a80ac5f30ab5404e0228f378ac23cdc2b1501184963b72807c7ab18f1403639a87330b922f0a805c3fd07ee0ba418f8f471761402615d87eaa00f029c0518714a00b106445d82eb07e93b8623284631761095e12b8ee11609400e60785f30ac13ff64008a469e2f0d6c78b4ff788ee3fc27fac8d708c6119445e88b90e1a3dd420c85c3125d3f2e1fa83f906c6055a770cfcb15ee189457c86e10d72235c77088bc9fe7106445e4fcb95f23f2c5808ff51fee235a7e5cfcb15f22b4477183ad07623ff455a8af90d7229ec51f89f918fe235446b8c5f15ea209437681050cba198c33688bd1172106420d87f31e523fcc419882f15fa2bfc2a387a92003220c3f48fff8b9618827fec46308ca1ae453d8a3f13f23fee45e88b90832106c7944ff9882e3fae0eb84a89f972be45688feb16023fd47e588d69fe329f400880150026277a7e5caf915a23fac58086b9117a106c20c88b91fea235457c86e715ea1bac37687f314f628fc4fc8fcb17623fc45e34ff795f21b9c57a86eb0dda1ae445c87f3117a106c20c8a7b147e27e47f88bc7176223547e5c825106620bc57e8aff0f5e3f2a7fac45115e2118457683c108c6119422486b914f628fc4fc88bd1172104420c841b09ae07247f88bc717621bac3874ff18ffe226457d4feb95f21ae453d8a3f13f222f445c8c511eea104420c841b0fe62bc47f58c7f11aa235c57a88250dda3fc47f98f65106620bc57e8aff0f523f2e3f48883195231e47e54f658d722ec449680891f6a2f1c4ba89d70006001c3fd85c30b8e0d1441a87150c8a1e747938f649fe7209453d8a3f13f22bec3ff8fef178e2bcc5d888331f522bf27f8c6b911723dd445e84110832106c6288af11fd631fc57a88d70dda23544128a7b147e27e455a8f29062220cc417832315fa2bfc7f88edd15d93fc63f98a7b147e27e41f18fb715e63fbc57d87a90f1209a43f5888505f60b6a794cf75125a3f3c4a885c31e513fbe7c485070ffe087c7f6cd2b0c793fae3f986b914f628fc4fc83e3089211942318bb1178e13fc3fd85c30b8e2bfc38687150c7a23440e4888f0c523e9426c81fd06aa0d3c16d87eb10762bf43ce8f270ef13fa61fb868911ad3f9e2cb89ad00ca28c40044fe5835a02ec0ab4fe3808a049a7f0c1b30352049a7efc1b70dca2ec27eec72f0f321d527edc01313953f660098a369e471af47914fd78caa193c05f80f49fab02cc31786509f9f2f1c7e78bb09fa7209c5c84fd18c0e1c4a7e7c6eb1eea303c35e8ef90e253f360118021000204927e5c5a50c413f2631780bb0ca13f1e4a781569f8b06a43874fc383620fda7e0c94912413efe3eb82c49f7b1f0c4594c5d8df231727ddc5f30c9d3ebe37c8c9a9eeb1bac7ba4ee9925a3ebc5d842579dd22c145818257112e2c027dcc509125d3d6e3988afe884b03440944257960629ec51f89f915f22b442128f5b0f46235446b8c7f0bea1bb457a825715e23b94486821f04423e3c19f8323095a3b743848aed1f22075c55a4f919f6e041457986630a0e14742ad4f8f925a2ec47a38fa50c7e18f428485011242033c485490d94f628fc4fc8f85176202244eb8f8f1f222ad40eb84a9082a104c7bc80cd0c7224327c8cfb715e50a161258aec84af2b4421287a318fe2bd412b821f04423e441d88ee3050a2ad408286630cba14743368af31f63141c2af4f918f4631fc57a88d70dda23542fa882514f628fc4fc8f91156a3ed4419831906462bf4147804515e63ea63d88c789f2331fc57a88d514fa27ec7c8831110660c8c57e8edd15da0efc0828e411f320e5a7c8cc7f15ea235c37688d50bea29ec51f89f917623d1c7db8af30a0e3e367d2863c84af126c56884250f4631fc57a8a7d13f61a0c12b839d07623b8c55a81051f523904331865d072e11dc3368f9515e62bf43978c0484af1e8c63f8af511ae1bb446a85f5104a29ec51f89f91f0a022412b89d71f1e2bcc7db8ab51f1a0d6c1c0824b04823eb457e4f8d8f463e1437685f51f1a3ec47c84fb78cda197407181051a822bb212bc639125a2ec4044898b121a25ac1b180b3016a033c1c1825707ed10965818a7b147e27e4224846508c2118c2288aed15e2227457d8fa9156a3edc1d88425043e08847da4fb794fa) (ReplayFast.packedGroup 6 0x3c006800b1396286c28380450abe147475882d7107609b43c84eb19436003c006800b14461fd475844b9a22628bc00689fb113e00b40158257084e0dc41e488a100de01c4203844908e211cc25e84b911aa09b404e88250f2217f42fc8bfb1046222289fc411227b1a8c45e513b905a24b289cc5fd0f2144de2348383226b06d446b51338b8a22e2898c0b502a944be0b5869ca25b11a40748382a25700bc014861f0cca161a2acc1290ab2182a894c6e111ae1a3c2249127829a1022892c9151319447647d8cb284af003c006800b04ae3d9688e8a2a84af280c7b289fb04ae3fa644d8a2684af27fc88989fb145e11841ad802b0052003c006800b005a095c1ce83a906e227cc450841103e242343398a1b028219a45058113141e141c0e086230c7a1a8c7f490da84af11841ad89ed13ca007c80288d51d5a317c1c183811cc606d4044892d12e6228450d825708362484891c7ff0d8222e212bc3f51a5e095a846c02b005242327b2c00f001a002c50b89df222628bc50189ff08c20d6c24d89ed13ca00ac007800d003e002c016889b146e1ae46858371073a0f241e589cb13ba22e47bf90051cc2235462f8e631ec944862718594a23f003c006800b223b227c4ef44b1805600a425a84b10281444e88991189f8b1ba47e2511b81e6194288cc8f311b9445e48a898d084144560b586a10fce103a889d0dd08fe444647988e0a21f10b4203510d884e101a885c39d055d397e2328e5ea21301145055107895a0604253510591d62372881c5bf0b82356a880d0ff0952060c0bf8d50a1ff06240c28d50a1fb19b432e50fb89c214c287cc25f08ee0e6287bc4671cc6235287ac2d70fd543ce22b8380a1e316044f150efa1d222e2876c88f13da279400f86c10d8618d43a887551002087c69550eb8e921902874c8950e8a18f2873c60b03a61c52872c47b1891372e6e58a12a1bf00a401690dea1c707140a050e18392050286fc3570571437642588490139436e34e89c2a1b33d144aec95d0445435e3c4832906b143563c3878d108e09b2869c7330e6a241a868c8090fd1433e2848501178543363118d62a197070434e50c9805600a40f281010281431e0e1848ea18b07cc0df88e09027200420e88c09023204c4088078a187092c39c8385218303c448750bf80ea01cc41150bd8f3e1dea85dc7c30b0d42e6295852d176542de2248408a16b13c42a850b38dca3812858c0ed159d42be0c9840ca15b102417f840e86370c6c10382c2a157102420683311cd142a620f81d1095d429e1c1909308aa24b2852c485080d428e54c8013002228e2850c69d0d42067c2e78078a13f00e45e39096a13b22541c183810e7203940748be6a137215c47350998382043a84bc5f1212b06dc5d8509387060c841c250918c5a147c329508f8026005401e508d83e2052a845c6f51935422641d8788a10f18ac44a50858f9a200a262c4c51921420e05380a10ac62a2a840c6f511a541fe1a28f1aa0fb1bc45af507b8c3a1cb283cc35509b141de312868ea0eb0d544445073868a0a2a838c62d112941be10082e7058941b62988652a0d70fd43e888d4a0d325247f2506781ee0e0a28ac56909e21452832d065176124de49b86fca0cb3eac44a506389ea17f42a450618196190282fc0ab015e2fcc39450578a06156a6bac1f10cd235d266cccd90d92415c34e81e902de031c32e505d815602bc395505b807200d432950599232012282bc6c90e4d414e03289b4a0a3249c5d889c10dfa18945e3904d8a061ab431e4ccd981e17c42b04bb9999a049a12bc2070589083e3328bb88173095c57c820f017224045788ffb8d7231427fbcf3d15e13fce3bb888f0c9d3dfe35f8f29883622f2486cde31e46248205cc20f116a2c1453d8a3f13f22be456882571602241424d80b91fe61bb437586e715ea3ca457988d51efe2bb4771835b07063b74731900501c6090c5d8892d12ea415c331851d121a257c3d380451d9603942af822509fa242a7bfc6e715ea1bac376849b14f628fc4fc8f7f104e20cc5d8892d130225d482b8ff70d723fea7fbc7a707620114765828f0eea157c2b085bf0e0a22f445c84190e9e200a7bfc373093629ec51f8afd1efe3fdc55a4f7f8f4e0ec40228f7f208f0c64191828e9eff24b4498897512d2415c78d4f29960229ec51f89f915f22b4446a8f2915da3b8c1ad8edd1cc63dfc80282431f6a2ad2794c49b14f628fc4fc8ad120a22bf441986b9117a22e420c841b1e520ec47b24ff391ae02e624d8b0114f628fc4fc8af915a21194230846315da413437586e711a23b84496893115ea257c4ba896920a6411c55a83b11fe62bcc02290571d963c6c147904b01721cbc112841905ea22ea05cc0450eee147429086631e4e038c1b181250172225282bc34505e2415620c88ba9fe72b448298a7b147e27e48288afd20961ae47f98fb4a0a329f43d89050a0a729f456887930f4e1e745798afd20a314fc6698d4d0cc6042c4ef504f8ffa22ea826ca7b147e27e457c8de30d723fd2107c257160623dc107500b87561c260eb84ac841f2c0c5828a7b147e27e457c8ad104ae2c0410787a711f62bc477284511e7a317c46a8c7f0dda2bd48268ab5121a1c245764f9184f6157a486c35b07063bec31480b30176402c31f4709820a198c28e889d15f6)) (q (ReplayFast.packedGroup 6 0x3c006800b22e228dc4ff8fe904ae281c7698d550952464c25382f10e16278c8cd919d141e272c19f91991e12188c3d189e5003e247449e804901a619043a78501051a090c4874f098c463b4c4ff8fe904ae281c4f689e5003e03b40e58d63070e194c2f88243125a3c24774519da2a2095c503800f001a002c336866513ba075c50b519b9da627fc007800d001645447f4835f0706039407889f30cda00728ccc00f001a002c8a88fe91da6095c50381d52202285c332801ca32f0d7c3148894a32735548c95195805200b43e382b28e1735543859193801e003400589fb230b22ec8c7470b801e00340059171146e1e8412b8a071fd23b4c4ff8d550952129c4f689e5003e0bc48c281830b92249449089610e160e1c1c081a711220d7c1ae890f09fa1d541118283067e158c2af85e512591c2e4f691850b92007c7f48257140e3b4c007800d001645c451b8d55094e0bc42548183178e26c44bb87a1062a0d0c13e85070ac6157c38591918bca18328c2cfe904ae281c769800f001a002c6aa84a705e227ec8c287ff231f227c5155185801e00340059171146e1e8412b8a071fd23b4c4ff8d55095227b44f2801f0a0e191431e817f112618a43138639124a0e040ff890e9aab27fc007800d001645c451b8fe91da627ec12b8a0713da279400f889f1456107c20e9185116e1ffc4908d550f42141c322863d112618e47a2918d83fe0e026aac9ed04ae281c005800d001e27ec208889f1456107c00f841d230a1ffc5e389b1124a24f445b89ff22a2278c6aa8a17231227cc3368a0f0c463544874918b86be034a8c4c1d71ad2461e38a85e70c154616005800d001e27ec44f8a2b1172095c503800b001a003c4fd8411113e28ac20e841f13fe45c451b8fe91da627b44f2801f0d721b0450b89251aaa282c8c08cf311221cd439983830166243a6aac9fb005600b4005800d001e0dc44ff917122a2095c01780290cca19cc30f8a0f13ba0f7c31180ed0f8e3554329518389f62f0a8c0c50719e6223c3204ed39da61044005800f001a27fc12b8a070896271422b8a2f0892101c03788e7109620f416e517f8a4e182a8bbc7f311753b4e007800d001627ec44f8a2b22ee2284769517784ae281c4ff8457145e112441e88df11e245da8bcc8a1143545de50b800f001a002c4fd889f1456454e35c88bca2a3454450b800b001a003c4fd889f14561ae48bc51518016003400789fb22a6227c515889b114228dc50d917722a222f28bbc00b001a003c4fd89ff113e28ac1ae835f1126224412b8a0713da279400f841f083a45fc45b9176a2ff27b44f2802f0052003c006801f001622e467986a30d5e1b044f189c3124a187c2bf8699121e14742c4850109dd4546005800d001e27ec4ff889f14561b043618257140e454451784571fd227b44f2801f1176235462f88d70952129c18c81ab05e224ba8a8c00b001a003c4fd889f145645e435186b9142e4544208917f22b723c48ad51518016003400789fb13fe454c1ad89c5113e28ac8bc86a30d72285c35789c30d821b0c1ae835f1122095c50389ed13ca007c44d88a10d3a28dc50d816b22a245fc20e88b7124a258448785010ea21d5c3d18222a2ff3fa412b8a07095207244788726a2fb27748bdc0ed070d45e64ff915306ba0d7c44989fb04ae281c4f689e5003e22f445c841f083a228450d91778ffe249448791758a0218f28a9c00b001e00344ff8257140e454c22589c508ae28bc22489fb00de227c4508a2b11ce212c41e8ed305ba39128a9d1531fd327ec12b8a0713fe0e8c7f4517393da279400f877b0ef217cc5d88bc70a123f743a8821f0b923e328b8c89b13f545be35788bca2db142478580d2a2a727ec4508a1b00160034007889f145627fc1c180e30702095c50389ed13ca00ac00f802d22da12a42568411083e10748a983710cba283c07680f113e60f3c4e5824304ee433c806516d81c600ac014800f001a002c0e4814313ba03b432e801ca2d71894357863ea2d30bb4253478f84c21e3a8b3c1d5095145963d98788a2c70b5c20751618be21dda8a8c257140e27fc037800f001a002c224844b138a101c8a888e6a2bf0cbc3f5515d8672125a5e6c2d71799456e22488e0a2b3091c1c05157913a28aa8aac8f111b9454e19e8241005200b43c9827f056627da291c6f90a46193a8a8c333013a214c16e514f8a0e282a806c9ed13ca007c6ad8759201a1d528a6c5270ab61814391514b8cba198c332851d1f62282a8a4c9ed13ca450e46b8c5f126d45064859096a2271b746b14257801a002c00782571f7b289c44d89de897324047de425784ae0f8c4ff9113145e126c015800f001a002c01689fb113e109c515837111420e741e483cb1436272c4ee87a30972276c397824b22821de43ff88010fe61cbc1f189ed13ca003c006801f0016209441888271066284c3f587e905760b5c8a188bd0d5e1b0c4e18bc70b562ec40d1809ca2871ffc40089ed13ca007c45b914301a2060431f86450246224c3a780e904223e945d851418f4622ec45c8a470d821b0c8a144b984ae002c006800f13f6227c515802d0056109c1b888a114360f244e583cb13ba1e8c8a084b8a28727b400f9116a28301bc007800d001645044f187b12286451e16e9145908e0cbc3c4514385ae20ec1368788a283) (q (ReplayFast.packedGroup 6 0x11e404e4f65a2be09ba48fc7812336286c38590e10056003c006800b005a27ec1b884111a5e22ec2588a130fe6285c48191c88f03003c006800b1ec91c2e385891f142d1c2e8cd8a1b1416141c007800d0016474c5078d5b21c2095c38590c90f02277a4fbc16f0d391e06351806d0056003c006800b005a227c1b88427145605bc35790da8e17466c50d8a0b0a0e003c006800b22e21c2c3c991d3141e356c35190e104ae01bc015802d0cfa27dc4fd889f06e2109c51584111d6222ec3f98903229a287c135878105b61faa8e9ca0b0e161e4c12b91d5072a0e4c086919b1436141c870806d0056003c006800b005a27ec44f8371084e28ac208816f1d62474c45d809d0fe6457e19b915ea3ab466c50d8a0b0a0e003c006800b21c2095c036846f08ee11e40b7809d1eca474e8cd800f001a002c7588c4f1386471631286af0c79470e26b887d09a53ef631591c493ef095c0058393072e11e4088470b801e00340058fbd21c21c2c86f89f68e17466c50d8a0b0f42229487089ed13ca00ac007800d003e002c01689fb113e0dc42138a2b082212c48e188bd0d8622ec6978507142e43b43f988011426190449091d313b61cbc7ee870b112a087c4ee80b7008a46fc48351d384ae01bc006883b0f121fac13582daa3a3209c46a51cf8c0a473619e8886a35318142c050e1a1c20034005800f13be01bc036802b005a0dc444f8442a1c300ac007800d001600b487091a8a397095c2418481013941168cd8a1b0c0a187c50585072089438688f90e0a39300bc014800f0c3e44ac2c088830c0220ec2a851c58de219428dec61711054386208800f001a002c8cd8a1b1456438445d87f514454386007800b001a104451590e113c6471412b802f005222ec3f988bd0d721abc50b89c30c3e44ac8d18581141e14742a886230ca620ec07187eb07fe0e52870d1c5001e00340059171146e466c50d825713da00a400f802d0f42141c8e188bb100222f435186b90d5e1b0c50b89c300ca46f48d189b5145e471c2b1855b0a3a3d344ed852721c200744ee80450d3a198c4fb81c1056a097c04e51c7981e18328e2c00f001a002c8cd8a1b140e095c4f689e500de01b4015801f005a1e4c4fd8371113e10442218a2b1a5e284c8e191c5117622f43f988010d721abc3618a17138624848d191bd145e471c5058507180a223c39a87330e5e19044838a1f019a20ec4f987eb07fe0b5c1ca81010139471e3c9919b143627b4007800d003e002c3e387b113b61cbc8e387eb104a23543bb88d308b2427a8e3c257001a0ffc16b826f072546f647891bca38b003c006800b005a00ac4fd83710822466c50d889f145634bc509806d00de110c1f191c713c6466c50d87932386095c1b989ed001e003400f800b117622f440087470e9e1b0c49087c7238a272c8768640a38f466c50d87930822470c1f1825706e627b44f2800f001a007c005850711761fcc3a388bd0d461abc36189c3100224848e2864121da3d144fb81ff0f66276c34e8779080637228e2c637112a02dc1018934a3871ffc36088c0a383246402351bf8a42157a8dec2572377121447051b981c6048a8dbc45b125d46d624289c4a36723a447051b18c561b7432851af8c4636a28d6c6b91ab512ae006800b001e12ac7de51ab8b56372e41f87e8895712ac6e58a16a3530dc44ef51a788f63842878c6231129372e1ce891f8056003c006800b005a27ec44f8371145612c62089152895722941ce919b1436095c037802b0052003c006800b005a12c44ed87950e5e12ac520870b13ba0ec44fb89fb06ae437c44f8371055e1f1c5158411084e090412f8a0b1a5e0b6c3bc8dcb19e512ae8cd8a1b0e5e1e54381839d0056003c006800b005a0eb41d789fb13ee27cc44f83711456104425587c7141633cc28387ff21c21ddc2ad855f0bd21834023891f1369438612b800f001a002c28e8527003a423608286690cbd12ae8cd8a1b0e5e095c0178029001e0034005802d05720ad419e834d04821dec28e84ab072a04140808a0f013a149c30b90f08957095c015802908920e4487084aa89630e7412b8029005a12c450383ad13ee1ecc13182b489630e7412b908d08ee11e404e8845096227dc3d990de8963095c23b8479013a0e74015802d076227ec4f991a706e20e44258508d9206095c452839d005600a4007800d001600b41c98e1104d6272c1d889fb13e6227c1b890c91aea42345158411013a19cc30b88bd0d463a6a8d3c257072e1e44071851d0a8e283c8d2c6230ca51c2e12b80291aea4234339870aa34716ac72888bca343214c473519f835206ac46b519d8722198a8cdc00f001a002c45089dea33312148cac8e710ca23828c9c3bf22fb04146425179820a19a432e5151890a239a872c8f321c93fa60f9872a9e130cd41374ed3877e07c42694da384de0e6a6aac393073604141f049ff8d4622e2385ca0b005600a4507867d0cf2188c29381f11b46194a18ac321062a129a12bc9fb22f2003c006800b1da627fc7f489fb04ae281c014802d1aaa129c254833d0e16278c8ce8a0f1e121f1c8ca82b904820f3c8be4f0984ae281c7f48ed3001e003400591511aaa12a438589e3233a283c8cd84a723260bc44f689e5003e272c19f91991e1227cc3398a17039e467c49889250dca170c2e4870ca33f) (ReplayFast.packedGroup 6 0x3447d986ad178d01b6007800b001a40348cd8a1b00e2272c3cc90db0e5e1da40158c0513c63ee451386710c3e01b2864c0e70ca53ee68cd8a1b001e003400589cb1fba140428487990e5e40344ee8071141e18ac86d8a07005612ac4f689e5003e22941f08c1d206643243bc90351f723e146a88bb10d622f1a864c071141e466c50d90330c56003c006800b13961e643978c1d13da279400f8f27019a41168b5918ea06703ac8194fb9819a0344146828b02323ee4819c6f31ac94036007800d001600ac7f48256805b003c006800b0056095c0168fe98772277a016c071141e188c8cd8a1b0d061c0c007800d0016272c3cc90db140e1cbc01584ab04ae277486483bb146e30745018fe90ef2209480680eb01ce40cc016821f18060a3414587f302320cf47dc8d510d86411444488f9145540ce41290dca01b466c50d84ab21b6281c007800d0016272c3cc802b04ae43241dd8a370e061a0c4ee8fe9206a01c4507872f0ef220945018623183a3594819900d03a245cc86ec83322aa28ba81ac34104420a2a806c071141e466c50d800f001a002c4e5879921b6281c25589ed13ca007c091812701a203347dc84ad05160c9410f90b89f73466c50d89ed13ca007c1a0833f05063ee4806503384ae003c006800b03961bec0db8a2f0952239c2c791b49fd3280c0388a0f0c46466c50d800f001a002c4e587990e5e307486d8a0709560924122802d1aca3fa40e581b71fd7049c13e84ac9fd30924122802d0c46466c50d879913da279400f8bb1217225fc0668d510c82247c091850904f607443629033180500b64f689e5003e00b2501c071141e188c8cd8a1b001e003400589cb0f321cbc60e89ed13ca007c3298df90eee03ac07382491e4e2ec428084ef12fa1d442de87cf0b31247e8cd8a1b0c46190428087990e5e27b44f2801f024a04a407580e703a23c9c146828f04420cfc8b948b18f32149c0c5c507204501b6036802f0052003c2c3857f1162154404c8fe880e3466c50d800f001a002c12b891f142e45e44ee89cb0f3201c432e914b0cca4422038d19b1436003c006800b0056095c25590db03163fac517891f142e45e486483bb146e280c44f8a2b13ba272c3cc872f0ed227b4036801f01c60e341c7810d00e207cc81a8a0b0a0e30140228cf31ebe0bd409287ff238e03448295035a336286c397800f001a002c332912b0c3e1964395851d0a7621f46a3809d06760b5c509491f9fd628bc007800d0016247c419883113be436c503802b2336286c12b89ed13ca003c006801f00160ee444f89dd1456075c35c8d690e2a22e440988bd0dda170c20f892e923f095c8cd8a1b001e003400589cb0f321cbc015891f071a304c331491f9fd628bc12b919b1436003c006800b13961e6486d8a070e5e1da425589ed13ca007c48f809b04de0e6c071810513ba43240eb889f14561de43bb88d511a6049c124909704fa437c8549034923f1da448f8feb145e095c8cd8a1b001e003400589cb0f32436c503872f095627b44f2801f013a0c4486e89dd2192075c44f8a2b0ef21ddc46a88d30482425c1cd90df01c620043ff8127178e09f485450dd84ae003c0828f2f0cc619b42a550c9801a002c00789de80e3247c037800d00e2026c41f860105ba19643318407027222bc1b383e080e301bc036800f00e2027442083330b62101c34c88cb06ce111a7f5ca0304ae1da424290dc9407062c34182570c8e003c006800b21b6281c01584ab140627ec1dc89dd1fd643245174feb8b1e11446d88feb095220cc0e59148a19312ac86d8a071406163c007800d001600ac12b89cb031627ec1dc89dd2336286c3cc876900da43248af8a170cca282c022914b071a0434470816f0e321a728afc1d70952112486ec91f21ba239a864c2572336286c39786590cba14741c68e390eed062e86d8a072192280c0c5858fa30a27ea0c5c00f001a002c8648a0322be466c50d89fb031620048c7418b801e003400589cb138643240c58a0322be466c50d879921b6281c01584ab04ae27b44f2802f0052007c1dd83b9146e27747ee821f0c4a190431e80d1019a17243528bc71242285c48391a313c619942c7851d237f187c2bf458fa336286c39789ed13ca37e4277824904ee163c5d8844f094d468e02291be8317280c8cd8a1b0e5e27ec0c583611801062e501825721b6281c8cd8a1b0e5e00ac007800d00160ee40c589dca2bf436c50389fb22be4616007800d0016105c8c7515f801e003400591848317466c50d89ed13ca007c31285090a0222541b1890f124a1ac40a781d101a2062a864c00b001e00344e189cb04ae43242248485239628bc2f089df21b6281c8cd8a1b13da2794007800d003e002c44f8a2b11ae235437b8833176224b486f88010ffe24848a6c41f21c31ad445e50dfa336286c3cc90db140e1cbc4f6801f1176291c3a888b9083e17145e350c9801601b43b4891f02e2003c00689df0016003c00689c3113e432286dc02b04ae003c006800b076a277a864c4091456368e208916e923f095c0068097021a368a3c0c6f711ad1c2e086839a805b03ac07390b880571c2c870802b0f8e437a015c00f001a002c385891f0f62277c8cd8a1b0f02438412b802b001e0034005802d06e2104445e88bb1a5e1abc3f98a131386468c7b2839308ee))))) (q (q (q (ReplayFast.packedGroup 6 0x47ac54c51ed8c161c4a8f5c08d0116023c311864f1ae613e4671863d0d4a1a6454a51e78dce28cc04f89eb1bc622e46a28faf18fe20043ff88331f8a24ba507c0af015623e455687250f2a1da43238a33015e02a404f89eb011e1a8c45c87f30fea2a94311863f0c7a283c27c8507104a2a348f3857ea3d3161485a8586a3cf154427a87e89c2702b40558e12a3cb11bc8f2818f17794796450807308de0ed41b88393080e102410b818d04720a4c26951e3882e2c1a8f0c3571109192e449864aa3bf0e5c7848394a3bb006406e51db85b21fba8ecc42f086201e28ebc91713b1475635486e10d212f263f1830b179238528e9c1690d393cfe2ee819f00f118c63188f3ea397211430151c98d1a41dc46b85ef035e02d40bc8325124e24c45d8894f121e3eac0aa91b586c22252719c6e11c6218f4284850720ee235c7ba870d035e0c947194eeb8d2a1a340d7817d1dd5466e3d9918584c21e2269ac7ff1a6945ce791870d0e1e181c0c0892ea2e311fc470515f91da453e42c847d11bd452e54080130022005451e514991f645061ab888ca25722f488fc7070951442646a8c5f233e0c645d850f5968a2cc46f58b1aa1db187c481872ca1bf009c0128758a1bb1e243c3853904d20102864d19706ba243a854c065139e200a651c4611776328c1c049dd94ea004c00a801113b942860ea86bb0e1d42565b09011164540de27090368017002c850508f8016423a408c00b10213e560058f949ed3002c7b44f9980163e62761c00b1d853b560058ed48127002c0494ec180163b02048c00b012100f6005803c812b002c04a403f801600fa75ec00b1d790106005804094cb002c5324c978016325a369c00b0da538560058e149cdf002c7374cd78016335a636c00b18d930de0058c36979f002c5e74079801601e25e5c00b179520560058814a01b1bc44694fe9867a0aca7dcc19102dd3ece17e82da9d63065426c4a23833207d250fc5e72129286e373870c942f224405b88d311aa1ddc3bc84e104120c848a04a0f917222f446988d5030a0bdc31e85c71252273440190ef036e224405b83e50eee1de42f8820906420de4044892a9417002c01f80410f261e544ed883b0f15281e60e89fb8a5627962cc84ee813b1cbc12b809d0b1e27924f9c61f0f6216024f6c6530be2194204ecc03148e02724f2cf2717620a2c1788bc68b1f09247c28778895703ac32881ab0245095e110809d843e2f0a037c3bd08de3842015c47b003f0ef41cc400f81da048a006c10d0729002e12b800f001a002c015801f1fd227ca017c85121e900b612090348053213446f401fa23e3ecc007800d001600ac12b89fb077628dc8cd8a1b076e272c3d183b5140e00b450f89ed13ca00bc014801f145612ac20f806f1416278c2c786b921da1b0404e8a171242288c75887310a021d4c10f89070f62187c8958581141e1474864458f80de002c006800f117228aa04ec00f0016003450589e313f612ac208802b04ae0ed4503858f138a28ac0168a1f0d5e270c41d87b11d7e1e2429e838b04d639fc04e4a0b80de27ec255800b001a003c515802b04ae0ed4503841f1f660eec51b919b14360edc4e587a313da279400f8cf30a0e460439a87331ebe033445c85c1178501be4fd84ab001600340078a2b0056095c1da8a07083e3ecc8cd8a1b076e272c4f689e5003e1fd445b8a131fde01bc4f144ab801600340078a2b1f6612ac015825713f60eec51b919b14360edc4e587a3076a281c4f6801f1a5e284c7dc900d2152293c45d87ff0e9e01bc5e38a0b21b726c486bc0451ebe46442af406f805a287c12b802b13f60edc1da806f0fe620ec3d890d721b54036007800d001628ac8cd8a1b1a5e284c0168a1f067a20ec45d87f3201a436c4f1500d801e00340058a2b0056095c4fd83bb146e466c50d83b713961e8c7dc82830e9e3d7c2af85e52336286c3ff8fb313da007c45e86b90d86414c3064fb9805a287c007800d001628ac015825713f612ac1dd8a372336286c1db89cb0f4634bc50988bb0fe620ec7dc833d201a1d548a790db8056095c4fd83b5140e00b450f87b1110e181430f8a1703ae411635c8714a01b12ac0168a1f001e0034005802b04ae27ec1dd8a37076e272c8cd8a1b0f4634bc50988bb10763ee419e87f30e8a22f435c8a17201a0a3402289e30f62187c443500d848209f43c887890a3a1ec42af8a0a9f73466c50d87a3001e00340058ecb0516278c1208cb49f67003c006800b0056095c4fd919b14360ed4503911f1456389e400841d117528be0e0811090c321843944a278f66320a016c02b04ae003c006800b005a0edc4ef4a038a4e247e31586dd0c9d01c62a5866280db038c1cd402d80e2283c007800d0016272c86d8a072336286c0178029005a285c3119171201a277433d81d71162278c036864f1c4e1c4a036c00f001600348cd8a1b139601c45079171146e40344ee88b113c600b433d8a17005e00a437386dd145e280c28e857f0b0621ec43388dc805b003c006800b005a270c8cd8a1b00e2283c315800f001a002c4e5879921b6281c397802b0956095c80689dd00da087c4fd83bb146e3074819891f1bf21de4822919b14361e644f689e5003e033485c833f064a0a3c08f84ac923f466c50d821f044227b44f2801f049209ec5d8892d123e) (ReplayFast.packedGroup 6 0x36441d683a314f2011c5408da71542283e3d98a0e9b4f1e6c29391c70ac1364620e88bb05e212ba6bfc6c10a0618f269dc9091562348c55480af015604645f987249a072424558845b1a06235a691c1590cea23fc82e4d0392122ac40ac86fb15222fcc334920e921323c44844a1787460e1a484cd2320be056482e8673151a242450b8aa10f522a742838d5a942f24240ac905d0ce62a3450b8d029a4702bc0558d5c9a0702b405788890fe637c43ad8a9c942f056482e8673151a417c29389090f2620946c887769213417c0ac905d0cea2aa43398a8d015e02b46d3888a8dff02bc05688431afd05666928cf9155a056437f8ab1015e02ac39486a312122a0469d862314ea18f453e8a170ca6138431f80d120ba191c04f89eb0cfa154c45e88b90b8e0bdc0328d2313360d745f4d0ef0a152426470847b1211285e07180ed150223846478909890a47f237fc159015e02ac394815920ba34ec3238d250cfa188c67c8aad011a022c0478ff10d4628cc05780ad013e27ac31f863d11722fa43f98aa1111a22243c98d8f104a285c44a41599b6629d40ac83af1a05056667c8aad02b21b0435786c31a76188c53a87031466027c4f58909150203b46b1865313da4874681841d00ca248449289c7214e2244864852b1fd6021422986ff070e487e19188d49fd7027c51989eb1242429c1ae892912d62f1c84f8bb1070e072c7f58254a43b03b44f68d6319f22ab438188bb1a06027c4f5921d05e201945e389c7243e1bfc0e584550951487e519809f08ae4424254521d9466027c253845308ae115486ec917138e1bfa484cd3b0c4624244788d3b19f22ab453a890315122294045808d011e05643578a950d46188c3238a33013e2ac408c8fbb0cfa48740dc91fb176223545508319104a1ec425390dd082e2f84542521d99f22ab44818a8902b21b04361809f011a022c4f5808f178e107445d880123de2a727ddc0eb0df61942484cc5d121133be2fa8fba837328cc04f845908b62ec20acccef1a76188c53a864719f22ab404f89eb11fe240c4788aa915122ac408c867d0c7e03340688a7d0c7a22f445c8c510b8e0bdc48a8bc7129e05640dc91fb15421ec46dc8d66a3f728cc04f8faf176247d622c8c76837303ac37d919f08b606e2677c9091a761bc43118cef153a28cc04f89eb23f534ee54891f5155223fc69d51f594ea33bc8fa8a9ca3f718fc31e88d30a0247228fad05f17e62a4467c8aad015e02ac046808b011e1c943328a8d0f42141c4788ab124321ffc40089031512486c90591f5238a2a528faccf9155a2a440558bf3015e1c943328a8d0a0e1ffc400921b0fea2a94519809f13d61a7434c814d0b5a47ec7b786410d8622dc44986270c52249448781fd040226dc1fd91f4a3f733e45568703013e27ac0688065125226d44b191c71ebe088c0fe8203136e22540b6863723f5486e44787330e6a348c32052198a0e1e846799181117622e43ac87330e6a1b041798d229b9f16b46e75217882e22ea90ac41d094d33e647c8cf8a427115c5ed4da18b5a1a625d4c7ad175133e66d08cf8a423162434c520f815e02ac3924da18d923682906cc8314f1373e0fe89b69adb0e8c6b683af1b9d482e3d08c04a4130734387520785e2129a902c39b053e0e52901c16d081948063fa8752a3ff24f406951fd951247ee6288a84a0a7414c30551f99362182a8fac16d1509479e35c8aac9b2702bc05687f30fea364a6b9c83d154934ee333905c9a1338f41364be98ed2228469d4a0f815a02a413183c3056d04665078aa117d21ea408c411b815602a41dc81488233283c5508be90f262a7469d8d731a122a348f380e3015602a431185070a4618f432080cb030e29f40a18a75023603b407581191502158c2e091f4a3ef227c55651f59466027c4f588d711a61124192839b187e2ec4120826315122f1c81a8a78a3e724441b24be99a122a345078aa123ce038c5f48cef153a34ec3d08d7301c628cc05580a9013e27ac31185070c9e18f4320851d0a3e032c0c38fd5028629d407681191502158c2e0878d0482098c53c8257051947c646988250c4638ee71d864ea3df22847f84be9815602a45f451e7a3de188c8f38d09151a283c5508a33015a02a404f808d011627ac04788d30df21bc43738d730ca62a5454c86a31a761b2431e8aad09f2140c45c88bd11aa1fcc20882f721fe112484f84670ece3c4422c8a8111422a14544840719c2292a8f7d1e7141e20943118aa11c76194a8f5c7f3110d479e5078aa10f52283c69d8d731ac934265078aa10f62342405780a900d616142c38d9d89e214626b9c0af01561b9c3928a989a13283c55080af01521eac2c285870a3a13e431180af0156193c3738a990e4a1a8c31e4be9873a05246848a74941f191c05780a923de35cc5078be9151a188c327851d0f7a16125f4ca33015e02b404f89eb0a4e33dc32a8ff3111e18bc3168825104e20c446b877b154a06cc4038f271b3a221a507ca9d23d6283c3518be91532479c5564d738c8e35cc8f7c769015e02a404787930f3647a45464d738dce2a64045808d011e1bc454a80ab015e1c9431186c9155a1a8c37c86fb1466027c4f5863d09f235cc31f88b9117a06142e382f7178e2ec4419877d064223528f5ca9d141e2a643738a9d23d6283e507905ca3d7)) (q (ReplayFast.packedGroup 6 0x2a6437387b51c750fae5f98119104a0fac5508159153202bc056867f8f5e36044438aad0ab31fcc67d43eb8232056454c86e70c8e02bc054808f0ed235c454686770f86046e85d90b50b0904660ac8a9915520fac55088cf09362fcc4128827154a417441988311c260dcc519809f02362a4437381190ab234943898d27022a19fc2a9860b135e35b44964d2782b22a6408d8a910dce2aa41f58aa11c260dcc5f988311066233c24d8825104e2a9482e85591a4a1c4c6938d6d88b631fa693ca33013e24c448b8945136a45fc7eb4d258f2a056454c8a33013e27ac0ea81d7039e24c4496894512423f5c3ba8527151a1f1c53c83ad206915660ac8a990c463bd208dc15915322aa41f58aa10f2a1cbc08d8a7503ae35b43a885590b8a3d222acc15915322aa41f58aa10f2a046c53a83af03ae35b46018d1917e620cc4188a33013e27ac2ac86ed11a2022449684ad095225e44908343030a349a2acc15915322aa41f58aa10f2a046c53a83af03ae35b46018d1917e620cc4188a33013e27ac2ac8d25124115661f58aa10e5e056454c8aa90f2a35b43a8811b14ea0ebc5f98833106228cc04f9221178215626bdc15915320234045808f0dc2487454a455983ae1c4c81e85589adb056454c8aa907d62a8408d8a7503ae0ebc5f988331062209c412849b119e28cc05780ad013e1fcc0dc8889120a22d44db880513923496910892c936f0bc417b84ae837317242e187148237384c082811b1c2604140ac8a9915520fac550879517e620cc418872f013e27ac3368a8d241633cc7be82f511a206e48508f43178d046e046808b011e046a1f5caa917e6384c0ac8a99011a022c0478d7b15220fac6b689b708b20c6425681d714ea041408dc11b1fe126de6bd8a9115520fac6b681591532384c519809f136e235c62f86ed011225e4797865d0cb229d4071853f03ae049c54684ad0952011453ec2ef068526de6bd8a9115521144542845b17e623440ac8a991c26209469287691466027c4f590a1136e375c54685071e8629f448b892d13b2248417a8e6519e529f63039014936f26dc7d48a8c936f056454c808d0116023c2838c051ee6223c44887310fe643a43208aa50d4a032c54a87eb0fd20b642d689b723fa042c06443eb9af62a445548e1317e62094692808d0116023c6eb8a8d1bb629d408283eb1efa112453e83949efb141c0ac8a991466027c4f58f7d2302191432086bb111e235c62f8c050dda0bd47bc4f7d9c2602ac054808d0116023c065814114fb0ee47f843eb9bb629d40ac8a991552384c5f988251a4a126c4678a33013e27ac22c831906460fac3d98a79075a40d47c284a7220e086c10f841114fa0ee41b880cb113e479c7be4ddb955235ec5488dd7151a056454c8e1317e620941b9849b119e075c1d783eb0f6629e40228129024e02cc9108fd11bb6116462a4fd18dd63f42910c159153248363768f3b88b6235a6edca33013e3cea6ebcbf3104a3ea26bdcaa9023205643238bf3104a126c46783eb0f6219e21f5d05d07d534963c987a324192fce7098bf30f262eac5488d2515521e8c3ca811914f22a846ed8c8297571e4c3a080691bae2eac5548d7b15421e6453c83c51a7e488411e4d7b97562aa43db8d7b14f21e945464bab8f261e8c3ca87a114f22a845d58a8c9baf1e4c05680a911362aa43d1879514f22a841db8cde97e7056454c8d4511a6056454c8e1311aa1144542844915222fcc046808b011e1b8454a869d0d3205b42c48dd7072648ac20382bb17e22a94907c5ad241d48ae046808b011e0d9c7f84dd7848248a45508269136e16b42a28dd6a4531cbc3bc52278f5e36e2912c213047136ee39787991aed23de47b8dba9c2734447094f19913e3fc2709ca8108ae056424d88cf015e02b47098db5111234944824e13955a2a047098a79073e115c0ac8a991466027c4f587f3117222ec730855d18be062435e8707083a3c642564e139c26488e6928aa8a44302b405482b904260ada7f5c0ad015201a444d88ab05720adc109823c9c272a040ac8a99131e056454c8a811c2620941d188a508ae126c4678a33013e27ac5f98feb15421cbc3ca88311066209c552905d0f8e2a349108aad1a6a39842ae892d2256107420f8920a443022c046808f02b22a6454091fb152a20243f487eb243b16b434e920f8116019c8fe801705b205ba8fec08d00d226dc0b682daa3f71b842ae505f89ea152a82ec159015e02b44458887101224127f5c49b119e056405780ad0f66222c44388c31209384e6188a809b67060c2544da799920d0a69dc9d11241242600b816e82b3242435181589a47235c0d98650941f11bc7094159941e2a240ac8d3b0cea19cc33480af19f3240c74d490992122ac45078a8919f22ab44818d03815e02b405588b9117a1fcc208888909b232564128dd8941f33e455681591a7619a43398a91151a188c54e8d7f141d2a7620f86c31179283e0ac8d3b0cd22a443118909156233e45568d231552317468181150e0628cc04f89eb1b4e2a7448a8bc7125a255c0dc91fb03b623545508319095a0eb41d18a79141e2a0254ec41d1466027c62e88bb125a20043fe8459153a2a9446a8c9510662a826d3c1591a7619cc5468669152224245588d231552340c67c8aad022a1c0c04f89eb123225444d7892103b6) (q (ReplayFast.packedGroup 6 0x1e645234d2589d23bda68fc7a71d95344639b8d469a0f1e647fe4d03908e466a50fc0a7143d32de01c909698eb21343c84bab877a43e2558c32f1f412ab62fe905e955308547d94aa5818e4262550c4f90af92a660338013002200544ed4a9180ce004c008801514812a3665b8a88945f031c5174a8980ce004400a801314c9023e0338c74811b004c7b4408b97423e6c5b34067811e022c04680671fe12a161da847b07252a061ad8c1694f3118476e4a7581961912519c1cf1a3d282e45e870f05ee467c8b949eb8dc21aa438648a789e6144a1e6c4850725019e0338d6682b304141dc8396815b1bac64d406985e60bbc1454067811a022c0478ff11136019c55888a711d201a204fc215047101ae892842280d3229c5548067156223cc5448069075a340c53c406995222ab46818bab114e019c55888f315120f3440087ff0fea2a940568eab00d629d4505815914f2219443787eb0e8228cc04f806913d622f46288411083e2a1448a8bc705b224fc48d823906e20ee45408fef151a01246c787b1232e2a84069824b0c8a1d3c146415980d629d40ac8a991466027c046808b13d6023c06580d70d722a7431f916b12423d146e78a949a0701ac53a8a91155a02b450587b30f8e0f3c5508a8d0e5e2eac45e8411180a332e2838cb5843630363228bf381960dc2548c08d0116023c7f840af85b21faa056c3cd00ce2ac405780ad0fe61fd46b988869417229c554806b00ce2ac43a081591532027c4f587930f2a1e846b587a315422a345568a791b7230347a688f3078e14fc29c8a8904ba2a4450580b10d7223044098d511ab6107c8b648a79a22229c5564bab82b21ae454c48a7914e0f32507c25b072524062258d40914f019c6c98ab08f6f14b485946ff895212bc18b83428cff20f447983bb88ea237a035cd1100d62a84397806715622ab433f88ef1b260eec0338ab10e8202bc056888b107a332a33fc15915321ae4035811500ce2ac404f89eb011e33d4552883d079a1fcc40087ff1b261fa44798a89153a2f1c4d891890aa6141c82f86811ab6196454843cd82b2341a035c3cd151a1ec4035446d9cb218f2035c46d079a2a340338ab1022a1d04421806a8153006c28c406b82b202bc054806b0f0e31e429c867b0a32161a236c06708da2ac21e6c067156211b455486ff11d22ab41e68a790f6636e490c43cd8cfe1bfc0338ab108da2aa44798a89075e056454c81d711d22ab41e68045206a04a40ac8a991466027c4f580d10d723fbc45c46ff80ce2ac42368aa9108619fc0ac8a99079a02bc056888b11121ecc3f98a7907620114146822119e6141c7b0921a8cff019c55887a1155211b647786fe879b019c5588241079a1e4c4218788879b1edc54083cd02b22a6433f8a8d0482229c3c887890a3a1ecc3d78a791552090c12380450ac2157c303860909fa24042368126920328cc04f89eb01d203945d9446d82b22a6402280671466027c4f581d7039a074c5d88089178e242c4c8822101ca0d7c765812507060bbc17280b507f611b2458c73503fe1d4a453c06710862ac23dbc0671562210c3db8aa904821ebc3c447b7811e023404587b7151209040338ab108f60e4c1da8ff08f6f19fc54688a7008a09d40338ab10f6e22940ac8a990482045424d81d7024e038c1cd8397089212141f084a9150a105c8fb48a7811e02340458a791fe2090405680a9076e1f163d982b68f6f0e741d883af14f2469c544467f80ce2ac412083c6879b0ea491143c7908632d2033c08d0116023c0338ff0823320cc46a8321245102ae0718c4480cf0f1c55481591532227c55686b900d6019c36d8119151202ac1e684270cfe2a043db8ca714f21e8c45c8cf50fe62a942038bbd0f8a1fa4412883b1af22a823e2c14d02b22a64046808b011e16248ea920f15291ede0ac8a99011a022c047844911aa235c41286e1152a1a7420288b919ea1fcc3f58aa48cff0ed450743cd82b201ac033889f0db62ab454c86b902322a2405680ab150a0f3454083b50cfe20946c688d48cff056454c8119151228cc05780ad013e27ac68188b919ea3dfc3f98aa51fea221c3f58d7b1d550f360ac8a99150a397c35c81191512233c05680ab011a022c1b98bbb1d5a126437583cd073a399a1e6c46106b6056454c86b91466027c4f588b91efe401473187ff125d0f1e0ac8a99078e2a8444b8aad244e33ea1e3c3c702322a24046808b011e240433f83cd1fe119fe05680ab1bb2136a1e3c72f02322a2405780ad104a2404444888b0fe60eee3c987c319d22a3208cc741015e02b45f9882502320eec3e28feb11150eee53c83bb152204643a080af015201ac1e38a8d0cd61f0c85d8d9d0b090f1e08c8bf3078e2a843978e1307762a445d58825015e02b467487f31112229c44343c79c260dcc08c83bb078e2a445d58bf3104a40bc54680450a0e157c28e83eb8f5e1e1a1ddcbf3023220940ac8a99015e02b41f58a7507762a343db8a79116219fc55047b787762a3408c8bf3104a384c05780ad0f6e2a8439787970f8a34fc44388f784361ed63f987528777056454c83eb14ea075c3738e1317e60464046808b011e23dc3da83bb1fe123de0ac8a990f6e2a8447b8aad0d721c3a3dac3eb0c8e384c5f98119104a1d043da808b0f8635bc00c801b0222477a3dac62302b2) (ReplayFast.packedGroup 6 0x21043f58e6f0fe2196429d8537101616bc1eb880d0cba225c5818899018e2a9475e8265043208fc1e284b9187b485c57843d791363b2c34e8e43031a0f5c61e80b89d971b2c0cc819d01720f5e1eb8e84915f226c1e98aff13c222644f388af24363fc416b832f064e2bbc76587e5110a22ac47f91fca437197444d88971606483e0e088b90d461abc8fbc69d15ed3b2e44d8897115a2c0a457c89b07a62bfc44b8b030fce22b685d88b88cdf19ac32c85370a76197444d83d315fe278458287f30cde1fa43f7882510823fc4086810915da3af416c88ae8cdf1fcc33586590a6e14ec44d87c307a62bfc4f0889923ee1fac33789e7115a12e445988ff15f23b2c7f882d7065e0c9c57791fd856202e2765c89b112e2c0c32e83d315fe04340848ebd05b23b2a8fbc66b0cb214ec32e889b07a62bfc4f08b05104a21043f38ff1021a07040e28aed081e22be5dd8aee915b19ac32c85370a76197444d83d315fe040c07f8ff105aa3af2337c06711360f4c57f87f30fd6226457d8897160620043ff866b0cb214dc29d865d0f861cbc53d89f9147e22ac44188850c360c9c17d85af00f23fc40ba815f021a04240e2892100162bb475e840903fa2bbc7a28d20850b019c44d8afd11322bec579879723ee1fcc90791fd115a22a4457866f00a20a1455686632436220c90ec5f71ffd486e44d889915f61e5c1e98aff0e5e29ec4fc8825108220fc7f887772452068c08685250a422bb48cb8be6850b226c1e98aff11322bec39787e90fde2094420883f13ce3fc43bb92290a3a090433182b5021a0a1456851fd91362bcc57e889915f61e5c1e98aff0e5e47f290cc63d2427189457b520f91362bf444c8afb15e61e5c1e98aff0e5e199c8fec6590a3a2ab46ac51f791362bf444c8afb1be22bca8f3c72f0ea147562308aeca34f11841ad8388a2ff03ec04850c981722bba85ac2fb06b1417e7568aee9f67097c66d40c1818205525fac7eb11df1fcc6f843d391360f4c4778bf511c2210c424884b1fe23ecc0e281c30c46189457a8af70cba198c350866b15590f4e44d88971606226457d83d323362be21e9c89b22fe0f4a61ec8ff18790f4e44d88971606226457d87f50e622bcc28383d315fa3a9e3cb875087a7226c57991a715f2226c47f889915f63a9c58288971606475457a90b507a6417c4128af11fe2479c57b90c902d636c457750c9a1921a828f3c6af19e9475644d88ff0f5e226457d8ea7112e2c0c65486671fe219740de916d0e4d469e44d889915f6225c581919b8fea33ea892c25d05693fbe084816901913a9e44d88971606226457d87f51d4e33ec57c4ea79136226457d9125104a211c57e919b15e63fbc28e85271d4e2bd28cdc89b22ff23fc44b8b0311322bec30f86710e4645b63518cf4a24b226c47f8b0511322bec3e590b515ea199c32c851d224a2bf44138fef15e6187c39187c300ce222c441834919ad449644d88971606226457d87f50e62340c7d48ad115e6441e28387a50ea143e61358788a19316245fc50bb9136225c58186a30d5e1a6457b4bc980ce05b40b2816b0b5616942d68ff100f2277c16a8bc90fd60ce47638309080d42e610682c4a16b226c44b8b0311322bec67a87cb216a1a8c44d889716061abc57b86990b1222645fc8afaa16b226c46e8b0515fe191c44b8b03104e2bf43d78787216a1a8c3578af70d3217f427a85b10a92186c3388722a16b226c44b8b03113233d457d50b39136237458288d7089242ca5e4c0670b5a16940b2816d00f22f2404950b380ce226c70a8aef1d5a3cf45768af107820e4c197832909aa136c0cb8bcaa1331fac57f505d8d5e40be577902198a22bc280ac6af11713fae71a8afe9b77209c6dd4cc791ae234c34683250bde339a33acaf707ab1abc6ad43d39132226c57d901515e620947f5905f0cea1814436905d1132226c57d901515e6141c4238ff103d2136c1ea83d3156a2b443d28f5e8ceb019c44d889915f640545798507205e22b433a88af00a2331c0f490210e51331e579905f104a3fc46b78847065a0adc57e8cc7212f149c645505f904a211482ecffd15f940be283872320431a8c6ad501580ce1f0c30f867109721c8c1ea83d3009e42ec2c284f119a13fae44d889915f60ce47f58ff108f211cc5768aef06b6226c311889915f6405457f883b191a2bf280ac89b11323c3c57d4feb904a21142fd8afd1fd62bcc7fec5271fdf1e5c6454feb8ce212e425d872a9f670ce444d889915f6278442188491b8a3fc4244848d15de34845764fa195de0d6c5764f7d8b9e16c27b4c6dd0e193d860e2848e9e931a8434c819302dd3cd603986da9e4f031c0b74ef780ce23846bd88dc9d972bc45768ab515de3ad61d0844b1ff1399e0338011211d399635c86af16d5396667186a10d32064c2ec86da9c77097c1c94e1580ce0b5c70a4e138336111a6edc72f21e1373e2458dce9baf214c46e4dcf90aa237a6dcc53b0cb136762958daa9b27019c0098015002228aa6c7c5511b1b160c2c285d30a31360619582b69af707145fb4d79809a0ae26b9c04d056d35be19b808c9adb043432e408d80ce0232530c79914c1328e1ad8ca29ad70e8490946d78f963ad236ac6d500ea1b5a6b3c8912191095e01282569a8f00e485c4d41806e3c9a69fc0a32041349e50e8f34948f)))) (q (q (ReplayFast.packedGroup 6 0x474457f811b1c3d42ee3ca8afca1673fc40e2865ca0d30414655505f904e2bfa6b9c7c71ae540061d783a915e211e45764f7b87522bb2765c1c30d393a5e48191e09b3b105c8b74c1b8d4a35a25d1c0d30c7d22ce3f9921682fb046c580817d1d2e2fd457688b317462fac08d8b0118362bf40be889d15f61e5474b8bf515da1cbc2248a7b13f228fc41283390eee3fc428e81c50912198c5778af506b6188c60e8d9c9d2f2fb40be4c1b9b7a05f25fac48d09163fc2345c24b049e088a126c1f10e5505f6581844902362c0453d89f9049a0ce441e884310922bfc57e8ff108fe12242468af115de2bb420b835b1746305c6289217200a0fdc1c185c902fa24843459068849b2c0c22488dd11e223cc57c8af1049a12242468bf4849b2c0c46e88f111e6306c1268ff098372bc457c84490916121c5facaed15de0d6c20b8c5107ee1a8c354814d23ed09362f088dd11e62bc44788af91606233c224811b160229ec4fc8a3f17ea2bec35c8c5115de12145768ba318362bfc54e88bd11720bdc3fd8921124a2f1c4a489a713a226c474b8ecb111e224c3138f45070216541268207049e20e43f04ecb927a18f431f8ecb000a13ec8c480d29d97359c1c08383112a02cc10589069d2f18948b58d590b261f4c6b388949ab31a4c34681b12261306e0338af118a22bbc53d89f9100e1fac3f482d105b216242d5859f0b5201e44ef8af7117205d4058862522de1a4c346863d05ee06c40aa85c71f812fd608d874111452f2642488dc93c30d6c60048ff8f8e2232459c47f08fa3fc244cc35509b9199e333889900ce31b446381ef0e5221e426e489980ce199c46686c90da62bdc1aa84dd1132135438d871f089219bc4128bf70cb22bd433ac6f111b1199e033889d15f6046c58083d315fa1e5421688cb119230dc577861d0cce12d426484c71112209433a8aed072622be12092288ceb227457d872f06b6118444a8f7b2425199e033866687a7019c1e98847108a3fc40f4867506aa21b43698728915b188c690467587a6211c4228ff103d219d457987b10c3e2234454c8c70e51226603381e909ba199e46586668ceb019c44e8afb02362c043d0850707a6211c4228ff103d220ec57f87310ea21fcc1eb88cd0ccf39c461b43d3913a2bec08d8b0107a61ec457986670fe6202457f86718e6233ca333c3d30f622bcc44e8afb0a0e199c3378889119a1324394466f80ce231c83a86d28ccf019c438861d186e23341ebc6a30d9248621e9c067113a2bec08d8b01078a1fcc63688c703de202457f87310e52187c6798af2878b019c442888306aa18743698c3711990a163d290228237226c08d87af07a62bfc41d87891e9a27845828285078a22a447f8af90dce2bd465485450cba0f5c3f987eb065e085c7f884b9821202421ebc89b078a23fc57c889719f62c0a1e2c89b02361ebc1e98aff10761e2444b8b03078a220c44587f3065212e47f883d7117112e6033889b07a62bfc08d883b0f5e0f144418e6f101a0a143c48f4d13c22c1425c8af702be1a8434e800b09ea1f94365819d081a2be457786e715ea3fbc048825d017112e637886e115ea2be433381e30e550f1644d889716060f143f988ad00ce226c1e98aff101639bc08d87af1e9a17e427a85af09721a740af81631fe233744ef44b991361fcc44b89ff16050f16033889b02361ebc1e98aff1e9a17e441d87890fd21fac44284f50b960cbc10b82fb156216bc7f8809100f22f2434e800b033a1024155c1c501910a1644d811b0f5e0f4c57f883b050a2bd46548fa90556199c45490011136225c581828515ea0aac333855915f10aae03382ab11360a1457a83d315fe046c41d87af1e9a15144f08b050cba043408481c515da3af476a905e8557046c44d87af050a2bd465483d315fe20ec3c489e1160a023c7f88e1504d62bbc7568aec850b226c1e98aff0c46046c3d78c1b1e99046e44d828515ea0f4c57f89e1160a046c44b8b0311322bec4fc8a7b15fa35144128c7f08921b9c35c86230e5e28fc44a8d5b1aa222e445e850123921fcc20883e515ee1fa45778bc90811046e033828511360f4c57f8af911fe0f1457987c30ce2187c45987230e5606647378883111a210441f8ff103ce046c03382ab009d0f1644d8af915fa226457d83c509723fc40d18df11136225c581828515ea226457d85070fe622bc3378674915f226c1428af515fa149c44c8afb0f2e0f4c57f872f1ab119be44c889b15f6225c58188010ffe2bf41e98aff13c22c141428af51f5e29ec4fc8a3f1ab61a8c361869d12422f244968aef0cd7118c63b44b991360a1457a8afd07a62bfc4f08b0511322bec41f8d711be21bc43f98e9715ed0f5e44d83d315fe225c58186af217616ac57b43c591362bf41e98aff13c22c141428af51f5e23fc53d889915f628fc188884121661bc437d892d17ea019c44d8af707a62bfc4208afd112e2c0c53d89f911322bec1658df10fe61ffc40087e9124216940ba8078850b226c57e889716060a14335865d0cb214ec33783c5241e3fc21e2c0670cd6226c3e186590a7614dc33788af07a62bfc42087eb0fe2203440585af078a2bbc5e4800b08190f1644d83d315fe19ac3e186590a7614dc33788af10821fc43f5880b0b5e225c58183c513fe1a721e2c06711360f4c57f89e10cd6) (ReplayFast.packedGroup 6 0x2bd4311913115ee227457d83d7108a3afc57985071ca218f2662c06722622bdc84c8533113a2bec1eb809902362c040be8b0508921a6466286a111962f3c20287ef15fe474446a873115fa209475f87870c062bcc43f920b04360c3a898d09907ae05f4582844918b2235446b8af5104a1b843f48af915fe474457e90b38a8e185c8e5509987ae05f45828449213242cc412913115ee235c37086030c2e2be2898c533118e1a62859c17d1bb22c1284cc533118e1fcc44e8afb07ae05f4582844902362c0434c8af718b22bd42a3853b15fa2bcc7d6c72f19e514ce1eb817d160a112458185330fe622e43518fad15fe474457e90990a8e17f457a869918b22bda84cc11b02fa2c1422488d51f5a2bfc8e88afd0a6620943c3875b11453eb658185330fe622e435183d71f5a2efc57b4fad960614cc70fc7f3202914ce08d817d160a112458188d711aa20941eb8a7b13f214cc57f87e90b5617f457b8c590dc22bd457c86590cca19a457988a3156a189480a916f22d61d040688d7f05ee42a2299c11b02fa2c1422483d723a22bf42998af718b22bd465487a9114514ce08d88a3023605f4582844911aa474457e882507ae1ea43c38ca90a7a150c2fe85f915ea37fc34c88832426130448243d78a661fcc84c90b302fa2c141eb811b0892426446b86e115ee235441288a30a661fcc7d68af50e06387c0e281c30cc61a8434e8aad09ea173c36d85b119aa06743f58fef13be0b6410a8aef0ece1eb405c509980ce14cc3f983d71f5a2bd470f8af302fa2c14224889d15f6141c84c863d0c8a235431280cb104a2bdc8988ff1038a070c7658fef0cc61a842e78bcf09ea16c47b689dea2630f5c0be8b0502362c04224889d15f6387c579909911ae1bb446a88250f42141c31e86450c72189c3148f750a661fcc53d89f9147e0c441988bb10fd6242c57f821f23a22b446818afca133227457d85330fe60f5c0be8b05089229ec4fc8a3f0d461a9457b8ecb1fe20c4419c833121321fac7a38aff11aa20b446b86ed176114ce1eb811b1602387c579817d160a112467d8b03113a2bec3d0850719e611b439786a30d4a235446b8afd15ee20943828ecb2436023c61d43d782fa2c14224811b07ae2bdc8fb920f1606228c46a88b9104a1a8c34e81c3011e44c4299520f80ce47dc1eb8af715f2387c579811b160222743648afb1d961e847b98cf31fe2023c10d87310e5e0ce4198821915fe2bf434e87eb0fe21e4440a84f502c6277a8fbc3d715ee2be470f8af302fa2c14224811b16021fcc8fb889d0d922bec7658ff1011e0ce4198832b0fd62bfc8e88afd0f2223e428e88890c0a486a8fbc7f30a67046c0be8b050892235441288a307ae2bdc57c8e1f216607140e185330d3a198c9098af4a167046c0be8b050892235441288a31fe2023c19887eb15fe474457e85c18f521e22299c067012e070c350869d155a13d43658cd50d8e1ea42d880790ece1fac1688aa887af2be408d8e1f15e605f4582844914f627e451f8c590c4a317c46a88d715ea1bdc2998ff1216607140df86690cc62ad428e85c107ae2c0c451916b22de35fc8fb874101a20bdc5d88065241d0f5e08d8b01113a2bec283921b07ae181447c87288b83046c580817d160a112462c8af50a663fc40e286630a3a2be48598669156a189470f8af3243226c480a8b03113a2bec283921b0c7a17048e3521b8f42141c2ad521982362c0470f8af314f627e451f91f71606227457d918119e603347d5453382fa2c1408d8b010892235c37b88d5104a317c3128c591c3e2bcc53d89f9147e0c441988bb1126224744d091f71606227457d87a10a0e18f432086b120a242647b98cf304421ccc3978fab0a6603348fec0470abd42663f987f9213147de31286af22d645bc6bf88b905ee47260c28bc69c3f472470f8af523fa3eb457c817d160a112462c8af70236484c34e81c31fe2023c1989219114647dc461861f0e4547de0be8b05089247dc84c521982fa2c1422491310fd62bfc8e88afd0f561e22898d1310eb61e2457e521380ce046c0be8b050892316457b8a7b13f228fc35186cb0d921b1c6ad80791606228c17188d511721d0462f88d7117a171c37d90ff12420194496920f939e20bc40151c9a39247f60be8c95160947260be8b050892387c57a8c5915ee046c8e48b03114647f43f991310eb622e457e87890d463b2c04751fd823605f458284492392228c70f8af51f5a2be43398c5915ee47f457f91d115fa1eac30f87891106023c38c8ecaa3fb019c7d68af902fa2c142248c5915ee1fac3f483310b5a16947f881c503861a7436580e100f2032416789dea393387c57a8fad15f205f4582844918b22bdc36491c923ee2bfc3f583311d963fc28fbd1d115fa1ec430f88f911054726033817d160a112470f8af518b22bdc7d68af90d92230c34e861f18da0634394500182ca10327d6c17d160a112463f4e1f9f5a387c3368ab51f5a19940be8b0508923fc40e28663198614fc2b3857115fa36d40be8b050892474457f811b1602400457c91c9113a44c43b387eb155211cc4828882a39305f4582844923a22bfc08d88a31012220c44388fb067a1c245784fada166387e0be8b0508920ce419a83311f5a2bf48e88aff0fd6387c898c17d160a11248e8880715fd387e0be8b050892)) (q (ReplayFast.packedGroup 6 0xd649a4c90511114d1e5d08b670dce2e0299fd33f16bd4d165bd86e716c137166e28b870e6e2e129a1cb69235a2e0a9a0cb650dce2dfa99fc6e716f14cf635c8b78a6731d7499c533b91721ae459d533999c61a6284ec43500f13d5684e889508ce3d5299bd2d722962a640088d9321463f644ea8993135200c43ca88b9117a317c7308119266b1ffc999c2f7125d4cc603c932f8b4a3b02996c7eb101639bc995d1d920014ca60e281c1081d0936481824ca64f1e54914532588ba117c5d85323849220ac3bc52d780264b5a83dc90320f54c8623b84da8f8b0d5c3e2531f913e2c1298ec83f1082399a98dc88911060c9c17d87bf06b14c666ad863d0c4a2d6a98bc50d0b02172c27b53158452449265cc61f19714c4e1b18894a6232134473530f8f0e1e443d6826ca61b08bc1b8530b8f5a1e220a9c14f02a54ae607e83e0a53b4ae494e8c34a573005c96892b90916123495d52b9a5a2239c3c28ec6a53b4ae4473929d09264bbc33152b98916123446d92b925762a2404a92f926130e443c8530782d62a62982c94902a94c0e08283bf07314c064bc86fea5ff1ee492652fd86960aba97dc25b25d94be600a85410cc5493642b924ca5ef098c60c52f5891a4bce0808398a2cb210c8b252f18b5a1fa2977c54500814a76086929ca5db123438552eb8a8e37f4240848315114ba60eb8b82a5cf1e44422884700254b96086847907354b362a3847908ee4b32971c5450f214b861de8c44a5bf11bc20452db84c60ef43d992daa5bb30dc46652db9af6383a96cc32b11114b5e008801514694b5627d8906a5a745a41a08290884b074421252d18216198a967c479011e0ed423b8e67072d4b3600992baa59721444278e66a59321144238e66a58f222c441830706b14b164b08924a587210c960c8f311c54afe2d69222a57b0edc70852bb8a8a151c0088040a57309a400992b790ae3a7295ac19703e54ace00a801100260072958c3b718893e661358f98a55f02cc07c52ad8b36180c2e984f6a55710e40fa4f8b98a20fdc3518f8aa323157c8c88562a55310441b852a7876e38ea952c3b1008a0492951c3b1008a0a32950c78904d62a3294fc5f90a914a7642b88591ccd4a6e4209299869a221a89dc82f2275415e8819056a52f0efc64252958f664522949c47f11bd360e37386b9117a360c63f52918d5e1a4a947c87d10de0c3a946c439086e01e2945c2410496056458952898d3a1a640b292878b4a01e2942c4570ee22352941c4331cd94a0647588e0a4ff49f455d83a3156d49f61d783a9161149ee56483af16813da63528f68a4f30ff41fc836106c6106c20c8bc29e2b1e2478a878ca4ef105c2288c51242e12a425386b30d6a481c5e39108a4eb1ad449742d585aa004a939c4b50e5149c63c887890f561522937c87b0e4d49b6215842900f149ae3d58a8ca4d310d42198078a4cf1634497526588de0e4a931cadb075a2cda930c8d518be339a903c2f7240d45a61799168a4bf0e7c1ae824321e5497641f88410021496e92c8ae10f3a2e1292cc7950f462b8a79fcb8b0f462ba2033c0671e7d002e033800aa11f019c847481180ce20427cac0671f293e660338f989d87019c7614ed580ce3b52760c0671d81004e03380128023019c008401580ce005264bc067192d37f60338dfc8da7019c3694e6f80ce39ba669c06719a5335e0338cd698db019c6364c3780ce30da5e7c067179d013e033804e80a3019c0284bf780ce2fda03cc06700f12f2e0338bca902b019c40a525785ee445a92ac11b160222845c452538c4e18a45f3525180ce101c20482d102ca01e2927c7b1108a493629e878aa497019c0468011002a004c020878aa493210c1e387870a7a023a923c72f0f2a1d42900c731240149161e18f1ca48723c44704fd980ce00547ec52419622092c5bd51d980ce476291fc19f088548f6186830b06e140f6386903d20a548ee03388150fd548e632c86630cda043a430c85f10c13f6e03380151fb535ee03383970f1a35ec3c452378bfe48d635086630d3248ce0c98532a463030c087522f890e101c19988e6a45b006400b851900ee08f2915cd671249489e59e8b6d171a37ec56252238fde1fa419982daa443019c0098011002a271290cc44b074636aa909c33105b542f612590bca41f17f427a85aea3ef1b2c34e51cb803616a416e513180ce169403c90998d963c9e0af869c98331ee460c4ec782160e6a719c22b1d8d372e42c88e6998b1a943128e328a67070479343d382362c0453d89f9147e11240be8b0507ae1784299889d15f633142ff85fd07a62bd433186591b962bfc2d58af70c4a235446b86e10dee2be4332866915e62ad4283863d0d6242643c88afd0e5e20cc679920b05ea414284cc0e3089209041c88aed07520e1a6e5c3d7198a17f41e98af50cc6038c2ff811b160205f4582844923a22bf43c8878704820e443d98aed1dc60e1a1e9c3d7198a17f42ff8533113a2bec2f0811b160205f4582844914f627e451f8c5915ee16ac57f91d111aa20bc46b8c7f15fa1bec57c87910f0e2ec447c83d304821e4c3d98af11dca34a45689101206a2f1a662c53307ae05f45828449213244c457b8cc50c021fa434c8aff0d92474457c8afd18fe151c57a4cc5a1320f5c0be8b050892331457e91d11b962bfa662c533198a) (q (ReplayFast.packedGroup 6 0x9ba75dcebb1f390f6602983d8a0f31b2c38d871920f201e2a21cadb16c22d8c586824b26c512f69eb84bd18a2510aa5acd5b16c552ce47087190cb152c66ad92b2a95f1c7c26c53d3830a248273bc6a102d64f4ca548e77002952b6481835524da136426a81f107b952ae9b1877d0a4e2d4aa54c6170c054f4e43f834927a54fa69f48b30a94f20f45d754a59092238c43d8602a91b1fd459e547ba91a51eaa51c2c927a5528620b8b328f870d54936830e881749b420547bb8f761f0c28d549f964e314459d548b865e522aa4ec89f28e94ece27c889f2765526e35c8b10a9331ae45be5497880e0c9c26a4347a4da0d1c03c5495869e1362a49c357077a134a937d26f0e49524620b8b46a91f0cbc1998790a91b234c46b882728cd522e194830e868f0b241a354899632115c5a15487967a15745895485906a2744486548396a62e3c6b88b62a90322dc3224ba7974e51fe1d183a715ad51f61648406a8f72d042ae8b16a8f31dec4478cf6a8ef2e5c71a8b90a8e751cc5715475a71a234aa39c82715c90a9e12d8393054e0862a38c8d10ef951be34c869d0b9a059403c546d962e115c5a04267a6f2099c009546b859a0862a34cd8928c9519e59f8457162951965a88b351a2a2c2aa31c2d9081d4dce5898b3d08ae4dcaa30cb3d0fea2d029adcba117262d9c5cc935b16ad517e9a888d2a8bb209c6a2545b802609949bc54598c8a061445e5457823224baa2acb6115b62d8c6dd8b0ca8a705ac34d5379a6f2004a9abcb191686115c9ab545196822c5c22b84a8a89f20f4998544da6a2502aa25c26b0725512657e8ad11aee2bb29cbd3970cb9511ea0b8b66a81f503c5c954458a3a3442a21cd5b166d51065a68b5d16f636245be4def849637ba9d7d3af15dd50fe0808e66a87b36c4578543b81da3c5aa0fcb9b172a2bac5ac8b1d16d21cdca0f49c1904e1cdc6888d3911a600e419085f1036e249c4e086fd2873016c579412f872604bc1cd54379642114459a543597322d8c8d68b7ca86702347338398a863031c01e4f9d9f3a2cca69ecb9b172a1cdc69e542f96621ae4593542d9656114459f542b88ae2c7aa14d341173d4fbe0e0869aa7874fbc6d893c3164d509e1658347868e0c3a9fbc35b074e4fdaa12c2d50431007e01e803f003d508e59386e71645508602d8b4c9cf7064473d43d987b20502a0fc527217950765918b0d166e112c84a4eb183363ac2a0dc07302c6024c16d54199e0a2a5aa0bc6b916b9505626a84d907a238b2962d2c50445504e32081870c793b161ad8b1894cb2a247628a64a82303c46a35393a7262c1a061c0c30079503e35c8b7aa81b1fa419987eea8172ca45dd8b12a8132cac7568b14a80f089c10c540590aa500e16587eaa80305a404853ff91ce1a649fec5ff1b2d4fee58f8457160d4fe60f490eca7ef11845eb53f585aa1faa9f9c01724454fb60af816927da01e295cc39b07264ae401e53f184964c9a9f7cb47166e351459d53ed9eda02429f5cb67172633dc5ab53e988962c6a9f3c395072600f41328e66a7cb227c05c5385a70a234a9f1c847069e4db29f0cead16314f7e320862316be2d9c36b8b62a7bb2cc42308b1a8aef15e42bb8722a7b72c4c58b8ecd1d5d4f66594845116794f56598845116894f46596845116814f26008816ea75b334439153a396622e745748b1b168a0e9c22593aca6a7399c1cd44f3a75622f467a8df484771d749e484f327464ce49a98bcf04764e9e16887ee84774d4c9d19339179e10cc2ec851b0f8e4df49e484f109e6006c9d3889f04761a8420293d4a6a74ce42ec851b0f624e8c9e484f309e24df49e8844909f21e4c72c86a10d9605ac202840100f22f149ea821b26a54f5e6ad8b66a7ab4a3c18792d910d24f4e3018014a7a3121c2448015279f21243014f719ee22d7a9e6d38d11a94f2e32c8bf711b94f2699c875d19a14f1e0e28e66a78b0f7426e53a38eba4e8a9e1cd4516454f061d38bd6a74300642d693a0a77f1b2c03c53bd8c462d9a9ddcaed271a2eea9dccd5b16d14ea604c93a8a76f2c8c0768ab8a76b0ce446e53b3817212f69b0863c897712ec25e872aa76307140e180c901214ebe20b8af0a75b2cc458d8b9320222ba29d5cb2918a22cf296cc33925b14ea604d8498a74f02640e18d970d414e961aa9380a7474ce46718cd100324e863508193038605ba9cfcbbf00214e7658983a915894e6e19c87e8a7332e6458d8b931bc22ba2453c5cd114d4e5e299869aa12b2c3484a8adaa72b3f344f85393a6c22c8c6b18ab8a7232d048e88b3ea71f026c247538da0be2bf29c5ce67021615040205389818e04429c3cb99270b209c5c953839ae22d929c0c8fb11114dfe10d82aea6cf03149b3537d8aee174c28d444380ea01dc22145698ad213c428b537b845a0c3a9bcc2d304314dde243848900254dd620088cca6e72e149b8d1d1170d4dbe19c83310fd54d4e6e29352a6db240c4445357a6ae2e7a9b5d217168d4d4e3aa935317194da6246848b00254d9e0c7816e9a7b2da45ca8d3d16b14d9669c8b92a6c71cdc3bc5241a4822b7a9b0c62316454d7e99e88b8a6bb2e1c5af8b85169e4d6e2938d10a6b31b5c57f5357972e47445c853559d6e2e829a9cdc511aa1d549a84fd39fa62e5a9a8cb87104e2e129a7c8f10e454d363aa8b8ca697) (ReplayFast.packedGroup 6 0x4c6e0cf840ca17b00447ec4271914209c469e91ab0f7a1efc3c990bd263605ac34e86a10b4a4df45815385904a3db29bec6a3117a10441e99250a6372a640468013002a399c00892b31396278c293862319ee1b9c851931b104a1fac9bcc2d126b349bc944531b91aa1df4224824b250b0e6c51e4e47a6de391a937c6c7277d47de334824ca17b1ef46aa9079a35634f4038816b0d422ab432c866302061a0269ed36f1a7935568d58d5508924dbc46a8071104a071479ac7e91da72ab43314d559a7a01c40b5911523ee42b49984d3d90823852038c0151cce01c2505c4712929244e46b88d3064a50645318a2117322d4c5be86b9141633ea2a6c83312590d164968975068909c63de87930a9a34f4450827116091d7e28e82410cb24c0c3404271922615343de87bf0eba1e4c6aa8699155a09c432c8663020a1a02138c7930a9a1ef43df93990eba244c6aa869d0d322ab45f086590cc61a0409b875f027209c48e18411117a503c35c907884e305ac238840504e23b4a78fc5a7012937062d380149aab37042378f1f0d02355432c4e4580ee3cd26e0c6a3273222f49e68449082210240c986db00ee16dc22486a3117a10442038a4b081205ac34b816d1c8a38f49bc85e115fa41e457f84490d4622f420884070576209c39b8d111a72234c3f080390a3a0c8437684e91b8141e656f8b7d1bc22c42722c2dd012613dc6aac51d15fa344457f49138f261ef42a689131a7b2284582937d15fa2bd469e88d1104e520a69ecd452881244e2a687bd0f7e1e4c6aa86990b122ab445083e30cc619643408105160a4f34a33939928f623440db946d0e6e51946888d390fc21f6401c85250a424904190820705d60b0c6258973011234f44894d558a9a1ef43df875d0f26228458289051c8a355422493cc9aab3a84204840703261b6c03b85d526360ccc16e8e3d1aa9391675086a327324f34a3d8aff11721124a3388d1036e1cdca3293590ff634e401c851d0a4a148492083211b83198c6258dc10d0610242038697057613dc3f0803d0b2a07f44d68917001234f68cb8a7e93471a842e791d90f871024206833105b915362a687bd0f7e34f44d18cf90c3a1a740b287c300f1268e2a687bd0f26228434c85890c8e1c0c1f1868313462c124e0c9c123a1268e57f8afd23a2209c4e0873711a601ec55587d90e6e34e468887e10ffa17c418d86fd134625ca69ec54d0f7a1efc72288a11a79413e20e904ea05b107490388ba9a7b4df4224902d0f26507c69e824120f140b63c993cd205a41e41208afd1a722d8ca4188d1295541e61c9839b07c204e409a926ea05b4f34a3d946711a2510ca55946916a62c5c5a0928500b53916450854d0d3a05ac3de8699155a2f843df87930cc6196433483e1021e1d7c7228241072610142408ed38432399c2d3803c9c8b2c1457f8d3915f9111e18484468a9f05b45de454d8d8e1b2c03c87bf0a9a153c3e1c8a127660d54481926d295a136476981e9215a101c9c482cd05fa522c1cd454f91421b1c36580790f7a1efc2a78659155a4ce43af87c28a9f1b1c365807906aa240c93690790e3619a423793c48a9b1b1c365807905c61a8c38187bd0f7e1e4c2a68a2914d62aac5c98b9915d22e845ab8b450e6e209c9c2935b0c8e3444991904b23a214842928cb708b6242c7d29051019e18fa2a6c7930eba1efc3de86c70d9601e472288a115ea40b428e854d0a9e006c04d826f276642f4a2ac39b27e3038c8d2502d8d462bd445e8411276640b285ecaff283e4e349e6946928cd40b6856840702da1a5c0b582fd09ee101c16682c92916284c4ed809513c6272c95c87370a4e42f48a54e4591421ef436386cb00f21a8c8168aad1c8a4ece224937da79a2c12722d3391c8a22f29accd1128ce4f3299cc6a102da0b3416480410a822392816c6c70d9601e43df875d0cb2198c38c87170cd240b40e292d9092e399c08583910ebe51ac5da803ca05b0f8435190ad02da1a5c552839309ee00f46858e3c9cef4a3418748e5802a05ac350475da67208ec2ec875d0f62146a3ddc7ff1171145632c86691b9908ee3dd88970476465428a45799ab62d8228ac75d267217643dd88e50d92145428d85790cb21a8c28d87c7276523963ae8ce32672176428c87bb0d4205ac5e793a708661b2426f851b0af2154c9be85150d4608ec27c879311ca227c32c840705f60b244448015104a17845828b011b8a51d499f93450eaa4c9c5218777006e07fc6ad902d0c79239643294a3080d1eee99c85d90f761d7499c85d90a32006428d857926fa338c28a86a3047613e472c86a10d9639dca5988e502de06ec39588f50979239611d93390bb21d7428c8e590a2a39dc67186a102d6529447888e5002939de99c85d90eba146472c86cb19c61a8400c851b0af24df428a86a309f239dc0b7865903761cac48184bc9cef52dc99c85d90eba338c72c86cb00f24e9c28d937d0d4608ec27c87930f8e39dc936835512064db426a882526b20ed49eb93db1ab62d9456d8b6127e22d7a73bd3390bb21d7428d87c7296e338c28c8e590d9601e49d386a102d6006c2bc937d0a2a1a8c11d84f90f264d549ac91d9080e0bf4a458e7710ca1cac0f9945529730ee41c95455a6e6356ca2a5359a7ae4d6457d54b7a67217643ae851b0af2145432c548ba916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ea4c8cae5171e2e1c6e2889f13213dae5e3806b1ed62ec2a87c2fd013d26465cc88d711a620cc64d8a2114c62a8c683950329c254345be8aa314c6288464d88d711a620cc683950329c22d04a738b6308d735948788623036602f4327837b0112351c4c8836108d5543667d86b91bc63fd4a85d2571179538654e91b686cb0f945c78271170e53b46e287c9113e0d92527c3ad0dda1bac3738a4f11aa20cc49889a12a0a3e3c839d207148d293e1d686ed0dd6234422c904b29fe24c4523822105e20bdc48e8291149e01221b2cb9915ca1e4c1b24e4d84961dec726838686cb04646838a2114c62a8ca818365073a0e9c1d88b17159241cc62f95091f6e2d8a839ca2114c62a8c22488d11e3a1ddc5b185f12a110d96a8181191a0e28845318aa30aa61a0c1b28b4129c2317ca848b6329ce2df437694ff0112087c122897920e5542637d8bb12a0e2f1aa73c9030c3e341ca7386650fe627fc39154ff8dda3e3aa6fcbd704960d74a6f54e19a0e28845318aa311a253fca7095078d86540687f88bc86cb540c08c8d071442298c5518683153a53fc0328bc718be26945d895010df62d8c1b29505800e0914297877aaa0714243ff875086cb2c5c62f8a9d1442298c5518915178e24845d88f45233e1bb40da889509522df420b917906ca2b2405b8122aa03092c92f94df8ef60e1c32681b529bd53fe5108a63154623443bb94e1213e14243608d5a87cb53b413887c90f260f945718b8529fe540450e8a5f153e480436b8cf51a5e08842e28189122a263449088d311ae20b489d8f1108b61082a7fcb851b8a1e4c34194ff2a03227c5c954ff8fea287452f8a9f24021b5c67a8d2f05e6087c35185c5031224a4032892112e626b43248bf90fbe20bc89d82c30df61bb420b8b6116f62cfca75c6650c3e240c39146498bda44821f2d4ed04e21f243c9882707ca1924a7588d2a9fb227c57454eb913e53aaa7cc827264e34448e88d150be211640db8089126225ac4d0825309d6082444a54eb94ee27d45748f63a4021b5c67a8d2f1a2204648e882f30b8a062484f4649913e209c71a864924222aaa324cdc50aa61a0c3244f5d9ec613a4297859512fa267a324cc2b1a7234448e881b70be209141258249006e209c65b89311eba25bc4d08db109d6192444a4f5d836e17c41258249006e02244988991134211ac27594f911291926a75806305863d72275c5f10c9213ac29754fb876a0e4aa7cc36307de35042748bf0a9d725f44b794ea87cb53b444f827115c21f243c986830aa60f929efc903197307c465c43e59716296c54d8a19104e37144698d112646378482591d10be232dc0db89971f4a24c444a89a127be25ec6a383e522a624da9efcb8b000a02dc29786471aa24f7ca7bc6c10a1553b6a768afea9eb10b446654eda9da2bf2a79c67329e306ec0c681f2a9df187c3328722a9db09c46e287930d0653b424d8ad1147e27e453d88271a224c8c6f0904b11a617c48e881b7196e02247d28991112a11ac05c83630e06351c49b54ed84e21e4c69c91d10642209c4698d110be200dc6e2868315f630ac53d8ad115e232dc6f0904b08a234a44b7897d1f4a2254a75c97b000a16543ec87e10ff20c6aa74c31b0fc1539e341864729ca2094a7054e59206187c332907529c749bc39154e191a61ddc82588d50be206dca6fcf8f126d53762378406a9b72b846bb8b12a42333d49088bf8a9b309c445154d781c6049aa6ac903076a187443f8617251a534e96784d4a9a34b3c1ca54cf8c3a01e2a66c7030d012ace1d683af1565532e5958827165950f6a1e8aeea9870e74a618ed08cb7199432d54c581fa00f2a61c0db06e1515639c8776a6fb198c2b8865c9c33064c3504dad8a4e36b470c4271a6fa228413851d58122290404983b52865393e0b1869c84e309c45804dc9922e26d4a61475b87ea235415d8dc884e309c43ad880723561ef43df87931c9d430e0da94c49c9f393c57790c315fa2b448ea88250fd6532c57983d315ea149ca2a54cb842e3d92a64caf31ae22bd28eac8d5089211942288a7b13f22bcc5788af50a4e016c7d78e190efa1ce407182411a820e6407383bf1569430e57e8ad11dc63e848ea8bd715d940e6498873b2185393e57e8e4f0c8e1a0c57780b90e0645e45689039104a1fa42d68aad25a2198c08693f5007940e646a903915e5531e1d88ab4a073118c2328a7b147e2ad402288d3126e303c29285609e6b092481c4e4f9e6a393c5954f359dc63cd441287e9155a198c0718f1715d93cd65dd8aec9c9f3e847718ad5160e092c1c280e31c9e209479a54c58356049aa61c55f0ac216fc30654c184820e4a3adc8a10eb50f9e20c841b07ce3d8c78849c195aa0e9c583475b8f2609c43df87bd160a1a0c53d8aef15fe2bf405c8703138109c63ad8270a97f49b496f54bd8d3e1f942065489a9122e7aa5dc6b9170552de5ab94b38d722d32a56c34f06753c7e78f8698a9570f4c8ca54a588ea4652a51cb570a4e2d9aa4ac8491111522e308888884e3227413849a382da268c5f054758a6e13daa35d179157551a634e869902ca168403c52118d464842a21c16d17c242b420486a124de067ca20c5cf0db5507e0b593cda15a4eca9e2d26f27114efe2148e3d28d54ece0058408a7131ca42bd872684e309c49bec8a11609) (ReplayFast.packedGroup 6 0x44dc4e988910af7540c5e345799c4e2a7450e8a5f153e2d8437c86fb0c4615e45e3950912a6267c19f8459095a23540ed8323051e047c08e86411dfe46922bcc5090d8215e21f2c99904e20d943e485530f260f944fa8a3b14ee2ba42bd8adf0dd61bb435c913319f604644008bb1125a54b4a7f8bc7149f26bc873457b949e187c3818a770e5e1e4c341823b2a3215ec3c9811922661c0c53b8a3b13ea1a0c1d18e2715a653942b68c5f2a122b6a527c61f0e0629dc51d89f50e5e1e4c341823b2a3206ac2bdcad7120654849e2882505c6539446a41ab823244cc54e8e2729ca24a45e38c5f12f22ec41a181ab095915b630f86650cba043498e8a4f101a21bca7143e587ca2664397827106ca1f243c9823b0ada0eb41d383b10af64d1c58d8fb7159915eea928d07208a44cc39794f71856154c34194ff29ca15ec62f950916b953fe37586ed0d7224b47e788bd237326bc0c089918c161c522bdcb111f6e2b0a2b6c7932a4a1cbca7b8c2b0aa615b42bd8aab268e2d145c086470dd61bb44c88bb1125a24c402f8063148e0884178891913421d54148828b2a0a1404024824104963e9404e8b1b160603341da863f072e1c1c8dc457ba08a15eaa6fc8bd14ab060438a457b9a0e44cc3c995250e5e53dc61585530d06264459d94e511aa317ca6f88252a1250cc5888b5d03462be474686590af62952746c3b50a7614dc9678a6d27cd29561da8e8d25a24b3c52a93e6949f196432e853b0a6e042c9fa8ebc9323549439794f718561b9c37586ed29fe2644498456d8f261cbca7b8c2b0aa6126c482856d1556293c5c0456d8ada411605380a3208a2a5a2b6cd0722661e4ca92872f29ee30ac2a986832a5a5394a938c5f0ada15eca84865916b954b637586ed17622f1ca95c6bf2a53107c45e55279a0e44cca92872f29ee30ac3418a9d149e2f1ca7288d518be20945d881ab095a12a419e841711122c9c3f9880d29cf22e4726c6a325110f9613887c90c3e266439783650f2608eca7395192a260f94a929527168a548c1d68e4caa4f1e4c481928d2a422094434883f108235dc6c98b1b03d234daa92c249106648a2a91c44927aa54468ec92509c9b1cbca7b8c2b20e6548c33295111c9a2c6aa91cb670df22d9ca8e86fb220224baa8ec50927ae54562e48750aa23317ca7b87030d06191c33291790cb224dc566851d233e1deca8884ac87cb187ca8c83e4aa27187ca6983ad07622a1ca898a72a9a702940508793051e092c53f9515150e240c1da928d2a4221a441f94d2aa2b0294051951509590f9689987930232341c39794f718561c0c34194e511aa317c41295092866467ca9083e5075a0e9c1d88b3728d751ac58443e5aa42341c3c9872f29ee30ac34194df2a3a0f9459b55218c3e240c9e2880d20e94f1603c81ef2789547e946846f23ca101c3dac2d100f10f960d1872f0cca0f9458491790cb2197455d851d0a7614dc085877b1482430c9fa827b0f69547668387930e5e53dc6158553153a12b42548bc71242105c4cf95051e8a225449a80b7000a14bc3bd82770ea6546e45b863eaa33202c2d295178d8e177aa8ac0a50146112422884af150610442038e2f08120b440b6926f1b4226a26d9c41f1b6622f2899c7ff2266491aa73ca7b16061e4c39794e729ef00e401b877aa9cf1a0c3818d0729ca23544128c5f0e5e540c08c8c2b286654248cf81b515ea0f9477294df023230ac39794e70cca2bc4a7b8e550ef553de2568aed04fa45e40938ab4a9cb1cbca818119185623440db92290eee00dc2f89433aa1224da4ccc27106ca1f245c28ae113323e348e493e5165147264048fb505a210cc5e2920313aa38bc8d58d3d081a070c0094fb5979e4a227c6c8090d9223e430f88cd27121c8c0cb86730d3a1a640dd85a5186e07ca4cccb8b1146296c54d8a190f263e34447943313322de499e86eb0dda33ec45e863d0c7e2ec417b85c723912666a19873b0e72223c3418fb529ca2662a19c31110662354224846308b2119c5948b3d1626109c5de91e5076a05ac73791ab286553962f08c5f1f5e17d42f8844916be1df4332824104962c4c32c8ec70cba0e4c29b8041021a0da4a124fb59122068c8cf81b70df606d446a8b5f104a1dc433283e507122cf458983ad0952196420b865d0a7614dc594810b007a0b5499649998c3e1c0c52d8a9b1432154c49b8931124e53dc4cc890f12ae017c031850b0c82033456281db0ce6093459e83ad1b213e3652d8a9b14321f2c2a9879329ca2de499e933f0dce1bac3768cfb117a0bdc7da8833011224c45d889cd1342200ca8285c71f193ed652d8a9b1432412c3bc824925163ed456254e58c3e53941d683b1167a2b14a89c6730499539634187930aa6286454d8a5b0e06539446a883318be187ca8994f705c649bc90a8b3d12064f142bb81ef1cde01e42d285dea42b0d0490a551391aa20cc4128c5f0e06296c54d868316be24dc33283e5233e393459e84ad162645e432c8ac50a3a1deca88c27d218553de52d8a9b14325424a76c6c11ab6171c45c54e591a206dc82587790eee09242f88cb7126e265c7d28d470a56225405b8d5129ee19024c8c9a12a090f96481861f0cca5394391880d24dd0d9613887c90f2653b41f28365132135f60328bc7136a2ec4305919f0e2508ee3c984f91afa)) (q (ReplayFast.packedGroup 6 0x3db4a038825115d5416138831728ea228aa7fc241264d52f618792030436089c90589e2a8eb4dec9ac53e18c3a54629bdc42f06a60b4442ec22f061d0c5e42e831729a535f60b2869c90bb0c5ca3a8317297a2e741388d7d10ba21cc43787f317122e443e48e6f10164deca7f8b2f242e2d0c0f78b01165e10e469b93e0a6f72b9c5978b9d0e5e2a9c5338a250f2654145bf86eb0dda540c683937aaa0b2cbca909217168552f618b9475062e35f44068e6f10162e743f994ff02ca49bc58091d9297953fe67d8b7ea9b342843868bc70bca26c43884d7d862e35f4a69c89f160135f618b8d7d28eb2e441388b89172e209c9088b9ca78b034409152f19daa4bc451b4d7d9afa53629a5c45929c13e36418852d0eed35f618b8b9d04e22e245c8872f15ce1f243c98d7d1f1a4d2c59793c51936341c3978b7f2a062a9c5338a252386235a9e2c317172209c45c48ae7173a1f243978d7d1f1a2dfc683934b165e1e4ca818aa714ce289437586ed26f754945d88f7f178d4d2e213934b2a222ef420385a525ba05ac16b91ab00294d2e8d5847108e642f27c6c61f0af64a344818793278a54841aa8825107e210485e81e91a6e35dc58c4d7d95ce2d0c6be8f8d1e7a2cba7c6cf8d1b16544403b85a50c3633fc482934aa13b120c24090bc8e232ec430581cf0e213e3630f857b1f1935f65ce875d213a169430d85df0af61a8ca148d7d0d423f6496ed1db02da28da84ecb9d1a0e1d743978793213a2dfca1486b90dd61bb46be95031fb254446ec8aa714ce2894412883317622f1c0ba80790db63db45f08a36a13b3e345978fd90d861b0420b84510f962a9c5338a2518be23544198d0712522f1c4b98bb103620fe485c83f69fb331445974f8da3b23e345f08da10d3228dc2d582d91a7a10340b58fd89f1b49bc1688bc52406103451b869723b53bfe167937a9afb16b4a3a446b89d60de61bc8894886b44cc71381192a590d9605180a509590c5e1b282710f920c5c21a8b8508d6127e44f8afc88d7287452f8a9f0aa62e4c23585b71016169430d875d0bbe15ec3518b7b1bc633ec46988d71eea127a235cb93143a297c54f855308d62cfc77f8b7b281e378c67d88d311ae3dd43ff849f90020c946be446b9e7a2cac46b844924a2476457e4435862e09c41b287c908d620243ae94d3086a3e3446b8449093e30dc44f925101722ca224fc449213a4f6221ac8090eba534c2a987931f1a127c21a4a3b80223f6a21acadf14ee28ec4fa872f11a6326c46b8833089253fc35b86bb113e35f405c82e315aa01e421a9250893f3e34404875d0f26534c2a9849f28321cbc469883329ee4b7224fc72f11a620cc61594f72832127aa69c8090b4a186c36685dea5bb235c2248c9b0e5e2024a6994ff0d46227c57888fb25b953fe387870d233e24b44d7860b0a12170c3a854d3967630dc44f9251265f02e4593449f91ae112464d88090aa63cf422d83e5093e4cbca35c5a50c36177a997c89f15de427692892832139127e4968919075a1a8c5e7870f1ad20b8c24f80491f1e087c148446b862e09c41b287c90aa611ac50c8a9b14b62e2c9978b79267a378c67d88bd11a6326c38682f71066170c6be532f8c3e15ec997946b16794cbe79e8b2911ae112492891d915f511ae18b827106ca1f242a9879308d627d451d8a7715d24cbc56f8de3226633ec08c8c9b100235f2997d32f15ae51ae30f857b11a62094a90532f94ee28ec4fa88d3106220cc71394e311ad11ae18b946b283211aa8e1cf7f1e2111ae18b88d3104a0d942358075265d11ae3c9831728d6534ca7f872f185653dc46988331062235c23583652a4e2d9c5818449251a54149ee83b523863c7461f81bd1c5a288c34e552791ae112439794f7185644cc683950d15f25414a91cb272a273c44a84c6c31e5153fe3978c2b29ee2d1459d91332a19534ea35831704e20d943e487932832126c48288d329fe209403b880b0b4a186c9a5d34b11120c9c3f6546b862e09c41b287c929a60eb41d383b10c3e15eca35951314f551ae397879329ee549430f857b11a6326c46b88252a4251ac59b8d650c4606cc44a8931017a251407a5505a51a548c5de54ff8936235ca828d0729fd534e13883650f920c5ca6995090f26549439794f71856187c2bd88d31936235c41295212a4e11ac59b552791ae112430f857b0ada3824a888af0aa47101c0b287b4a9a7187c2bd94d314f5542624d861f0af6542468394ff20e554263c9861f0af6541624d95250e5e53dc6158c9b11ae538ca7fd5231605538e89994e0862f09c41b287c929c60c5a983c8091f6a0b4421991ab1c8e4c1c20650e78892439ca1654e39f1a227c1e980b915de439e9418fb49333075c0dc87150b7e491a2bcc89f14f50f9644f8af8862f266413883650f92154c3c983e5153e297c50e8ae3172615e45bd940f268a33ec37586ed117a1ffc40090e723720a2c1d383b1162a3edc563428b9f0a235418b8321051546e610f874f0c8a18f40c28d2aa1cf297c54f892d2372349a2bcceff167e0eb42bc4eff8c3e15ec4819521104a21a441f884111aa2a6422481e909b226f689f87288af7202c3ae95188af31c0c50e8a5f153e1f2c2a987930d06126c54e8e270af2191c2b68b1528ce235462f8eff010a398c37e88910af626f277fc937106a) (ReplayFast.packedGroup 6 0x6141b89257073a06aa106c271041a1fcc4378871101a39bc14f8b8b1e4e4d7a14fc20d101639bc406887110de1fcc1528271062e1f1c13a87930a363c9c14f88b9296e1ae47d68b7a9e4f49bc73bc72910d3063434e420d84e2083457d820d054a39dc15682711e4e4cfc434869d0d32169403c815f02c654bc4ea4869862e09c43e38b8b055a3c9c99e93ab079222f4208886927e61694556869700f206749e180c890d31f1c15689d5045246ac1b8854b033a21a2793c75d27c249bc03c8a391c9e275251cd0992a5d083673b875d054a0c5c3e382750f26083414fcb5717261cbc905931b05ea141c5988aab14d628a43e58683053e2e0437586ed13be3bd4a098f3893bf224c31490d903fe080491488d110660ff41fa892702f63f1a14fcb5717261cbc90582f5155628a43e586830e064f84aa080790b9205d479c420d854a39dc15683170f8e09d43c9820d053e277c35192870d7228e24efc8bd11720bdc92e429f855a1d749f0926f00f2393c79389de841b39dc1528317041a0a7ca9d92878d3a1a640b19286aa771e4c3e38cb5055a09d451c86eb0dda1ae43c982750f8e0ab451c8f7f117a22e420882f70ffe552c8d5854b10d23c9e793952fa356501ea03801294732dec5a68a15152e295c51c872f2266141c0fe8cf3180a200411190d912c6504c4944cb5964250bc5958df12a7622f214fc3170f8e0a9473b820d055a1e4c351829f117a22e420882f70ffe54ec628841b196a1b9c37586ed27e61694556869700f2067406493c3268a2a3c5068a5128ad4f0e07f92bf8d02196265acb7b169a2cec3978507079232d46024bf384362fca156c01b257d0a7e15286a3117a1e4c18b87c71cee083445c953b08361ffc17b84112a921bac376954b045246ac2a5886900ea064c0ce83710d420f2414f82ad2a5e0862434c0790b4a4cc4755882510d2235435084490a66505433193c2aa97276c01889a91326515aaa4cb4d142a2a5c52b8a390a0e24840fe8f450c7954ee3ff8b21164e28045228a831656141c21a86452217061492b420d8eba1f1c13a879327c249bc03c8da12216393c3ae93e1041a01e2a19c1ed0cf908360ba926f1b421f2c34c8bbf0d3a44c40a68191031a4e14a198451242e105c7138db10ffe0fe41fb8825063e083416293f512e626a44c98928a8672904548940790824fd29c2c9031375442e0ba8b2114022a0c59585070e5e44cc3aa924705ea24a44b1822303fa393c4e24e77854a09c418b910b17164e141388b8b1cee2bea9c2cafb16520d4c039822f280e3684a138b3d2a8e36c49c289d4a80f1a8c68593ab273f0f2448189bb2a860dc4aa280dca4bb22f445c87ff15f21bac3768aef08362bf453d89f9147e515a885c073054a0c5c3e3910b1c8a49749a393498d3a1a642998ed2a4bb0c5c7228da100e64974aa3953aa4bb0d4c1678f6d044e209420888bd285e2eeca4d825b280d39de7228da1062e0d4c03b87c7045e50cc34e869902d216ac92e939f0c420b2c73b9348a86750cca179521059e3db41139407104a096c21b8e0aa86708bc68582270126539a885c2a5062e50cc8858b0316623684a138b452a8e36c49c28a2aa21750cc1528271062e442c451553b812227da113c227059e0c3a885d10b284f08bc1a9807300ee0f24481928d2a76550ca138371273e0372885c22f1b421c0c1a987930d06551c88582cf1eda501c412824111aa48a4a1655478d3a2efc0b4801124ba500a885c275007629044ed80311352264c01f910b035550ce13886a32866228aaa2c1e90e3e49749b6554387a207c426e553f9d7a03fc32e54338d061e4c18b82750f8e0a9417187032a8208bc1a98d0b2a7e0c3c16591ab28660052aa0ca2914d62aac5c98b5716621cbc283920b1ab618f444990d903fe080491488d10bea20cc1fe81b1126d54fe117870306a601cc17186831a160c3c16782cb29ce54dc35085ab002250ce0d1953b286654f65958c51167d54ee48181e9137550cea9c872f29ee046461588b90ffe141c841943329ca317aa9ccb2118a22cd2a9bc16923564f22a73c9c50122025401d803f18a20abc1e48a90854b09c418b87c7054a1fcc40694e72a674c6c5c554e78fe6539a98dcb931f5a2d5a152c271054a0c5c98d8afaaa0b16948ed531b97164cdc9bd9475267a22f420892892a660b6416b89d502da1a8462782ab115f16940ce8078854b0c5c3e39505054a41e49a242a58f260c5ca8288af054a4c6c94455218d7228e298dd33726360b6416b95210db61694350816d13bd54860ce81650d4216ac4ef82aba8860aac008531ba636548436d531b82ca4c6a152c793062e54144579337054a4a2299bc5ad235634f447242a58f260c5ca8288af266e21a415282ad2a3e54d603a9330aa3f01e48ec9519833a0dc299bc72f0f260c5c3e382712a0a22bca8c83c9084e54cc16c82d7266e169464f89e3007600fc9bfd37f24154cde35180792a22547c0ba844908e646ac99b5533a656101c2d284491b6a1fb2a8cc793062e5414457952705ae0b64a8289050f260c5c3e3872f29ee30ac45795330b4a17543508889107e5462a99c0792a5e54c60b286a0aa5f16ac3f386212691549e99595218b4a1fbaa8cc16d02d6428c6c989a9086a2902995d32b00f122be722937b1b422f8457e82d113be))) (q (q (ReplayFast.packedGroup 6 0x1cbca7b8c2b0f9622d42fa883315f21bb4283920b19e6420c17a8927122e2ec47a39348a6bf30ac397920b19e60bd47a3931aa6b72a5c49b5349927e273c98dc72f0a0e33cc31e8645100a18a403086090372158c08f80d2a5e32c2c96ecc37077a44727e3c89f15e535563aa85c71009244e40493371f6a10cc1a982d1297910d640486c911f22efc4668da10d3a152c0c886631aaa14ca0d5c1ab086a244ca3b4ceb83061bfa489c43503560c5c3e382710f26244a51cc8010ea60bcc45d4913a8be3f1c6e28a3912262d446758b8e9227371446988d719362094413883308922a8c5318a2116a6244c6798aff0d321fcc40094e316820d5c7d685cb26d928e63518fc7147233d45c74fc7a70e234a51cc6a311a6235c64d8827106611245518a6314422d4c6f8880129c63f1c4898b41147249ba8e1cb43101a234c46b8ead104a112458c8f6d077a29b451b85ad1d813fde7fb8aee8a9f029c0508a8f0a4e158221ac1ab04e20c5c21a8b9117122c045ce854f0e5e2cbc3c98c9b2a0608345538a67144a235c79e844923862d0c83c8b7e8a9f2e743c987c716aa1cbc64d8507180a540c3a882f50fe62a9c5338a2511a6235c412883308925384978854f168510d61388435114517a62f985e92435442e69a888f1afd3c9e0448183260110d63e581ab04e20c5c3e384351e4e29ac5558b9317162d5c98d8b310e5e326c90582f511ae11249ea8ee120f226045c08f4310093c9e21a81ab04e20c5c3e3910b1e4e2a7c52f8a1d16a22cac10688d311ae1124192942d08ca41e4a078b7b22e622f2885c7c714322a6c52d8b4f1652235c79e844927b241e45bc8f432a1941e62bd8fac9e4f10d40d587930e5e3c9c64d907918560464a7b941922154a1e10691c2a217235c899872f19e62004a71950d2a4541e6793843503560c5c3e387930af6442c03c81751936234c46b883308923eb43978507241600948998cf3210653dc4008f1120f1442e1718c9b11a6235c4198449147241e479e8a49150e28148999512a0f328045228a8329c62c7a51cc35314713c9e397843503560c5c3e3879316423c9c2bd8f3d11ae2cd42248fad86ae0f24481928d09a915ee30e857a9e4f2a2c5268a09296e2d3462895032a1928e61e484371206135221ac3171ec606ac46988d7104a1124a9a9510835709c418b87c70f2606ac5aa8435172e2e245ce87bb8a0e1b5a2a6c6bd0f7510d60d58b0103563eb45978b9d062e1f1c5aa827117122e445538a67144a1e4c2a68b7f1e4e06ac3c9831704e228945338aa717222e243e38b55173a3eb4597854d16fe10d41568a388a9b1cbca818df11002153251cc75d24de28e221ac1ab1f5a2e7418b87c700e610d4a148e45269110d618b822f06a601cc59784351b42509c5a19547146e3db44128db09f5b06ac7d68b009e4f21bc438880d1e4e39ba7d6c1ab062e1f1c5aa827117122e4447783170f8e06aca3a907928513d8e406937a8a9b1bac3768f7f238624842a688d49c9f0b449018227146d28e69f080791472393c51b4cb5a5ba1a8221ac6a31a1631449cf8b4285cf34e468891d1064217c465b8521036e24c44b7897d12d2345c103825308c20c6c3fc82e70ea508364009054835708341388dc5062e1f1c3c986830356286454d8a5b170a4d445a78b87171634e46888d8923a20c842f88521036e32dc49b896f12fa1ae467d88bd0ffa1fec1f3859529d106ae10682711b8a0c5c3e3879303561fcca9d931a835709c41068dc5062e1f1c3c986831f5a06ac21a8a2914d62aac5c98b9916ae2cc498d8d391a22474490585071a521fe494344359b8a10d46e29503221632d47b186eb0dda3dfc8cd8cfb18962a8c5318b8f1002515a885cdc504ea1c0c88592011a5e33d417994e4a2171c0c6e28b53241633cc10d82f52a8106ae10682711b8a0c5c3e382750f2606ac5148a6b15562e4c5cc8b57263634e468891d12416141c69487f926bd42665568658835706ac21ad35b15fd06aea8183e303563d8c8cd86b919f6312c5518a63171e2d4c45e84350a0e442ca404f6396f62df450a8a971ec506ae38183e30d0606ac361909926b71fd486f8cf315163d8c5a85099aa0649bc5f08aa314422d4c9058cf305ea24944b0822303fa51a450941ab99ea22f45a984112416086c0d54fad9b8a0b8c1a98fad213228a45358aab17262e645ab8b312416141c6948d391a224744943c32103fe17c484f935b1dc1426617186832a924fcc9438b7b16fa2a5c84c53f385c608bcaa086b927e55526451870305c61a0c11795419b8a09d49f994e5a9ca54ee86f8cf315162d447b18b52a9cb1b0ca8187f5116e2a8c5108b8f16a62cb4490892529ca0464602896d12c241bc111836107e94fce67a8d0b09e62d4c1e4850718193eb61718dc51f5a1c0c72282a5250e28a45358aab17262e645ab8d391a2247446948c050a0e4d7e19081ff213e32dc9adcfa528254a1e35c8fc6854b2f8403b842f045e0c3c16682c905493eb63418fad14d62aac5c98b9926b6191c69c8d1123a20c842f881b7126d3eb67d688a2a4bb246c4d8804723214266a7291d09f8f33d457f4fad87c601dc13a8683085e08bc18782cd059206ac3518be1054b1a7434c816b1b820a7e04a85b0835733d445c88bd1546298c5108b8f16a61ffc28386450196) (ReplayFast.packedGroup 6 0x9c45c6856d089e2e842088d2f17363d0c51a87f3061a23049ac94ba946b2e842088d2f173636845f08a35225e54ba7a1d13f1741327e2e791db193e28d22b6cf43089f09c40d58b8d17422d1c599921710021ffc75c84171a5e31445ca872f173e28b45578683153a1ae44908925170625244b0856d0f922d6413a920b0446000c1b0820107ea0fec22781568adb269c5a3872f14de28b43c986830f8e2bac6f78b1d0ada2da47cf90f1183a0d8c1b08599120e140429584ee9e8709c40d58f4321ce09c40d5907917423ae445d8189168e10745ca907917420f8c5c6872f145a2abc3c986830d8224844b689a723922e6c5c6872f15d64c8c8db51c997423ae45c687930f8e470e6748b58a36f2e843608b9b1d722e3439793550a0218d460b875304060b0c3ed87df10521652873cbe11b4228d416c8e2f081a070c0b28e6f2a5d3d0e5d08b470d4641e46288f43166541e673b8ba09e873d0c2ee880d1cde064c582932b0fca1a827a1ccdb266e41e4a978f43146a16ac64f50a385a2103283cc16b081210340e282d9146a0324350819d28813d0ea9792d7146a0b5c9014cdb8d9649bc7378cdb05a220fc42092d702d6103273bceb91171336e16893371eda480c51a4c4d864e2222489c8270fb121c636488cd10e2244c6364a09a00205944c0c3310811244e3648e768ebf1d742ef44eb885249b49378e70844f49bc1ab86cb1cde089c83c938503764e84aa2803e886b2cbc6908b188807208421e88cc862f005485142e7a4da11c426c42a7802e03720ddc3c9045e0aba0d5c3170f8e06ac0dd82e7086a2e5c5c882a7165e209c6d891d117762d0c22492dd163201d41de869d0a660e52153c3170f8e06ac0dd82e7086a2e5c5c882a71c6a10d45cb8b9128521a7434c8aad23a21124201948911f610b41ab94148807491495f42a783562f8417381bb062e23e46be8c6d0d3a23342018401085a10cca348a37054e4d5a21acb9716aa2e4436686c923a213ac96e8435165d13ae9a09382886b1b349348bcf06a61b242248435291223eca0a93cc886b491485684070d021a5c99c865885ff227c9c642e7837606ac18b87c704e21e4c21a82e705fe2e1c5a79351170a296c54d8dc50d0634e4688935d00b638d48e8940b04820c8428e85f1089206dc9ec86592606533449b42ff8f260f8c5c38b4f26a22e1454d8dc50d0634e46888e3523a20c842f88521196e25bc4be86991a2e162418d82eb0fb10b9e0d5849f03761e4c13883170f8e371413a82ff09d61a0c41394f705ce38d2275c1bb122606aa17fc1bb05fe1e4c18b87c716a6209c5908d3923a22eec1208449286e336c58542ff8356127c0d581bb130206ac3c98271062e1f1c0dd84351b8a1f1c13a87930d060bfc3af84ea85cf0b9c4efc507210513ae9058cf305ea13aa3afc79304ea1f1c17f868311f2227c6be8c6d0d3a23340b58411085a49a4200861d0e521c8c0e481f3026e19a49028ba528a2209c2a794f705cd0bfe5048a4d16a6209c3af86990b121f643fc82fe8ebf2a2c52688f91afa31b4466842d29f22cd221acdc504ea1a0c3518bcf0d920b8c6268435170a4d445c3935d289a23549b1877708921d7c9ec4435916a09d4341849f29ee10d4a0c8e3511ae326c5a98b7d165a46dc7704435985653dc17f94f70a0e482c841863d086a53dc6158b7d165a1bac37689de989b37141f18c4d15362e149a88b4f170e2de446a93630eee38d437583210a4232dc727c96f12fa0c6c68b4c4d893e13ac4c0ce351227227c57f44eb985653dc17f94f70a0e420c44f8aff086b209c17342ff95162d4c5a691d11a2234e437386eb0dda34a41908917125a24844d2852f09d61404a0941bb862e1f1c17f8b55172210d40d58913165e26046d08b2f10123cf475688d311ae2d0c58c8825089223ec1ab83bd141e136c1c991ab0fd61a7451b81bb189926065e786cf1ae22d9479e91c29227393c7da475ba4d2233217fc4350356202418b87c704e20bfc8e48b291e7a234c59e882511f60d5c3ad88cd2702244c34c42ff90121f1c3c990e705fe4c1c5958f3d11a62cfc41288fb06ae23349c087e91227172c61b42ff8f261f1c39782ff21ce234c41289131b4220243e5869d0d3216942d5889f27da188446b844911a620cc4128c9b28321cbca7b8c2b116a3d0c79e8ead1dc224ec4c08af926be4bc459a4f4396424884679920b069a0bd49c08f4292271cbc48950e790121a8c5e786c926362dec38688d311ae181441293a521cd4c6e3978c2b29ee244c3649419179e0b8c35187cb116a234c46b8c9b104a20cc3ad94371e863cf47708b3b236f24ec4c0931a9e8750645938b1f1e8642848db4435886a534c0d552dd889211442308b4325ba2c629a4c1d701a51d6e3648bcf0d9a20243ad4e4f86a6202499b84331c9d10d613881ab062e10d45e54fc7877a283c536801e9797227c57d475ba74a46ac31044358f261f1c404843517964d1436488f90af60bfc4668891082230dc98390e70eb62caa5e5c72f05fe1e4c3e393491f8e425c44f8af485ff20243e386c911f215ec46691ab12261a740c8807905fe2f2c43388410e5206ec9e44435893e1cbca7b8c2b0c8e1a0c21a8fc7269223543bb9229036e0c842f8935b0a0e482c679908303fe0bd45d88fa51e8e18f29a4c89f1f8e)) (q (ReplayFast.packedGroup 6 0x740d588e911e237143c986a309e628a45358aab17262e2c5a28b3117022e6469488c116ce4f5c31185070a02225460e8b5706c20d8c3e3823b12162ba44d793231dfa1c443748f8e918300740d588e90d4623c42798b990f262e2c6948b81168a2e4c5558a6b14524c1c6e29195089239dc2a987c726fa4e8c57480e3020a0eb48399323159a23040eb93c5146939de5988b8b172629ac51487930f9239dca9982750a0e30143fc86450c7a086c065889321b207fc160877b07ea147420886630cb20dc409c8680a627430c0228342a60f52ac0d54ed3a6fa3b4a981c4f316054bc60f78728a5bb0f4426d508f890e3b540494c3d987a2bba7b6c011002a3db2808c8e9114500760d5801d200323a4504401d803a228a154c01105513db64ed8a2a9ec32d5ca5b95389e8721bc504401d835620f400e886f11b936ae387949e941320f446e401d803a06ac04fc83d2231007604f81ab107a0074504807500e60ab43f58dab28361a72615cc2b16cd36aea9793ed0d3930aea238b3718a22c8a520c89314c1282600e809f25ba06ac520944f113e20f47b6822f06a61fa4a0285ad141228aca9094e6948306ac41e875d013e1f24a3580791eda007496e889f0fd250142d682a9141354dc34e49db938a314452044bd8c46416c99e940f0d7250bc54b8f42855328ac4e28a412a42314200ec09f25ba06ac44f883d0f260aa403a817500e610c40b2951126562f34640844909121fa416c8be10b5616b451589db0062264c4d48a4113aa00f40208a3d2a421cbc33183a3003a52c431185090a02204c60e89251ace36aa154c1ab107a513c168932c813f4b740d5889f107a027c72288f307761fac471921308fe54ba04fd2dd1c8a1a8c0d5883d013e1f241548681097a0ab453792f1033a067c8d587eb0a961964504822906e20e748ca84491856356c73b850727562e2a73bd53916ad30ae5ae8b6716463fe459b4a09a426465225ece4525e201d40c9819f24a24cac5e68c8109120b648d58071002a277454c801122964acc07691af13c50aa672283cf097a0ab4978819d033e06641b882290552052c0a08679139703fc01e44bd879e39149788075032606740cf819924a2547c5e684890552052c0a091ab0cf2195c9e1908e813f4b7472281ab107a1f1c25e8a09139606740cf91ab0fd6027c1b883df232a4da49094a098f8e39140d58e77139601d40c9819f2a3e32041ef49cb9c8a513c0d544bd8f8e4b7472286a3035620f43c989cb0fd6513c04f8175033a067c1b89195073a0ee4224936f24264e8c7b081fd2a7a4df425e941d1aa240041b293ab0e5e30aca7b95030a022822800cb09163e404456b4a09902631444928ad5160e243c05b8bd6939706ac96e89cb25e2064c0ce819f200228248d5933705562752978ce45289d272e3e392dd1c8a39dc35181ab107a34f48d587eb0fd2513c16c85ad0d2e05d40ce819f2766454497882ab08921224a61914b145652c44ed8031132626a44e58bd71a0e1424280922aa5fb3c145218d07183a40f2978c66d1d7a03fc9be52dd83564afe41e9154a5530cbc10b8272a0030b64800528f912618fa8e4c59d0b4215428dcc673079e036c0f68e84a36f194c2958be7070944fe06592a8a25f22ec54e8895083a249410189610445332e31d875084b3096497e49b980ca26e43624c9f85b20862537cab915763144566457b8d8e1864391444f885a11c4a0a8408844f18a406941ab83564c7c113427191f6233426e81eb18d9089e0d58c9f16662e842278271171a2e543978b9f044e2e0c35c88bd19962c12113c1ab160a06ac1388b8d0d06113c5d08c9f1666089c5378b9f172a1cbc5c687c716b2141c3c98cf326aa1fcc2bd9427251a01e40f7938494df240c5c68b950e5e29bc5168aaf0f261f2457593890c3e07c43918acf0cca2da47cf88952a06341c1b08f432772354428080d121cf08ec4904f438e5e22541b083632a061b0c49089a71e86241c36b8a06844f06ac58286a30356327c5998ba1089e09c45c68b950e5e2e7c11388bd1997104487387c70792332a873cb830f263dfc5c68b950e5e540c5168aaf083224844ce88b914de1f24575855323724d34280823b048a0d848258c8721de17cc311852e84773d149898906844f06ac64f844f04e22e343c989030d8e49bc946835504761f1caa18b5900a2141c11393548477113c93783550d8e4a3448186a30356327c5998271171a2e5439787930f92187c87381f103d21c6c027823b0afe14746968777076a3a344128b6926da3544065923ca1cf1cac69b8665163a3e7c69050798a3a321a66dc80b2a09327e0d58b05089e109c1f181ab1742126c1388b8d172a1cbc5168aaf0f26327c8738eb91736540c3a98cf51a5e0bcc3619116993f06ac2278427174209c466d8b831c8a327a665cb591996482a64fc1ab0d4609c45c6879319ea2e6c5ca872f2a06113c24d90790f8e2d646f88801193e454a83cc44f04e206ac3c98b95171a2bac68386a319ea2e6c39795030936327c45e4e7784720854a934c9f87c628b4557911702ea39bc99b8175193e01e266dc6a31742336c73b4f438a0218d444a836306c2241a51ac921178e24b44d881cf1321113e51a844e90e323e44384a3583564c7a460c8290eee17c4a6c456d859a08b4947444f8356) (q (ReplayFast.packedGroup 6 0x185c94988e30d3211f483944bd96c62cb44568b1687af01c40d594a5035601c44798ed3097a227c5e487110f8e2bd46cc8cbd232a3b8c23f92211532452c00883d71fb51c464798bc91da623cc3c9919511ba11fc38844bd8f2606ac03888f31da600746e2868314ba21f425e8b310c4622541ad8cbb163512f63c9887d0fea480467a8d2f21be0bcc25e4a5d9546298c5108b6317322df48c69435165a540c31188b90a023dfc877880106c2439a434ccbb11c62094a6d47bb874e092c1ad8a5c8e0b354c90843d786b62982038c01d1b8a06ac3c983d700e23b4c808889f0e0a46643dd8f8f14322a6c52d8b85167a2d7c5898b8b21e22a7498387c710d22b84351926f049622e4171877b0ff614ac9154f8f8f7606ac1eb8705233201c4808889f1da600746e287931f1e1f2443486a324de0b8c67a8a2914d62aac5c98b4516ce2ba4a8e8b1b27ae0e8c6bb8501104a238c53084491ace44044924f8f8f7606ac382870307ae01c4808889f1da60f8c00e8dc50f261a0c13a87c725aa425c8628a291f1e2d5a862cd2f0fea480436b90df1a75425e54f854f151534ee2e282f30312445c31a912e8f7706ac1eb8705233201c4808889f1da600746e288cf0f262e1c5c78aa314c628845a08b6317322c5c3119503183a1eec5a987c710d22b943518d07296a140454e922b21e11eee3118527212e141c679877b064620dca0988011a751c163dd87050f8e154c3c981ab00e240441eb801d1b8a466444f90c514322a6c52d8b8515c22cf45bc94db17164c8c35c8829117a22e454e82f723d943160d591990f263b4c1f190c510fa28a45358aab17262d145c08ae92a3a2c6c31183ad26460a946bb8c1d104a238c22491011ed543168cc90c490fb2d748cd8b668f771c143e385530f2606ac03890111da60f5c00e9199113e21f2382c793035601c476983d7003a37143829199260d1c163c9801d035601c476987052022371444f87baa06b004c00a89d4a0230f5c03881ab232a121c2448bc91fe13e3ea998b672a3a141c31187f9282626e2382cb87171e2df45a98b632906149c283921b0e0a52d2769cf8f1da50a963fc8a4680e306ac474886511e20f5c00e8dc50f26454403885530f8e4044152887d206a286454d8a5b170a2b845c58b3d16f22d7c99e94db16260eb4991824b0c4622f445c8cef00d22a748f6c7fb146940d60d588f10f8e21948a888e90f2647b45148a6b15562e4c5a28b8116ce547458d8ae907464c8c125877b206a14ac878919706ba359c6a389250dd242828f6c7c7035621948a888f1218b1e4c36b8cf5004e1714a4d947f19ea1a8c697879324020bcc0c484110fea0f8c90886990b121f7c15d8201063e0b0c2038973089224a473bc365150d21f66e28b87171e2e645518a2116822df45728b1716c646341d195030c463544683824b25fa1dec3268387153a114c84f42a5a2a22f8c473937d090e399c29d9239002e2f8472289a280e306ac1eb886522a223a4437887d11e200746e287930f92431480882a500e247b498387bba5aa52dca2387bb1cee2e02983cb85169e2d7c58985270c4646bc97cc77b06fa22528f6d18d23d901c65f188e70d3a1a64243840500e216749955011a02206aa8c6d499173143163e48275035623a443288f107ae00746e287930d463914862918d23d94b5667a8b570a0e4f5a8c6c8e722a211248c68a191536296c5c28b4f17162cf458988bd153a0e8c8cb88b905ee1fec49092d511263d141278380a5ab225431e835d25a9463667a8a2914d62d145ab95331636301428387f9074618f4449918d21b147b65c38b991546298c5108b4116a6204ca818a9d0a0e22f44908925286a18f432284111e8a24f45f1862903fa034c8a8922f13461f0c5098115154a4be2862cafb15fe33d45814f8f91ba4df45e4919510964f1a388c82510962a640098011002a4acc4f1909713a90f5e0d587111f1e227c5e483d7232941ce6e085b09da723745e4919510963b4c0384f8f8e2200740d58f8f23da1f1c43486a309e64e8c5e4907290d3187c9c4934f0ce621a486251ed83561c447c791ed0f264c1c5c98b8b16ae2d9c6a99096a60f007427986a30d3a06ac00e87111f1e47b427986a3179223748ca88671096070c9a78729002250cc0b751ed91c2237476993cb1792212c33280709f1f00743888dc503561e4c4608a2914d62aac5c98b8b168a2cc45c08b9923da30ac73b86230f8e225460e93a315d20d849918efd17923e3c0d18d9311bf212c24588dea3db23748ca8bc910963b4c6c9507391ba4654425848d1b253b4e0e281c31da61a82388c01d035623a44788dc50f2623045148a6b15562e4c5c58b4516622e045cc8d290e2230ac3118895183a0d848ca84491cee154c3e38ae9075a4c8c77e91011f1e2f1c37481cf136247b273bcb930c4630745c58d29155629ac5148b572a664fac293805b0a0e1fe4374877b0646504c4974711803a06ac47488f111822e643c98b8b1a522e045988b4517262aac5358a290e224c1c6e2869d0d32465476981c301c614cc06393671f7205d473b85530f8e4e8c574810509160e341d693231dfa2b346c9837103ae178410d8123146a18ec3aa4e7797161e4c3e48b57155a301432c821b0d020f3c1b848c189e650bc99e94990fea485c8cd8b3a8e23) (ReplayFast.packedGroup 6 0x5ac0e293cca69b4d345a855679bb2510a98ed31d1cde1fb2180c3012405559639b87daaac7185c4458355097e49bc394548d9d9a51b422b948caac30d6417d8305080d557e185823caabb201c69e546997c20b4c16494690125204616888110fdd556e3118b0caab3467c2545443aa0a05aca2194630121541604b80992a09555e23a88e0aaab28845318aa3125d554e50c8a5b153624baaa8c041007a198aaa7c8c1160555361a6954b84be0ada6d5c6b914de075c6d5553597262e2c3979534930326042065549911a220c1968358aa8f2cec2ae8b10aa8b04347335541917a22eca9dd18d0fea4cf2a9cc34d056d54de4da860aaa6b1e5c602553395fe1fd457d5531865e0cd4203542b87063c5ca154f7d8d423df434e5513a9ae198a71dc4811c750e7e1cf8ad0a6ef08c43b3532d954a1a8211fc309047d32b60828cac9d47176c28d4d539d46543a5e6cbcd1aa64aca66dc2d926ee4cb441f801302d6103466d91d8a6ef210416b932c979b2f3400993772a252f565ea8078aa4f2f246c94dc3811a399c6e1914aa3af475c41b5525a15a0b72a2ac52b28a9548e2298d46aa3b122447055158912544a847d4052a2640d45e6d08f02da2f32a89c16b28c6354aa02c48726ee122400a94049aa7025ca828d52aa1b121c2448a90aa0b16b4472508f90aa0b5c84785ad0fe153e64f68530a9cf235c4698449104a3b52a72c5ab2a6221a2a71d34711a5538671a8b86a9b716b416c8090a82303cca0854d99cde4db2a61c11b29862e7c5978b01285222845c88b8929b2227c5ce54d996ca188c7d78b7f14ce2a9c51288d71dea4a1aa61d4c3023621c6479887111c1530e08d94c3165d533615c82b5065209caa61cb4316fe2c0444f8ffb173952f65628d63162552ee49c80d2a677485c99d54b79116355e6ab888493c7004400a801313c552d6403936ea96322d446054ab86a208c46bc54a58ce6079c3934e8f8ce6187c747534f8c3e19cc9a74c938c36324a81ec023207936b63cd8dac8ccf23f433354978f4e4a8a948c6252521479621891e4813b1e6404e4ff59e0a3fd27b5c3651ed540f6782903ca2e73c148b947bb8f3a1eea155c16d055544260529108889f0d2c2274667913e199a9cfc3b5273d437650090dc89d7240c2754345814a0d1286cc02521b114562a28514a90711c4a4b466f920619ba8d1c79502311e7e3cf91a2a9031e64a92547fa9863b8a6bec6cf1af9475604a91d4a6471cdc99143c592060f12924c7b12491336647e8cd8a11f215484741bb86a206ea9d0d3a11b4141a633690689f2b09ac7ca4ebb87c63aea201c8fb080519262dc8648a397026c8e551218b724482033c30d00cd35e61e88d78a8ef028c05284aea8eb1ba4a35c1cf0e1d517e277864f0dca1662a2bc82b04a24d8a5facbed17ea46caa28c8072355513e6e28894a35314748d4544d911a3a4c31054419292055a698c62f1a6150de10d8370a81b503455487eea867486447354278a3a18142be541d88960d6c1d08bdaa4e70d6c5848ff9156d27de00880151e9249cc03a85cf13ed32d63cb86d681bb32d45c940c5818a063c06e541b8f324802810d41b20422c0aa0dd02f1661502e2ee85d51119501600889d4a7e70cd413953e7a8162e329ebc50716b140d60089034a793226c58253c391362bba9dcc213007d4ece3118adaa74b31c456d539fa59e4f9a9bdd37b0cb94e3e5c28b7b171e466c5c953898032043a9c1c11b00394dee32c8aad24654d7e589835b16514d6e5b4882716c54d5e9c68b04a69b2d4c4138b58a6834d445c653398d8e167434c533797da42f298dcb2716f62d7497e8b10a60f2c2497ec73711594b5630e928ca4671a6491986a0a4e717fc2d8523796820e8c58b522ba1e22cda90cc099271d47b624588e692e3129c2548313034a25c28ccc5c52a29465657d872f15f945b647a8cbaa25f23d48b850e78c0248da86eca83222d43162d58a52a0e711fc9108a99002a004c9598011229627546edc35b1bb540461ad92189fb706fc0e281489f1f0f24114837097ab16945ea4ed386a2134a70ccb3116ce22b458d4d998bba1a62382c7051721354e2449443012132d6a07953c803b06ac00e91948e231ae481744bd836a43721ebc5cf0d4105f64508b02803b06ac00e88a102f900760d5801d097a1c4447488e1090e12241eb47118356465400e81ab097a121c24490bd0e222f2252ec5ab10d238645df487da3362e5a388c1ab003a12f45ce8711171115b6217856c8e23121c24490bd10de1c445cb916d17c21a7434c8f1f02ca10042ce80790ada2c02388c5ab266e32d225ec1ab232a00743888b89035623a425e8b191da62e443978b650c4634845974711835646540d5871111e60074438c47f08fa0f5a434ce6f23551c4600e8b9d165e06ac5a1871111e2465420b8449097a2c641ad8f8a8e2300745bf8b2f173a3fec5a147059bde2c6225ec48d09160f5e5e490bc80e3105c90b83f50fe6402200ec1ab0f2600746e2807111e63b4c1eb8b8516be2e1c3118c1719762c4c983835b0f8e2ca423a886887af06ac03883d70e0a529425e470591e621c43648c37232a187493944bd835601c447983d719763b4c00e8dc5097a1c443e388f319763b4c3c9870517262cc45b38b1b0f762ba2388c8f325aa1a8c67c88670c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1814661871501fe48621f9d5df10de4dba119d6072c0600a4b008cbd109647b4473844907e657f406e938306560cd41889611046657ecafb8b08abf7581c1f99383109600a4b01960111ce0cac65e91ed08920c4406e9611066a57f4119835b1f16583c59d4f8b882e3e2a119d383012e026c58d8b4527460d6c1d1838301c6198c32e95fb0a9615cc33682b7056608cc1ed5611964e28045228a83166250bc5968b1f160e2a7445c87370746465c3f987fb0ffa221c48a8929124218144a389730e2a1c340e781d7125a03dc41485ed29d20e1aafec09b2bfa371406e809711822aac5148b9916362e2c5a2835b07461e5444a90f50706038c331865d0a3a57ec2a5866d0eee2b3441480e924a557f64608b3087e700a4b0396032c02212c4738335089247b465e809b012e57f4ad28f7d0cc6053428e853f0b820fcc3c9957a87e758444608f6114d62c6c5c58b452b92141c1ad83a307e6482c44a855f21ea07fc13d90d8ac232c9c5988b2d23362ca2b00ccbd1855566604b9599012557ee00c95faabc72c9c588844b167524ee29b92388053191c014893b2c0e530a49dc0292c061a0cb03893b109632f48f680dd2bc65804b07c6b92c1b2284817560b98a22d045408b08ac03188c5938b1116760d6c2258c1700e22df2af1c6230c8e0c445558a2914d62e045988b1b168a0d6c1d1844b283a37ac1c18dcb2202093c0788d472bc61b9449689272c02253c49090119fca0fca49dc0292c0e191cb018311119e1a0c4258cbd23da57d43e5893b01ba40448ebd1d70f2a2ca45bc8b13167a105c1d1844b2255475e311960b0d724eac8eb8b1f1612517e1ad90eea3af46b428085090a0e1ae46a8862320b61ba43728c5318a2204c5418b07146a245c49883a3019e26b48dbcd6728be46da808caab145229ac5c08b3117162c6c5a286e50dd21e548eb9010ac172c9c5bc8b112c131cbc6905607890e446a27fcf0b21e21b94374835f06ba2ec448588bd153a13fc20e8a34ac0b314c87f892105ee0bcc3a95271917a22e487f87fb24ad446e42588e69b971ba488d4029ac06191c04b809b1b96564c42c847d09160cd4afe92712bea372c19a80970136577c1e38028abeb2304ae48e18a8bf1ba439786230c9a03c43bd8be70a02517a25ec62320b6314c5bd8a97164e2de4afa872f0c9e469460e84bcac07212c5f55011a8aa40421f9c413094e0b941f95601924e24fc35b8ba2abff104c5e355fd80321e44afdc4f51e9157be7f88c3314753c2e3118d690c7e378c8d688bd1faa1c3406985bf083a3c2aa9bc8431511358601a8d60a8231ae43118de31aa240c46b2905b0e1a1c3c2f295eea0e3188c44a873b206250446b2493b98560c44311953716762a1c5248b1f16122d1459f835b0d7241c4af190ef1bc614b4293893b0ca154de188953701ba578c01c852d0a56314ca0c95faaa6f2c9c5228a8316562cc4a1795e30a5a149c8d694750e1a245cae59536abf74044afccb1b2bef526c62855f580722dec588852d0a564042af9c3a31db90c3626a84db24da4a341868197088957c645088c0abdf069c08b8d3eabdb2e5c5bf8b9d160222848cd8b88abd72dec3cd8b4cabd356e45a895e78f422e12af2cb0320421ae457c55e3a06230aa43ecb7f10fa2e7217cc9b70682346417c493b9ac603cc0788bb11276265c06986412b96142a3c7c7b90f1d57862808256abbf025c04d957b262156b692395ad171557760938a729447288c26c55db8c2a221a926c2632499573eae786a0abb31ec400e55d787860134aa655d59716322c5c955d3813216ac7a455d1974a2c027bdcf7b1569573e2fe84f51ef93a7e1e88e9eab9b01d42d0809102dd572e2e285bf0e1957265cc87311715571e0278580ab8b545485e4c8996ae2d9c6448b8aa7db368434c869d0b4a057c73793ecab87070433155c196ba3ff45bc50718e7241c2adfc3b90729544e28e85572a253a061a88e80ab7b0d4c11782b89abf18146af55bb97262d9c5ab8b991b1256e63ca879b169d56de3fa8c3cab6b0d4c15c830b110d370604d85472b424b446e055b38a8e1e1aad8caa50cc556be23f8a8880532134ad785ad0a9231d4047832f005221bc3f555afab2e3aac1988028a30b239c8c2848b04c6492c2fe878aa30b4614247429586a2134c14a830eab5b485c59e514f91e6453a8c2c859230955deabb8014860302540b686a10bee17f43c5826d06a6221c18683009b8f07946e355ab972e2e243fa8b9cab531e843d18ad8ab4f14e42be55a5a46616c47be80750a65568e47381c31efa1a8427a8786ab43215ca194dc19e923704abe829ea433075c55c4d81a432123c0478d80ab3f21448c2559d9af63842acdd56b09ea55b2accc5ad1e91565e42887f0ab2b05ac244958aab27121c6e5559190ae563e2a18786ab1b09ac3c54bcf979e3a82ac5c0972a49337666e8012ab1335445b3558785f60b72ac2cb4508ae2c6aa92d525081d0cb619683290f114cae116932aab0705ac7be558185a220343f55571a40255c21ebc16d07ae2f82abfc785110d55f62ff85fd1a9d352e166840c87af0f5c6a5557baada023c5fb8788aaf300fc020878caaef150c5da5575802a55ce0099550aae33dcc5a9556f96be2e3499f9030aadb1e346b78786aad717fc2fe8786aad31e24300878ca79b) (ReplayFast.packedGroup 6 0x1fe496240098a0213fc00489b50dd121565358a291556356ca3a84ff11422e2a27fc5010012242c4d68bb122420afc4158bf0819f00a4adf80cf06262d9c1808d93091a2384473886b104a4e0caf292ff0cf613fc27c8d971ca2356a27fc8a117322e4c39b8b8b2b761e54609857c86270c04adf8c2b2b7e0c040678029062613fc42188e708921234925959110aa1a8c8c686b9285e263459d8adf082e0eb445d87f30fea2de4253926b067a37fc3c34855ac1a230227fc7a911810c4eadf8301019e05f45a283130052210c473848d1b26564442a85e108922e645988b8114d628a455586232b922e2c87884ff06c60d8435186b70d76263479f8ae91dfa3d1c4908925047624f42808eaf0c821fcc069900b067a0cfc4438bb10c0a4e6a4c6c8e7091a461434c4855875e0eb45668b0315d24ac442a94c489ff2d145988b8114d628a4555862321e20d8477a8d5b2202141c2808f61047648644908efd15d10c4e5a28b9916622e045358a291556188c3c987b10f521ecc7b095c917162ba490588951dea141c77e8363282619044928257127a34cc02280d28603033c1b9802922a21214424941f1b85033eadf86830602033c61580dd09fe188c189918d2c162cb2189cc2b2bea037427f873706262c2458f870186b648aa189c98d0c4657dc18986b92c16291227fcb3117324bf458d40cf860256fc00e8029119e1a0c0678a0d151e29445ae944716ce2c3459b8b6316c20e8c39b9197117a2a7445c8411083a1fcc3fd892500ca24844a289c709fe4acc2f088491a2624b4380845304a235a407b83869a27073c68991cf0e2913fe0b584890811033e18095bf019e13fc4c6c8a115d913feadf830107c613fc59d8b4516821ae45438a0524e113fe0678683006a05f427f83130dcb228457f431387461ae480386230c7e372c8d68c53117a2a7445c841d0ff63c2c4928065178e1b9449e89ad17624484229898d06261cdc3bfc8a115f913fe4508af8819f0bb40678b1b16222c5c8cd8b1285db2cec5a292491681033e9c78dc50d060e8c629803505da033c3cd8795170e2de454d933d117a13fc54e88b9083a1dfa067c3a318a6188c60e8d3b0d72372c8d6863f1dd22a8c5c38ef51026141c81e80cf1e3f440472440cf874646b428086b91026188c77a8aa30c7e372c2298fdf2aaa24c44be80cf236d3ba635c8c1728ae466c45e9197153a0d7454d841d1dd134ee69d8b7c85db0e8c01a8c53271e371431183e315562e045cc8b8b1ffe372c3ca8d2928ae24b4b028f1f1092239c2249101094e3dac17687f90ea53c7e0148d931d4b56540b5801b1ef91dfe3fd892504a2114c415877e860356fc01483012b42210c473848f2bea1ea4ad14301ab7e0c04384cb5d16ce2d8c57a919b11422d7a180c84311ce56fc38488f70052210c47384890f26492c22490c106022df458b8b871d4a1e8c3d08ac915ca2d4c0268f1e86030c0459d9249a3362cf278fc53d0c2a160427c91ac860300a442188e709121e4c92595911e3e2c4c3d18aed15a6215404a830113453c7e01488e709121e4c92585e10c4611241d18ea51b66314c1b28f1f0d72466c6e588bd1aa222e420e87fb122a554c49f80d301e20d7c8494f1f8f262de467a87a30d462b7c5f088551e3d43063c9884311ce112458d8b8b1e7e3a943d08acd16ae013429e86151cb21602384d5bf1086239c224803518a61c245518b7d231a2e645a08b17246e50d46a8910115fe39244508b869c93188c77a88130a022454492893f1ace0e0c5ed80f101a51c2662983e30e122cec5a28a870d7249c2384c84311ce1c2447bc8a107a51c26629884311ce122422483e300521a0c69d88f70d7246b454e919b117a3544a3a88b91626501454d841d0ff60e8c2f08065122a2494aa989ad127e44844c6831311221cf439f90c121250c4e8cb87e101a60c4c384498d874652d418c835f269212b247bcc530c46112455595c916362e2c6c983a31b9634a42f09101249218f43aa8eaf05ea3d1c48a8bb1131a23dc7248423094d23de494896306ba23dc11152498a0e49245ab4d3b87c62a5c5c08b1116f22a743fa8cf51a5e48043988d291d5e34ec8cb95e0ac0334a43118737112a0d841b183ad1dfa440403289b50dd24c8c7d146e98dd24e6c6b8860a97eb227c5fa55fd85fa0b7299bc8e92a3a4cdaafdcdc521e157de5bd92fd164d1dfe3bf83810a56359aaefc89f15e156fe44f959987a646ca7ffc52d1ffd52d63e690f0a7371ba46b281a70e254c2e131930aa5ff0404adf521984c64bfa8f6c92d120e03c44f64fff8dca40c25dbcb5d164e22b45884035807200d48d28a5092771fe48b4875291ef3dac035833f094d215612e956887e72d542838b8884672edc5bc4029823600a443880291686580c5bf8b9d0d72446c2438fd8818f006449d40298466215447394b52c0e580c119885523da32f40148c2b11ce112446e83f301ba4e0c19580970136486447b933b0fe654bc9cd88872b323ffc66180e3018e03fc34e927f0d46527c628927307062c2247bc85511ce23741f9938327420cac19a8449197a47b404d8b1b17162d149d1835b0e5e1e541d1838301c6198c32e854b0ae615ac15988f72535486642a8cbd11ce23741f99383166250bc58f8cf1164e0cac04b809b2a5e4e6c44395991ffe)) (q (ReplayFast.packedGroup 6 0x24038800b21ce237447983d8801701c4005840190924542005c00b00e223dc20045738f521e1a005c0710016214c2d58c4f23422ff40b2816d080a02542b6ce6f1789002e038800b08ea100642488e68017002400586590cc6037472c8071013200a44518bb50ae6005c0878139026210042ce86990baa4f3a200d1d906e2354c995400b8016371406e8071001200a428e853b0c0217f42a085f911ce1a643508475003a39140b284050ae61b6c2ee888706b2228c114821904824e3cadc877a8017002406e8e5900e20264014909b0a8e215c63d957708ea198c32c8573002e4b9c109810f0f0e228c09c81310ada0dc4200800a8ae700a404a8be11c8a0b744d18bcf24050f66873943281bb2fb4038c00900520aa403880dd091a215206ec00900520aa403883d900e20374014800905521ba4a8a885503861a7445086a320410376004807100520aa406e83d988fe2eda0b4c68126f50376038883d0dd2002401482a900e221540e1869d0d42169436d81752a2a4e841ec81c50cc6152c176927f01ba154c351851d0ae62ca44c6879502d115ce0048029055201c43748855038a1974a8a93a107b2198c2a582ed24fe4e540e1869d0d4629bc35085a50db606740ba844901ba15cc9c1885f200e28d40fe8a4918a24e8c5d28229160529265248b45167a4cec939872f112a20043ff8d2a974b2f540eb82411fd212b251ad3a11fde55424c6d39514de2c9c5228a83163e2ca45988dab133237e440985f5064628d21ecc0710052002415486e92a2a4c44426898d089211fc0e281bf03863ea4331865d0d421a74340851d0b4a1a8c36d8175033a0f647f792ef03fa2f344508f611a262e945008a4515062c7c5948b310a0e204c8858fec9a273cfc3d093aa979b09748b24ba580a605041ce8bcd16122b5c59e8ba51db92f366288bd517162ba45d2c5071f223e2242fcbcd16750f665d283d904824592374d00100e10bb608190fc82d32ca46458b2a80e300a400482a907ae239c47091b30dd24e0c42f82ed021a198c32e80711a26391469985370ace3df43b3816927720e6a699cc9d0a961a0445087670036491411b4d13821a198c1eb91d327fe1a643b384f527724bb2038c00900520aa4176810d0cc6147432e83d711c2239c37488f3236620940388dc51a2614dc7be816900824bec92d877701b9344e6e2868125fe2bf4adc877685db002401482a907ae239c47086e910d623cc03893832366344c91a86630cb24ff4071810303821a0493f869d0b021a8c0218a6f024e0bb4450902085db0bb427981d71701344e004802905520f5c8d988e111ce1ba44798071104a147468988a12bc9344e06e8dc50eee1e545c58a5da67a4eaa374c00900520aa406783d7838a070cae7866285530044aba4071801200a41eb8ea52ae9002600486e90552530c42688dd1856002437482a929864c44224884d165e00a44c68a5d16322d0c1ad900100e22e72615c5ab17f643147558ab10f110aa600486e90552304e42991a10b5643143f89213002e574a5e9cd7715a92976988884d2b5d0aa600482a9097b23dc42a42a9801212f4154870988f62eda154c029001212f438486e910aa4e849b4848d055112f638486e900121f2c01488cf0d06297425e907314ba1c240048683119e00a43e586e9097a2ede4798bd2897b30ac06e8623097a2edc5848b3d2c122c7a5dbcbb718260e8cafc4c138c46314cafc80351ffe372c1ad844b1bd60d94880838304a2093c5d880f1129640447d144bd96222de43ca84bc976f2c9c5008a4515062cc4a178b0724422ca40d18d5b0a12204c7ff8bb708a62ec45e391d72141297638486e9001200a4988884d15122374224847f274230ac3118a5d0f12304c59d8b4516122cf458f86b928bd304e1208bb717ab57ccafc4bcd97022c441ad8070976f188c5938a01148a2a0c598942f160e2ca41d1863f1e3e46b25d2cfa1174a43d457c83810d722c246288b0694bb21343d887b310de15243f58c7514a3085c136498da62221342468a88897b12f45bd48c5913e2bba25ecb271676578c25e835b074609441c046e9801200a446286e914a25712374c6e9217a122488a8be2918b00240148709131a23145e68a5190a616ac34c86a11c8a05945ea498d86e612148d094431b8523160048a5d118a122438480290012364c8a58011002a004c18b95210912364c23a950d235a0e8c22491010c4618fc0088013002a26a401889931fe23924450908e918b002442ac83d11cd1ba642986e911b91c2680080088dd316ac34c8fb5118a0b443f644ff82fe2f1a004c00909fe1b964798cba89ff56fc38484ff10aa56fc00486830c4623044c686e90dc91dfe6bc821304e51ba624d931b18a646b435c9007006a354445c88bd0ff61ff40c28bc700ca26c44d6877f0e6e3ffc37491211762495c15f882b0fc126366e28895131a2c5c1ad8b2c931b2edc44a919b26bd23065cc8b930e6e386242ac00908ea444227fc30100110c4e4928921121e47b407890928603210c88c4009ab7e0024af640cf9086239a004c009060256fcaf895e480131a0cadf831316ce0c045988b45019e212447384490bc22e645c987370c462e04af2889506c60d8442a86b70d7622843118737112a0d841b18b4514d628a45558b8b0f2a580400495ad0eaa) (q (ReplayFast.packedGroup 6 0x2f3407d8e9f03ca01341e887b91142370400a8d8c8ba71f1c8f485830ba656f403c49f78f8e03ec74f804d07a2051c06b8bcd03ca09640208539002a2eac4fb4d338cc214dc75e4caf845e0d446bc4bcd81f601341e8814701ae1f1c1e8804d06ae185415b8d790b0a084c29a803e84b308a412c8012976b0f4406d81eb1d0928de0dd807881f71f1c07d45fb8aea2f3431f45758c4a188c5ad40fb81f615d402685fb0132040c4508a370036363a51bc57507a217ec0f28e8501f6040402689f786de53322fdc0fb0aea0f4402685fb176a27dc733853b0a6a28dc00b80fd04e62f161ab82b693ef15d45da80fb07a201341a58d79056e08a412f89f701fe14dcaa845fb81f615d41e8804d01ae036c0958a49018617ec2c185350a6e399c089834b2a95292600d8229114232bc0098a370a7636322fdc0c30a1a4a3403c8351178903ee2ba83d1009a1ee46e080fb1cce14f45da858501ae17ec6418c79022503ee3dc83d1009a4c542ba80fb038a07940488e850a72036c2c285830ba64a3476980788aeb0f440268a490f724c542ba80991a76354c9464575809a0f4452487b91b8204c43368e670a7a15d49468deb1a660dc26f5c7b91b82399c29e88a119c2044c00c85190c2a16022baca490f7201342ba8d2a9b8309841a582b69aa703ec0488539262d34ee0988a490f720f440269315026e0dc45e18e6701f6071404884d30a7234ce149878c9a5714f4689c60f0b0115d60988a490f720f4402693150a1a176c01e898d06ae4b242ba4cb188fe4b0a627c5811827176c4434bef96ce2e045ba8bed8d4a21c636e887097ab23cc4dd4bcf9cca22f2524c13707a201341ab87c71ae635e41098bc5251a08a45e7803d0a1a01343e3861b149216025e7c3d1009a03f43e3861b149208a42c085db06ae221c15b833704e52f3673286a516e92f165e182b709a60e441394bc38136025c1a582b7011e134a5dac3d1009a3a142c2858303d6174c5d2d28d261a01e2524c3d1009a292407f853b0a6e040c01e8cb11ccd29261e8804d06ae0adc6bc821313ee390407e825f1cce14d451b49f784e6026c04b89f6946f00f40898a358452096c15a4a138bb622324fbc5510032044a4d1c1c50931263607d81e51c7d230670882631af5113619f844d201521f6319889490e3356c48f870d09f246a242fc5fb0e55216605b81851785215e32e81030551214e0048b24903b18ac88946e984821e2a2b6cf9f1b962da20d4c1a9034e0e0a202c2c30fbd0f5e9eb8b8c8013046c00443a187422b2a06ec80d14d22212004c00901ba28221bece67011a57ba14fc8a114f505de3608bc6801303745e48008801706940bb901e8013002414f90bd01ba002c1eb88e08017002414f90bd01ba54745978ddf16320d6c5b28623172e15b460b8b90801303745e480dd053e002447083d705510026005837d01ba0a7c0048405071a2cb46ef912f162e0d6c3748b40880b0a7c0048405103a0df4004856d053e0374202885310ae44bc9108a9925fa452a42bcb1f260e2cfa429c00922da377c548481da56644bc59b440580160df406e829f0ada10146ef89f711b910162028b23161a0d6c374c44b1f151016470849b0892431c2028b07162a188c24d869d0d46582a202c62309360e8c629905b06ca10147be869d09be1a8c6b38c172a7915b606e8c3486fb037414f80092a3a46ec1be88e111ba0aa45fb93cb0bfe198c334932c86fb0df406e829f2a3a2f241c6437d81ba2f2406e837d053e5474aab8a9086fb0a7c00580dd186a54745e4800915324acc6e180150022004c39b86231352264c01890f106be2a74202893d1ace14ac32980ed06fa2774069877b1aa21e6c351934f13c5101654e83d9117622e420e86c112490f663fd87fd12490e3600a80110026284a16fcad707622aea150c1db0959002e14f800901ba002c47088dd07ae0aa45fb85ff2796439c33186a10cd21214552400b853e03740058c35054223046ef952685430a7c06e800b2a3a549a005c2a1053e0b7c5f680150026002a16fc2a10012238436482df002a35f463693751ef90b7e00486c917de4412150c00911c21b24765429f81ba07de9da88e082df216446e41699ace429a06ec8f1001101c60f292dc805313d42a4400b80223df47a480112b9a16c2004c11b00162dfc0048b9d0d7201c4597887118a22d0a004d00117da002c0048029217a0f5c8d9407180e21d04005925480e301c4005802901ba571442985ab189e46845fe816502da10142b68a3681bb002c038887d171101c60058029266d002e004802900e2037400590e711ce0f6423d8c130dd24e0c0b781f70cc648d49688105072216742fb85a7053e05a4150821905be0bec151c81d110d0a863b2822b2b8d07de87388e708f6304c3749383013200a429d85fd0a8217e47a486990d4248cc7228cd502c6325c443876706b20a84149839682df002c004807121ce239c1ec847b01ba304c3749383013239640fb8663246a4b44082838d0b3a17dc0b48581009e05bc34e86a31c8a48fc36d8823033a221c1518371260505be02793671f7205bc85f888705460dc4aa741f7a1ce239c23d8c130dd2026429d85fd02d23d2434c86a12466005c722923f26ce058c45181f702b20ee41b88141052e3c22374c0990a8e37042ce923487b3) (ReplayFast.packedGroup 6 0x105c93b913709520fdc49b8f9f00153e2e00a801300223fc47c5838d056e0c5c7b18f6b18b24d644e14f9f97b603b4449835f06ba351c3294f9d9cce02341cc83b71fe13e2e7c591d118d22a627c5c01f1522005400980111cce02340154c69802600540088041011a1ecc611cdb50f150ade00f8a911f16005400980111cce02342ae88d7184628f2015c44908ae4a1200fc2b7062e00ac96b8f8b002a004c0088ff11142275415b831700564b5c44f8d93003e31a48a54f9195122a627c5c6e71ed70aa4959401f856e0c5c01592d7002a004c008801f08923b1a60fcf751a7e1c3a015c08d056e004c00a8011008200ac54c8357184223cc3d98843296d00ae60f89e31cce023401582b71f16277460f89e30f8e3daa7c5d14b00122a5418b8013002a0044020881d24724aca7b5c7691cce023401583570695307e0048a95056e0c5c35286250c7a141c81a8357183d346e0e69172856f005415b92b3002255ca60fc7bf1f151d9630f87c70b090dae0098015002201040468c750f1a0e343d6873113a90ade3b292d700122a543158e67011a00ac8a588f5002a004c008803b06ae0adc3e387b313c62a642938ff107920abc1b58d1b13b90dae1e481f12a860dac0a042b786ae1d9496b8009152a18ac733808d0056452c47a8013002a0044020803b056e0acc1e483d113ba03b47b589e31b52307c54c4f6b8c3e160444687632abd1d9600a8013002200ec04683571ed61d944f1811b1f222a6400e8e9915293e4600980150022010404687b30f191d9600980150022010401d808d06ae240c30f87c70566160444687651f213e5e1ab87c71c2d3e462ed85189f1700540098011007602347b5c2b707923fc27b0c385070e0d7c1ae95229e9311ec1cc4f1f8c4a3c2e3578bd89dfb4e7c51e4ee980e60b4491d4ecb8c5a1cf444a4ec7802a004c0088c7f2aa24aca75ecf231bc624347e79003125931a63818011002600544d489930062548446b8e6108ce378c67d88bd1eea4cd2524c66518d103fe336804d079e040c07f8a4900813aee35c8ba09c2752dc70992c69aaf040c07f8cdd00790cb62b5832d108e355a75cc0d10c7d3aae7cb8fa902064b22719cba90a8a098c3d6956926163b1cabc84931c665512752c7a324011c260048b0f16721c245b84e59952600245574be98c4a45bc45c863d05ee06142e3891500ca24fc4cd89cf1cb2034c00280b717d13966312863d0b8e141c40180d3016e02d444a87d32521394600280b5252241dc724c5ed0b2d386637386dd163a00245874e138c4201dc1ac4e0b94e200245094dff882a57fa6f5cf4d1076483c3f44d99a49e399a6a9cb451aa62c6a6c7cb5d16ce1aa45ad4d79a9362c6a6a9cba1268e15726a1c27d070d34eea508b469a6726d48c84d138c462d72667cf9f001215d2657cb0923c62c6a627c40d080e070c8ae4c1396522c8456a8b31165a1fd48834bef9f3a3aec9fd4bcd96522cc46978b2c978b3b3458d4bb59dba4edc1c34a719d722e82509cb6d16ea1fd45b849f794e22d6a4c6d16b0c8221ae5ab85071715183e30e95488ba72c3c22b8b388ad70cb466741df8202077c06d81408aa342b47098408899b22e445e85bd02f6495a1a8ce0b27f62352184c5210a4a2eca17ec4e10a5d0ad67328b750d4a2e0214ad56b0b6108f615b82b506a208f212ccc83175211e45fb40df8a72143c2c04071809a0f446e080fb06ae1f146bc808d03ca01c4039830b05fa0c24118829509ba3f6c0e2814101be48b412c87850ad656d212cc58110d63afa038c04d01f60d5c1e887c51af2097412c81e519c2370403c823d099a4ee429c850f0b02154403884dd038a066c0a0455190d64c3a266c3d101aa263212cc07500ee186c11e8511192e55fc2c040fb87a2013407d8bb504b21ee46e09315099a01e41ab87c51af2154404681e50282035c4fb85392771154630d8d2b108a304a266c2590f7232ba12cc89f02e7174c3368bb50ce603ec1e8804d04b2032c4508ba51c7e079430787c706ae35cc26680c90aa205cc64295310695154630d80191cb216042a891c90c023664443477fa452300c41291ea8c1f1f1c307467796ce2dd43528c7c8c1f0f4412c80cb009a183c1148bc501f60f4412c80cb1c7e07945da8ba5009a00fc2868677011e14d46894677807e174c33980fb07a20964065860f05262ed45d2804d0cda30fc1a5833713ee186c44384f50fe6177434c8bef1cca22e2266c2590196183c14980fb07a238fc5da8ba5096a133461f834b066e175a307c0fb07a238fc1b884c91af109662e9866d0ce619dc07d83d104b214742b8856b11420d5c6b982410c1e323c4798de70695183e3078b6516c237e45af460f8c1e2e746a18b7e8c1f188c307863f2ade1e54a07460f8c7e55bc643940e84b3096406b8bb507a201343e38357056e35e410989f684b32ed43bf8259013603ec1e8804d174a38fc3e383570c1e0d2c2c08c3f0986284a5dac0fb07a2036c0f58e3e8eff03ec02683d103ca050404b87c706ae35e41a5836b08f2371a1a5c3d1009a1dfc15b425987a2013412c80d700222e941a587c7056e35bc30d8c4e84b31f1c02683d104b227de1e8804d2b7a01e41e8804d06ae186c6b985810a1a00fa2e9c0fb07a201340a38bb51d3e035c0f28bcd04b234cc4fb85d313ee)))) (q (q (ReplayFast.packedGroup 6 0x2a6441d80111fe2004c00a91d507c600c454c800b147601044d48993071a43543c987a90f6227544f18d2f19ea48043988d350312088488b42a9802a004c00889c503561124230845e83570054008801300622a6402088d5104a29920bbc0311f2100ae01588d480630054008801306d628f4046803108924d4a01dd5cb0c7900c600f92d711aa05dc15492b300621dbc87840318ed2007c08d80110026005496b88d711aa317c763817705524acc62c89c3035620cc4d480310df62ec418b803b13260d044f1861f23d219cc87891a513ba1cec39c80e712150d0600f92d7023642f40058a3b035a2a443ce88d51066317c00a8013002200c44d488d71d8e0aa495986fb124e255c496899306fa0eb4880905703b624841a084ac82ef3dac00980150022046c85e800b147606b43ce801f25ae23540bb8775112622441b58ec7062e20cc4128c5f11ae47443b48041135200ec4c9803118b21bec8d289c31762249c05e81ab12fa251c6a080f506fa278c30f8581258e13e447c8d5b09de364c360859886fb01146e44177823642f4448800b14761e740d68a91075a007c96b877b002a00440098ec7062e23544198c5f11ae1da402089a90076264c01882a92566440462c85270df6270c4f18bb10356187c7f88581113e13e46c98d5b242a05da1b5c11b217a002c51d81ad15220eb43ce801f25ae004c00a8011008226a44c980311cce092c22b925f070e43cc448889306be15741f488d50ef619340da883325662ec449386611216251c29084e101ee278c33283170c7a402c1a08f46835b004400a80131456007c96b800b1476046c85e8015002600440d689c51fe24fdc77e421d900e1faa0d6c45d00260054008811b217a002c51d879d003e4b5c4d48993006206b446a88d718be20cc3dd83a704964f041c3836b11220d7c1ae8d6725f206d42708d47122e18f44e386af0fa506b600980150022399c046837d003e4b5c0d688d31066004c00a80111352264c10e8d6506f641c210ec11b217a007c96b800b14761e740d68c9b11a620cc00a8013002226a401884691762092c1d38e35071a209422e89a1128a126c4c992b30b721dec8cb865b11263e9431383850a5e03dc0229497051e08741a2465b823642f40058a3b0f3a004c00a801104961dec02089930062399c44a8d670a4213844f1863d0cb654822dcc9930062223c448873b0e7256041c2890f016645ac31f8e4d138506b622e8013002a004408d90bd001628ec3ce801f25ae26a44c9803111a206dc82585b90f760e9c125836b1aee06b41f488910e72245c1c2890f138e02cc8b5863f0fa71ae437e47bb802a004c0088e67011a0df22dcc01f25ae112400980150022126c233845f947a47547f8445d88ba3fc21bec37d1479117600f92d70936004c00a8011135200c422e801f25ae002c51d811b217a1e7400a8013002226a4018844923aa452c125846708d20fa4498445d91aa235c62f883312621bec7b543e9993620c42f8877c86fb11bc1cd436b9126223c3ce8d7711a24f0200fc009152a189400a80130022046c85e801f13aa1cbc0048a951e32364c44a800b1476341c3ce89a9132600c4357916b2a0618f4280836b043e1d3c42c88be86d7002454a80150026004400f89d5023642f40058a3b0f3a1cbca81916b1a0e26a44c9803128361d4c1c687f3107a1fa43f585890b5e4a4403b817905b624946b38dc2803f0054009801122ae046c85e800b1476004c00a801100122a5431289a9132600c4733808d0d5e45ac8b788b90c7a061417b85c7178e0df44e289db06d6007c8a5824b1dba0fa499292910bda1a3a1bec013002a00440048a9522de45ac0c286af11720bdc4c989a90c4a18f42e38929139a24844a489250e8200c41f18dc31ab2138c6b38c1710050dae00a80110026399c4ed8c8f1fe1082e1d3824b1dba117422f835b182a40e43dd41ad84960e9c3ce877911220e141c081b30e721df48258dad01da03c46a3890720b23cd200fc39d074e3d2451e400b80164b5c00980150022002454a801f0d5e28aa00fc275002a004c008801f06fa28f200fc0150022004c0d689c506b6002c96b8009152a007c548811b217a0e8c3e9862518d226a44c98031112a18f47b6868f0d1a0dac2738edd0b1216e454c820b0e5e1cdc0a99035071a0b8c4079222835b007c548811b217a0e8c3e9800b25ae002454a862504ea00540098011132600c41f18f9f06be0d7431f863d23de1a3c34689d502f2138c2838d671222241c4a6893f12320554069804b039606b40934f9f802a3fc400592d700122a54009801123de27548c78f9d8c4a43ba7c5c625182d1f4e00a8013002228ac00592d700122a54312801f1522005400980111352264c018916b0c7a2a744ed8c51117222f46e182f70b8e24844928949134e356427185ed1ace165c3e9889498d3002c96b8009152a007c5488015002600444d489930062112478c8d930c4a1abc8b78a9d13b622e431e8411083a370c2e384091242114c22a814d125a41dc2f6929094573c64515400b803e2a4400a80130022399c046802b00150ade31586f11dd6193c27485968017007c467827500160df424b400b823642f400f8a911e32364c46a8c69153220cc62f88d7056e005400980111352264c0188f9d22960e8c7c589c506b6) (ReplayFast.packedGroup 6 0x1ab42df863ca2af2dd45c086dd16cd44c60cb818d18d14466ac28ba0a22b423c57651138c4a2ce26e7cb81168a075c566402b9b9e12340155111a67650ba883cebb170529b65368a0f0121058e0b18090a20b197433186650a9543f63118c5ca1eb143cad350e783e219cc3924cab8cca32aa27fc4a7095213fc8844635911e22e431a8750a18f177426b84d503320c1c03c45e5a062356c387870d206e07642f28951133a14c283ec041282103f608080fd20f943060c081890e1d42f635e88b8a16f1cbc60050b181c63ef2853c47509ad3e9e21c84d290cf2dec7d38b82847b219c11e509b93521e2a847caf108ae2c1270ccb111c322c3283ed577012141ce2a2878682df238463d816f20b3122400550578dc238d281ec59124cd0cc6198901b0052565a81cc6d1186d37de6fb800aa06b18945b650218a0e2d4280fc099012e216a064c0c9012140467ad8afa9fdf11fc26c41078326102201ec10700793fb683e8b6c9fd30cdc19488849fbf238423f800a9f8307c448184dc9f7305640828e411f310c2e2ee830b1cde325c4114fb5869e11f426d4fa381c646c2265c8870996220a44ccae50fea2b8221ec6d3087a22627cfc34f26413e46339872c8e771cec44a82090ef53db647e88cc9ed7053c1fb4eef95ea3bbc3738f4980122c1279ac359110d3cae0ff822481b303640484f1984c61eccace4f1587864bca433c01b1e291bfe49689750dfd219643388650e453c0641f884100153bf6397873504a9004604c80109db31fac2ff87ee9d3b213c74e4ec78902458a735c1811a7d399e04c809b092939762248e109c9b103420381c3092d390e7e08f009bd72f9c9144dd78912121c0054dc39b422f865f080908aa3390c2a84dad8c4a45ac31e8d7f01a203348c14d7da26622ec45e91a3100249d2634c2d908190aaea2888072aba56043f487eb00164cc4a6d8be11f6a06741554c5796223ab45934c3992064bc2615c7391e5506b623f847d03592a665ce8fd916852a462a2865894cb0c2c11c4a3da5de151c005842708e6059c20441e38ba2483c0f14a3b91722e82515cb8d16f21b845b649e3a1be28624eac473080d2206239800a8fc72b3c1d48b1c8a93198c32e853f0d0102563d983570561024e96792bc8123024404a80930015078e3f18786807f00fc5c181e30fe620245d08ebb1171078e2a489c5163a1ecc41d8b9f23c2220c4428b47067a0e8c4408ba113c6078c4ea49e3968e2c7476c8b3293ab20ec3d98549110a0d4c03c89c5163a2e7c8f08b4707460d3419e8883007e2e0c3f485f7243a002c0ae89d5081210c458249d5889207140df84ad03ae2c1456783cf01b638fa440c83b0f661524442835311061fac3f485cb00f242243c38ab11afa483a2a4d31f174200fc4828881100e1fcc3d98b831076340c844878704ba152470e8b7713aa539461549d5970638745bb800b13864bbc4ff91d293870f5c9a145498f6620ec3c3851d211209044e28b1d173e1eec2a448818f660d5c14e803f138a2c7441d8b9f110e270c12087870a3a17e4310854980e23ea45678b69075203b472e8652853b20ec405888703c7172c3f4403f8f6620ec5cf81e3007e0a74405861d110d0a765cf81e311f200fc5d087b31a0615243f989ff11f21ecc01f8d030a921fcc4068e6f10761e1c440800b177e0a72440c9d5053a057c34f45499076221c38e861700164fb46f5429d974240545bb403f920623e44408877007d04261ae90ce807f0d341a9883b13c601e401f8e6b001500fe41d87b30f120d4c41d89e326622ddc03c833d138a2c745a383a317421ecc12e829d1db21fa459985cd0b4600fc0b38787007e02642a481090192032c8b545498a3a2da42a4862b0b0e19cc858865293c70d4c3d9883b00ea278c51587e893c70d340058e9100ea1ecc6f541e3938a2c743d9883b173e278c19e835706a60d345a383a3053601e40f1800b092e185c44187f310122e8476c8b3314761ca40f692b529e2102251dc9ff1741078e41d87b303c61e2214dc80b0c3a220a0f1c9c513c60d5c1a987b310760a6c14981e310121b4c3f587e91106233455885cb24d1078e5cf833d163a2d1c1d18ba11db22ccc51d880b1cde21e458281e32a3e1ca251dc83b0fd2220c2e58a2a93c71ecc41d8b9f110a175c44586171a06002c4f1880d10761fc4515c9d51e99278e3d9883b1116185c44287f31cde187c4038b8d1012340c0058b59101a175c4e28b1d0f12078c5d0824104ba2ac44f1815d168e0e8c679889111760e0420890b693c7025c16d89dda4da11cc26c49db88e62f924ead131241d27365589088938b098c4e1c7b3211126a642388450015264e39487270c3e19f245fc3bf1bb20e52407c24b1bf11f4e4798cec8f7714f475f47659762245c5e389d9226620d232dc7b304d919363c7800a8b73006c03b85db24451606591835b1619117e1dc8f1c88bb210c7d4438d91e2238a1b5cc391e2d0d06339804d0ec903fe29b80fe862f2d1c0048b388553242c7d284e10c810236245848d249a002a020c8d3064a235a018c3d118ad00ae6eb800a8027123400540118136125a005c00b25ae00c4a9b8a98801700440468013002a399c0188a990016010401541ab8d8205de3fd88b88017002c0d54041904a2a22005cf191b2605dc22482a90062)) (q (ReplayFast.packedGroup 6 0x2a0c5228b250d5e45ac8779319102646ec0668108897722fc5838b230e322cc444e91b70976390490f51b7917e23e48e94719964622fc38c91d3236e23c459951b7963e2c1c9e18b2f119e46dca7690fd245a23548eb8825144e2b52916ca01150629149a58e272059475e58388bf27862cbc54e94ed0c461c0c3b48a011506291446a9215104a2bbc49087890f0e22841348539165202c486991d68e3322fc38c861f1206487c0f4872aa45706cc46b521f8c3e240c2b589a915191c6645f8b230ce64d8438c91e309772c8c4628b3127862ae424d8a011506228c25d8d5101a222e445e94ed24ad12ee5838b230d461abc59284bb187e28bc34e44bb80122ccc58383b5089235ec1c884bb11a9383e1318e0f077a35ea38cc8bf0ce62ae48e98719243e23e4598521fa3c62c7c3b48a011506291459488f116663eeca7690fd1c4e47549a58b2d24c2316441d8311164a4fb45465219889238ca088c1c50221243671386e7121a380449641a5834a2cc23b9c8910ee60e12909ca0115062c1c7d09070a41307c41df84daa4071f1c6f351efa3323bca429c6eb0dbe214c59951ed8bea0c6449641a594021894352863f117a061431e88b90b8e2a0c17b892112921a3c05a8155034a1c3a728c6250d1e1a347288155010e165a89cc35711e611ec6479093185206f4955509388f60ef426a481986ae187c3e3888d101220644108c6d19ae30e2377c7a11d5d05a659286af0752188c5008a83148a35943298c131ab61bbc270916f11720bdc2e38921124a05a486e475796622cbc55c83a90c8e4edc5418a451aca1bec37c87571762119c90f8bb48eaf191c9db8b2f157228045418a450eae40b68f18b2892ab115c81647578c46304ca768bc71aca1be437d86e71002389c45c88bb05e62554066863b1f561d5a4aac3a90c461904007850103ba25444aa892d1ace424a609c6c31d7112ee58384bb187e2bba25dc8250236191c45f8b0708ee11e4910913918260efc1c587910a7a17e433e84baa2730e4489c923298272c1c23b84792442046c4128647117e0e5c9708c13120652a43c195629827488441285ab0bee17f459685731d7e2ca467c87310d92304a8f5d0fd23da474c24d8a83148a47ac02e51ed83661bec6b251eb88920c9408d8b2f00821bc459283111662474c58391e31652228c8d19211187e0ed45958b2d24660e4c2d585ad04d200f491051d3a3a6478e4508aeea3a7474c5958b0702362cbc58f88df166646dc32388bf0e0628045418a4516522bbc44f8b3126c243f47138a9d1c024754596883b138a2b548eb889121de1a8c35786c1164a24845df892d06224fb491051d78f46380454e8e2721fa43c4a818921178e24949a5899d125a254c46a831906463e14256828f043e076c0228933023a001483651d5953a06ac490934b22762352793cf27125d474e08d8b2f163e237c5778b3314022a0c522889f11422cc48e98b28a36f2ccc5008a83148a0e741d68aef15aa227c4508b31165246dc59591d39f5e47267138a9d1c0224ba8dbd2bd04c646da497d133234624ba700c45b1c01468622c88d491bf2c1c46f88e111ba12344249220917f22fc7d1c11b165d36ae376919f0e1d2f063769208917f46a45938b071506291435c88bf1f4647245958aef11422ca43ca872f2a0633d445c88011b560ebc45e90dd1bc603440c08f6f22d61c5438485e71666182c8d186ed178136ae8d48b27160e22fc7d191c915de228459486b9165622e440087950e5e540c5008a83234218fc31e80d10a0e2f1c4d88dab0936542a8e4caef04c60edc95e91b78f6635ea12cc7ad04b2383a7d1caef11422ca455c86b914022a0c5228cf5165a22e43ff8801138a46ec5958b2500122ccc7ba91a31f462c7c9a5952d11ad3e8e57788a116521ae424d80fb164222f43d08507221633ec17b90dd030a191245fd1a9164e2c1c56a8fa307620eb455c88bf163d3e8e56a8b2723521ae45838aef236e2ae445f88b915722c9c35c8a01150646ec7d18b24a3772fa48b54fa391422ca43ff87f3164e1ae445a8b1f102633d459688a514022a0c522800923562ccc4828f751b064d2c59188d502b2117c0828f2f104a0cd49d086630cda152c3c18e12917f2bbc4508b290d722804541849b1f462ccc45e8cfb0fe61ffc92b8de321fe1b8459188bf164946de8d48b270d722bbc4508b290f462c1c5008a83234218fc77a863d01a2141c45c8801178e26c46d5849b222e22f26d5c115164e1ae445a8b1f1b56075c8c351a1822a22d459386b915de22845948cf5165a28045418a45111e189431a88bd2a062c943f98801235600245998f7523422c7c6d581d7269654b462a88d4a343126c9678c3f222e038c06891a0917f002459983bf1c82041445f8397104a3e648ef94cb042e1faa7d1c3bf001211ec5928f1d072a3e8c59151a9918a2cc28d0c1810245463e0f4872882b7056c0645111916a444242cc02310b121360b3958a82e320ec7604161909a1fa2048c1610121056e0ad809082cf059c048410b8216024206ac0d50121035e06b809082db05b404840b18162024200cc01902e1005e00b8170821f005c0874111802e0442089c0170225461629d866d0cc1460e11582af05621f04028516383921c928aec6a528d54136312904c9f4f0f247d345bf8c4a) (q (ReplayFast.packedGroup 6 0xe745cc87f3151a2e4c6178d389b4b2d9c30a8a71073a046c3f98fef151a220c7ce9387003a090450983930de236927f7c8251972538a7cecb990fe62a349b24c89873a33fc6be847b1c820e4c6448849258132266b788e284f335f413c8c8906022e82644ccff1afa0e7408d82791f722d9c72089a92b5657243f98c89289630fc1c9800b01c609a4a6285431f3a3e6c5c04f9d9afa0e74793cc790b3652a2644cb5716ce39044d48f3f171611249678c890c2e4db425993bd10d63c9c6024f3ba44a0dc2793c39d04363bde8308370991331fc5c0427999fe35f45cc8b9304f2117c224847b23a229c213cc11b2b563cfc5748b9316ae322413c95349afb3bdc5748d7d16893bde44c8ef7167a0eb492a4ef791321fd45a08d7d875a336267fcd7d193633fc44c4d7d95d22b3467fc3b119b3046cad54c9b95921fd45624c7992064a3426b84d503de316e1aa807897d30d6c7874a8d8f62291630a8882877723cc42183ba94671b847564957a3ca0ed42378c85177a25564aa81c1002d2556a1881c10031237e2e084f2918b07a47f748bf8e1a1c3c2e18a3290a7326c418916089ff468c793446da11635f2084cd7b0725010e4628aef16621d5c9e18b2f02122c845008a83148a228459487a10a0e442c23686a30d721abc59280091666010c3209181111e189c9b0862910021fd43aa869904ae019459692c50b5a1a744da81fd2862471c33181218a3a486a021cb3108da1abc592800916661ae4a1786a327862cbc0848b2111422ca43d0910b0a0e1d5c5008a83148a18dc42988bb1a5e1fcc4008b2d1b4224944908065178e145c48e893d12c226d49f091c72322486c0218121163e4a3427f80cd1ebe434c3aa88950406088a27fc90301962ae406983cb03e202c426b8141038a54ba090c4ff075a048402344ff89fe4d2c22c8cb718b5214e06586af164a0024599810916422284594850727862cbc3d0875714022a0c5228411116e3dcc3a8821b05e60814448873306e2249486e839d121e126c05980cd28562ae41dc8b0688db4f0c59781091642228459487a11662442c283875714022a0c522863d08da191445e88930c4a189c3148801019618e420890dd164a249410d82570012243c1b88ad5166607fc1ce83b721e62c1a3abc10916422bbc450889f16522cc428386c328b1137e4188c24897720ec84480dd156105a63d9835723c2221c481921c821305a408487b1165504269e181690ed200745928793165e28045418a4515de228444f8b2916621cbc357916f2a0622e417b84bb02121d5c59984df21ba1c660c2916a89bf422c9a58a9d11ae1bdc4974109a78605a43b4801d164a2bbc44f8b3111422ca435788b909761f1c56a8cf5165a1fcc3c9872f2a0645bc3128b2f14022a0c1258d771bf2209428e87e90b124a440bd8e890212495a25dc6af14022a0c59388bf09be46ea132c6f71e7505a61328b2309762cac9e18b2f14022a0c522816916662bbc450889f16522cc47d791c915de4f0c5978265164612ec59588a11652227c5988169166644cc38c861f163e214c4aa89030fe647ac6da888282d3099438c816915dd1d5e47888de82d300245928b2327862cbc5008a83113e2cc435791bb11e2045446f93b702d11c661328b2309762cac2a98b270e322ccc0048b250dba23140d24719964e22fc1b986e7131e01044ab8b290e32227c909426589762cac2a98757166609948f18b29118a1c669e18b2f164e22fc5008a83148a2cc489991a31cc202b45d88917136a182c38c8bc70d7e537a38ccb31100233ea132c4bb16561d5c59993c3165e28045418a450cca09941b98719151a2c7c5f791e316521cbc3ca86590cba14740718df92856092c1278fa106be227c5988e271b6644cc86792c50ea92a368f18a8c97a707c44818030951b09941b9866509762cac594872f12aa3e845468b3119b230045924a8d84ca25549e188b51145255625d8b2b27862cbc59487950e5e126c44f8b311206187c89988530fe6220c446882506ae2f4a429d3c3165e1e5460188b911760bcc36190dc84cb099458347618cca3a2432e810d1d19099633284bb16561d5c59993c3165e36e432c865d0a3a14dc086810b244209943b0879520591d866888b2d284a3c0410d93f50fe61d846018b288eaf1d5c42986590cba23c477b485380122c9446288528e334f0c59783a30e322c7a429cb27117e137c3128b310d5228045418be90c7d1d5e0048b250cca19b459388bf1572137e352862514022a0c522863f01a22bbc450889f0c7a2ca45988ef50a0222e47ce8d671002249225dc4bb041e22fc593853f0f1a090463c882527862cbc5008a83148a3d3c755845d195226a455c8b3303460ea446a88d308ce214c37089310a922c9407195a5070a137c6b3471986e64f0c59783a913822bbc07d8ab889772a344aa8b3309761c645918cff113a1d5a67fcb29151a255459984bb0e320dcc5918cff0eaf240c9e18cb90ead33fe9e1889f1f4243c43988b2d1c4220ec1e24a8d92aa2ccc5918b270dce40c428e8cff1d7d255e373889d20fa2cc24aac4bb0e3223cc8a7884325262a3238cd02d26c246a49e18b2f16462c7c1d1837314022a0c52288b5153a04240048b3317de1d5c6c189551c060d4470494ed022a2454490895723da0a82084ca9d1402) (ReplayFast.packedGroup 6 0x14411e484788c6112445a81a306e6226407e8bcd093654cc1a292ff1936011478d432b99120cac1c5c8450f750cae644838b116a14e43d88787108629c4412956d20c23e741958c9b1a8a155430f8673108e15f427c8d971ab61a8c35794531425211e29c87b120c23e7430f86730afa13e46ad921f0d464fe2195c8b50a721ec43c3884314e241847ce8847104a55b48f1832b022a40340278a131a8a23542aa844913e6365c47291d7243d0e2e64487b124260e2c4d4958d00150e2ea9987b11a9a22d47be83b50716213490fc1a320c23e7445a832b01fa22645e68a7110863afa5e6c4f30b9222dca3088b5179a3cf422886f91b66308e253833f09650e2e224848d0716308c5384f7d916a478c8308f9d072a112424681c314e231647be8a12a4273224909921f077254ca90fc51d243e19cc30f91e3072a0e5c6d28269011e079c2418725028a1a8c06b902ea43f41847ce8555116a487a909c51d191241847ce88b52426155490fc91f14260024538830f2061484e30f832b193614748308f9d116a03f43d887f32426220c443890311e20cf4a308a710c46194c8188c1301d61be4a7684b308b212b425381172a35484e8f188b5104a210c3c28a7123d737641cd51e3a0c23e748f1851d27e1478e830832b0f62478c080804f0f0e209442188b514e2038c7ce91eb13e6338c27c8d5b1f7a1a8c9f78a12a3d722d4538830f11a5478e4d48ebea0c31ec429f8d4d1d16043483051d7987e54ca8e9c4c1110d0cae3f9832b076e54ca195c263249e1ec47088c45038a002c4d4832b2a9a1e3c2b78886a1973e7446a88d308923fb499f86f9219647260b590ad24de1a72865cb870ff61ff454d8a1914b64f645948f11083622f4a9986a3076a432ca6851bd8fea1ffc5318aa314424a1c5964f2b916a284c71885550cd2326c35786250c7a141c79551b7ab72579a8c2c3570fe64db42aa86a90dc2378c020870f233e12ca8b0c8f32929216e4428e9310b5453e5c287f5171d450665d8bc4a06b1e4c8a0925a9e572e146e29035116a284c5c387fb0ffa2a6c50c8a5b20fe56ac3cd88951b5a45ac104836101a21de448a87cf129e35624b0c8b50fe63cec83f95ab0c3a240c8f08885067a0d5403c8b87153628640ba83d912c2187c64480530c3a07a44818f2b193654cc871c3cb251a036c87184d69e5722643d388b501fa2e1c3fe80451a3e3cac1474f3b920626a48de8f3aa1db28bc61f50ddab5641fe44d9532a0c326a4839810a9f8b30a4a994f3b9352002c1a788849e4715142a3810d19ba042a741cb870ffa2a6c50c8a5b116a284c81a86af1b5a364e1ae8d9e9afb08a404a475f87861d7a6abc5d50c4134de681800a99ff15142a38d568ebf0414622459b861e155446b80411eea3c8c7e28de30965130e1ab8886896f0c3c2aa94191bc63c8c2618f75096d15568308b78898722d4a9d44b791a6010446b88b50966397c8cf8e0108d206cc3898bc50caa381c2ab8555096e2e1c50c8b3d170a2ca43fe83d9178e01bc4b4897720fe226225bc7f510022884a4244b387ce2e1c400955487cf1ff43fa95528427240c30b860320ea1674109430f8c8e1b9c25b42799206545c83a821380f249bc61c40fd8fe60e7467f8d7d04f222646c9811b2b560e9c5e282131c8226a4187845f187e512c1c98f9d01c6002c13494c50a861e1c1f388f314e23ef4509875d01f90f9e13c8899023656ac1d38bc519fe364c187845f1f3a35f41098e41073a512c00589a9187e0e4c13494c50a861e1c0718f3b08224a34308859b07ce439453843e78fe622f47de86a30ebe284a187c21319fe09e444c811b2b560e9c5e28d7d1b263ee43f98d7d1b26084c67f82791132046cad583a7178a39044d492cf061e12cc546847b14e211241ce8f9d18b2235c63f8a1307ce07c425bd061267d12ce94684b329150f9e69b83e706aa185c9378e9a861f35f413c8899023656ac1d38bc508f629c46c98213259e112467f8e4113520e743f989030986130418783e70f62576a1f3cf9d0c46014c33c814b019631fc1198640861f09e467f8d931132046cad583a7178a35f47dc82139b2609e444c811b2b560e9c5e28d7d19fe0e743f983e708be0564617844908f63c245388213042e3a0c25b84c106e20c3c06d906900f21f243088db5110d3a0e0ac845f1e12084c617810521ba0d54259837101b641a403c87c90c223a0c44150dd9d2646143e443e784f2226408d95ab074e2f146be86e507cd41863fa8b7c9e77135c26a812b06aa3cea1f3c2791f3a046cad5925b1b8a35f424d8cff14e2314c01a862321fa348c83088b721fe356c7f785c7170e2a6c5c2934124ae0f9c8e85061806a3e7462988bd2a821a8c36181f11fde4d74816c67321d93fbe3fa8801154624bc5c74d238df6348a7cecb630fea2d7a6c9d53304f132265a987f5169d09e65818ae904f22f141d3889b2b5509e66be8cff073a09e4479890314e22e04644844918fe23545b38fb9270d32265c0845f072a038c0454279873a33fc6be8c8914e209e46178da529a204046c9944b1f3e4e1c0f894e29b4b11dc23c800a985f4b3c22f4279991209e467f8d7d023656ac79f8da5230a29c45cc8f9d185d369613c8c8919fe35f408d95ab1e7e04146d24f9d96ce02644d48b93197251745c04c2f94e2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd43f9875d0426155499f86bf0a8e22f4331818501c64a3c1c142138c2e084c2fe827887d71e4c3d98899116a03f43d8808301de0eec53884731352002c22488d706d223540908bc50ed22a8c195823c86d322d40908bc50fe6380c37b8e611f3a284c2aa854704250cae5c38c8921ee091c145831911260a3c10d874f2a6601142138c9b07963bda077c4490f66226445a80fd010604845e2876907820d6c1958a63154603bc76e824706d249845384369970e200422488df116a002423f8a1300161784aaa841b1ed503be5c3880114420f0422488b5178a237c0d184990012284c0a8808706b60fdc1fe8edd070622dc20d820701de06d4348868f09da3f9a195c8b5178a0f041ad844911be0cac538800908fe284c00585e106d205441c183f707fa06d445b87d50d210da63fa8a9b1432296c3fe835b1e5a3b74123824307ce054c20d83f686570d6c22488cf0932068c8358c5f21ee106c1f34083916a1ecc07e8121178a1da446f831101061124238847d14e2317c1e0835b226e12cc02a841b20d608f2092cc5f11ae237c37684b300aa3dfc195823c81070c443d88c89116a1ecc44c87930936229409088df0fe64b0c53881251f3a0fac25b8a1306d21554376808309663dfca998043084e2ef4203948f05a615140b64369812e026c9f1861d06d21454ad285b10cba1c5c34c44b787d622d49618a7106221ecc452812111be1fcc37a86e10dee12cc2aa86b506d222f420d875687d722d43d98793258629c418887b11912226424d88a502422f1446f87f311ae3ab4234804306d215546f1808309650da61a7890327c61874173926d03e207bca4183dd06d20d1a1e0cb2d06571fd4594423d94c64982041c07f01061bac60388d31d7a20b44008b86824b22d43d980fd069e0c443d88c89113204845e288df0fe612dc70193e30c3a049425986f912060d3c75688d3200620b464d8b2d03e20b9a092c4b7120605d403c9533086e31e426c83cb0392326c0768fe282431fcc45a832b047a04947ce83c114e20fac51380fd096e04840d186fb11ae348c0d9862b0caa284c28e82132036002a090d533024a22d41e08a711f3a048446f90fd0966248c4558c9a92470fac3f9832b047a049451388b5078229c407e8f9d096e390479d94d503e2240c39486a32a01048645a87f3065608f409283eb144e03f444c8f9d078229c4188907f2b56048425b80410de2284c4558c9b1c82002c79d82130c2e17f43ae82789157188c6094121aa6622d47ce80410de2284c25b83b5114a154c090882f11aa112463c861d0d8e33e2090c7a7116a01043788a13096e1c0c188807d0936237c5108b8710022f1c4a989b103ba471c0908c9b008a2ee2090c7f31c82002c090821287d704947ce88b5078229c419588df28c20fac44c80fd20fe56ac3d384b70e063804455807d067e11642568db311aa4854191882f051e28840228922915743f470088df115654a425948df8ffe1fec5c348ab9c02172487e87af953a12ca1f5c23d144d0f060928f9d047a22d40048a130782112423d848d0916121400585e107d62f3428e88dd11e2247c2aa43eba8c218ac45a889901fa237c379865109e6069c45b84a8878308f44734125847a22d41f5812511ce29c2092c12507d61ebc086839b04c622643c18395012e151c28e823d0656154c1e0810d073609041ca839d0fe622d4ad588ab1936117ca9948ab8f4e011414791cf0ac11ebe61183eb024a151c28e832b116a3e54005839b07260c440718f23020a0e743c987af0f66326cad58899008a4a942b081271fc2170c60788aa98470fac09285470a3a0cac45a8c231f2a002c1cd83930622038c7918105073a1e4c3d787b3193656ac44c8045254a158462f88d7024e170c86188ab82fe12ca1e0c3c118c222ac7094c23824a15141f5810d0736098c44c84930162151c19588b511ae308cac181671426032437080cb1e621552611c3eb021a0e6c1318899072a0e7462f81a323ae237ea3084f31b6622dc2e48c2287d704942a3823d116a112496694611e2a002c246848314e23c6c3d98783113203f41f5833f11be22dc2534f1b824a4b3445a85471e2a002c2468a71038604342248545047a0cac2a98f1b04c609a444c80b10192032c7988e1320fe2412798c10d0346191c1b988b50e0645e46308c9b2b564a9407c894522d6317c46b89bf0df93c6e11e87889e2b04949668449047a22d4188826b09161204538878907d71ecc45a80fd28c208f46d988df18be22dc2e49559096507369848662824b198c11e8bcd11320cac45a81cd0aaa03f41f595ab1a9e423464d87a7024a518402280e3021a042c093879120360904005828f2166128c2d3916f142507360929461116a08f45e680fd113207341954bcd8f66098c3c541cd8cc6038c0828f311935049611e8d4f065622d433180e3021a04140858c9b20e6289c3c8901b0f26226407e8241071e0e4400580450bc20a3c0928127067a07240bf84db09a6240c47984110aaa29c445e81cd0b921c1c423c041096508f645a884314e226a411e8f9d021a2094331878523d508f683f88b5108629c432389a903462114412832b0aa61da4ad590cb0fea20043d08a631546351446a900d11a615542248a130df247245968463126225a442393d10f66098c78a92bd077a) (ReplayFast.packedGroup 6 0x22d40908bc5010651842ae948d18be03bc2aa83a30ed231ac46f84b31c02467c0da91371f3a12b450b835f06ba04941078c88824b00dc4908bc712ca241c4d88255238e1e9c13e856109c2158a077c08328c222d40908bc50746237c09280ef042629c4a46898f1cc236cc46a8c5f1f3a12cc18883230016285c2a38dd2842704941f188b50106518446f800914261aa445e900705ee107c1098f9d0dba18ac8d8870f0d1e30b472142138106518445a800902422f1450986a9117a107c09280ef13520e8c46f87f304261b7c37188e7096611241b481d7095a1c5419e833f0c0a221c3d9889886d3237c45a80091426084c371808328c204845e286a9117a107c36f84b3024a03bc4d48411245e2a242a388e70892401c3c387b31132091c50b8c2d2375084e09288b50012020ca308a130d5204845e288bd083e104407789a90746237c386870f0c0a073c24e8213001617842a3860309661e1c2c487b30d1a226444991588427237c1888981096605342f18690824b22d40908bc50106518438183a309e604943548e0a81df22d40908bc5010603bc7ce83691936040c04c82c914e2084c50986630a8a560a1b4c8b502422f1404181a328c20e8c46f8eb503ae0f041648a71291a31cc6d984ad11aa0c6425942c990862f8a077d461116a263c538800914261aa436e862b09e622f434784890822449a041c0830aaa22d4164884314e220940778121178a22d41098a13177623541e084490c2254ca041c8b50592210c53880ef010604845e281e9120620940d188df0fe622d45dd88d311aa0f04233832b0e5222343518355117a49bc509916b0dea0614259432b83d2240c436861d13b90b2607781a3010622d40908bc50ed21fcc1648555120647844418885113203f430f89610c3a0d5464487f50f4201e45318aa3196229c41959261089211841e0926d17c90b2607788b5059232c453842c98d7222d41648a130e0603bc1b488bd024a10441f5c4731cfd0da60778099010622d40908bc50fe603f41d483571936221c038921d0c42175434c42c9916a04845e282138dc21aa46f18f7507cd03be041812111be1fcc45a89a91e7615540778a130d520c04538821307820b2400585e106d23e742cd95331912109c30a8a8d249e221c8c284c11a110da6164800b010632a2164c9a90fe6020c79d8555116a0c0453880ef14260d3c443860513d5084e45a8121178a1fcc0418f3b0aaa03bc5198a1281df1fcc0418f3b0242002407783c104263e7445a800914e20b244d487870a8e34da092c8b502422f141e0835b08c215543b48124859322d40908bc507820d6c23085550ed203f4092d0f7024909e6443823d8c2a002a109c8b514e215546388bc481df00243f980831e7626a445a8121178a03bc238800b0bc232a47ce823d191218548e98a8c81df54cc00487f301063cec4d488b502422f142138bbd080e05940778f9d0426026c2f0823d1912493c30a84c31a1108f645a8a71061e15542cd86bf07cd084e005834f059251a444385d500f103be4d4907302da32a466e4083916a04845e287690fe61e4c3d987b1113203f404180ef04f200243ae8a7106560fac2758aa3170e16d44d4800b2aee17841b48213047a155418791bd1f3a54cc2a384b68b6b13ac55188b502422f143c987b10f66226407e8279001229c419580ef0ed2068c11e8461283e0f02275c3eb116a04845e287930f621ecc44c80fd04f20024538832b01de229446f87f50b6a068c32a84b30dd61be441685551f3a4f9c48181e91c5613ac30884d702060f7232ac8b5001229c4a998611078211841ad841b20d518460b58bbc8b6b0fac45a8121178a1e4c3d887b3113203f40418279001229c419587f30eba03bc46f89a9001655dc2f08369042612cc2aa933f1efe151ca9983c1096f109c2048d0925ce05b21f5c8b502422f143c987b10f66226407e808304f20024538832b0fe61d7407788df11a6235c756846907820fac3fe87f5105a554c0ba9533084e2ef4203816b2a1e002cabb816d277e01e4308859d2a2e378c2aa43eb916a04845e28279001229c43c987b3113203f43d8808311ae11a4469832b0ed2298c55183eb0016178467343eb84f222d40048a7102422f1475683c101de05ac5de8afe84f303bc45a83eb096e020c13c800b034622d450987b11912237c02088d309da12cc60785f3105a486c5c344ed80aa1ad445e817b0d221a3c27685ef0f9e165c5318e4a896f020c13c800b034622d450980ef0f261ecc44c80fd0f6232240908bc511be4b0c53886e10dea155448181e9065612cc35a9533117a10440c0818509ae0f2c6648c9a865743dc233835b11aa0f04417832a84f322d450980ef04f2155425b86e107d512de13c8555116a17840778121178a378c1f383eba58629c21f3c8df1cc2211a13cc8450bc222d450980ef0f6232240908bc511be240c4718a7104f2010446b846909661ad445e817b0d221a3c2c4862b21663e7213cc617013222d45098121178a1bc47ce8515216616d42e787230cd2326c78f8e8281df22d404181210fe6112407783bb08e629c44d4800b11ae0fac3fa827914563fb448186170a2a42cc44485b5097e173c39442798f6622d407e808301de0eec0908bc514e211cc00585e107d626a422488d706d2237c46a882f07ce)) (q (ReplayFast.packedGroup 6 0x6bc0b9830f063b00241b4430f898205ccadc88b5191202046e28a7109be13040b995b9116a03bc2aa8c891bc629c412480811b8a53dc6358fef035e326c2608173116a03bc2aa8c8911ae398422481b3178a381c1df8f1d1f3906be0408dc5098205ccadc88b501de155464494f7114a31ac3f9830f0fea0c740d78a710782234c6f188d7104a3fbc1f38449237a467c5e08bc50e263acc302801d0996220c443840706aa0d3c2688a5905b90f0626081732b7222d4077855519120c3c0d78a7123461fd418e8aa301023714a7b88a5093631ac3f986e10dda284c7f7801d0d7e074c7bf88bd0e2a061430283c1104a221c1ab889901fa33221e0d4f70eee23542ab805d075204a20d7c0ef02e6322426095b90aaa22d418787f5063a200446f800911e6284c23586e32aae0f047bf81af2aaa2124471844908f62f141d482511db911ae04080ef0aaa00240b98eb3117a104447988a50fe61c3c38681c90c0a2bfc0d78bd510921f24441431d8aaa13040408dc5116a137c292860714e21ddc00485f51d661c32187c0811b8a13040b995b9116a03bc2aa8c8929ee31ac5c387fd049229c40048a130d5222f418e830f010e1b7c8b9431d970e13040b995b9116a03bc2aa8c89049229c40048a130d5222f420888f32646515c44c8bc506ae424a187cb87098205ccadc88b501de1554644824914e2002450986a9117a1ff40408dc529ee31ac1878d1b0e1d0c3e45a80ef0aaa05cc64484c12b72092453888df0012284c47986e32aae12cc7bf83c084932e1c3fe8a9b098202046e28c6b11be137c9a88d391a2238d48e88e310642148484f8cb71efe393a0b9c0ef0aaa13040408dc5116a154c1248a71061e11ac3ca8b8714b62a6c9a080ad1c6a474437086ed02e6326c2368321063a31947ae87e088db237c259892d0d7e293a0b9c8b508d6020492d81732a6511ae12488b514e2154c0778555093613040408dc518d6237ca7b80ad08da2e1c54d87fd1c6a34e48e88d110dda0c8484f89171efe2694235805c88db03bc2aa88b5049229c426080ad0aa631ac46f87f510022a8c1f6919f125e1afc0c088bc87db468c05683ed0dda24bc49686bf135e26421f6cde308d90c3e12488b514e2154c0778555098202046e28c6b11be0c3c1f68de31f1a01046a28f0509664d448cf880108db414c38943ed81de22d41248a71061e13043ca94e082431b743548120849323cc5e481af91e613040d688e0824322f417b862b0ca243043879007112a1a3c0d380bd12420fb498240ef92061fcc45a81af001232f4509812101de002c6d188c48243130412495b9116a122464d8c89035e240c19e8357113203f40228121051d092645a81af0012284c2448c9b1206126c26080811b8a31ac46f87f30c3e40d40dd889901fa092419e835522de189425b889519762f14125835b051e028492b4249997a240c077800b03d226f446241bb92060d5c26141af9206229424d84c1010237143f988b514e206ec44c925b29ee214c2368c890c3e06bc1aa9075111a209400e88d311aa1de46bb8a130af6092427580550d6a3ca402e41af837611b4644861f0102496c45a8dc514e2130442988990912326c48188a50fe612dc275857b11a606bc2b1457b914a1fcc0db86f711aa158e5098825003a220a276c7fd1c6a474484f8d1089d702046e284c129ee31ac46f84b31fde4c8c5c344b7916a05d403c80d11826188c8b58f9d142619942bd446d8102496c45a80fd1b8a29c4260885329ee22642448c9b12061c0c452849b18d6237c3f98553008a1f24236833d06aa0d3c68f828f03fe092c12484b71106209446988d500b61ddc0db84b300aa0c2449b805d06c621f225bc2f50c0a187430b8f5f00f2002c3a781750346554a236c0811b8a22d426089030fe62234442885b0c3a209419c8d77178a54cc1da8c788377240c3f9835708da07a40f784b7098606ec64444c38c3e23fa0ddc44906ae22d4538848909821fcc2a9805111aa4744412936d0c3a185c03c808f03762bfa25bc4b70c3a3eb4a9944c18102453a25bc357116a29c448188a501021fcc9b6888d104a00743e38a13191240347ce8f2b0e461a8c45e841109aa0f24a99446d92063f1422488b514e2240c452808118d61fcc46b88d5104a4d448f087f5003a298c5518b8f14261bdc2368411137654ca0d7c6250d5e237c46988d7008241dc34681af0bde13b4259448983e2045448188a501021fcc45a8cb906d20024538801d091201dc1aa885b110a0b9c4128339078248245dd8bc4891304541b48009116a29c46448081236e31ac93787290e4e187433480791f3a00d49ae81750c4643f46918fee86d3322445a80811b8a31ac509916f0d5e18948b588950c7a061405b850701a62e1c54d893d07b10486125914081df185c8b04081916a437407788b5010229c442191550aa9020e35784f28103020ca3088b502422f141d1948d1b660202092c343095902060418121291a237c62f808100f601f4259408181060484a469461116a2f141d1920711be020ca3080ef18d62f1c4d891c712a624846528949116a04845e2855d291a317c46a855507460494042808121ee20bc191831911260d6c1af835d170e285c25384ad120e055407188b703b604740768f9d0dfa29243498c8909c6084e3d08562824b) (ReplayFast.packedGroup 6 0x2bc41cf8ad11b7a2c1424484b3104a2bc458291150c8e29ec51f8c5f11ae09947d48af3008a1e9c96984b704820c8c61d8dc8896f01145788a7b13f228fc147833f084a4142259d1fb15e1123608d8aed15e20e7c5688af7091a2bb455a80ed00122c14244882515e2445453d89f9147e35ac92f838711260d7c120832318ba380c3298bb10a3a242c3c590912bb22bca246cad102362bc457b8009160a2bd4576839f0912209488a8769156a29ec51f848d0f963ea457980450966075c80581271fa20cfc0748ce689672bdc4128009160a2bb453d8a3f15f238843f593791f423fdc731912d0bea24da246caf5104a2c0457b8009160a1da4576839f15a229ec4fc8a3f15fe20bc4168fa915e601143d388d725a6430c89d8917126e26940eb9013025212a430493d28913233c243d11511a911b619c93c688d707a4005436986b63aa20fbc6af1b5906b682c88e080bf22d466c8047808e03bca3084c10102371463588df116a017c5388009142607dc0d6889901fa496ca7b83690d5e18948b78c510c7a18fc44a82f7124201944a489d11336356427188590a16080c82587f50b1e17bc41b43e78d5e46ea1b4c8df00f601f403f84b2861f0cf444441ad916a017c5388009142606b42aa86a903ee31ac46f830f06d20f9c37186df096601f48dd436981de22d402f8a710012284c0d685550d520da424284f286d303bc45a805f14e2002450981ad0aaa54cc1878c9b079e0da40238c89009a3f6c3e380811b8a31ac46f8d81090e04840058f9d0c2a14ec2c243e781de22d402f8a710012284c0d685550d5222f427984110812053483b4369835a1554187836919350c3e45a805f14e2002450986a901de51846b486e3061d0da645a805f14e2002450981ad0aaa1aa40238c890f8e013433688711f390c3e45a805f14e2002450986a903ee03bca30804718d6237c1d781d71ad21b7c259807d0e2a26dc82941ad808e32243e388b500be29c40048a1301de1fcc30f88f11bce220c424800b0d5e5474279405f81de51844528047191213040408dc5116a017c3c9801d0f8e214c509889904ca4534275405f808e322418785550c3e03bca3084c1010237143f988b500be226407e925b03ee214c275845b233e235425688252399017e187855501de518402f83af035a326a187c4c101de51848fa88df015a4834a9584b280bf1304077946123ea02046e28c6b11be017c3ca8b8715364d443fe91d11c6a36c422d81f7124212cc84f896d0bda53a463241f781de2a74a30405f84ea1304077946123ea02046e288df29ee214c187845b03ee12cc64d805f00aa107c0e886fe861f1304077946123ea31ac46f83651b66481c5e384b312ee04968cf812483ef07dca9980ef28c202046e284c110a647d40238c8911be523422d8173096654ac2aa41f7879e54ca0d6c047191203bca3088b5073a0e8c5e2953302e7013451a861f0ce63a3c2c384f101ae53140a3404783ee06b445a8a71008e020483f95ab01de5184260830f08b6467c46a91d111ae4d04376855502e6326c8bc92370952141c18ec8b70c7905ce0d68081116a29c483f95ab01de5184187845b11aa4d0440084c123a20ebc6d98172861f13040779461116a41fcad581ad14e247d42a98081236e371426f88df0f5d07de0d688b514e2011c2a9808120fe56ac8db80ef28c213046e28c6b11be3e74293905b112a3ebc2a7873b035e4d746888e011b52396c5d880bd12fa242c2cc84fd09dd06b60d6855511e222d42a9808120fe56ac8db80ef28c213046e288df061e0ebc92188dd03ee2f242248825001636cc3bb87790346123429284b304a22f12187c553063906b645a80091426020407794611b8a31ac46f86a902423e7445e9007083e46ec0779461116a41fcad58553010246dc35484c11b8a237c1d781d71b7e35a430386e3061d011e45a804703590c3ea8984b3035f1dec1918776808f02046e284c1116a41fcad58553236e03bca30804729ee31ac46f84df06d247d40d788bd05ee107c259807b08b613b446b81732a5a326c8bc8554835f22d445b81af0e0655020d7c8b520fe56ac2608553010246dc6e280ef28c2011c26f830f116e47d41b494f70c8e15548bc8c9b075e06bca3b89370783116caac40478aa6020445a907f2b5646dc0779461098237146358f9d0a4e18ac316862f142600242a794f700b61dec53883232682137c7008801121a350449789311b92107c48e88bd008e0ebc27f41ad94e200240d6436981de518445a907f2b56154c04091b7178a0e8c44984c11b8a237ca4684df1a2a44dc87b8db3240e5552187c0ef28c2237c35a86850082235c22d84b2835f22d483f95ab01de518445b8553010246dca3b8dc5098253dc63584df11a6209c9a888d71002116c0b984ff03a2061c66441ad8c4a284a0b9c4c10aa6020445a907f2b5646dc6e280ef28c20ebc26f94f718d6237c5518b87178e24bc8d1897708b6072c46b9313095903be45a90dd098206bc41280ef11e6238c5e481ac81df0c3c0d785f5098205cc45a80ef0aaa322404088df14e24d048d186ed09661afc45e8249830a3dba0d7c30f035e02046e284c102e656e445a80ef0aaa3224a7b849b11be1de43bb8525063a29c412491a30dda23543fa880109662a8c7bf8cb700ba257c345920a861f))) (q (q (ReplayFast.packedGroup 6 0x1e2a036c07b00fa015c03f805500b2237c693811b154e1e7405280a101460a3c120824b14fe274453989eb150e12b4224806c93d72744539807b00fa015c03f805500b2237c69380a50142046c553879d051e092c53f82410146049c0718a7b076a0e5a4e8c07b00fa015c03f805500b2237c69380a50142046c553879d051e092c53f824113d6274454749eb92c2046c553807b00fa015c03f805500b2237c693879d13d6235c05180a5095a2a1c32386e713da2a5a4f5c07b00fa015c03f805500b2237c69380a50142046c553879d051e092c53f824113d527b64818cb9212d27ae22494b914f527460ac8a7a80db01b409345798af22aaa4b0caaf02362a9c4b083a7075a29fc3728a8692c329ec557807b00fa015c03f805500b2237c693811b154e1e7405280a101460a3c120824b14fe2a1454384ad08920e4c1cd83b91247038caee48df94f6248c02b805900f601f403f8055053e554c08d8aa70f46258410d88df240255524dec6a31199258653d896100ae016403d807d00fe015445095530f46237c44f8aab00be26f406588a52aaa02940508cf50d4645ac8cd918115262a5c54595d90c3e27443c48241051e0eb41d88a8721ce29ca4e8c825242126f649189bd14e60ec402b807f00b201f402a807b11be555405080a302522284aa9805f121a1e8c3988cca937b237c4de8a8712460eb4a3b836508220dc445083b9121a29fc35784571cb126f602b807f00b201f402a807b11be55541e5889f06e22aac45084111a5e554a491c89f1555243602f88b891bf29ec45089231556237c48689bd04ea226c5539045014a0284053883b21123d34481829b0482147406e928d00f20a3c2b0922503de0e74a3f8a8b0f76369426b49bd937a25964b28aa6937b29ec3d18990933703b4093490d94f624344c8c8a1153524360528a8712ca2a9c1d680a10f46237c4864965913629ea4b0c89b154d248e7c188df04ea225c55387a311d623ec54383ad11be0294050890d851e23fe120908891d720ec40487eb0fd2221444180dd064e17dc2e58359001630dc03c88cd03262f7c25d48df8f62015c02c807b00fa01fc02a87a92aa61e4c4ef8a8a894b0294051844b094922ae3c892cb072d22665d093872ba921f645d8c030c6a106c20c85e3258909168258245190e17cc297486da30e1c3a423c1e90e3e3c049b647d587963f0235ac7d50d6a1acc49447d5917a22e420f87ff12511ebe9238b948f17185c126421d907608723b9c141028a19cc029475d8c2e3a4c445806710c11d5e01e800a8af71cdc397857b100e1abc5b646ff8e5e2d7a35fc44925811a4637387128d1744bc78088dc8d0b1ecc8f044e589ca3e0232acba10c5f1abc5578a2d237518b66ac86428c3305647848f1c8c230dc445082388c130144740457f963a0e9c575424384860e1200ec66d0afe161c29f801c81cf0bcc962892104ae267407394f90ca5181e9e681e502d611cc0e345ff8dc645722f5c52f0bd617c434645e38e6a46d22dac915124a253c48784e31ab1166ea25943f072913b63fd84ec8b1f21043f582cb2661162e22b8c588af71abc5b845638c3214442c345579ab613e438694272061056e25c815a873f0e7c3f5455583ae0eac093454f83d2277227fc7eb0fde17fc2d744fd880e313c72683350f1113ae20384830902002a075c0eb01ce2eca268c9970a15023604692bc8997035c06444b7990a28bc96f44b396721aa45a2448d90761faa244c5010ea9117606c80c887d30994496913b21010c5e36e86e7062d0e7e8a290b5110d043e29f87ab0f1a435410b82c9041e198c552810f038a117405c840f15dd0b26336865882df2bb4578839f15a2046c580816f15fa092c3ce83e915ee0b24582911518b24f0457a88910ef637541c342c987d22bdc1648b0315a2046c580816f15fa2bb4578839f091220945f544898f3a2bb41258ab515e229ec4fc8a3f1aee1df471b88910e721dcc1c080e50892114c4859281196e306c57c43e982de2bf408d8b0115da2bc41cf8ad1001244543ce8aed04962ad49e088910ef60e1c28e80e301da198c57a42c995a2046c580816f15fa1e74576824b156a2bc41cf8a7b13f228fc6f78aef05922bdc0048b05222a12246f083e923ea4e346d99215070e2094074876505562bea164caf1049629ec4fc82c915ea03b4315865320663d82164cb010592038c3ce824b091a0e044488c990ef51236224908f11ce20949b1885515fd0b263ce824b070e0e14224908f112238e46bb416f956a2bb4578839f15a229ec4fc8a3f091a05bc58184b315ea0b24582911524be49dc8fd826518be36cc90a8af9096e038c1c1838711260d7c12389271762253c5e3890b02aa1acc2c58692896f29ec4fc8a3f149207dc57942c9891a05bc581905d15e22ad4246816f16062bb4568839f09662bd425b80e3059112deac9884317c6412400542c995e22c0c2598af52b2612dc1c38241256e0b2400544c1870e090474e44b78892033a259c0ed0c56194c40e903313da3ef428e8af9160a456ca0e80ed14f627e451f8bdb070e36cc90a88910482091c63a808917622bfc4b98bc7207a0c6c3fd87de82df123455a8af115da12cc57a941d15de05bc582911518b105be25b8af911d605ba25bcaf501da3bbc6b244b3891a046c5808ab515da) (ReplayFast.packedGroup 6 0x12e3608ef28043015401090430095015e3528de480ab25940368a9700ae016403d807d00fe015414f955301221e5454f87a11516258405080a305322a3c29f86590cc619b4491406d80ae016403d807d00fe015414f955301221e5454f87a1151601b453b80a515561dfc5438357120623147cb81bb155e20944d487f303d2257a052c05700b201ec03e807f00aa0a7caa980910f422a2c30f80f900da29dc3ca8a9f04ba09843c980a711f22064543818f1106202440f8e69014a09cc46e84fc84e7015c02c807b00fa01fc02a829f2aa6024447c806d14ee1e845458819150e03e412080a714fe25846f68a82814b029c53f8961082249a4052418f80ae016403d807d00fe015414f955301221e5454f884313062aba052c4a51505024607c806d14ee09044b0805700b201ec03e807f00aa0244aaa80a51a722a7c12e826113062a1c1ab818f014e29fc1398449070e038c53d842706ca2a3c14c80ed152e1f545394365947a198a139c57901f201b453b824100ae016403d807d00fe015414f9553012255540528d39153e09741308983150e063c0238cf504e6209442289a911a62fe442685890d0e2394549427380ae016403d807d00fe015414f955319ea1a8c697841100da29dc3d980f904ba09841ab9015152609cc54b8299151e41cc5f042739206136444581e909c10296048818f155e09cc543836508921afc42180a48d7f03e44b094770822029c954840684e72abc02b805900f601f403f8055053e554c07c824111e60eec23a8d271b0a4c9a0c7c05700b201ec03e807f00aa0a7caa995550e6203e412080a714fe2584541835b14f222543128e588123258402b805900f601f403f8055053e554c07c8241014e29fc0488d27264e20944cd8a87031e2a0c53c8edd0d7e2aba0c7c99b150e015c02c807b00fa01fc02a829f2aa603e412080911a4e4c9c41280a7255201b453b827327e63b0c2158a7b081a063c7c7427380ae016403d807d00fe015414f955301f209040488d27264e20940538ed51c2a09ca4cdc96101f2090404880a7255229fc6f6947706ca2a0c2088d00812320ec0488a8713060d9455789918892239a048c0f90482029c53f896101222a0c53c8edd155e1124961409180da29dc3d98357053a3d3441d80f904ba0984ac0807913222a5c14c8a8f20e64aec048847303c212e40e34991920607bc44589dd09c1029607c8241014e29fc4b080a50146239c22484ad1dba2a1c23a8a8292bf22ec67e88d48427185c39140f981f22a2c109829f1535138630b800a81f301b453b84e1153e03e454b829918322a3a07cc06d14ee138454f83c7155e258405080a313062a1c1498a7301f2049c54780e3149123163e3861f1bce3e5c0dd83571092002c0f488c500ce1ca2270c4e1150e257c4c18e59155e258405280a3095a112454b8a2b23662aaa4c1c0a714fe115c1b2495f8efe2a1a46fc6a318a11e2e47891551bd221240d6477f814e29fc4b080a5014612b4224845724862aba270c57909c229ea149c357052513860368a7706ae1f1c03f807d00f6016402a805711420f24aa982b10f2a086c60187f3037641121b2c96106c90a4e1e88d728447024403c40f9814e29fc4b080a10146266a053ca7b00da29dc03f807d00f6016402a805701f2029c54380fb151622841099552814f01b453b83b701f2237c54b8961014a028c0538713095a112422f8a8f1ed2088a07cc9910f16154c1498a9714e625840368a77014201fc03e807b00b2028c02a80570252049c06680e32562349c3ca80f9151e0a6678286dd04471b9c72c40f980f601f402b807f00aa01640368a7701c64ac46938373146227a432380f91866250c4a3824112be3eac4c18c870a5e001c27082230ea90a4e03f807d00f6016402a805705322284aa9821315161994149810d1b722962109c0a1014e141c109429993222a2453989610142028ca6b829394e601b453b83b712c2028403f807d00f60164051805500ae4ac469387950252032c4e88371043630cc12082930532187c3bf49d192c201b453b83b708222744a3b8a86951329cc4b0806d14ee02840518a8929ae4ac2544ca8b00fe01f403d805900aa015c693879b212d29664b0806d14ee002c95384491b4a39da527c26322c925864b08a7a94571aa4803496192c2227c5558a970d7225848038a9692c30e740368a7712c229fc1d483a314f629cc54381f106ae240c5e987d508924a3430e89df155e1ca4510c5dd1b3623524efc61d12063ed423f800b0e5217748b04961873a258453983af14f62a1c4e8c9d100da29dc4818cbb113e2abc55589ed13bd024e422809293db240c1ab88d5089230a463c84d503d2104478088bb01de27ae3df8c9093bf240c0368a7719762abc44f8aab06ae274446a844918f2135430e841122ee22224e8c06d14ee20941ab8f97151601444e887930f36338454f49d180da29dc4128f97151601fc03e807b00b2015402b90831142141caa94961873a29ec46fc8df0f16264246fc06d14ee1f1c036817314ed1e2e54587a113bd1a4628e91a480db1e2c54789610146029c0368691152d01b63c5811b154e01b41d88a73075a2a1c03d807d00ae01fc02a805911be349c3ce89ec8f17046c553806d076229cc1d68a87074e29fc53d8c2f113e2aac822828f8cd2)) (q (ReplayFast.packedGroup 6 0x4e5a0d2d5d9030e19b40d2861b0b0a04cc32f41a583d619b41e5928d0db601e40d28371045a197c099853313963b3c2c141a58cda04ac32f418783ca0b24077c4270a6e14ec00584711302101c169816c8147227c14c836501de002407d83cb022a126c2a9829f056a00640518187089211f423f800b04162c945938b230dba0692105c03300aa17842ba855306b63b741c18241249e490484a8dcb01e2082c49689af048601840c0886c84870154019892d12722e8a105c24704a22b8a0c3c49b022a0024051841111e6135c26a81e5069e002c42488e2803323cc00483cb084e310c23a81871cf613540f283550032005c06b861081470ad405188bd22ae015401982b50aea2dd45748b671452082c5c04187884e429a077c60727be0d9414c80fb079604542a9856d113e061c0779447231a090c7658055006643dc70190f121fa188c629873f0e6e245c49889a50caa243a121d18d288e224c62e850b04862e02285c8930dce31fc1bd865084870154019835f06ba224c701811518a61b0c121846706f624b45d886531272034c154424380aa00cc1af8893022a2354417913b1272228406986bf0c8103be121889306b618fc065850b06e22284021950f080e112446b934701de22e2285c411084e139e45e8b30830f154c0c38411251a109c2d284e7117a090c1ad8b3089cf1a8ca17835b08c20fdc0a6869a830f154c2738677288e43f47018c530c4622840c386410b8a142c1ad942f07d61afc1888bbf00151afe02a803306be0d744988bb11ace0aa4280956e8a17015401990fd1c06314c31190f721e213944968917176226544d2850b1f561cbc32ac0f120d9061e02a80331142511c87e8e030c46032c0c383712a1e195487b90f1125a245c4988939134a25a406980051faa03c499f8653070a3bf453085308cab0d6ca1783eb0ca919de450824311260d6c31f804301960fac1b8950f0cab101c224847111aa002c41290c52511139e3518e450486224c1ad863f0086032c66d8610848700cc02a913721ee090c5ae8b81142a43f4a7688bd1172541c999424380aa00cc87b91371eea24b44988bb1132a25142738a0d15b62d9c67d86550c523e9407b82428cab18f487784e50b8e142a273c055006643dc89b8f75125a26548788a1b0c46314c6ad86e709ce440c053850a8adb04542a9889f00aa2da45c18a2d0936441c5d08d5b117a28eca83856d05ee171c5e38ef9136221b2303d3df06ca04543038b77113e1952303c1150936227c01985751dbe0ad446b804108d2181c5ba8b67170241dc62e82ad0cee05e469f460780aa17945b58a1507cd179601980411bc6307a0d2cb25034a2c9a105d0271b96082c2f2458f9e2e3ef459244a59c06160489b443b87ea0ff40bd8fe487db015462994ed07d90d969ef836487db43fc92b4365913e2c6c07d8ad3093635e402a8b1113fa04541f38b0f00122c7467d88bd1eea228458987ff07da2c3470c907c855b1894352863e8533126c14c83a727be2c44156866d161a38642528b0f00122c7483e843a855b0a641d393df01f60f2c1568365094a2c3c44f83a716222c6c6bc858f19f50fb602a803305ee27f42a98b131d9a3d3c58a948107da467c735458f8fe6002458e88a11d9a163c1b7950f028a1fac0718f011f36040c586458fa3560dc4a3f80cb0b1e18fc8a582ed2ab5129602a8299074e27f408a83e708750d9614c83a706ca10ee44f8b1a86cb07940e48299074e4f7c588811529361c3c70c803300aa1c3c38a85e70c0a27f42a988a507ce2c3c00495d9163a1bb467d88bd03720bdc30589af136224b45e38311030a452c322853b15410ab614c83a708762c6c9ef84111af222f214fc8f519710a6607d94fd053e22841b280fb15c22b4c08a82ad053222e40238f4f19b64ecca2f8ad486cb03ec570811515c6496439782ad00122bac429829900660154570800915d627d445e88b905ee1fcc023952f19b6068c56a841b125d0ab602a89f506c90a7e02a80fb11422b8414f8ad313ea0f2c156889f06e21844574821b2a1e299418184a500122bac3038ae324b21cbc3a991970eaa011c28087d510a61fac56f88251cc237aa303c0fb15a60a7c45083cb055a227c57483710c220c0c252800915d62994a87821b15c2181c9008ae50fd63a4441288511776002c4ea89c08c0f03ec3c990d50a3a14fc3ea8adb1a1e2b7a252c05501f627d408a836587ce2b72156c8a101f6032c06d80d7113e2ba4156916b15b90ab607d889f27be0ab2126c61f04990ab65748adf0d7222e402387f310d2163c6d0800b1c8a181c156429f81f610ec5748411117a0a6635186b915be00e60f8902c806f32f40054035808e3872019c03714be0a6401c8a5714b600cc01a8a4d1e9e298c8cd829f14d500e652d803714be00cc01a820f149900ce1b28a67006600e425245799c8213f64d492a0894b1e847d84365913628fa198c2b518a10a7e44f8a3e84e70f0c65640378236299c01b80391bf209cc51f4299914228fa139c8a114b5063e271899712fa142c3fa859681f31ec42b540a780aa359407890fd11ae01041bd9064814b399c24a83390661028e598916f164902867778af881230b64168816702ba168c03c407f812e02642758e4c80fb225ca69407b8f8e4782036d4b70bf2222a02cc89b15ed) (q (ReplayFast.packedGroup 6 0x284446980410c0e2bdc642806303561d946354c8594222a5c635c8a116d931864508af682e71f1c0b94c4f8f62210c07c92c68ba701645b98b750f46442c2838b0f075a126c5088b771c4e174c92f855d152e2a741b28c5f194a244449e86fd0c82462c89b4c3b967207c41e58b7515ba01645b987a316ee30ec587801d1696014c283910b0b1e19a40a580cb0c8a1904361888f0c4e18a412b920a8b1f01645b98b4b0a0e2b741d381f107962d6c2ba93190c821a8c06587731d36038c30b861d0b1e4a3463c8a0b110130ee02c8b3903e23e7c61d8b4b00a6141c6ba93190aea1a8c32080cb0ee6040400586171d3530ee65c8b388a9f4db430b861d0a9e002a619ca57062d30a62398f009847033412b4c1f8caa30664b48252980f079c8bf814297d70e945eb4be794e60c5a5f2cc371ed92f8640f88cc8253075c1d58555255e04a25efc1bd07292f6e34d8ede97ab042c8ef4bb99772165a5e3c9a7062d2f1604d88491e692f063038f56977f213c3f84bb992fa19da1c7c38f0191122e28e85728027122c0094bb3995226a487c800a97633fdc5824ba396f235a45624aab9556002a557d1d913012aae2419524954f2e7c5c6932717292a8e3fe87fb062d2a865bf8b6528521b740048b72953f3b8c5804a9b83aa073ca208316952f389c54e831695274be43294a8f859e01e2546c6bf0ca92a2e57a862b15ed1bfe37f8b6090fb092c07683a510fa0e14234846706ba0d7c4908652899b1a3c3468ead09992a2634f8316950f141c602875105ea296a541c607062d29fe93684d490fb03b41d28386806700cc6b340a78066029a02ac05510f91ad602a86b494f7015485440e78066015407345b5806601542da43e780aa0f9a075c03300aa03aa276c05509d929de0198055228522fe0198055117d0fa6019805507d129ce02a803323d90176019805500b924be02a8033125d29ae02a91ba94cf00cc02a91d4855300cc1544a6380aa37fa184c03300aa0c223b2c03300aa1d920fbc03300aa07da42cc03300aa216215bc05500660ada530c03300aa433a266c05509990df6019805506f9297e02a907094b7015496243138066015418943d980aa0f6252cc0551ac1295e0198d30949b015479c423b806608ea524c05500664a1a4dcc055137128fe02a9116868b00cc1a24a318066436249bc055006624da515c03300aa4d2a50fc055006654b250dc055006637224f4c055006649824e8c055006649e20a9c03300aa054a4cdc03321a5265e01980552275265601980551ea9260e02a925692cb0154929496180660154663406b80aa01aa498c05500663312496c03300aa3baa494c03300aa3392318c0330c61249e019910884af00cc02a8256813b0154019809c924b00cc50f492380aa32da490c0551a8d245e02a909e922b00cc7d2491180663d12487c0551e8d242e0198faa920f01540198f7891cb00cc02a8ee0914b01540198f10913700cc02a8fce912f00cc69f486980663fd2407c03300aa3bea3bfc03312211dae019890a8d7f00cc487469f8066241a33bc03300aa2ec232ac03300aa24c2303c055006624b22b6c03300aa245a285c03300aa249a044c03300aa02221f5c05512290db602a892880cb0154032436580aa249219dc055178d0c5e02a892085db01546a042c980aa2f9a14fcb3b062e2cda14cc05500663ebc378900d1c6a01041328917135a40c439786f10d5e1dac29595030b2e1a32126d1111171090e01991f2847356a47998ae0845b48041164235845a020604088b8845b2e2cae4886b0ea9082e44492d906b1061e439833a82230e5c0888392805720f401588e282673b14597412ba8122e52051c7c70af90076051801d01df19b4126401d81de109c20880a3113e007415a866d06ca0a6407d83cb11420db4021822d06b63aac095814701c622f41c28ae904962e4a095c66d022a3aac6dc812b02661972095c647001608d4105865881df0074051866d06ca0a6407d812b01de14fc29d88a1030d08d64798fb4830f01d432e851d0c8e04540818955001632f44c08186845b07940818144806f23cc5e48036825703bc05182350cda0d9414c80fb0796147429f85370a7608e40f580790cba04ac4e5822d06e108e632383cb022a22840c3865d0206002c238834f09a502a60548238846b19b432c82ed0a7600da105c51d030d04b629d82c881df0b24051401d803a4a34051866d0cb20024051864706ca0a6407d81150a3a14fc450818707d603ba00ec01d0259069606b89cb028904b603b80a30cda2294aec861b025a109c1f580ef0afa1764a37412d81463aac30d88a52bb20024051866d0c8e0d9414c80fb079604540968145034a15f428e88a1030d069603a85330b9a176434f412d8c362294aec80090cda191c08a88a1030e14742c2812d0cbd061e02a803324b634b40c3835b17763ab423080bf226e17d40018efa830f2cac594880f15a902fe02a803306b62eec75684611e2e43dc89b85f51df6022405f80bb12e6225470683fd05d23efa00ec89f114a028c33681a5003a04ac32e401d83ca028c29d800b069e14dc29f851d114a57640c381eb001219b41b280fb07960074946807906e248f411682350086272c92d81470ade221c4128bbb1a59007605188a5030e07ac336861b0cba04cc00e85cd0bb2) (ReplayFast.packedGroup 6 0x28448bc8b5b0aea18e459c81731696141c3d08d5b28261b04713833b24b918e657b8047094212c60f884272709128602c8b7315ba0ec41d683a715822ce46a38b0e808f2bdc1ce805916e62dac2508add07620eb41d38ac116722c3c023801922fa2ddc76f907d16b5011e6308b6d15ee128402c8b7315ba0ec41d38b0f073a22d415a8b6b0f4612c431c8507169622e43a285010ffe011c4008ac114222c947bf8317047607f42f185751e9e1862250caf718d62bdc1ce805916e612843c987a10f2a2d2c5b78a07161e4af43d692b0940f01645b983a307522ce407d8ac089432dac45a82b515ee2844503881311721ffc45e839d0822107c250863900ca141c4da886c940f22d415a8b3911721ffc4008b6b00b22dcc8cd8b71116a0ad457b839d142222f420886390e8a141c5a580fb15820ea458789c522722dbc5bb91a310a636ac5e08a55125d18e631e8645019650dc31c49639c5a524a45bc72f10a624ba458c3571f811fd63c58b768e8f22c41ae83808b331f442034577913e2bda294c05916e61e8c3ca8add138a2dba277ca1105ea0fac49f833b13620c5c4d3874f0e9a1d0445a8a130e8e1fd452d891104ea18f418e8641112a1a8c35c8e65016e08946e9869f16b6045486b804f1696199430f8f4f16de13bc28e85290b0a46fc2cc89030aed17be26484cf06e1166659c872311e2018a277c4ef191617bc2cc422580b22dcc45d82f514220fac49f833b13620c5c4d387f30e0622d431182251b3e1d043fa874d0e8e19045098895040602dc52d869f1ba6281c5b7883b21ae2d2c3d8861f110623c44818b77116e2ce2112c2f506da258c53d822504061cfc8784d9f942222ec17a874f06da29ec4b182250406367a6f4cb6f11421e545b645d380b22dcc1d183dfa2f22c3a0edc1db15ed0816891805916e6107c1d182f30e82284418b8205112624440ff838121e611245bb92431cca215448642059422107c179831d07be296c1ae820511290c763a7831c87bf087c02c8b730f4609d450882f3083e0d9457b8417164a0e8c24d83730822086c45a88b90d7239943a486410ea2032c6f4878b06e20f7c02c8b730f460e8c1b981151bd6174c5a547498a021d2401988949bd701645b98a110c76491c3a88b6f1bd23aac5ad4de991221ccc07983129bcf43f430340f381e60e0c6eac1b71ac9374e320941301a5372662e94ed150535ee4d485c08f5b0e446bd422b84561eb48924dc398b22bd26d6c83b110d368e6d58f7500b933be16b800a8bcb36ac2f2483986ae13544dd91e1037e26a21beccef0112275c41c879b0a4e1dec44a820906fa307a6cdc79b1b1136163978c87035e307a6c0c7f31c3921a66f1870d117222f443485c31305308629f8c2085bf2acc16f4d77917222f454e82f70b8e29ea6b9c25108a60e026b5c6af14221b0419d41a988aa06a42544a378c2e18744818fad251a26ec0df81ef011e28da2b8ce6f1e02220c83a857100f2167c3014d418cca3502150ca2b062e0cec46a8a7312a60a826b3c24b142d35861d88f669a8f07c41dc842708de240c26b4d418a7e1ec46a68a910216197a69fcac1164a0ea4a1d846106b634ce8968a7688ff0e8c22b911f0ab911f623e847f001623c45e44d3199b6370a45bc3af1c0243f46ad8607145622dc02088d514e6129a696c3d11d29346e1da861d0c2e369463c4d0f9b8a33ca43bc3572a85134e269887709ad1af63ca920722d2300a0bbc6bd02ed342618b8d0184ca422c3034cfd8d7e26aa014d56b0051339e05983828c1f01dc3074ce58fd642d44444ccb83ce04040a4428f851e002a663c5070f4a3aba3bfc0d30efe24fa662c0270046190a0d6cde9179206b20bccdc10015055605a817902a932f638781d707cd32e60328d32996f106c4524cb18d4a2f620fdc19503f532b60b384088d5b14243568d5a993f099402086769937096c64f4c89856a3792642c997062d2f066078bc094a301944da49c7816629624dfc32f14a11556022855492b7147464547d1832225523b2c045089a09f4094406d86ae1ecc03687868af7515c49042c7969a57045bd42878a82386a0a1c143031a032213fc36d12f109f64a2865484ef14f430a858480c7018c043cb7700b22dcc1d6808708b638048cf827d11ae235425684a9116e06d44128287070e0e0c120827f049609dc4488b6f0ea617045b6428780b22dcc1d68b7708b648545088a9d1c02021c13e86c107d624fc19d899f233e12a420b836d095a0cf446a882511ae06d445b8b5b161e0b1c8bc8ac12186048c1438045050618ec4ad8b4b0eb2225430f8fa916da2dbc3de857b110d0b1e31b917902462b0213ec05916e60eb422d921514222a745ad8af711ae06d48cf84a9082e076c1f5893f062e25b425688d5010a22e43b28b0f137e223c449891122f22b04861828304fa08443e882c6937f28441f5893f00ca273c19d899f06da209431f895b21de421444a495b96b601645b98891016e24ac06980070412080c8619497050e2d2c297877b1f522dba3b2c3ad095a497c1c38383122209f41af863f024e034a0edc6c111721ffc635406380b22dcc1d68a9d0e062ddc5ad8a1100c61bf449b89c7137e0cfc8fa845912b626845b7921511aa12b4032882503b61b047d488b91696170c3d3901280c701645b98a9d16ee))))) (q (q (q (ReplayFast.packedGroup 6 0x88e4818223048e31b443c8e52848f187448183c517ca21fca574223920619bc4668c3918d9024616b82d10122002c2cf91cb044508963ed87dd0e7a16ec2f68bc70b2905fe23888808127240c31b805500b22dcc0498b7719762c3c0bf8add044a2dbc3ce824b048e238c5db882526c62dc2123c44908ea3b74592422581261eb45bb417f81262ddc0bf87ad16dd05fe481809316ee23145a5863711422db4397817f03bb016447a8b7282ff240c049868b16ed024e481863702fe2c3c68d809306ae0dfc9b6888b048e1ecc258938516de11240f791d11cde2dc2049cc6b044a2dbc31b817f161e00e45608add01261c0c6839481068a174c0ee8b4a868b28445ad85751f760c76a838dc8844b18dc0bf8b0f00722b0456e80550126126c3818a110ed222845b681dd1696174c5ad85751f7643f4a8394ed01ce0a2c9008dc913d2083402e40e79422089410f831d01ce1ccc5ee41dd80722b0456e805916e62844283847b22161904a0990d7019a26bc4d8899b067633cc17a8754812701645b989ed00b22dcc1ab89df012637a20bfc90303ba209446a8bbb08922c9421384b107da240c31b81dd104a23542248bbb164a109c2588add02fe0d1445c81e906563572258c357079213521f6c05913da2dca0bfc1dd104a2eec59284270c6e2354224890306fe2b741a2817f03d22b041e584d686ff0f2431c417f8c6e01540ee882511aa119c4698bbb0982240c24d870302fe2d2c30f834503d21ca439586a30cca22f41f68b5a868b3c044d4887c82ff0114666849b126e05fc178834483bb0dcc481863700aa01645b9849b0e06284450381dd048e1f5456084b107c6163c302861f1696014451b8add008a3d7c2b0851d06fe1fcc2a78a0b03921c8409380e30cc227da1bfc8b9117617140c48a3f05e60dfa2c7c63700aa281c38182470faa12c41f18ac11206126c445936d0fe622e445d858f18d521f65b78de116e1163e0c48a110b1e0bcc3608a3e8b1f062402c8b731422300c3ac8b6f0b8a1ec43d98a3f16962b741bfc2ef1a3d091e208928d117618743f9936c83bb18dc02a8a070982240c381833d06ae2b7443e8b4b12a60dfc5ad817f1582163c635417f80b22dcc24d80451ac203b41238127254a05fc0ee8de712a1254e1ab887d00a60d3c1aa863700aa240c38186170c3a002c946807903d2438c4ed84b086ff191c43e8b4b06ae2b7419e805916e618dc02a8a070982240c24d8703142247dc5608d1f008a35841208247049629dc5b7837f024e4a942e081c902fe2db439481dd04421a8c4a988b914271ffc19d487d86ae2b741a78355140e240c30f887d0cca3ea43958b6f03de07a46f0807900162dc42cf853b0c0521f602c8b730c6e0154503870306e6007425883e31582187c1ab8add120628445ad8a1311061ec43de8b6f16da290443e4a1386ae2b741aa8637093628443f988b911761a8c0c48a1300f239bc64b85b716e22db451f82212401284e30f8c38940f01645b989df06ae27b656e87a318d5277e3c9890300b22dcc44585d71c2e4a345a587d50f4e014451b8adc898318dc23488d7036a23544128e0316b6068c02a91371e2e0e1c4488b250482277c260800b08e20b5ca5649df80b22dcc46a882516e247445b78fa90b822d2c47acb6d00be33ca260c63708d2235c7018b5b0c2e47dc560809b036a015478b8b25084e0e1c46a8825120613045b7824b15ba0d5c9c2854f03de39ba260ce0301d213045ad47ad91ea30d231bc89f16e9174e2e986651b7236922e9cd1b041e2dbc1da805916e60e4c61f895718f2090408680771562174c5b88827264e31aa2e9c0751e02202c98e936d0b3e0ca400544b1964a01645b98d3f06b643da250c8b514222dac15a886888f701645b984b1094211ec5bb44a18892011402a84a12186235a258c7a7076a0e4c61f824101c64a8c952821b019618dc68583708943011402c8b730f4e18a4313889309360154508844908de317c46a8b25208e401432a83450d7e347c0ff8d60807301645b98add00722d2c3d384a1111e15d40ac8105048239043318f990a3a1dec5b744a180722d2c250863d0a0e31aa250c03900a6016445a86a3056a35d468d8cf8807312c401c8d0b094112c62ba9069185d128602c8b73076a2b7401c863f01960dc44508e4104362db4a878ea511722dc43f98f010fd500e645a86a300720ad202ac04715ee0e7402c8b7309422c3c1d183a9074e2ce45608add003a07c45a58bd306ae4e14450928d16da18744ef87a100aa2dda250caf718d612c40238af700b22dcc2e983b115ba240c1ab8d1b19762ddc02a87930f2a222c0498b6e80ab2b741ab8047120612845928af7073a284431c8f97111622245a587b30fe6442c02a8b6e8c7320944f645d3896222d40238af71582174c8b6849b120630ea2e9cac10962126c1b984a1164a011c57b827522f203ec1d98b5b0aea2d2c4c385071ab6504c1068d6a89631284592804715ee0e7402c8b7314222ce41d683af082e2b7456085d316b615d44508b6d02e62d2c28387a11ab6504c69786c116e2178c4e28eed150d128657b8c6b15ee011c250839d00b22dcc2588ac1075e0ea459c8b0f084e11bc4818cb289632bdc02384a100b22dcc31c8b0f074612c459c4639822a2bdc02384a104ea1c0c1ce805916e6) (ReplayFast.packedGroup 6 0x18da010cb770aee00545b580391672011c0108575062a189c31186291126045457b8a11070a12a490381cf15360d941fb8945164a03dc1c18b0f090a117a1c2c11500b22dcc01c8b391422112422f8b0f0352160c1b289450d7e03dc1c2824f03fe2dbc905852e862b00545b5803916722a740ea8b75095211248d94021808e00545b58039167215dc08a8af716ee284477a889500422c3c8cb835d062a114c2c1809303aa428435d94130e2a14043b589248b07200431b43159dea12a490381d501270d94530893d1ba5008600a8b6b00b22dcc77a80391672284404983b916de00845ad815908be09042248013264e12a425392070bc2073c0ea8319150500860498b6f002a2dac02c8b731dea00e459c8a11183a008418a84490726090471c9326862b129c9039101062e181c18a8319264d00860e780210951011e00a8af7008e18da2bbcaf7034a18da162c2c5087513be29d800a834b045400a803916722844732841d083e22e43ff8365127a069431e82270c89069657b8115002a2dac01c8b39117213bc56e83cf083a284420f87ff00ca26d41b2893d062e22d427c85070a022d2c436804d0f8e07242bb81fd0006034c2fd866d034a14dc2c1457791721ffc48890ef10b218fa277c03916721074508841f0ffe01944da8365123a01645b98055002a2dac3d18291043e13ba148cf8910da012425182908a5f3aac5a5446791da457c63d8fde807300e457b444b88ea46ca210c7790efa1ce429742a186420172145c7e9243a221a072c0e5132906062338c76824b0bdc4c589af139210840308185030212844014039824a0a845b78039161e112c5b8801516d600dc5bb8e61015a0a2c2bb8b250b76209441f8f0102fe2ef40e088a10cc6256c5b645bb806e2ddc44f8039161e00545b58e61024a2dbc0568577164a16ec2258b7109362c945ba805916e600545b58a1111422db415a913319f622f43f989830fd205d42cf85a909fd16ee213844b16e205fc717910d177a0b5c0488a9502ba3b022bbc12516de227c5ba805916e600545b58a111efe16ea250c6450a0e21b2145cb77113e2dd424d80150aed04962258b710fa6227c5ba849b002a2ddc2bb844b16e200e4587889f16ea2ddc3b48125164a005414587f307bf0ad445c428b9e9e20ec01787eb0fd20b640b4826d147a1e4201cc68b01262ddc1b9889f16ea112c5b8849b002a01644e2803909423b7c7a7828b0d020f7c32c468b86e6112c24d868b0e122dda345c89f16ea2dbc00a8b6b015a01645b98a1112ae2c947bf8e5f0b77077463540b381661daa2bbcedf094114a63fe9054806f23cc8b8803688971f2c44f8b75002a228415a890c87bf0ed42a3854504d209ac95d803d29a10cc62a3909a854301646f48b7285172c3c1da8a8516ee53ec6d28449072e2354412828b16e247445b7854726110a2e5878a8516ee53ec22483b524ca2c946d292e505422dbc44f8b75051631aa150c54711550a2e02c8b73002a2dac50888d70dda1bac7bf81dd841a24ba0edc191002d04961ad846100aa00545b580e79d5a1bb405dd0f713d1024e6de8085164a439400a8b7506622ce2042c84322a1018e32a83630d7d00860d98dd4802b00546308b6c802b15dc02a809300b202145878b7316721c0c5088a9d002a191c311804b01762ddc7138a9721fa380451580630b76299c46b88d516de0c8c5b88a73054214a44e28add1ac2008205dc0930aee1d0459c88f10f162824592808780be485a031ce01125d008602c8b7315ba1e8c5a585770126015400a86230096191c59c8a9d0e0628443b485c516ee021c71390fd0b76010414580e70541005602c8b73010a2c3c2bb870314222d6c0ed80bb158200545b78d411696141c3d08021111e1cc43208b71019a271448590db15b9008602c8b73010a2c3c5ad801516de35045a5857701262ce40ed8a9d0e82482c67981dd09de271410f8adc802b2d6c2bb80931672076c0428b0f00b22dcc54e8af70e821e5439780630a3a00845a581dd241633cc09287f309de48a40fe821f104a2b74331810d02161fa42d4801526de4a9a010c72f00b22dcc3ca8b5b01762b042bb80931672076c02a8a9d1422154c34588cf1c4e2a5c42991f50041018e397805916e61e545ad80bb158215dc0498b3903b6015454e8a111bf206bc0928b4b0d16233c7138a9710a60086515860700c6235c01090c2824b01645b9920b19e607fc27740bb87be021657b863701262ce457b80bb08ae01645b983a30e06284454e88d50aba317c225841d010a191c70194ed0b760a84191917a810b024c59c805916e60e8c57b80bb08ae2a74225841d18be157446787031422018c0ed8317067632944bb86fd010a0492225c4a91176129c45e92071ad6249a05dc05916e6024c59c83a31422227c5ba8a9d0fea076c592841708960d6c480900507ee06a418b80bb28811a2e30f8b7711e2024c59c86650fea1c8c46f8b248cc3149c31cc6072382286a2e9c3c31e31171630f88f1189d16ee5ad8a110aea2a746e445778aee2dd22c7c7d1081d15861df859a89ff1ed427f44c1920639c45f2447b86ae27aa1f6cf17225a0394164409381262bda1bfc61f0f7a220a1a2c79d26461cdc4298de123a238d40db805c848f02443f442239206088c61b86d10c3a207c39484c91111)) (q (ReplayFast.packedGroup 6 0x2d9c8ab8b93159a007c31587950e5e491c6b48ae9180622543538363114740dc12b488182362e7476d8acb154235a20cbc11b0012005425e92bf2002027c3f983df10b239bc440887d0c6605d45988b8117162d9c8ab8b93248e18ac3ca872f1806225410d8363236240dc9f595cb1606038c12b83b901b62ba471f819706e121f63198b3116ce18ac3ee485987be203440587f320024afc04f84bd107a21f442c48818c662e7243ec009002a21f43198b310c4a1f7243ec87d10ff046c451487d820a00240ac8ab10fe2483c331485982360f7c73781750fe6400495f809f093612f4004801510f2216443e8a29173a2e2c5c98dcf159a0ebc35e82b5191235a438a89990dbe018243ec009002a4afc04f87f307be18ca43cc6331701216641e89908feb046c06c88a28cff046c5bf8b9d165e3fe45654633a42e387459343df8fe6400495f800907be1fd40d6886f107a39bc8a88be30cfe05d43f99001013e12f40048b8b163618cc2fd8b928c670e8c5148009002a1cbc3ca8753248e239c224874722d218cc1af8a608c6722546158bd70c661a7c4ae47f58cfe4afc73781750fe6400404f84bd001200543fa884b07be28a45c08b8b16ce455c58d8b93248e18ac1d1872f0f2a2a4c60188950a56080c1af869f2362572c1bd86bd062d212e41e91508feb20f400492bf1e861e1c28e87f3200200541ef87d39702247c5b3467f82361fcc80092bf001200545bf8e1d173917ee2fd84b39952002a04fd001013d0f3680c83cc813f1f4c33f84bd167a027c0048b45096622e4004801507c62d142598a050ffe200445e87198e3228fa33fc67f013d1f4e04f92bf0cfe2cea04fc09f0fa51f765c98b1b2c122e2a3e9c4bd257e002459d8b3d168a2c7c25991130bc618f48a9863f009643bc280841910b11f460d7883686271ccc39a83128f6b1f1c026867323d10e8608d927f16320e845a14435823610d239ec6170e4630e42b847219f42323457d45998e422e0227fc1a109fd163e14f949f18a23bc22c1c63d004e29aa242c009002a0ad4312868c86cf2f8c05782d706ce002a200cd7726310f3608d8009002a2d943158aa1173a3b6c34643678b5217f4042c9cb0cc500d601a808506ce212c8a84367890a00242cc8583079a0d9c64081c10802002a042c11b02fa228a01ac085023612141ca839b048205f400480150b1e38f412d836722a21e2c41280351601163e39e84850736163c137473d823605f4242839507360cbc203836711451666a9287b50b31163e3c58485072a0edc1cd826302fa002400a915103b6159e02f857683b72e2c39e8b92806b371492d8779172600d45bd417d8b1e429424281db07360cbc10a8e3d1cd205f400488cf0f161f447328263240a1d9c27c8567199e18f22c7c58f02f91f46042826e8b1f1e2c2088009179d159e32e91510cc6159c4248c9c83b7121400481db0b1e101a0edc1db090a00243da833322a11ed6a9282dd00e625520edc4850012076c16987b483b74ca40ed47b585761e2c8a887b5021a212400547b582fa454400487d11b1e1ed23e8c82501c6002400a8ee723622df43da86870fc21cdc4218b7a8f6b22f42088c8110920704005477d8012005415a907683b7101c0ed840e8e7b046c4128b9d29fe0e6a123c2470fd51ce606a80c88e4346c45b3437d838a1a8445780c880570ebc567401f959a2d140048015003e2e048ab8c1a803f046c0048015119e2e741b98acd0e0623c4527802b17262e641be861f0e4223749018849003d1c864788dde8e1301343e380090c3e19cc39587230b0e06642ec86d886fb2d9c315873716ae528c3cd8d9b035e40cc1be46fd8c7a18fc0688a608da3002400a4215842a57f2345c03306c918de59b881d157517ee16b802f03c6565a2ddc6a5167516362ee85cf0fd9160e10b858f1c7915de70e8af88aeb026404b8aaa871f422c64f41a5a7922e7a09fc5930b1a2a22030c33b23f101668ff8364802b005457b405584a6081c0038d16807309d43ce83e1298234e2010c1051e5e198c2a292eb1e3a0e6c249813f071e059c7ca401580722ce400a8b6b034a2b040eb805916e60ebc0108a11241a015422c889f16ea31cc6c886070aea378c80e831680ab00545b580391672008490681a51582015446b88d518be15dc0308b748aef00e459c801516d6075c02c8b73075e0084508912b083a12b418c8575943e108e0dc90bc80c300e459c801516d6075c02c8b73075e22d425684a9063229cc1778975131626bc2118061030a062438a8da70c1514be251893909a2034c0c2916689a302dc67344a39282181c81d8323070d0e16449838488a718fc94783858c52203a0d2c01511422db444f8b75056a069445e405595ee015431b42e588a2249c251894b06760b947e5438398be0d6c05f8003101d015601c8b390042114400a8b6b00aa105c89588d680432bdc0108c6a840b117c8348012808f134433b402195ee227c02c8b73002a2dac01c8b3900422b040eb83af0e822bdc5bb8a1116ea0ad454e8d9118a222f445c890d164a011c41e806522a226d4587886d040a141c3d08f86862b223c8754021804215dc57b88bb0c6d008657b805916e6005401087a10f2a1d2c5a58b6f1d562d6c18a8d5a80432bdc02380150042223c44890e9062b227c15a40478ffe) (q (ReplayFast.packedGroup 6 0x46cae846ad82362a7a340c11b154d19fe08d8aa08267046c09945498236152233ec11b205119ee08d8a988cf3046c4c9403f823600fa1f9c11b07e5196e08d909c8c67046c38245fb823652222fbc11b19f117ce08d93a28b97046c95c459f823619e21f0c11b07c1163e08d8ae68aef046c5bf455582362d0a284c11b0cf513fe08d8b9687b7046c1ed43dd82360f72273c11b163112f608d89048803046c5ce43ff82362d521e6c11b16c90df608d867c8687046c34042b582362c02159c11b15950aae08d8b908533046c5c4419782361f220b0c2b307a20142063c11b018e2dfc5ce86b9003e069424d81610dc200540cb88251e02559c54c419782362dfc5ce80c7032e05820fcc10d1941065e08d8b7f003e06943708015173a1ae45128c51117a2c047d1841d1a62336c1558e451712153450f831129ca002ca21816b2a0a0df20b0c11b0d72007c0d2849b18a23e8c2ae88d7163211247ba819702c216dc8a984111602494422f88a1002a078c9134161823607e45128317083a22f2063c11b16fe2e7435c801f034a28945b28aa103f231447d180c7002a454c20e816100ea16dc2d2831702e22e447d78197a41a0104303416182362c046c59510818f188c35c801f034a1f2c906896102361ae400f81a518a23e8c46b8449201a2094a73862305322e2440388bd048e319a00fc7cb107a12f495f9001013e065c0b080c7079a0ffc4678ccf00120ad424d8015091210045c08b6717260d0c00f87c7009a21c2244c0271ab62832200c40116f22d745bd87950e5e22f46ad8895082e107c20e85010a120c5c60e8949134e165c0604401997a3c0c36f8bd9117a18f420f841d0a1229ac0308dbe87ff046c00482b5002a2dfc5ce8aa10236289465e43cd879a002400a88cf24b60a241ff8b8117162d9c8ab8b930efa2ba42ff891f182a1ab48508fc9075a14ac04e43ffa4b60a2415a87cb08020ffc5bd8b610dba32f21ffd25b056a22f420e841f0512314445c8ccf0ffe1cbc18b889512924064060c68d0d2606c406043df803e2d9a1b3c48916050d0ea5187d2803f002400a862b22ae007c5668d6316350a1e2cb869283f3075438741e38ffe38720d0c52b0fa25152063c83d032e0d0c2c780c7294e0a1a063c83d257e027c24d81970686031c0f18f630012400436a88e717c602bc3f587e9048e0ffc2cf836700f207e406c81a0818f0d0c42580c703c609d40b09001257e027c25e8b030236126cae88aed15fa002400a857707be2162244c6a915f10f7e0048015119e1f2c57d841f083a27e48ca87ff0f2a1ad41b289d707be0d740198a5b09110f7e3ca88951ae618c41d5c24f1c6e37e42f98836868712f495f9001013e05840f180c7075609d424d8009002a0f7c2098795051213fc31984e710022c9caf18b110d6a105c1ad83a312f2129c6b9834289ff4afc25e9001013e126c0b083ab001200541ef84130e5e2cc44f08b1a89cf4afc25e9001013e126c0b080c7001200541ef84130f2a0a2470e86a9184e20043ff841f067626c43128bd9231229aa209cb7b17261aa4a9e43df97162ca46f98c508757126c0048015056a0f7c096ca2916622e045c58b930e5e18945ec863d112a2d5c280850906c60d847db869f1b9e26bc43640c782362c0408d8009257e40045ce8edb013e3f6408d81e3032e027c24d9001257e20f400480af17c63d8c47391511bae0eac5aa853b0c2a031c09686630daa180c0fc80c32862167c03c91d903410eae08d8009257e40045ce8edb097a2e246f2801483c721540f1819726dd078e08d8161097a20f447381e30756002c0e2841326fa1f22209c83d03c6065c04f849b0012104c90780770b963cd2209c83d032e1fa21d5c11b02c2065c04f849b097a20f429d85fd0bf21f243f6888705f62f120f1c83d11ce078c1d58dd7032e027c24d883d0fd2560420943ab907a239c04f849b09fe20f4473816120024afc04f84bd0012004c2f08663056a0eaa209c5f717890eae22480e3020a0eac209865b09cd104e24d8a6f0086496c24d828918a2104c20a8b8117162e4c5748dcf133215540fec0610e29078e08d883d11ce112446e8161032e400495f809f093612f4004801510f61f240f181fd015e1fac3f482cf0bf6004c2cf82b500f205d49be810500860eac628865b14522e2c56684130c4a18f431f80cd14c10eae08d8ae715960eac33f465b89362acc6288dcf095117ee47384ff9bba123a0f1c11b0f92239c224849b00124df432c8ddd01c619b40fc800b056a1b5430185a9021650c4061848f09fe078c5c98ae91ace2c6a0f1c5a90b3e078a27fc11b0b52167c5ce81e3917a104427f4161832e20f400481e3015e00bc0b08be3257617ec8a8865b18e9058641e81e3032e05843dd906318ea00bc05780290f66454413647bb83c620f43dd858f9bae239a242c0d71c7d00a6014878683c7065c0b08589107a1fac80092bf013e126c004801503c62ac4197821700ee483c7a687b304da0f1c15a84850b1e455a43cc009002a4ebc42ccc2715f10f1e8ce88e683c7400495f809f097a0f1c0f1800907bf0ad4628804283c7002400a8b8b19122d5a0cbc009101a0f7c0cb8ced10de078c8448ab117f5065e1ef8e6f02ea1fcc80092bf013e126c25e8009002a216443e819710f222043198b311716) (ReplayFast.packedGroup 6 0x54e02f8dc50da2227c5c086a50da2017c5c086dd006a2cc45cc87f90fee28a43158d5b0a02054a1e3c52b2061054e44a907706c2054a0edc0cd10f904b6067801f00be2fd409680132236076a096c6d117ea00dc00f8035179223c45c086a50259076e009800b11ce04340ed40cf827e227c0678c4918f6004a067c01f006a04fc36880cf0026236c1e388a100be2e2c478838b17322cc451495c917022d9c5ab87f90fee1f4c843862b0dba147c1b183610d3e409c18b43c78026151c1e3879086cf0d8c049413f82fa2be4478813f07a631220bec6d1003e00dc381813f108605f47778dbd160621e42b38be32b261ea4259417d82fa1b4401b8af113f21c3c0eb959907ce2c0a0bec6a50da104fe00f813f15f600dc3688367160605f402f894086cf1b443128afd15fe305c4748367035a2bba1b3c3e317ea3e820becaff2b6e2c0a09fc13f113a05f20c6c737105230920bec03716064ebc8b786d0827f2bf400f8aff006e2bc415a89f90da20f8c44e8b03031a05f44a88aed0ff61ff43c58af906ce22f420f8aa307b20cec4a4813f112618c46b9824f0702115424e86770dbe1c3a09fcd93182e0d7c09f80c092a31b4458188b90d5e2c0a4a0c8b90f160d9a078c0f10ed524f67bd8bd30d59249e0478d7a82131ec4084492584d20422198c7b304c60cc2482c7ed00150cd60ac833508bd24060f686c90e49223e37d922b1c0d000e3bd81af183e000c52c4313911e0c4a122c799048908b63e5822c8183224c06048398f6620e2408c6e720f91b66312898c848f02bc12341df8772077a34ec07310211a0e34186d8802f1a0c00b45b38d0616ca2d7c6830b5d005634e80148d9f500400a416d82da00520b1c1630029169e2d380148d9b1b3c00a46978d2e00520afc15f002905960b2801482d705ac00a45a18b420052365c6cd00291b2636580148d8f1b2400a45b58d8e00522d5c5ab002916762ce80148b5b16b400a45a58b4a0052189c8910625008e01185b491eb1abc72848ed8baa2882122c007048908b63a0822c90730f2441c432d81360cb245ac8b52a81237e2a68a48918b1a0c64448af883232da2bcc7b10af1067e1df8df6820f067c08348ab8f4e3582440c3b119911ee63ca8c02831f171c0c746198f4e3d7a075c3b90c3101fe4ea807e800300040754173877205ca21ec8fd087901c63dc807090fb009c5304025804a296a23bc4771f6515866d2856084ef1ec413b408d8f72023243dc7b91c1d21c647988c490b30ed4a684855876e28d2425c067218d1eae3d590f4903323f440c45b98b9a16e23e0c7c1295520f61e48ba481bf1eac06f482b8f8e575a3f6c6651b71024616c8090861731b4185403f803e00fa3e8d5eb0aed1f264e08fa28f7749ec27f469b9e7e100234ccec9034919465218c628a6b26a4513409f813e00d21ccc699002902ae34d801480133b9435a839d15e20ebc55a80ab15ea02843dd87c900122bcc02685350f723114aa68d98801302ac57a87bb001102ae77286b515e20ebc55a83d32489002657c86b5073a191c050839915fa191c77286b5073a0024055865080133b9435a839d151600245828e5d11ad0e663238e0701c60e6467b8449151631fc7a447bb8c8e028477286b50482098c57e87bb15e61e6c29394788f773b9435a82630f762bc23e4c6b5075e2ad4080839d25ea0e6435a848317611eee1d7853515691a8635080148bfb1e6c2938ff31fae20c4419827c8aaf096c1cc45358d6a3b943e395d7009a2bf41ce85350bfa155c665861f1d1e23e47f8860111063c84ada87231012335a2abc6b51dca14d457e85fd17ea2c1402687c715f23edc7778af5113a2beca2e8aff126240c42ab80150a3a1a8c6d08d8c8bfb3b9402687c70ce619b457c8af50bfa2c140048bed002917f6336867301423fac3368af50ce62be405086b51dca1f1caeb839d0bfa227457d8931002a359407188092356002c379c483072917f6467866d0ce602845d8453595e22c0c0c6801f160a14d4339866d0aa22be229ac18d003e2c1457886b50a6a2bbc3798451002a31646a48af522f22be229ac18d003e2c145788b030d6a14d457c8fb70aa3360c57a4535831a007c58286b51dca1f1caeb804d073a45e4665861f1d1e17f457a8ff12b6a14d42a8844918b21c269ac80148de7063400486b51dca1f1caeb804d073a2ec479780a11996187c7478ff10b0e14d499c94510a31154635a839d1daa53142a881468bfb17f400f818c8bfb209435a8af1075e2ad40c6917915ea2c1446a8db1201a1124577801528863c020c6caf1075e2ad435a818d22f217f20c6c18d002a2be457f8b0315fa1ad4379905716091bce01a88788bfb06345458af5002a2bf457f873715e20ebc55a8ee504ea1ad41b9870926ae20ac414803515de17f4579879b0a4e22541b0877b19ee1bcc60f470995ea2bc457e8ee5002a0ebc55a900d160a2bfc6cd8af30bfb23c4384418d95fe2bc458183af156a2bf477286b5073a002458293570f762bd43e4818d1b362bca0c6d383009a3a3c30f867323d2161c2fe860109f256d4937869b0e4a063403c851100be491c57d47c995ea517457c47bb820a3edc579879b193234423bec6630bf2330c2a54739840e25c2382c9cb0e71046e1c983b5077a02e201cc11b00711b5608d8fd28d6b)))) (q (q (ReplayFast.packedGroup 6 0x169412380aa972f2bcc57a8e9915f9101e57a86f117610b3657883af1569005e24181c6802301e493482cd002e101c00885b107312e4688a8dc297130d8c3b54b7f970611445934b77840600925bad395094e12a45ba92e9159d2dd646b88d518be467c18c893703ae07541728ab88b230d8c1f78bf10b2616445464637961218dc59d4b73968e2b3c58e8b33283a2da25b8d57d177d2dbe80688d30dc22d725b6c7951719005e1668d4b00fe005a52acf011d8248ec2d482cb001516ce52a85b3013237325b5cb831676219c6188b1096cb1b743708b6896b7169c1cc4b55988231645ae47af8f5e2e325a5cabd075e2cd25a1cb47075a2baa088c25b02212ce64678bef11ae19fc14f83a31c312cbe13481108dc71b8c33b468f91260fc43474b25998e0ffa33ac67507992c6646b882d064a348c02e4b0f81da3ef257bc51f09fe0ffc66382989583185c76182d9226210ac8578728954f006c7618bfd00ea16ba54bc2ad1701281e0f784bf29b1273e2da8a49251a0d54406884709b916563ef87db105a1652157c2af05621f1c02847ef8b4a1fba437c87310de13521e2c427078900c60f28357111a513401885d5038602aa4a2c1690fd1100603e840085930b2432a91a7128a03da49ec5ad0fd1215e7a6829d1e2636b2427c3f31d4d12d647d84b5275212644668d5725b101c603882b48ef3079455346979db2102e16893a702fe1a5c20543c58d5a00bc427817f07890c2671b87790eee094418447c18cd2215a3acc669152e54fa35ac5ab0d3a2a6a356c02f015e1fa42d585ad0b4a05fc005926d1959186e4d4878686eb213c550434b95ee1fa2038c0710d6a2b04356893d08220d5c3ac87b3069634dc1e98dc68697211473c888680e32bf449e84110eb22b0435686b5073a0d5c1ba87930f361e545798afb009a01c43e0834b1786221c0f5861b00f10dd6576813f160a2bf44e78aff26ae0dd49b149cf8d5a2bb409f8b05127a10441ce8ac10d6a0d5c7e08af9022a126c3e58b0f140e2c0c0568e610302200e2b689cf0c0e1ae467d82f7024a200c7bf889703712c3e3e586ad15da04fc582893d08220e7456086b506ae3f0457c89f90936281c58191330d7233ec8d180ad1cc220043038317083604921bac37511a92c063f4958115ef169403c424782d63c041234ae791fa1b1c4664adda1fa380c33b493d8d5a2b0435a839d06ae24f47e08af9140e454c5814a0787a6447249ecaed027e2c1435a893d15f22b745818c37085a2bbc23088d70dc21b2c5038e0c95bb24f48a98af89597234c6af870c927b1ad41e9893c8eb32b0435686b5073a1fcc1ab8aa316061d6457c8e251f811d6635686b515822a8c2ac8b028e6b1d443ac873505e60092551c35718da23ec5514ac19ef60ad2559ccfd22412aae67f8658954f040c3368e9e8c27184c3398e571d092a8e21f8d2c954316ac3f44a9fa93622f2529c02914a629241cc4a9b94922a662d58398952f19a45484a958dc21aa42f24a938b4a0e62545c7b30f0d0a4e21f8c6d20721302038c2930f8e0d5c19b834b108a01c240fc8fb06ae452440f8c6d186e34b2542c165015526ce0bf840891c31afc4d948dd9e1a3ef2424c6c707310036a25800c89871b546d8434d82da0052009c8e111ba212400943298c3e222444183050f8e0d6209ac8f90c3e4b6419484c311120cdc09a432991f2187c96c834d065204d630f88f9113e0e6c1c983e1026a3e420e0c1c107352a0e00589a9203529ce04d8617108a222444183050f660d62181c09b013221143d4926b0ae64c2c443854306b20c0c66a876694df46d411d4a6b80ee01cc3414a6180820fa252dc3f30c7929562a284f6949f1ea45d94a498b6a1b2403c400d801a002a521c1e9135129062ce839888f7240c23d4333869e0ccc4444a358b6a1b2462d89031d2622340bf94ae944b05ac00a471f8c2e1ca21e2c94100150bee17d83491c990cae47e842d119a1b4c1aa83c5111a3a4c195871f1443282c0054a118c3e36ba4eec7bf12060d5c0f48c9113b92836946861d23ed282627a902a83230e6400a81910a6631bc33184f5155a151c2d84a07829a00524fbcf77002927b60f7872693d74354ab689e7821a216214ac6a1002a173c14a440f801633748a2840e8f9b22543e688d282c32134a9285452b8502561ab81610129277e2fd88d493b71efc42d888506720ccc20349d7808a21b24eaca2b23a12636366898c881f05b420749c18dc221a228fc51f24a926562c48398932711bc20392652906135471e958693232354417898a931b1b2c03c498ba41a25de62f8676842b025c10a807e92e320b437588d2868f23ec44f842d11d2443c20486cd0d96279c0b58079068e4efc1aa800b02da135426c854103ea04d4331495d91f60d5c227885a92b719dc4be873117e2345c00384e91a2231943cc8c1e92af43c41e649559a061204135895387c20e4a4a8d20d1293265c46a494182d61022474c8fb29e9236e47d842d0fa64a5446688451aad21e648a889490530d0c32c446da57a4ac43d982631cce04342368cdd25c6042a3e9c8fb0d091c3e3a68e3714611a7e35d8eb88c6307540e78a8282a30fd41fe8a6302a1159e20883f882a3054433b451f8e8212ce03e8cd888ab2f641ff415380be054c44f8b6682a7017c0a9889f1715) (ReplayFast.packedGroup 6 0x317c0a68265174a0c64191840715a22bcc8bc88ab156905363638015119a05342b345038a0613ec2c8ca6f062d13a60da863889031fcc636875102ea21f209ac135263d082e0828038826b227409a4191904e1bc444a85e311b2118c2328590826b04d4105889f15fa2bfc413943c826b227c578820b002213a40c895e90cca04d20c8c89f09d206441058694826b35b447c861f0fda002c240870b0e5a04d463688c91c511c2e36988cb28f91a5657f8dc50d2a2bf49ab87770a3a3a2234ac2890c4a371444a8dc515f62bf49ab8af30eee48a48fa8e3523a23e4c2908923041202dc3b545cb96be1e545b044e98322082c44f839395ea4d5c80641918416371400888f9113e1b1c1c98849002a45e42c494f10e5218742e58191119a1fcc57e84e912262d022e5c6c711f207cc3ad4393913e2bc41c9820b09d116863ca8d1089d3227c02193571b610e4e363889f041623e40f988cd072649a2219c1970c1d0e4e30e8dc518f62bf457a935713ee50e211fcaf515fa4d5ca1c420b8022082c11f8393113e2bc46a0870308662bbc6d88aff105e13a2219caef08a210ca220c0d114a10fc6312826517c60bc62f18c5f11aa1cc44178997112a195433b83630d7e298c28084a728263abc17883168727004444f8af1047e082c6e1845115dd0b9623284630f461cc43128f0f06c20d8c1f8869520ee40942c887cf0b261ac412b875284fb141c86b423f841623e444f86c7088208fc4249179002a2824a7886630e3e0434541423f913e2bc444f88f904161b1c220823f1dca010c2288afb15fe2bd44fc827d0fe61fdc46b88cd0df6104488084a905ca129a13ecafb15fe2bd44fc8aef15a2188c3d18c3a847f1b1c3d982630f1a28241cc420b913e2bc4105889f11f21684224827d047e45e41f0895507260034ab082690c2e2114a92888929e222a2274c2390c4a2bec57f901115a22bcc69483e9112a141c7c98939135e504c05b90d701a509f644f820b0b42116422d844906e62bd480890f10de2359446980bd21fa209413e84e88b4318943818dc31a82099446a8825144e45e411c8afb15fe40445798ad1156a47bc4cb8507135e435a2b4c39d059a3b9462281010a6910ce6da8a26847f1ecc131870b1765082e44f88f90d8e31ac4d48a2703e62334219926914e608fc30e860f28b62a0c10587830ad2172c2d085de83e71b1c636815182ca005202dc13321e1004603e889f113a2c1444f8af100b607cc28a8011113e01c43e58a8117de3e840a88b13216e2c520a8c15106a250ac1c087750ee21db431292f89503227c576889f00e2115c187c80911f2235441295810da60c3a0f9c011113e20243e5883b19021fac5f782bb160a010c7d0876900e20ff41a88e0918be06c4644415184ca02ea008c05b0022054428a81f3163a2e6c5998b950c4a2a020f9c89d03e51f5e412837f269907ce0a8801117de07cc58b91d1162907ce0a8805b0a2a00446e283510c4a3484a65415180222fbc02d81f302a22c745cd8b330c4a2fa47a54151913a07cc44f8fa102a22c4c7548b1682a30d444128fa915e20e8c3b4835118be09945f08891285643dc61689e90e621f5c5948b4f209a05425f0c3a30c4a22541ad8b2d16422ca4500882f0a0e41349058677282645a419d41f391f2227c3638849002a110450481f2888311045f04011913e2c1444f8011178f2bc4576845718e927de85d8afa8a2b23e43638849002a53bc55681f38cb2198c3348aa48023227c44e805b00222bb4578845711aa09944128fa90c4a07cc808889483e71894038889115f62bfc4fc8af3132e141c905904d282645a418b401191f21b1c63580150a2a05940b680110c3a1c8c394866903e5016e02d889f178e2c1444f8fa117de101c40488f90d8e23344fb8042978f227c5e38b049917202447c86c7173a1d6a5e3c89f222a2f1a5e7cb0b1d322c325e3c05b113e2354412958117222f1a079cfa100e20d4462f8bcf166e03cc5844bcf9f4201c45e78c89974a43dc5764c819076202447c802f2b021b4c46692690c3a0a6c63ec7b319c9016e44e931f113e2e44363805b0c3e23e463dc7230e5253cc00a4c6b8d8e289202dc89f160a227c6358af128f6016c63ad35711a9016e6e2946d28ce115c46894652b72016c5864c6b913e2c1444f807118d62e4436380430732418c6518aec98d7227c88a889f00e22bc446a8825172223e4363801502ca31b4187c8cd082249a4253861d061d319e3788eac98c30e8c58e4c4fa2f20b32150c1b7054129f62568a7d0951094e1048252989314045464c3b8e62235c44a86fb0df20d841b187511b6214044178a8c94c30c5c4dc86f114c130d61d18dec8167188c81f8d651f26178c0594c278c46029a612cec70015306e0b18014982b28940054c0f875e0e8c562917916252ff63818a7697c718947a84bd7a57a4ac40e280a4979f2f3c1d184a4979f38045864bc9a8261b121a5c81506952f1e36388490b4a16b49348079069a05946344bc591a6303c2f8921a81e703cc7318ba4978722441ae9199150d2efe11d8316976f1ac475c4bb1836e24da496c2a7018a42aa355c1d50d5631f2274ce5b1f7a147407180f5179a0e5408a83e0800b0014274892c974b022478346a78d4e26625cfcb790f422d325bfcb7f1675168e2d187e8973b)) (q (ReplayFast.packedGroup 6 0x19b43bc8bab09dd19b63368bac91b3032c41e42c986b61cbc3358895232e189c16448d1a67e3ab234bc011085a1a5a465c6250d4a44a2464c6a30029029e3118e61014d230e819805c91572c445618d9516b91b2e2d686a08d2f1a5c3658e4711532a6460a4879965233cc5904815a8464e4a3adc6590cba2ab455286a08843191c5dd846108411b2e34b801111862054227875b150a16ac005469780221b34365881500f20b4434b486592161d42424cd6d120920a6a638ad08f9f004447e817f2506443c36987ce8fef1fcc4de47cf8eb633ba3c6caa522091dd654c8da48ee325fc448836323de1dac2808bc91ab51db63118af48e5b1cb4008471395ea380c389475b802210b423988cd0812057440a472d861e00545f2815f10291c4e57a86f1014d1c2e4488f590ea11b8e6519063073117362e685ae8b770a1c0a64011ab7e00421c7cfa118010a1e36f86e282ab189431e85010c7e30445f1889506b600cc4a689ab02aa0a1a07ac69f03b5004644f8011160902be3528694802303d400880af113e1f2c57c838f0b761a521c7c7cb1a920e3a34ac6e10c4a36ac4b0803b0c7a1a34020908b09c62ee21c7c6a50dc218946d5838e81ef251c07b438f871e2582318d4871262551a057c89d015d12a610e8d0315510ca679e81a4815f01f4aef931f01ea02bc194841508a2010a194c0f5015e105400883290952227c004804301723cf472f866b03aa317c13a860712ea29f457d87070d7a183e30389390ca21e543978907062e47bc4cc8226895303d40578011113e2bf420a8043138a4f9220ac809048e10543658b9c882b3b1c9348409081a120c168800b00f216ac3668a84815f02bc98f41d583aa105425440f3804a29343dc40e78e5e244451889c91aaa1ee2057c0f50f96004444f80f3015e2fbc57880090c1e3e844fc8351241a317c07386310d2a22545768965070102be07a889f222a202446a8825015d03ce008889f001203d43e587690e162fbc1a88e0901e61c4c3238b3b16122c7c37684208e273e84004835115f248344f48e6315d91c2e07a8809107602be49e80af16021b341a644338dd61bb42194245848a087c90546958e5e1dc461a8b128c632c1c5948a0107461cbc0c088d70dd61bb44c586bd0caa243c019889512ca43ca019c89322ea00ca073cb1516560e8c1ad80e68c1f2de45888b2716f60e8c1ad872f030243c489b8a7680771adc01d438f8d4a1b841c7826512960536312814c8c1725d453e45a396762cdca2e8b3e8917209424540f5913a03d403e4567998e163a1f7c7f91a321d4a160c6290c4e0c5c12b899d1222301412242a980d60db498042a58ff2346460142218e621fe411040f581ea4c7a0a6c63f02aa41da07ac14d01ea5272124d20d112a2f0405e871303ae2962105cb7d1c6a2dea08bc0410c46348c7cd9031112a3bd433b805d06c60d840598a5905522f0408b871281eb577c5e5814d04160a9479e80f50022092207ac14d0ed203d45b188d30082483487e8ba481eb235c4698041241a1124412882d0a16251c44f82c10e620dcc08a8af51f3643c405e80f485832bd47cd903101c614741ca8bcd07c108861108752854b235c44f9114841705344698011029a551c5bc8b7d0e622094416882f0416235c2288249913e0922105c0111a262d741b988951c02235c6b290310892038c05e851d072a29645e68115113e0f820a6c011054a1b8437a86f10dee2cec5be8b7916ba18940a68b7b10ce1e545b58c31182e4d8c8e891f5048208242248c1f0736227c10542a586521bac376814d1b8a0a945028b41167a2cfc41387950eee4d8c9c8832112460de402e895b07de0b0443c437992ca0de2152c89f15f60ca40a6889f0dd61bb45e38dc526ae2bfc6d8837311aa1164044856d12d625cc4d68afd054a4c9a24fcd1516250a9602a895b054a0c6a219c0890c6225e453e43f982b2041412090790cc50536aef8bcb07f200440a6889f1b62121c124caef004215244aa810d1352002c7d48547105105361fc83290022227c0048aff11a2209437686eb0dce20bc4cb8991049210cc0a6875f2191053639893950a9205340868793176510ce3988021272a3ea45138239029909264ba89390e6227e40a687a10f4629f40ea81d70e0e09245858eab156d108678b838301c604542a443f98022227c0504249a32e034c229414d935e34a449d890f062e0534318860b049212a2194c01107c90c3e3658a92829f3ba41a586cd02a10536318890f0e2904d63cb8ce8802301f498f889f15e2004409a8567061e227444f87cb029a099457e91f52116340433b804308a2101c627896f1822189457d919517c61af444a8a6321720c5c0a783f8829b202447c804308a236c4412900902990c3e44f8af1191618941f1889d113e1f2c132849f211647d433b897d061e313c57d919515ea2f8c44a82b79f7a316405e82b6861f322c44f889d093e47d4132908b0caa26844048d3d11f20c3c22492830da62334934861d0652496c3078ce5086620944328553201a1084339824112a50ca68fa8265211619544b4862504ea11241b98afb232a22541299327104a234405783290536168ca64810b2409159e0088135113e202447c8769107632044e287eb11d60aec3d8804315e204d444f88090f96004447c84511b62) (q (ReplayFast.packedGroup 6 0x20b40208c410d4a18941568da320ee1a346d58d93016a164c546406d913e00445fa8091038210b40368b0511962be2048c1510062004440481c1085a11bc4f7866d11d238bc04882d7032643440b88f0104de4b920e0cbf5006243220a8c01111f605440e0842d08de27bc336878f077e28bc716839b1416136410b835505b907060e0815106e604fc57c8b050062004424d8b6501722cb4591862b16322dba0e0c15100621b4403690c882a30044018801f101207cc0a8842d08de27bc33688e91c5e02440c990d102e23c047b281c082a32c14018932f0062004424d80b902a22c8a0f9c01f00621054864407b87161ec429f956d19a63534367829480db004447d842d08de27bc3c7816502d60efc63681f511d213641aa898c80632274018889f15ea01b4109807b03e618ac008823d08963e84233944e847b01b4582421380da2fd498f41f3913e007c582407b80da1b4498f406d806200440368819047a227c03d837d00fa2e5c008835711f61ecc681832b061e231c109407d802210b40f98ae680f7227c0188af504e21bc4315807d00da01ec11e8fa1112a0c2439894bc86132c5c6b18ac884e301f403d806d047a004440c88fb0062227c3638fa106fa57ec68182131226002a11ec01111f608f20a8c6f10d4a31646d58041029a368c4a58adc80db01ec44f815100fa00441ab88fb006209c4227830916c20c3c422838b00d90c3e008842d12a605fc739800a8613227c0a88afd0f660f94149c6e723e109c67d080430eda08fc1388f71112909c67d088950e622c5c6388b7c847f23445894151887a01f43b48dc5006201ec467889f02a209c43c987c7047d09c6008842d06ae23ec4ae8c6d118e2a140b28cbf136505464678fa100862254aad827126b62eea03ec89f120e2bf403d8011113e241c404807d0062054440c95e905120a4c5e783090f9e23a430b883f0cdd0c2631280711f42010c44a8a790dfe09443788a5e8527004440486c715ce100c396843f1e020d2a0a8c89f0f960544018889f0eda1a5c03d889f0e4109c66898c712ab501ee1878031002201ec40c8271113e2e5a138c01111f60d5c1de838f103200c436384770016185c2fb407b861e01ec00883bd00fa0d5c47d82930c4a09c45c28b7b0d4a2f645a887c7192630dc88e8449188109c603e807b04e20a4e44f829320be0c22187d2db00210a4e008889f25b62bf2138c2930062227c3b4827086131da401888cf113e0c2457a87692bd237146a294208613004423b83bd06ae23ec3e38c9310b630dc551911d09ba369471682ff997e1a8203dc011077a0d5c47d807b1e0211e45ef84da80f7197c404801106ae23ec444807b243a4342149c011077a10b4237911c84e3233c1388b5d26b638c2138cdc5119e4d5c4b08afb0c5638c450a8191164d08f60f8829310ed04d686682b28063227c44e95bf160a08f40088135154600c4138835705fe04145d586631c8249145fb800b0bf24e0217fc01105fe0c2446a8449068e1d6a184ce3115f109c609a823d006256fc1848271061e2e0c5c683d180ae2d62187c031047a04d413887cb02a109c6184801107a22a8cadf835711f61a5c1878c3704e234b426e911d131a079425a8a551e0204143be938082a302bc57c4135ab7e2c14adf8031047a04d418486cd18da208400883570f8e23ec6498c370a2a26340a8870b0eb74eec021470b877a137471680148d9b00441ab87c711f6324c61b807b10b6233480f833914450c2600883570f8e23ec6498c37101201ec8a48f011982330a09ad5bf160a08f41a180310e16145409a830911f2197432c8aad07321a843668532861300c4af48dc5047a0a2457c8af315da2bf49c691971cc20c2209acdc505320ffc28f813505551c2e11e83430062145432e86590eb604345568f0121a1145611e843d95f224c457d423d847a00440f88aa307a219a421e907b17c908f6adf8b050a2a00c411e870a8f1f004421689928e1700441de881900fa57a46e28afb002220641ab8aff15e62bf46028d390436090415745158062004440c823d00fa57a46e285150c4a1e3c44a87f30e162bea3c7c0110c4a225457d8fa111d21a8c7ac863c847b004440c803106ae197c11e85148cbf0044404835711f60ef423b838f1e02002c30b9380871f07a423c84da847b00444049195047a3c049c087e90c3a185c2d78aad17ca4e2438b865e847b02643e7838e8063242c3d9801106ae23ec0188eab0a7e324c61b87d31352222c3c7823c8fa733042a44031921600441ab87b30ebe241c23388fb12aa2a8c40f88db0fa648747d08825135200c4582898b16f22c4c5198b289317189478789619c622df24aac01106ae1ecc3af834312c2241c4aa496195f6189457c8cb115e525563d986590a8a15245528294921701f400883570f6620643af890704ea340c654800b1226242c57d4953802210b44a3c17f09b1244e00881e90d8e0054260815f18d9242e7ad8aff15e618943d0850715da364c6948c110c7a1ac4543475f877a1d7c0288cde920f004447d883b10121a12424c665109123e600883bd085a11bc4f78e3b141e443c7168ed305b9052e1e581eb01b6052a34ecda50019102e20585ab0d3902ce87e80b311c91de63bc88eb9b4a166a3bcd50f1db22dc4532466d802211bc88744ef820a) (ReplayFast.packedGroup 6 0x3dd420882f70e5a100c57f8aed15fa1cdc8e8817703020de451f856d1a7231940c289a50f360bf4322440388de464c201415782ae2be24d9c81f0ff7204457a42c5a352204459141578936055c4fc881f15fa2bbc57f86b919f621a429487fb0dd63dfc45291d082af0d5c0fa87bf0e821f2c40389f9103e2bf457786b919f613846d58f7f117a02b43358411083202242858a7b12e6253c2e381b9058a18f40e488930c52524c0ab84491b4a0ff415d8ed88243048470e44898dc21aa424446859012234471a882c8b47168c5a042c595da2bf440f8aef1f424eec2308a791e2e1f2c80282c48517201c14542a1a3a238d41508d388a9f28940b28a99184914d604d883f0a9d119e41d890306ae1ecc342888b08ce39ba017cf4f107600bc3f48535243a31f24d5c9971d0e181a4cece6f02d126361ab87b30a2900460088a6a9317004454b468380221a0a04fc011013d031e00880c687bf00441ef44138022104a4b4c01127d11fd600887f48fbb00443ee4035802200d22ccc0110b31231600888c492cf0044a514899802222624b1c0112b1108b6008822c846b004411a40fd802203f24b0c011220d25760088dce92ab00446a949538022446233dc0110cf5251e0088a3a8db3004436c486b802221aa490c0112779244e0088cae9217004475d4907802235e247ec01114e10c36008830c91f70044ae448f9802254d2474c0112319111e008844691b7004472248d180224d1a467c011270d233600893ea918f00449cc48c38022511a44fc011285d17ce00885f2913b00449aa487f80224f72439c011281d215e00893d488870044221469b80221a6a045c0110115214600890be909300447504847802228a2416c011173112f600884bc9047004458d482180222d1240fc011160520660088acc901300445c947f780222e023edc01117411f4e0088b568f9f00445b346db80221b6a222c01108891e3e00888228efb00445c5475b80222ba23acc80114251a0600f890c84a3398c12886808e5b0594204817f0e4316ac35042c5849e0b12389c0111726214c32a89690ada26b45cc938720ae015469c470b8f2a0464899872f14721c2c8cf845b1b6609fe13f8a7c8e171e543978853023222dc044841f12f233ac45e46ff8d9a1b4e20d90e08d9b08343ca872f10a644cc49788a50f0110f64818f011106221430b843c8d8f42641cc46979a02453418b468d91863162337c89306c6348c490856d0cee396c4d689e50ed519b6354890c8ccf2aac32e45358a6a220a32fc4591ea50c9e3f9805f10761fac3f480dd0f6248746268ce481bb1fac06e8885064e0d622c9c5ad0fe1138637084e08a6b48743f445158fe6215c02f44e19c3a1aa43f98aca898f18ac378900d18ba348c0208ba489831ecc3f9805f10763a5a25accad00150fa600882651452293418b899723420fa2244cc410082368a240c4491ca5119e30b844f83de070212ac33b147e259c1ad846114f243dc3a382548897118489b80ba88830aec275443f90760e7e30f87b1073d10f61a7800a885b1b3c0e344158c3e1ec4441440392c64b7a1f2c01117022e847308a29268e309c5b3436980222cc40378b1a869733ec56f434786ae3e5c48183bd071e0abc6dc8d6e8667240c0dd87f311721a8ca7743219a2234e48e8832112410cae4908d84848f1abc24483e682cb05947378246861f199430f94ef0e4a005448194f0861320949b642e597b222546098bc2855b240c1ab83bd071e0abc780825f09c24db214dc755248e0bd45bb427191e2210c00f87b10ce6187c4458883060e335c391423d90761ecc6db87588447348c6e4421393f20f9a0fac01110fd07062158946829f240c41d87b10c3e0a6c06e8079149230e209cc90306ae0ef41c7853480fb05ac51290ad149101b61ab87b319c1004644e889f002100c64289402802300c409c806d0022202447e866707a601f481c86d306aa028642384d880fb004447e814f119900c615a803115a204e40508afb15fe1cc43d1806d00fa010c00889f90cce088469481c10fe631b4757875302ea140410f8bbe83831b1c0088ae7029f131c26040a1814204e609f8b048143028457d40b582fe002c053c1e909ad0286050801100da02d4053842d002207c447e89f907a6189426c83550e261b4c3348726814f02840538afe816b0dcc008806d00620f7433340a786d22bba050c06d0142004457683bf0ccd02860188ad115fe2ad403680a115f601b438180a700da187c39887a3002223f411089f915de189478785e306c6120437e86a3016a233209bc6f105ca316205ac01100da23f433384c70e51029e3d1822113f22bcc3128d290a0e01148c884410c81028657f8aed15f6004447e80a10c3e1cc433682bb002211bc47e80a70fb640343f98af506662122053c011104a088a050c011085a2bcc3128cc70a0e1fdc31e406d913e0ad444e80b50da22c14036813715f22bec4fc8aed15ea02840534137816a1b440188137219200440a78c2903e904de018806d016a1b4400888fb0172010c21681c103ea05fc2a38ca9071619643318343026e04e426e835510e6263447441f5802210b41a3840902ca31b20f9c82d11a50706018925b1b8a4d5ca2440b5827e2c1405a8af882a30f5c31e40b5806202e405789f90022126c048c6e111a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c3649063114e207c45e8c970ece1044216423182d602640fa83fb0c3e28942da86c91492325c3508231009e10fc06f85b084631ea41a982311b5a365c3b342a385f61ea44d482a3060a1b245248c97060610ac005430585460c121a4c2612a710a8e4d483fb0f52187c2058a4905460d241a995610716249a205c61f081e013c06f840a881f34dc9278b5b04ba0d3217dc3fb052a1ea4207816b05f6289435086c920c6229c64b8767088e10b67a6821485f7079c0b580990f52187c33987ab12021c9464b85b5149242b424182fb1b5a16c4350440f8f5226a4207830300160c143648a49192e10ae1a488850e3a221a182c9a90f520a54215430387f60a543d4861708561b245248c9705460c0c17dc30505f510ae0148398881f187c33987ab08170e2c20543fb87f601f6239807c87f7240c3d489a907f607bc20743fb92061ea44d483fb081f325c44188850c3a316a1fdc9030d9210ac38f8a20852b1ea465483fb19a6102c0b58a25052a1b2441d88071601102e3d48927081d0fee3d48ca9041e340c005816b144a1a843648a49114e325c9bb421d960a00e401781f50e82207c577821d07f60f6657893af08a22bd440f89f929da22ec6d983d9240e29ea1fdcaef03ea081c57f83d9903e14a457a89f90eda53b487e95071a4637244528f52843b207c57781f50f521c0c32383d3156a0f64527821d03462bc49d7943d08a2129c18c8a7687b32bbc7d08aed08c243dc69943d38cd2199a10ec7a9195204e45278da519a607a408684930859081e48187a90976087201cc0390569028645c87d90d46265201ccb05014200bc0fa89f9103e2bf401c8af50eda541c691817715e247d46e482e3083a292445d87fd240e2bfc2a7911482ef2bf41f1817680732bf4050802f03ea0f4c1fd938d15fe1cdc5788647103e27e43818a9d23ea23544698d150892445422d9179126e00e42f685f10fb21f8463283d9040e30621e9cafd07c600bc0fa817789360f4c57f8177068a2b4200bcec70016079c08080168807187c3da43fb900e1ad40b280150d421b2452485ad16020b44780932922090f4e40386b502fe12d47808a250b6a102c524417788f61efc0bb926d0d92325c51a40a1960a028415a43bd92061efc1ab838f021d0bae351832c814300bc05083bd103e1c0c4fc8afd15de2bd43b68af32a0e19aca7685271f5e348c6d4879b0a1619dc2b682230e76253c4da84191fca183445d855b05d613ec5c483fa877b028401783bd103e4ebc4fc8afd15e22bbc57a876d08a236cc45d866b240e088a1dec3bd103d0a4e48187bd0c3e201c0878a1103d20d5414943bd920607d43de861f13f22bf45778af50eda541c691866b1b920b8c2948a4915fe463c087429394921ca2050c1f50e82028440f93af13f22bf45788aef08a236cc62888bb0d82096690391d114f506a622881a90cd629da050c647005e1c0c0fa80a104b22bf45778af3271a2bfc39b879b0eee149446988d50cd6119449b4259920653bc12c86c9192d0286017890303ea201c12c881f15fa2bbc1498ad127ee2bb41e9832d0d46292445e835508220282196ca9907322ab42d68663021a501c085429395de201c48187bf06ae4784087882503d20f4c5dd84db077a2bb212cc90329de28441aa8a48844f20243e987cf119e366c41641c18f3a1e6c56c417786ae11ec481926d13b6325c0f7871f0381055e481871f1b4a136a087c807087900be57c802f160a207c37086a904b235a4109402f960a055c017817703ea1ea42018293017246a425e87a91952089c0878953065a23544128e128807055c017817703ea1c4424384028953204459b40dd90760372243c4bd0f5232a4113810f065a384c4128486844f1ea4113837b149d00be582815702ee12f440f81f50f521c4401784038aa22bc2017cca91a06002c0d1816b13f2005435188b9117a3dd43f982f715e2299c0178afe82ef05dc57c437b82d615d400d829482ef05dc40f40f19b2603c2124cd0304910a4e14987ce82ef126c0bb825983722c120bbc1f502ae05dc12c87a906f62c1424d87fa86f732a4669817f081e025c124428b8f5220ec10e88070d5a1fa4525956b0ece2ebc2e6425982ee43220dcc6a90dc22a547e6886882ef055c58281f506ae126c3d484e1037205dc4088d0315ea0926654817f001605ac3508015020e173c36d417795de3dfc12c817683730d5c3d4883b100e36b40dc86ad09521d9c2b28d0c82ef27e45778aed15fe397c5dd852902ee32120dcc7a910760a2a0abc2b5160a2be40ab81b8844f0594390822682af2c1457c881f02ae02e424d86b9189622f420890c915fa2b4443483450dc21cb457f4157856a2c1457c8157037306e440f403b815a1f3c46889210116263c8188d7111a600ec3b78248844f3b1c454800b1092120c20441b983ea1d0435c8cfb189636ac45e8f7505ee2bf45788a9d23ea299c3038a7b1272171c0dc863d0c8a075c113415795f2100c0ab849b13ca1a1460487cb015e27bc40487cf11a2022c4118c7f00820dec52f49ef8d7222f4208872c93cb055c201849b13ca1a163fd868493cb1f2c0578165297e26f62d286a08807055c2018af8896b0594a3187eb0fd22c0449e82d70b5610ac25a440383ea1efc40f864707c60d5c24d84e119f61ae46258dab117a) (ReplayFast.packedGroup 6 0xd5c002807117a621dc0f88da50eba1efc0fa415d856a00bc5828af9000a002424d89b282872d743e88b7b169a2df44338d88820f23443e7880901461f4a070cb2328462c84051c88f0bf900be15a802f000a01c41ce80e1120645e44148357160a207c0fa87bf077a11ec051935700a25534740885b00f21fcc0f7895e8147187c33281bb01e20d1c3b180a281c3313c038402f856a001400481f501c220a43df8357005e2c1440f84e115f100be002839d00e207d4070882900120d5c08387bf005e01441a1954d0cb21974086938a805f0014038800910520e741ab810701e2198c086810b005e169c23b800a820f096c8c140f18a6e14ec6d28fc681c307d4002800900e20e748c98b05103e2be486487bf06ae138413983570f7e04143318f1d1b4a18042a085f9110e325c0b1870481bf3dfc72f88b680ff210c47888f711c500e623e8bd2800b04fc002402f8a6e39d2002cb05000a00bc03f8b910071011e3e7895318b10016582849b01be0f8c03f80470ed200e43128af513f21bc462e84c71a4631640208fbd1cb6001402e80f10ced037e017807f008e1da401c8b051f42189457a86f1098e1f3480a881e805f01fc023803903ea00bc06f80e115ea041c1f08b0518b2112446e41078c4a1ea46418263175237f41cd851d1ba10386023807f0072045458281f504261f3c806848b1cb5037e03f802f160a101c01c40d598b21f3a017c07f03ea011c01c802f1206025c06a81e908f2037c1be80e1021e041c341861d0e55043e0f489030cf1038603f81f5005e011c04b8039040e010c582881f0c4a043c6098ab481bf07d4017804700fe240c04b80d508f204e402787a90c3e037c070828b109a124c4928a2f25be1314a5f40e1805e07d4023807f0072081c0708175160a010c40f810f8c4a043c0138af515fe14a462c900d064a088a087c3d515e9038601c81f5005e011c03f8903012e035409c804f08f2325c20a8a1106aa01e428889f30a3a1e141cd80e30c4a194c57a40d58f5226a495090f90ae60df40058543253e1c8c39588830332325a04bc139120607c41df8f9f012e02642b040978f5226a400587890ae6185c13485431106531464b80d50ee501fe0fa802f008e050c0fb829500fe043c0b7407f83ea00bc0238039028607dc14a87a9041e01440b782e707b608ac04b8161100e325c40d8e6900fe209443180e105721d8c2d9407f82ba41cc25c80c9033601fa0b0c05105ce0f6c1158097046e209441d80e10a8a37740b040e18972059c06480e1032a2c146ec81c685cf120c71942378f5232a48398db702ce12e406480e1033601d42d785130ece1fa410a416f83ea00bc023814303ee0a543d4820f160a0b9c66983e1046e05bc3f98c3d103d08de2e0882506a204341cb416f85ce0f840b7810d04d20e549d880e100ea01cc28982370ecd0b9e58282e7104a0d4490c88d485cf1e24641824117de3e841c08aec83ef07d43d48ca90016293cab68d0302de1ea43348cff0cb9050e0178039008e07d40a1830509361d044fc881f15e61abc312863f117a06141f3863d1afe22e44c182f70a0607dc39f8a7a852b025c3d48ca90f81050e48187a9195226a40058a4f2ada55ec66e900f20e61e242b5834f1a063fa430e8053192e0c3475883dd0cd233fc0a14047808e0ad210ecf010fd107b63de861f0ce6100c1a0804d078618042b195b500f207b4309410f82de0f84077c10d0de5011e58280ef008e0f8c01c89f9103e2bf457886af0c4a22f445c841d083e47d484582650d2e19dc2e385bd129618b2077cb05008e00e401781f5103e2bf40778af51d322bcc10e810e81df207c4fc849b07c600bc0fa80ef15e60a5423982e706050a5640f81f5005e03bc57989f909360f8c14a8303956a18948b79015209a304c4c142e783d2240c334810323ee1c9c0e3861d03261a0a14ac9030cd207c4147834f14160b9c208913d20f503be18280ee843b00bc23981f513ba07a43de890322de405420887f309b20dfc1aa901f1c5e32b411b850f0ecd043e07787bd021e154c481849b07c6087480a87f30fae40345b1834515b50876481847b03760d5c7cb926d192e209424088d481df087414a80ef009d0a56a7586650f7a187c48185850ac614ec341800b069e113a10ed4eb0cca240c23d83571f2e1a0c0f7885f089d011e15a8b05103e0874023803903ea1d044fc829515f90876023821d0071011e5828047007200bc0fa874113f2207c57e8aef0d5e08c457a8303060b07a4481861f181508c635794ed18b23ebc45788bc808f0ad440f804704621a8c01c81f50e8227e45828afd15de0c0e579879b117222f417d84190836413453d4047903e00e40fa83030aa608c43518741160a2bf45778af50de253b462c8d5b2062118c2328faf0a56011a181cb05103e00bc11886a315fa40bc0fa8aef13f21ef4351810f15fe0bec3ce833315a10bee45c88bd083619ac27642a396562c8c74c8b20852b2bc42288c511b661acc12cc259242d08c6118803903ea1d044fc8b05103e2bf45778af30f3619ac826901522de106420d84ed14f508c60fa874104620a54582881f07b22bba14ac231005e07d43de8039021e0e4c5824231805e00e4a75905d103d087682e91a8807307d401c87a9005e087414a82fb054605ac1188a250d42)) (q (ReplayFast.packedGroup 6 0x1fcc02f86a30d5e45e4187832c856b072415a830d943a2cac59f942d05f7105c6288db30d82083479e8db107822f9c25342b58392034c3ca913305120ad4149805f0dfe1e5489982930fe61cbc51c864705f60c0c19686a318a222f456b8b3508360b045ec43038cca35b432c865d1e0214ec29b93f502150bee002872f04ea0edc38582fb166a0cb4283920b0d46191410d913f11790bee33287c70c3e35b494d8904856b0724397879510a6468c51c82892266034c38183730c8e2c7c0be869714562a748bc88d714ee0d941b682c11572072c0da89a1112a048c12280b71255072606980b9056a2e345948005170a0bec570866b14321c0c8bc89031a362b1418188b911761a8c36086c3052a10643948065169e07244da88810c76435a181cb85042245bc845862502c21abc20d84190c7a171caa942fb800a11dc50c83b512060d5c1c782e7001622e480a88bb0bc21a8c36088af15324dc215ac0d301720ad417d8b2a8173496c05c95e885f7083417d8ae3143a1c0c8bc8ac705fa0a541088b5111720114283910b0d8632e217ec6250d5e45ac2f180cd0df90bee17d835705cd0bee13a88b911761b0436180b920421cd215ac0d30e5e1e541448a39056a2ccc168821122f218943578acf0bc622541b186fc85cf001468d8903076a0e3c16642d18e5e1e54a818292859b1fcc02f8f0111110ad63ca828901a644cc02186ff04220a4a158c23b135d0a563b080048423001402f83b5120608444e794ee85271e543978a391176491c20d8501062e18d45374211800a240c1da87f300be07b64e7832c81a7034c423880923521f6c3be87f70cd6397c056867703da208442b81d50d7a243c30741ed90121f6c3be87f70cd602b472f8655134219dc498872f108e191c0f68825119e07fc3ad811b048a1fcc7378915148e05d477a833a83ff00141da88090efa1e541fc872f0c8e11dc1ab81ff052619643f983430ea6491c67987c704360bf46c382b083ff09d43be88090e5e0dcc28e80f10ef636143e981ff11f1034e108925b0512034c13c8a5d05160014397824d0ffe200432391a310a6096c06f86ff16762dfc1fc841716e9096e1268b27113e2c7c50f88be81a70014108925b0512126c0698b8d16f22ca499e8cfb10d224343f986e102363c0441f89e681a7084492d82890c8e096c5ca8b8316662bac4b08d070e5e540c7bf83eb058224fc2f188950c7e18f41b180f501a5096e24d821124b60a24092820d04b62dec67d86b91efe3dd42a6919b015e1fcc02f88a51b6a046a12dc20d22661cbc0f680df0dfe2094433811b0fe639bc923863502ea14042c8411b800a0ed449e8bd50fd21fac2d582171b4a046a108c275042209e452e8795049a297413c828904b60a2e599896118a22d1a12dc80104b509e65bd86b92a79096e3858b1f01be2cea108c00508ee096caf4835701e203ec11b93952bd21e4c1088b79267a33ec48687f30cc6043413c42118f2a2cac5bd820d19f61ae47bf8e5f1eea153419d83170e961d343a1867711be18f446a889312220c7c191821084b711dc144825b172a2e0c5998b8d12c20d5c7bf919b117224343f9875913a60a2c149c00507f219643318343021a1f1c13ccf0104f10a2e397851d01e21ddc0d78b590bd220da12dc0050936049414483b704b62e145bc933d0cd633ec7bf8e5f015a0bec45e890d0fe602bc33b841108320cec2e384230c8a07240658ca706e236942d5940c84b7001424d812505120edc106825b16f633ec35c854d1efe466c3f9805f015e3dd445288d5104a24f45368aa11b49096e002820d06ae11dc0f686ff01be209443383f904b619643318343021a002c30a82818b56180a12dc0050e5e0edc28e80f10ef601445a6824126fd04965958b27113e2ca48d18cfb015a22f467a81251b56181a11bcb6d172908ae0b086ff21162c4c9f3835b08c229e41c18c2b07d9084e10680df15be4fdc5884207908e20248d487db0efa1fdc411887f0f2a1cbc1ad81811882235462f91d11cbe29e478b80890a160e0c1f68973129e139421d906f0ea907de37f8b7b0dc204aa0fad0f71a4d07b699388d50482112408d419b971a2de40ccc6a9138100260048b3282fb2cac5008b330e162ca20bbcb3f140a2cf458f8b4716761e540b7c20d01bd059e2148e6c82c311943c0415daa0e088a09fce4911e904e64088b0c817319940788658814722a41688a48812f2a6400540718df6119446b402f822a0f9a004c489164d001615a8005001201c42b4802e80130024017800500e204e45688097298e0ad204bc00500e200bc004809703e9002600280a300120ad2051c2b515f205f4002802f00e24b6c414839d01722bbc2b09265252e211413494c50a8615cc0fa402f827e0ad40ae800500e20e745828afd005e20a41668357120607d41de847b0f7e2bfc0b391d10892136c26a830d03de11140dd8608805f2c140178af515fa0574381800500e20dcc08a816115e23b941d681f503da2bcc293879b111e028c37c91f50c71058608a8b05103e00bc57a8afd13f20574381800500e20dcc0b08ad10f3a07d43b683e71f5e541c0bb8d2315de19ac33b894b02de4f7c57985271afe46bc50d833b14b23f94140841906c651c41fb416f960a2bf40ae802f11a65324149938c82cf11bc53f41619206) (ReplayFast.packedGroup 6 0x96441080630da21df42f98153040a0b420a9c0050efa1d6c3fb8809003e1b443e781530c561b748d886ab248e1ee4a2790372b9602f412b4205840a0012096c17d04b20b94165895d103209d43fb882100c6007c41688090da21df41ef87950d4e0a9409691a9108e208c4b4945703aa09fa096c77d0fee46a4368812d248e18944c585e301e90b9600288a104b2018c8d486d10efa0b34168c8c50fa50b363fb87c7009a18945f687dd1f6e1f3a165c03700c509660be8258856b30441f3429380be22e43548b3b010e2c9a12cc063047f007c11dc05f04634054368422b9652081e51c8a3e83ef32ac04741a38c8e1c0c1a88e0918be2094419893d0fd61fa449b85a50b56068c00582d50596292460d80788393026448480aa838323545dd88a50a522c5a03ac00512060ed403a81ef0d9231e438f8da48353035c0a341a183822d443d38ae280c7018c0bec8a10009025e3518cf080c7018c04b8847101246a43ed877d0f9e1cbc0be4097812e018c0d48b95145a2da45998b8d168e1cbc3ca841718a2466490b8d2f1472333c2f186c3183a1d6418b89d3034208ea0d4c097035209645c241a9812e0c3404b80630e5e1e541448a392346072437f80df035207d60389509116d07265918b1f26c22a747008dc883532cdc5ae841708a20f045fe4097812e1df4404872f00c61f3c3ed91a9108e05f649080bf912a178c3ca872f1f1a0d8c69191ef0cd60c84624866e812f00140318097017e2e145c68b2916be2864589823f06b611849e08ae106ae240ca1d8ac5003a550c9468231024b16d430e85f6817f025c03180bf172a2da45998ddb163902fe04b8063017e04945958b1518ce2d82092c0bf012e018c3978795051228e48d186ff024902fe04b8063017e2cac58a8b610177380c1ad846121e21cc405d40bf812e126c031872f0f2a0a2451c91a310a602fc3818125025605760389509125d04965918b0726c2380c18e40bf8f2a468c3978a390512018c09280df017d04ae0738b0c81cb4d140954097800a126c0318097170a2e345948b5f14322044118862316f25424335822305c610642948a4911762e1c68d87f301ca30e403c40e5920629242d287e90bbe3c042dc851703d2529433c4097800a0ed424d80630086025c50e8b9516c253b4408862316f631741069509114a088c62c88d5062220bc5c789031a36273c39187290bee30e40f485710015025e02180630e5e1e541448a39012e2da466785e3112a540ca848363062e21f460e8093134e29bc36b82fd13f5025e3ca82890086018c00287950e5e28e48d180df017e44cc37f829300be0ed41738903069e273ca84872f0f2a28e445b81a3012d02fe5ae8d1302b9018e031864701ca02fc5f7817d170a2e3459e8b291626105c1ad81c922de06a20e4cb3d2256521a0bec06301ca02fc5f7817d172a2ccc5a38b1d0e5e1e5420b835b22de36cc8cb8a391a5e0fd41fb87391db905f603180e5017e2fbc0be81c9143a0bec59f41c980c6039405f817d17de191c3ca8289041a08ac06f80e705f62c220becbef1656280458f8b070f2a05f46838d671b6644d445b40e580c6191c40491a90fb61df410388230e5e1c0c1ad88950c4a039a05fc0630c8e039438180bf170a2e345948a19162608ac073c46106b6039c75640bf81ca1c0c03180bf172a28b45998b1d0e5e1e54168835b00be1ffc8cb88950c4a07240f68b5907ae2b3c028920b055a07d457540bf81ca1c0c0318647017e287459581f7041a0ac617e83e683ef2cac58a846106b604ac073d0f718be039a05fc0e500c644cc0fb87030f2a0a2489986ff0526017c3f991a30c8e07240f68051017e0ab40cb843d03460ac42308a7685631e543978b0b0a0e482c569821f0f3e0ac486b42ad800a240c02f83c906ae28dc4e7918f059902fe55b80bf049e29e20fbc72f0f2a28e414480e50936018c583919704a207dc45c88bb0d8628fa128c71922dd07de002805f0fe61e54397870303922c84283920b03da2ae402881f515aa0b941ab8a3706121c3a0fac21f0f3e238486b41ed800a240c0f883cb0cd2273c39341c9800a017c48186650c3e0c14a77872b059a133c4e740e58936018c0e48b85171a2de45948a1916264f9c99e866b1cc202b41ad8a791e2e209c45e880312ca03920e4c06303922e545c18a2d16662c74397879523363dfc2a6835b1472019418b8251112a27641d589108393018c0e48b2b16f62c5410686b91efe39842a68f7506b607d20e4c0630c8e1cbc3ca8651234628e4429812503ee037c5888c5706b6039e89b893681a7001414a83b503d9018e0e4877d10121e5439787db2352211c069866b10a60ab441088571b62233c07392470a0221ac093862502c2178c0318894824f45e4181830f0d9239ba073c77d10121e546d888cf23a23cf439788530cd6481c0738d0113922f8c40240e78efa20243ca92070fe6211c381864722f224dc181832d1032072c0d881b50fa61a8c09388f917b2011444980e704020ff2156c7db22f20a5440c88090efa1cbc3ca8853108e1c0c3e9886b11f233cc10d87f3055a1d6c7af879f043e170c158860c855b00141da880906ae0ab415788cf29fd07260e482b5170a2e3412ccb3d165228649ec8c511b661b0412c42b58392034c15a8b95145a2ccc5a382d118a2))) (q (q (ReplayFast.packedGroup 6 0xdc486b83b9157509fe031811310761b443e5876904fe0bec3f988bb1226010c90b82ce85f71b4403187cb0ed20dd43f487eb0b4a010c0af80150d4622f46288913059f0be45a3427f80c6044c0e3807f047209c48bc804301621fcc737921702ea2cd459e8abb15ae442c1818cf28163018c08981c700fe09c4021883b06ea1fa43f5893d0b4a057c00a86a314924eac45e88b918a20b3c3ff841b166a2b5c0588f8917b2189c12b415f927a057c03c9403059e1b3c005415f927a057c9fa816284e31b4425e8327049907ee002845f02b209a404780d72761071e089806310761b4403f89c50f66124409e8a5304fd062e41d87b314a504f63d9883b0f0e41cc6818db7257612e4367865d038e032400a813d0e3607ea089c0050da21f2c03f8063031609c402982fb0fe6202c737880d251a0654089817500fe08e460488bb11721a8c1838b33171a2d645758acf16d22c7420c910b19e6011486690c306250c1e03f837d09360c1c48189ec860f018c3b4813905f22052089c005079607ac06d814109a618440e28112832b0014405928d101a39bc3f98053076a01d42cf88b902961a8c59786110eea065426942fb831601fc031827110761fa43f5820520c626fc3c84271800a062c03f806310760f244e287b306ae00fc14e928d044a1fcc40688b904e201443e28ab100522fea138c0050d4601fc1ab849b0da2018c3ea81390dc6227a112c83b1289062e03f806301f208e436887cb0ed208940c587f31cde22e40ba82fb008609c45c68b5915d62b3c67986c1060746047b98733184509c6351827105f22c2c5698b13156e30e428386050c310bee03186d10f961da40f6804312c20be4483418b80c603e411c883b0da21f2c3b487e90fd624f42d2950f137e1e4428e804305ca062c17c8b5915d60f5c8118ace85f30d6c22542e5800a4a341e5837101ae036c547418b96162b4c589818b156d09c6483834306d5089600283b5040a1fcc40588b9251a1a8c3ba886f19520032102c005076a020c1ba88ea81f320ec3d98d031b6e3d3483992bb09721b3c06486a10fea2672074c05f2029029e2f1836310f9020e00283b506ea369442c94fb28960034517826900161b2c01e407f800a018c3d880e90c3e029c041801f108623c42e2807f01f2083c20a888b011a09c41c68307091e06fc66b86788107029c17287f3044a22ec45c82051bea05f404182f8840b029c17287f300c6089410288bb12262fbc3d88f4f11fe2ed2112c2e50fe6405400280e90c3e029c03182e51d5619cc11287f3202a240473742e5800a018c17280a701d210fc17d88a101050bee00280a700c60b94074843f041e0896450805f117637d445c82251a750b9605380e900c61ec417287f306060c2445d8df5117205f417d4309800a187c33988a1079e0134ade85870bb61e3a181c00505ca1fcc053820517de03a403187690f963d3c01f8e6f237222ec1a88913176a0c8c25289e885cb001405380e900c62284172805f057e22ec6fa84f305f71abc17cc0a700c60814074820f044a2dca15fc0050c3e1ec433983cf009a0d0498a82770a720afc06b8c0685cb03a430f80630f6236b41a9883b139a1faa15fc9a92532002a102c0051142029c03180e91a82081402f84f311761abc6fa822526d62cca112c8bb03123024172921708322cdc03886231b92010441782bf04490b9658f8b23165238047138263a1fa299a102c1091076067435788b90fe60e7a0cec7b1211209a427e8f4d0a7200f408486cf087e0054064819d1cdd04260028263076e0422053c0051142001403180e9014e0074102820f00be243445d86a308220964027810f053f1ec44d48f3b1c2e21441a7835500f2002c2ed8d2a84b300147cb8a4327090816481883b029e387c20a40a781d2018c0be800512060ed415e87b100be22ec20884fd08f2029a074c00501d21b4400f90151142017a074c00500c61ec4074820504b2228413fc24d0fe609fc5f784bd00c652c441d82e5110a00fc19e8e091dae0a7a172c27f097a018c17c82e5168d0be60318e09053e0b96193921684ff2ccca118e08840b001407484bd00c609343f982050f6220ec4e290f9110a29a41ac4259800a03a40318f4f040b2284a5840e9800a018c3d8849b05ca00749ca80e9040a0964450827e827304e458e427f84fe0be45c18b8d163a242c667945e85f350ec09cc139162103a6002806305ca00747a788a100c6243402f8961113e526c78b82a501d21082172c17d0597001415e8579050e14243d8890d00be1a8c80a8e0f009e09dc42c8a2f00290af600287b1076a24947a6838b09fa14e401e8858850f00143d883b5124a14fc97b828680f73d3c03d42a599f62b0a143c005195227aa13fcb6916ba2d7c5868581041a397c2a68f7f08c243dc19d897684b32b3c5618ab718e22afa102cb331572508c5838b2311a6358c70288250a3a1ba4325412d8d462432031c12d04b22024031801f105a1cdc8d486d1002606364f0882282a723c430f87c70ce60d04026858709e24eb2009c8f1002504b612c82cb1042018c00f882d2352202436887f7025a1d6c3ce815310324c8c6f782050fa6063450185ff0ec908164ae88190fee20842a988470c4a1a9434f8d690e2a1b7c14385bf00c2298c15e82f882a70014450812d0596) (ReplayFast.packedGroup 6 0x30c0cd86d302c606641e8416396f61b345c140c3800a2284004804300e257a423b813706ae0e7406183430cb219742a08a6d02160e4411482ae8187001423b813702b2041413982410cc614742a0860101ae03240b1883d00ee2ac406181139b8a033c40b40c38b1a2a4a038c00508ee04dc2f088a106ae09d41b9849b0f8e13bc06186af00e2044c5bc8a1502c3083417e4113921a36040894137800a551442c41138c2a20fc44340d5959e24c456240c3800a13bc07887c7114211dc331810d0016178430a80bb0186209432380cf16f62de45c1820b23462ec446a40c3800a02ec1ab88870c0621442e885a7107a0a9c06140cf8d72243205dc83f050101c65638acf158a2b0c1d989850d7236ac8d1860680db27c45638acf15863dfc366406983e2050406586d880c708b4416400982fa00248d4806300d201b4368801f11f606348d4406d8efa01b43e980cf003e23ec679406da53a001436887cf0c56023434d875b019e1df400f882d11f6439475788950ea620842e283630fee1b7435595cb114501a600288a100121f6c8d4884700c61da43be806d1042215c03887d30f4236c479e882510d602ec82681610c4a0fc45ec941305f227a4344882306460c6418f8a27094e0ff43ad806911220fa467940bb80c600248d4806d10421f6c42b877d00e21f4c3d0886b01aa1c0c3b480bb00c600248d4806d10421f6c42b877d00e21f4c3d0886b01aa3cf46d88847026e1f3c4908e011f26032c089882d1a520bc2089c00500121f6c41087cf1c0246a46d887d310ae018c3b487cb022627a43ad833f1f0a411c253821b008a104440c83b906e104de0028703104a1f4c323917910320144073875b0f660edc5e692bd25620d2442a81c52575039e02290c3208e29da06ac7db1e7a1df442387f711a248340ea84211046035441688fb132234a449d833a81ab00149068f3d1b621da43e589c513d21d6c19f8f85089a129c256821b1032104438383b9181901c600487db00da215c8d4806300e203540fc407180121f6c03688570efa46a4031876900e2083c4908137041e1f3c4108e010efa211c084819d0d3620b447d91ef05e101c6004806d10421f6c8d480631b623cf44128fa911a101b6004877d0fb646a4031876900e21f4c07388c50c4a01b409bc82306b63c3c17c406d8efa1f4c3d0886b0c4a504c36c8057209a211c3b4806d22f24b6c3e7875b026e131a036c86b0fa61df4423881900a20334036875b21ae26bc4d8899b10ca0cec17a8f4081cf1df43e987a110d61f6c3b482550e0608d405dc8230176039a11ac00512060ed403f89cf0d4616d411a8645251a2fca12ac77d0fa61e8443587db0fee397c05982550842208a059c7f70efa1f6c42387cf11a202cc63f42558fa602c4082881900a20d0c036875b1caa408a038c0090efa1f6c8d4806300e207e412a887f01ab083c06a4255908e0af46a0887b105a1f3c09b875a83f318943be87f70dc21a9434a8c410e621a3c44a40718efa1f6c42381f90e06053c107882d11f61f3c49090f106b60d8487e882300e221ec34d877111ca3d4c33b41f98efa1f6c3fb8e5f03f2208c21083e483f31fdc24d877d0fb6211c1b982bd11f60a1c3e788d118fe43f408b41c18c46088a004c0051142002203fc2550561002603f86d1001203a2058c005076a0e5c61f866308f23e5203fc00900fe02c40bcc05f117637d40bc8417166a19c459e417996521cc443c4175966a1e8459e412b971a2d641eb87a11d6d02c6004806301021abc03f8271001205e411c827f093602c402f88bb0832106c4f1806301021a8c3b481f90e060ac40ba812b00e206ac87e81c0859f001448183cb0faa07c41a783550e3e135c00581c5028217dc06d94ce8563001468d85f684e3002403180810d5e018c03f800902f2126c11c80b10c8e09fc04086a303f21c0c12a827084ff0f5c75b4271801201fc0738b0b1626141c9ed4255800a240c1da8d1b0e5207a44d481cd001a31e42ce90b2839b4b340e641f980be071e99e94b30ce223a20bcc00500c61ecc1e4800900be01fc0fc88bb0822383c48681c70d4608ac48188b1021e12c4028817883f300141ab80630f660f24004805f00fe1d7c0e388bb082224340fc822ba67a1e84a5941c7800a018c3d983c904ea126c004805f00fe1da405888bb0822106c20c81c703f3240c4589385096201440f48179a75205e20e3c05f1176278c45c88e9120e258499e94b31d5e141412a41c1862e265c0e0417585f22c5a058c05f13c6243445d8189165a2ca4398919904550026058800900fe056c35793ab18a2083450282b082b72c8478f8b2880130024031830101621f2c03f87690c4a056c2638b491e162d7a0adc3d707aa2da2004c0b11c3e00220a8c0051cde20ec3d98d03195236dc839800b01b2056a004c0b100c60c0403f80090f961894357817502a21abc312876905f22c2c5ec8b1282eb2c845ec8b288013001403183011076126c0588373076a00244818d1b20ea4f8c3f487eb05b607e4abe93f48013405400486af117a0bdc3128cc507ce0bf40cd411397ae0012058c11300fe071c05887f31176018c138870304fe3024737817512261b2436880430dc652420bac175008600142088239082e106459a8b3d15ae141c88591811ee60194065821b136a)) (q (ReplayFast.packedGroup 6 0x1d4c9ae418d8fe606ec02882ac82af0014098802f003600241ce801d116204949464131800a04c4450801b06ae0b9c80a4131800a228400d835705ce00bc0ab8b95171a1cbc3ca91c3000a00241ce801b02620d5c03a89030f8e06ec0c685b5109620f46d280c505fd063600d8009073a06ec09880e10ba20e620abc00500120e74450835705ce346c0ab88b902df1a8c2fb415792063e5c0dd882502ae37644254157800a04c44818e25096203946d241219176104409040e180ea0382098c00506ae07c445881570b6a4a32017c0050036240c004839d005e04c4768857f003a19a40f8805302930524081828f069e137426d928d089223b483d4131800a00bc00d890300120e7468d917902c604c40be80a9032e40543f980fd05ce220c1a7883f026d02a60029179009e19941828e8d237e53ac00885d9251a1a0c054951882c72bac1d88ace826300140be8211052a065c03a8d1b120600241ce88b911761a8c208872902420d3c1aa84bf026e01e4a7d859d039209ba090c88b192a1352017c005003600241ce88a1005e048405c87e30c4a1abc098815b0c7a009c1f383a90da62c543668b128263240c7cb81bb104a2354224884b29dd0486002802f1142006c004839d0172048402882ad0fc6001400d8051146e22841ab890300120e7445c88bb0d46104439484b103d211249d4849911aa023c19c82af140e086c6e2934124164d32090c0050172240c637830529de06ec918923d149102e60028a0d116100be00288a106ae006c4818009073a0b9c1c780b908ee24140178b95171a0f5c8f34111800a11dc09b917900ea039435185b511b23dba072c07514820386002883d018a0052053c0051206273c54c402f800a006c1ab88a105ce40540028477026e22841ab82e712060a5445c88bb0d46104454c84b11b8a112446a934119e64d3200dc01b005e03840be8005001215fc768801d034203943e480a705120e9c1098b1281c30014017801b04ea2284070801d2bd2029c5ac8289172a2ccc5c18b1d16d22e342938f7f06b61cbc3bd8895147234d41278c32814f001400e95e9022a029c5bd8b791622315c5ae8b4d058e046470185f50cc10386004813115720ea458340a7800a0394056849b0012045400e95e90512029c7bf866b1cbe181c44b898508460ecc44d835b08c24012053c00928462c8c0708b2111ae0ddc703402f8036126c01780a702fa044208dca9503320ec44fa4111a4b60a240888b650d5238740cc870d172a2da45c685c30e5e0482088cb79164e1b4c0b140a7800a00bc00d88a1014e2e545168b8316d22e3439781e30241029e002801b06e600bc450835704ea126c0538b7b16f22c9c50a8b5d0e5e1e5431586f1112a235c7d785e306c61194231832a814f13840cc8793051100be002801b005e04444508b8316662e545758f7f171a1cbc6838ccf2686029c44a4111800a2284017801b0936002492d82890222044c162818d07622b8c0b78ae0822300bc92d801b051204446898b7b16f22c9c5ae8d232a12083445b411180120e7406781110b4a202c720821c822304442d685ab000a36940cf8859202e5312088c193073100be002801b114200bc5bd8b7917062c9c50a8b5d0f2a01de10681f4805f00144508373003600240178b95171a2ccc5b4872f0f2a3dfc51c8077159e333c4b093430bc6076c6a84077800a28b413a849b022a03ec1d98b59130e34d419d402f800a228400d8009073a00bc067807703b2046a03bc5a500ee202c088922283b316b42d5800508ee04443ab88588237046c0c9c6db03261a8208dc0050eea43b4055402f800a09d41b9849b0012045407d83b32bd226144c3898912b20a241628e5f1efe076463984230c0e0cec335820d1709006e24d8009005e046c76881150afe021454a801a810b2b7c1d38b10803705f4002811b005e0024768801d0342010c144801b16f62de41098b828037001408d802f00123b4400e81a105120454021849b1efe016407580cf00da209400d406da7ce01b446a401b8186021400d854b0cc6040c2ac93f4810b0214038411b800a00bc0218009114204c408a801d023657a40eac28907cd04c63f18131033b2c441d48ac282633dfc72f818d07522c544fe81311625063672f8f7f158e27c45628131815a077208dc005114209d401780430c8e045400e95e90512046c5bd8b7904662e0c5a68b1118ae1cbc42991332a120b2414d8a8708c206d412783888237001445080cf000a010c017811511420074af48f7f023601661448b95171a258458e83d70e5e28e48cb86452a06016208dc005114200bc00e95e905120454021849b01d61bac08d8131104a4f9c46f88d48263001400d80c300e2152c2d286590cc64a340988f8e82370214350839911b6064c7379222810b16b4556808480e31a84038839881d717947568906818716ac3508a9900e3064c760406d8dd6237a017c0050086126c00480710186228492d8289005e496c144819b022601b40cc83b115d5030e0028071008600241ce80c30226228400280eb019e20fc2d5811b15321a840c98e6e82272b7c1d88ac281d7369409b94fb065e405c19b8bd50b26033a061c00500e205640828c2f01d63edc12082170342198c28e8aad0c021fc4450811280e30014021849b0012228403895e90512) (q (ReplayFast.packedGroup 6 0x10c46b800525b615e4029859f029623ac4228e4100ee55f44848bdb00e204b203bc005029639044758077028e531429985a70d4101de00280d726ce150c2d392ad0db62f6a021c00500120e74475844929f630fc13494c50a8617842d384f71d46146c10285b7008622bc45a400d803600241ce8077017e0d0c00692cd0cb10036002800d29f630fc7118269021502fe143801a80ef3ee4002402b8eb60ec440c401b800a002400d802b17de00bc03b88a1001206441d18b07162a27f45868b132ab61cbc05f4191963e2cfc59e8b090e5e1c0203bc0051142002403b815d24fa06441d18b07162a27f41f39217010e1fcc0d14191800a002403b8ba7074205743348275140a2cfc59e879503ea0d043e380ff0cb901de323800902ba05f403b415d90420e8c4114077801201dc1d18913153d01de004927d163e281459f8b3d16762c2435c88d71b561bac164402f98c22d1a015c01b001200bc01582df168645e49318131000a2284004815d18a601da0aecae3075a2cfa03bc0091f5e01dc1d68e0123ea2b545708677242e541c3ac40779f5e2c7c59e820d02b900ae002802f06e6006c0048275005620243ed8821075e20640b9917902fa1f4c3e789670efa57a47d7888f234a1cbc001402b800a006c0048191035e05dc01580770f2a22840f14077800a2284604800903620ebc58f8b3d00ee2cda0d8cc0915722afc55d8ac5041a07e20d7c005032209d4017801b022a05cc0be95e90362091c0d741b198122cac5ca8b8516a22d8459f942d082e36c4106910b0c4643f4a838e011a4e178c049831f06c60fd20d7c70303622da45c68b59199e149c8d7872f19ee30740d784e8836330240fa91f503622d7c5a790fd041506c68fa872f2266214c0218451082e3cf40ff820b17fa2a7428381b105360fda105c7031c0219820ffce2718122d240fcd5071c0222da0fac1ff1669064600288a10012006c017917902ee07d4004801b005e45e4015817703f20a240c883e683f300248bc81770c8e09d4381828903f22d2c0ff83af181e47d455c872f0a0e442c79e8451082e2a7426f829b1f8624da0ffcb1f167a1cbc602910b041a542426f88b7150e2294003820111ae06c44e841f9824e19943dd94450cb107d63ca81e3958a0ebc59e4191875e2c7c37f8b3c805700ac5a34177958e0ebc59f413190420eb43ad411795ae360c56f40d590222cea017c01b005e1f6c42b80d501bf234446b40d5800a00bc004801b10420ebc40c88091f6e0cd40ac845f0fa6090424a879b1bba1474643817d0ef900be002801b022e0014017801b1142002406f95e91f6e05dc1d780d51585037e3578289082640541458a5d293e20043ff908b0232037c12d402f800a006c0178117822e228413c879514b9045e002801b04f20a2c08b88a114b9045e1268c090e5e20043ff811910a6096c06f8b5d1a2602fa017c01b001200bc0be8177075e2ae47fd8ac2805f001400d8fb7066a117c08284950cc6070c55686a080370014004839d0036202408b881907620ea43ad882311421df43ca8131032200ba0eecf011cde22220c8c005114220243ed87d306ae240c1c78d1b0efa06444168d3904820abc10d88f88323240c78088ef111104c6002801b1012002408b881907621d6c450877d0e5e1e541d4882306ae1f6c8d48847073a00bc481838f03763e5c3f988251e0220b409887cf124206440edc72f0327076c37c8bdd0325076e397864f0a5a14ac0c9c8950ea21f641b18361156504c623b8904805f001400d88090012045c40c83b10eb622843be872f0f2a0ea441187db2352211c24d87f7023202b472f856d0e2626940ff802e822f001400d87db23522024004839d022e208c43f83a70eb622843be8131017224843ee4131822a1f6c42387f7015a235c37386ed0591045e00d8809022e1f4c3ed813122f2055c74c87ce826300141b9801b1012045c3e9879b022a1f6c3fb810702b2117c6178241089234e462088d5105a20940614121800a1f4c1b988090f3604543ed88a1020e0fe43be411782fa4f7c00288090efa1cbc07d925b003a0dcc3ed884709361fdc1fc80ad005f1f3c468811718fd006e0048131005e058c00d817d24b60a241f383b115c62b8437f8ad4805f064c00dc005026200bc00d890300120e740908ed10afe00740f880530343065c7e084db251a11244768e70832f00141aa8a49059e4b542fb4121800a04c4017801b00120e740ab81630342072445080051a36240c0cb82e7024106860048131073a006c0ab8163005e05f40e481a103b32b841d88ac4839300140ab807512060d3c1aa8a4900f219e408784c90016167405581c9018a18420d0d25b0512240c004839d05ce0e3c45c88bb0d46062420884d50c6a1b042248da511aa1cf46e2804328e628e444a85e307620d9a0abc0051a36240c0f887290b6a292494683550fa904c6002802f00360024450813102ae07643f181a1273a076c70f81ba83b71e5415182890dfd07660ab8193805e063608a824682af001409888a106ae006c4818009073a055c3f1818d0326187c3e3812083432b1c1d48b14833f00149468fad270a4ea419c846a8327001400d88a102ae063400481310fc60d5c0178903073a57a40288a37117610449c284b103d24ea424c808f06720abc503821b1b8a) (ReplayFast.packedGroup 6 0x126c00483e30072026602f890d116a278c99e94b3031252643988a391a6a28fa046c005001200341e584270936007423791e50af2351c92d808d02ce38bc73786111eca04ba046c28900120f8c02f890d1b8a22ec99e8029a3320624103400d800a00241e58427022a03ec458800d00da00a442387db0efa208c3e987f710d61e844628e61003620b44b88eaf1a5208b43fc89ab04360c5c1b886bb14e901b60028357084e310c23a88f3282900a613a802904560264af44029805200e615a8012805322d402f890d19f64cf436186c104661cd2009c0050026002200dc0050027109c396400d800a002407d8427079622c424d8115232601bc04f8121048e4b7c0b2805f19f6050a004c00511420034009801b001220841d78818801b003400f80288027001445080090036004c006801f01fa08c409840138012004c00d803902ba003400f806c8073002400d801302ba0034368801f02a60a4a009c03900260032036c01b02f100e601c801b001a1b4400f8179016100e6002800d011a1b4401c82cd235100e6006801f2962006e006801b001200e43728ed0807305f4002801b001a1b4400480390166323c8b680e3020a166201cc00900360034368801f01fa405200dc0051142002401c801b001a1b4405f86af0d0100e600280fb001a1b4400f8039114202c4014c23b0019006e372800d800a22840048029001a006c03680d5174e0e840ae808524fa091c0c5817881ab00140048ba7074202140ae823d114205e2042c0050f6646e415f8e6f061101b6004800d005200bc5f7801b097a2ce4002806d00122e9c1d088a100120e746da80050f6641cc6db80d7010a110c2eb8e7d06e102163d980851116220c1a981510f1d0216ad9862080db00241d08eab167100a6002806d001a00240148ed1003a02140f8890300a615fc0598115073a091c0d040858052003400487c900da126c042857f016604e41d393a480530014036800d003600241ce87b306ae00a4481809b017e03540288a37111622344d4819f0bba07a41be907a81ab05f42608e2504b1026e002890306ae1ecc07d88b1251a1874a0585f68053006c0be800900da003406a80d90052067435c8099921a22e43f9822480530034036801b02fa035406c835700120e742cf80df00be026401488251352235422480c91b8d00a6014801b02fa0354004839d001a01b42cf80df01d617742e8809a813302645c640eb80520d5c00d87b3110e175406a816900120e74006806d0b3e037c0be809b81b2017c80a8398812b001406b917f028900a6002801b02fa003403680d500120e742cf80df00fe1ecc946809b10a21e3c41e86db045e56f406580950276098426984990052070c36c80aa813700149468357110e188404d93a905c2329c0f5885d00f1037e00283570f66089473780db03d63e9c0a2959f134503663ed887f01bd0356002801b02fa01b40068009073a007428480d91076035206cc009001a067406780be81ab1ecc06a80d90a723d3206cc00506ae1ecc14e928d00fe3afc844856f052e221c1b880d91cdd035600283570f660a74946817d0f8a0d24ade82771562002c03c81e11376035429c87eb0a3221d42c340d58b0a21d4246407788ba0012036c005001a00241ce80771da215fc00e805300da240c0f88669029101b600288a1000a00240068077010a02cc768801d00a6006c1ce81150afe1f2424d876901d6046c37686eb1896033c03687cb1076030c0388ba50b5a1694188800b03ca040c0a080db06de39bc17287ea81671d6c1d3882280ef001400d8009073a1ecc0be835700ee02cc481820f00a228dc15c888b111a20ec4d488510616463a059c00900ee006c1ce807f0f6602cc0288349068632a40058549152212e2059c00d00ee006c00280091e9e14fc05f817d0a920e2c05981c5037a329c064c411116902fe41183a9103102ce4d4864c80ef001400d817d001a00241ce80fb017201dc01f8b8d11fa02665cd8b5907ae1bba03bc7b3013201da058c2d10ef902660818cff0c3501de00280fb022a00241ce807f02fa09d403b91a90fee208c43f877d0fa621ac3d08c4111ae03e4376882d0cc62eec4cb851d123247f203fc00504ba35f203bc00502fa0d5c07d87b30a2a01dc69b8c47000a035c06490150d9d01de3d98ca8801b00144508005001200341ce801b00ee3c6403f82df026204545a1809900a6091c0bc883b0186166c05281e70202077c1cb87731cde09a449e80d6813300141ce87b10ce60e2c27e89250b36079c0808449028a035c29c8db50f0d01fe03b8009001a0e7400d8f190262498c5a18117075a035203bc00d003600241ce802b05be3c747338105188e07ea015c46d0009003600288a1003600241ce800d00864b6c0588b2f009e00ac0ec803d181201dc123816102b501de96d807f00ee04b201ec005057a0a7c04c847910b231e401e850d0a7227ca058c01b00120e740068043022a055c12380050af221ac004839d00861f3c68d816f1ab501a685880688087001434e88450a8e353c05881cd1e4e042a006c01b0012003496d80430fb6058c2bc817d1385010e00288a10036003496d8009008646a4015857901661f4a021c01b001a4b6c24d80090086044c165811b019e01de0ca82048087006c0068009073a04542bc8c0907ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2e34683872f00120f8c02f8b9b1d6e1d4c9919121043e10120a4c0090292023645e890d08220594763808c8293496c144837300121a8c2a7805f11760624360814902a3371459e8b85170e10740a14149a4b6017c45d8dc5051200241f187530c6a1d4451c944f0a0228fc1b282031342090c05e814521fa38048d288b70a6105165b18b610287214c4ea41178fe610fc02f4107921a1044051c1651302028c20640f982ca03e206ec1170009020608a82b501010326588845716a9020601780dd0472003425e8107019204ac5d380d5064e020445a9499267a04ee09c949a819303740644107801a04540838b8c81bb00bc006811501ba2e3434c810795d62d1c5a18b830a9a28b44b08947102622f454e8759062e246c4d882910e9e087c488863c81bb003425e802f020e04ec3d890150fe6037402f413b822a496c0ea41178f62045a083c00d097a00bc0838ba702560c9c45d80b111724cf4a4d949902721e8c1a541398e6222e40c4800907c6437c7579199147201941b68a3f135a25cc22b855d186219243a3882f080904ae06a805f19f62daa083c0050012041c3c9925b022f13f424192fe820f0024034890d116a041c3d8837b09f9041e99e800d05123edc06f8a9d01fe1074a0b88730c46520411140ff822e2b6a06fc4a9167500be006811504ea00bc09c884710421df43ed80df0c4a03fc3e9886b0f422f64a09864104ca041c0ae89531046316446a8c5f09a22f0c40741078c4a45e42e987cf0de2233207fc0050012037c09c87db0efa00bc1e7800d009a05cc3e386730c3e46e41a0812b2b7a161c03c84f1105a011c67185db23b603fc0d440df800a04e43ed800d104200bc1e781150fee037c620844912a6115c708845f020d037e09c87f70fb600bc00680df12a6310209cc0eb005d04be5bc86e1290d04b63ca8b7b0dc218c2075c6af022a18942c1402f801a0024017884710421df43ed80eb0e0603ec41688fb02561f4c43587a11a521d443fc812d12a6474440480fd12421f3c5ec941314c104b600480fb22f2174c113412b8fb602141a088090a3a1682075c7db001a2084423811500120f8c3fb80eb0fa64834095815d12a6208c63f88d518be14bc8c084530b92481c35d806b08fd04ae00280eb0fa61e843ed811506e6174c090c10707f22022075c7f70fb600344108009022a037c0ae895310460f947308c7f11aa317c755852f119e114c0b288c881bf1fdc00687db1042174c7db880900b3234446b8459007500be004802f00b2037c07d812b001203ec02f800d01d605d4af480fd1176107c20e8c09121a1b0418b81210f42521c5c38b1316be1bec3118523135504865858b4916a6380c87e89aa81d7002407d805f04ea003407588bb13c6243407e811302372cf45c38b4f16be380420e86230a46299a089c6c11176062439a86352ae2141c280863b062a0bcc585868b112903f63d983d281d7002407d827501d619a448686a30d8d03ee0028f6302ca292407cc0ab1152169455740df800a00bc1e7804d0f8e19cc30f95bd0b0e2924671839880b30014004802f04ea45e40b980df00b2174c13f80eb80be22ec48681891b8a4d74a818753147233cc31a802516a62d441018c1680b300147b181651536005a017c275001a045401780eb01f20f5c5c68b4717062d643d0889d22a600fc20f805881f3035407c822b121903e602f800907c622ec04c890d083e107499e949b11d20e8c22b87470e6248048cc802481ab002401c8077800a059406a40398012059401c840d13021024224849711aa1a840e2882500ed03ae01780c980d2032206fc005079e1e4c46095e88193017c0e3890c813f00141148c9a80d300240b28ec700720232017c009001a04542a98069013e28b45c68961163a2d1c5c1802f128e2a7440988bd121a1ffc3ac8365082205944a189b10066102443690ef0892073c311862920cd027e00280690f8e0f3c02695bd001a002404f80b101b20d2498a82dd0192393206cc0b3121902c6002800902ca03540048165016210344c08409092e1a840e287e700ef16b43f280771601027e034800d04ea027c02f890d19f64cf436186c1293623a459d8e270746115c3a380252401027e002800902ca027c06ac2d918d2476440587ee813f00140048165001a01a41e780391302102424b81bf0d4207142d6848480d33edc084882b013e02cc034890c81674cf43ca887280d300240b280690163001400491d9001205944de409f801a0454144809f16d22e344b08ccf128e541c40090ef1aa2012c1b280b723fd027e1448039011a168c4868dc511d24cf43608873118628e47c689d4811b00240b280698812120c02ec721001500e600280090822476445e88b510161a8c5ce400d800a2284006401d8a0e092c3978fdd1bf2465c2908256803300143128009084e44a401f400d800a00241e58427001a006401c87db0eb61df434d801d00a621ac02e81f112061f5450584d708e60a3c3e78069032d017600287d30012109c3fb88c5002620b41168d2904360dc40658f930c8a189c31486bb04ad0076002800900321f6c24d83e3003a0dcc8c985791a8e1f3c46888091f5e359446988d7036620cc02e4039800a002400683cb084e04540468053047200e40f889030faa282c26b8473051e30241f381968073) (ReplayFast.packedGroup 6 0x18f417b80270b8e09420d4cb85171a2cf424f8b86834300345a38abb166e2c3c0d041a396c2131c5ca41a1801a00241f18b4715762cf459b8b3f21160464346414b8dee11a446b4005829600120cac3c5000906464e78004831f17bc002418d896200120c5ca370009061641c800482f753ec00241739a3600120b7cd470009058e886800482b71f5400241599dfe00120a3c1730009035e06b8004826328f40024121907a001208dc1df0009044eade8004820f4e140024105a562001207cd28d000903de95e800481d7476400240db93760012065c3b50009024e21c8004811b036c002408b977a0012040c371000901ce217800480d710c40024063884e001202cc437000901261148004808f0f240024041876e0012017c3b9000900861e58004802f0dbc002400d800a228400b80090f16002400b801f006a1b440068021108e20843be882d104623ec3fb802f0f9e18ac44a8d9306be247c6e586ab0a3a0104404884315161b743be88470eb61a6c3c382210f621f4c81f8f25151101063ca857a805f00843fb8017003e23ec0048035104620b43be86d1005e202475582d0805f0034410884700120f8c3ca94570c4a1a948cb863d112a364c2ff850100661dac4a685ba804308fc00b401d96c22e3c3118c5d209e299a00bc17d001a0454017801710421d6c3be869b02621f6c023805310d6008400e89531046317c46a804104ca189436c8c592826134425194ba80831f4c006875b1042010400681310eb6235441288230fa6002433480490cb2197428e854501c6272c2af838700ee09ec03140498012231c03580730e1100763e9886b0efa0034410811506e6012413286d90196007433487cf21fa31643788fbd08b23f5452c4049801a20848bc804192421f3c5ec9413010100863e987db001a208408a87f7241a00844a9882318fe317c46a852f070a3e4a010c7db001a20843fb920d0fa6045400483730092008449087cf11a2022c7c98c5d0082271a024c00506e61f6c08a8120808f005c006877d005e04c43ad87db0d36208408a80590092254c4118c5f11ae023413280470de23aac40491f50e5e359c285919701ed023600681310eb6235441288210092208c92f861f0ce6211c08a890100d63aac3e791010102258c6ad84d10a021dfa040c703108e002435180f9105a34a41108a6080d70014411875b001a20840048809118e359c03b8e6f02ca24f407184ca8093154c0068821022a00241f1837301ba056440489210f9e47d43978c5d1a46181c32a91ef112a2464024808100d63ef405e8a5881031f3c42389631ab602dc28082ed1266080c146406b901247d433b897f12de0dcc381800907c61a8c362854f0312060c41688cf095e412c5ff895a80b3005c006877d005e04c43ed8821108e045400483e30fee483402c8953104631fc62f88d507ca14bc2298eab0d7611fc35b88730d7a01aa02cc005002e1fdc006877d005e1f6c34d88210012037440483f900b1007600283b9028e038c0828fbd0f9d005e017800d022a00240408017047202340498a2d171a2bac5a38b5907ae2c7475b8a9d07ce442c07c801d0d922e54737883b1601024e0178017011a02040758009020e08e40068ba70e06002435180f900be22ec4f181890d82054c3b48093167a2b845898b4f290e2e1c20e845718620d94032833b062e317c41789a1136a265c3068add233e06d479b8d430959024e11c800d174e002435180f900be22ec0a986c10312278c08a815b0c6a044cab88e270436087c049811b02c605848c0845709a1046e33483990cb20054512865d09ea151c1339430811b020404691790319023600283b9005e005c11c8081001a00248bc808d07ae333c13f863d0d46153a046cc0900120234351854f00be22ec0c486c102360014208800907c618d4ab8821b05e60dc451f80cb23022d245a990fd1a46299a0b4c239011a05a40a4408d811a00220b4c0090d46153c02f8d0f26b9005e040802f022a005c0b7862f001a154c0bd86af02d105ee002800d174e045492d86af031a22e4323805f05121f2c0bd8b3d15c22e14589928b04ca0604845845721e6285c285835f01ed05ee0068ba7117a0bdc08a87ff02f6099420f8759116e246ca338ae313d2012482388d482f70bdc00483e3167e2c2451f86250302422c266818502f61bdc3218693031e19da0b7c017010200240c68159800a0ee40ac8f1d020a03bc0fb4017800a0204017800d0012005c0b7869915d62d1c58e8a9d02f2059407c85b5149247648514179971a017c5cd8eb70c6a1cc41108d93232e21f20b7c00d0aa6054c755816302d322e448687f3087d058e0068c0902a61da400486a301f2017c45d816302d2059e3d18ad715a62b9456d8e2702cd058e0c4805f001a1b040b18169967a2c4c5af8b87083a059e701826282c700345d3811502b6389c1b28065123a2764024816108ae04e446a8c5f15ca411c41a4161962e2c340aed0fd1c02299a0adcb0902722d020a9c00902a6041e08388bc82a7496c144800907c61a8c07c937300be371431a919911761d4c3a88a390d8628fc1b28749162a050c58b40f981f2001200bc0090aa60204017800d22f2037492d828902922e345758b47199e2da45ca8a9d00961cbc683806506da30744d6897302a60594390801682a7)) (q (ReplayFast.packedGroup 6 0x2d648181b300c6011c06d4099800e002448180971046018c05186250efa1cbc44a835d001a20645f191970f96211c8458181029619dc0aa876b0d461ac428094ef05361e7c3e940978012018c014846f0319023e3e580070fb61fdc05780128093112407b8952800f001c36880e90092001a03dc07d053d01de0048063001a1ecc0c2804706ae21444969483016a048442285d680d32b045534029801a002496f94dd01960314a878080804f0024031800d019612da011c0090366065404b88a8800f009c48686af004e017c45d890d0312278c047800907c601a400387030d8200a420e833b062e26c44b689a70132008c13f80cd001a01dc03d8eaf224219240f940238132009c02f800d0046278c48688bb000e1b040c4800907c6023c0348029083a0c5c16f804f01822bac5c68b6917363adc66781791e1e480427c8203126a27cc05e86908183017c45d841d121a1b040c489e300460304066cb8702ba2d7a060c5531176107418b89a70676267c006804f001210443b4863501821cc4757813909f214040b089f30b2a14f422040c1801a2b245728b63038243f422c833f11aa12b4823811d023e469487d86408133009c02f800d0046278c48688bb000e1c0c360818900120f8c04780690052107418b896d067626c4351820f073209fc2c4807b158a2b845c38b4f21ae18ec9528881034e12744a4407b801a00241f1957100ee1cc43ef8bf90402341203bcac915ca09f45a94007811e003403482df004e017c01188bb121a06244f1800907c623a44b0933d000e48043988eaf054a04e4110821f233228fc19d83171286269c03b94171c02295c4cb8c5d22421f6203bd49b0c8e01eca598233008a48340944069804e008c48686a3001200963d98399144a566c4d48db70699001e0c4805f13c623a44b0933d24021cc41799199062e00944d3800704021652014cad7167a00a45a04039801a2d1c55d8b09161e2cda013c7cb004e026401180091076560404780770e1212f419388b912c201a401c40998f96023c0138023007e271400480fb01a9023e24d81af001a06c4047804f0046017c45d890d03121a8c4f1849b00120f8c04c8a250d8228fc17782f3053e55c45628ae11a3e2d3a04ec009001a019400a8dcd154a0d34331854702fe002c1698162813306c4047800d0046017c45d890d093600241f1809911d2258499e82cb1da204ea047c02300be22ec486818913c60024031849b07c61ecc023807f035e1b0451f82e30f8605ac0b689a90f0e451c3c48543011e058a032c0cb008501860b587b1249e426c133853902d900a61108a3e804700a411d802280530124011c06100be40540308dc500be008c00681bf05be00a445c88bb083a06241448065013a2bac5ca8acf0f5e2e6c6678b690d824c8c31d8c1d067612ac33b409d80ca06fc011809d02a605242a98168813b018402f88b911d24cf4694809c80cb018402f81bf117237140329199018202744b040c180c2017c006806511721a8c6e2830f19e62d4c9a680a0813b0a2402f88bb0052107445c8dc511d2050c43940659b8a017c5c68b8726a20282014cb3d0512371402f800907c622e401488ba80c31f2c013800902ca03040098023001a0b7c144806100ca2bac5c68b95159e2e0c5a38b6912c24d0c6a88a9d0e5e3ffca3a899921e2140405b809c80c31f2c013800902ca0184060c70900e6428a030c1b100460034144864700ca2bac5c68b95159e2e0c5a3896110261cbc6b481d713322a74160871517b2179c030406580d204aa025c00d11562d743788b828047008c11d802300931b443e580278c4a1abc00483e3035e22f431e841f083a009c8b588b90b8e01941f589ad129e3564271813e8047008c6e2805f037e09d4006804b009222ec144890d031206f435786c1083a01944d680c102a203343a885010ea61eec2ca82010049030666780c1171903360df802300be012c02488bb04ea0a240de841d121a1b046e28151028a1c2c700801c8097008c6e2805f037e09d445c88bb0352062431a804b147203063a98b7711290126011805f001a002402080ef1c76002c45d8411121a1a8c3578399002a169c062816d00920202011c1bf001a071414487cb0012008c07d8077038e00e45c189c3199e2e345ca8acf16d22d1c4b08b1d03ae1edc34f85531026012c0fe4023851200241f181a10c4a1abc8b5916f03460f9c54e841d0c7a22e406685c7004629ec03283eb000e1cec87789ad129e23d42f880c0838f002407d8068838b191c3e581c5038e0a24357862522de22e417b83e7035e45ac8208a9d019a171c53d86fd06ca2f6487787450a0208244d0835d0bd61dec58a41c7838a1f2c004804101de38ec00585e1051200241f186af202a22f417b8625035e410454e85c700ca0fac53d89ad129e43bc28080c18b2e03020e2c009037e09d4006816501f601dc144805d074200e45c68b95159e2d1c4b08b83163a204c3979503153a22f40eb836506da10440198979081235cc2248a7c80bb01040778ec700b906be35781af117106fe24d81b1037b371402f800907c622e436186c1051222ec51f8a3905d22e145c68b8726a2559206dc0db06ae02d40f78e6f0a6906c60d89015001206cc4ff88a8836711c416b81628363126c00981af8c4a1abc00483e3117a) (q (ReplayFast.packedGroup 6 0x194c8cb8d250fbd011600c801d138a02c200cc04500261abc48686af003a001c004846700322e7a009c357000e1e4c023800d00a20ae4089801d1b8201fc004806300261f0c16e821502da058c4d4958f2af50116004801d00de018c24d8259008a1abc486801d001a002401f8f4f0096232c0ce404b8372012a022c009003a0e2c681817f001605ac045402380460072019c007001a2b143d08abc805b003431b80c9170500760be8033047e01140168007006657a4006805d272a0154007805f121a405445d86a3061e172c31190fd1a4600743ca8b87167a1074533401d80660114016805d000e0154007890d0d4657a4006805f202a0c3c2e586231a464e5400e8b3e801f00349ca800700121f2c01d86af07ce41048b79015001e171c3a582f714f501560068045005a00cc9ca80070166243445e88b90f96015417b85cb29da356ca83874b14f5015602e8045000e00cc92d95e9016612f445c87f300aa02c4096812e80ab001c3c98009008203bc71d8f01148a002a022c0072bd2496c004804510e201b2022c00724b60d5c00480632bd21e4c02280551206385c0c688250892235402ec237000d015600380d9006501160198009000e496c05a80b30936006c3128cc5208240543a5819a8067001c3be8795101100b6003800d03c61e540bb400782fa001a014c82504823472007c625176d001e006800710320024007801f006a02fc3688625104620b46c988fb0efa00dc3c588210fee25744c586a507de03d4820400f800e1df4014882d1a52211c02e875b0442003c0168316801f01a40198055000e1f6c0078821005220b432f877d132e181c46988d50df22f144a987cf1a821f4a016c00d00ba013c003875b0066015401488fb1032003c41083af0efa10940e880d1008a048c3e980e30f62083c30f87cf124200b48809413067a0a0c224895309f21d4c4f987f32afe0e6a034c00700ba1d6c019870300aa003440c800f10420ebc3ed826508b6380446a88d70f9e039c10787d280bb015400387db001e20840068819005220b432f877d1a5223ec1d7884700120f8c13a804918be235c49d805d0c0e25d418b81d114f9017642381cb036a4f141544055800e1f6c0078821001a2064014882d0cbe1df469488fb108e00241f188091132233c69c88531c6a474468a8923036e25bc02a82212096245c18d891501a2256c5f886870c7d0156003800f104200a447d87db1012214c416865f1c6a47440db808912d62264491897d1a2a34e446782531f160152019c0070fb6003c410800d103200a4416865f0efa34a447d83af108e1fdc4ae8033241a25c41f7805d0eb6181c33b89af062e243c4eb842480bb003440c8821075e1f6c42382750092235446b882f086500ce003877d005220b447d800f1042003440c83af12ba0fbc3ed87f712e248346fd800907c62024467811928ba3454044856d0e26256c4b989a5048a0b0a016c1d121fe12ba014c7cb000e003440c800f10420ebc3ed877d108e00240148703007618945f18033098e20243e7883b1e9e1f4c435941300ba1d6c14290d70a3a26c43c8802d067501760038029001200ec312800f001a206401988090f9620843ed84c70f9e3d3c43594130efa1f4c5ec8265075e211c13a8049138a27a44118bc321ed00ce003800d1032003c410877d0052002401d8be30c4a1f6c13287cb075e211c1f1872f0232214c68080890ada195433b8895139225ac4d289ad00d21f3c019875b048a01744bd86bf08ae140435e8805248d017631280b7017a18fc36c81230d46199430f91628067002401d87cb04ea0174019406980120f8c15b4033801a20644108be3075e211c411895306ba00cc35e86b101e5017613a800906e6010471d809f04a603bc6fc8f010016147430b86630c0616a4085403b8e1201cc051402980121f2c003800d1032003c41083af0fb61fdc4ae80af241a059401488090076112420480eb00d616940b8403b91aa31544f44029800e1f6c0068819001e20843fb895d18e648343e580af075e1df442380090e5e046401d86070ada19dc3238975134a00a43ad8245122a1a7c77a8317136e291a014c82104ea01744a98a7c801f001c034882d01321f6c3be80c11206003c31280290eb63c3c694822100ee025c4114077800e1894381800d10321df4423835d06be2c3c37e87cf0d62083c43e833b21b61f4a014c90300ed003e4818703000e23ec416800d10321df4423800900fa00a403b8823017e1d6c8cb8d290442003c107809d0fa621ac11686a3008a464410f863d122226ba007c00d1032211c3e789211b261bf44dc818301a2003a060c00700d220b424d87db108e00241f187f70122001c3be8069105a34a43fb80990fb6003440c8847001200a441183e51cc225c44d589af011e1d6c11083170d76074c06884a0811f1ecc12440298012018c037802880d3026400481b300c6001c3ed800d103220ec0478903014602d404b8069104609b458787cf02621e4204cc49b000e1f6c4048099105a233c0608903012e126c0038809013220b43ed88cf01821df40069229118e09040238357055e086c1168c030fe606ea060c0070efa1cbc3ed884700120f8c3fb8853245238d48e882a10dda0de204cc009000e018c3ed800d1032023c48180a3012e208c58780990f9d) (ReplayFast.packedGroup 6 0x2a743ac4003800e0074001858f0002003c14c401d800e000c2c780010aaa3e8c01386328023485c004400f800e15547d1867b000e002400682ab0f321cbc0d29503079a520468386c3067600d437d86f90ced000e0038fa305560a64397800f09ce000c45683cc8007001c0008003001e00740088039005a0e6400a8aad2b6100e6003802d061d003e0038001000600742aa8fa3001e009c003802d00822a641cc80150b5a28bc01c800b04be0e5a01cc0410386155c3674035800e0ca2013c00700120044000801d0aaa3e8c0078127242e31443f982ea803b002400385551b3a3e8a001c0070022069400085551f460aac14c872f003a0f343118435000e188c08a827505320dcc0a383ff0f2e149c7d78f3d0df6001c14c872f0006194a00ec0070012004400085551f46105c334916f003a009c016c6a30cf5009e33486c6803b187c3e38341009a161c2788ce319a20e62008c007000215547d180c7001f001c26181a48003001c14c81a50556003c00e8001004e004400383cd0de235c41ff8903005a00ce27393df026900b603180cb08de05bca6e92df09aa135ca8780c5031d0046003800f053200740008027034a0044014c007001218943578a5a8023001c15582990b1e1e649ef804f002213fc0148de109cd00a606580a880231994182861f120606cca77800b0e56004429d81ef00f217648df4027800e018c48181a5055602d40c6851f0daa11240bf80270fda19d2013c007004d0006003801d001e0aac0d28fa30052163c01683cd0de235c41ff93df000e06941e686f105560a643cc862505660f1c019864f0a5a52047de904b000100ce00382ab079a06943788299078e18943978831106622541b080011f7900b60038029001e189400e82ab05321cbc21a800700120a6431286af019602a40194029800e0034004800f0c4a1abc7d1801d12060aac14c872f034a011c1ab8029079a1bc46b8802d07fe0b9c1c78f97104a3c0449484fe805300a40164033800e1152016c0070c4a0a643978434805300240038357008e240c14c82e7071e11dc48280279be20ffa00ec007001e069424d8007001a00240cc8576801f001c1558299034a003c00e803b09fe008c27380271b76163a013c00700761b5427f806312060a641558357020e21dc0c681ef02fe009c1e68ffd07fe1f1c0dd8cbf125a0e642da8120804f001c00482ab05321fb41ff83f31969008e01d80631206032c4c9401d800e003c15582990e5e06947d1801d09ce04cc011858f12ae001c15582990f32009c6f084fe804f001c23081ed17d60aca011c007003a0aac14c872f004e001c011851f003a003c15582990e5e00a442783fe8053240c7cb94ef0b6a067a011c007003a003c15582990e5e008c013c05b0799008e4818047032202e41cc80a7002a16b43c6401d801a001c7d1800f05560a6439781a5003a13fc28f86d50046163c3cc8027079a188c0c94027800e0a6414a8b248047003400381571f460a6401183cd0c463ff40ed83ff0f2606ec01380e10ba200a45d58a2f015500a648180cb06ae0e3c0ab80e50015009e0dd8f971206032c1ab838f02ae05cc03a85b51096019c0908bf7020e4774668871b0af9008e0038299052a04441ff401d8196055c0b980751206064473780d3021e07741ab81c8801f001c0048577001e1ae400d8019921a0022007c007055606947d1800f09ce001c2bb84611cbe02b446a88330c0e001c00482990a9a001c004800d053254241068316801f002400680070aee126c0d286b90026001c004800f0aee1ae448680cb003204dc6d2884102f6405c197859317a9003e00382990556003c1ff8df1096600741e6867f1ae1007623b8137003320fc061400f800e003400485770d72126c0d2800f002719fc434400f801203c423b81370c2a02ec486400d800e318a004c401000f05f400780090032007c01a8823003a1e2c3fb800d0026210c36888191042001c3be87a10fa620743e78c211d16090447380e30892285a00cc17d0032003c009801d000e1a6c3be87a10fa6042441180490fb6208400688190f26083c3e7892101da23540148a168033004c00e800f000e1a6c3be87a10fa6042402482750fb6003440c8821075e25744aa87f71e9e20b44a8865f0c15004e0be8013001e002400e83bb0fb6018c24d8847000e0f8c34d877d0f421f4c12c87f7012202ba009c17d001200741dd8063001e001c1f1869b0efa0da40098259011e0f92007c17d0032002400786d10f16007c3368022801f006400382390aa6007434c800f00be009c67d88bb121a008c35181890d5e083c604802d00aa059c20e8b5f170e197c0e0402d803a001c3c98009144a13f2013c019000e003400e800f00be08e4027800919f62434357807b0047001c5bc87a315bd003e00c80070d3208e400e800d1e9e008c16f800f01fe037c3d1933d267e2e8a011c019000e003400e82391e9e1a6424d80271da2003c0258022803305f411f804501d2011400c800d003a001c01f89c5074200b47a78175006637ec357800f04664102016c7cb003a1da400684c7074200e455f8dfb001e00b2022c01d00120114012c90d0d46009202ece01132d015600683a1121a1b049ca805f1176062400e876900120f8c59e8abb16122cdc5a08a3f01da188c39882e91b26)))) (q (q (ReplayFast.packedGroup 5 0x4755917901fa19a41ff83f30b1e196432e87a50a8e15140818cff13961f043c1801309fe147c7574013800226a4368803b27ea0b542488186801f00240038027000b001c36881a5001e001400983cd00360acc0108051005a163c018803b15ed00c600384e7074a50ec7d1402d920600043d9804706ae062c089888b1492043c4d44021800e006c00983cd0c4600140078001029e19f4010804f053e01f421a4021800a00040a7801b002609647cb81bb00b226a466b810e8037004c00280010042026c9ef8053032e056c09280f88027001c0028001041e0ffc00d858f0532003c1f98013005313fc28f8cc68027001c00d858f0002004c10783ff107601c42d585ad0b4a03e4014801514920d54406803102b24db4005871709721972014c00705662a94331851d0509006e000820f0026014448187b3008e0d5c0c58113111a222c52489a903d22182009c903004207c433491f70e4e187452480f906aa3f02002c007001215dc35c801307e6001400bcd5b079900160038009002600141a182b30aee1b4400784e7034a0a64014858f074a466c27f801b06d63e8a002c007001215dc00983f3000a46b41e640058012001c01080130aee0a64000802900a6466c27f883b005a1e449718017006e00140f58657028100de000883b1cde3b043f585a52a1e0b9200bc0011076023400b80d71d8208642d282e4805b000441d8021001e26fc3f887eb0b4a39bc40680f9011a489404040298012001c2bb80130002263467d4013800e003c27380130566008c1e6867f2199008e0048007000215dc35c8f4f1219004e003800d001200042bb86b90da2126c0d28eab0025003e00380010196003c481802300ea010c0b9815725b62cbc0e4858f009e0e3c0ee803d15ed003e0038009053200042bb800f233613fc2ac8082801f0024003857701960a6400092db233613fc1028e6f0ef202340498080800700040208f188003002400380030aaa0004007801d91e206b47d18417003e147c45d400f8012001c00086d10aee1aa400f851f1171000e01b800182fa001c00783cd034a007480680070012000400783cd034a007437886af00060f8c2aa82ab106220cc700850b129e0532007c007000215541558299034a0074007858f001a002439787990d5e540ca408d07007e3422007c007003a00b400180010556001c2aa8299034a00a401c84e70bf6157437b86f518ee003c004403faa52002201cc665008235b471d8904806b189452d401d8012001c016800305560a6439781a500760072016c00700120004013c5550aee031c067401d89fe147c36a80a0801f19dc80a800d0012) (ReplayFast.packedGroup 4 0xa640058949003300240068e27153a06ac18b400b800e002400684490da2069400285550002000c00a80191f46147c27f82991c4e22ec0d58a2b0822178427584091282543c030826b001500660438008802b001c0028555002a003a008c0070002003c00285550532083c1ff80110b1e00540144011800e00240028019001e00042aa801b0a3e00440128fa280371b44000803b092204f200cc007001e000410783ff0da200142aa8299002a13fc28f8567000e000408280f700560434198865a802b001c004803b1f46105c90b8009000220ec03885a50b561fcc3f5815f227a0052009c0070012003c36880050aaa000400983cd003617ec00c883b00763e8c01082bb11661faa010c009000e15547d1841702660fd200cc0070012155414c84ff00321b043618e27001a00c200dc0070026006c00780050042000c57b858e8043000401786d11076271401d80c300a6166c052810103ce046c3b983971cde09a449e80d68037002400380130da2003c0028555034a0a640008085022e006c01084ff0032001c00483cd0da21b043618007001a00242aa802d1c4e0c5a018c317005b001c2aa81a500ba277a010c0070012155401d92171f45006e00380010f6219cc01780dd124a13f47d181e7012a36c429c8bd08027001c00780050532)) (q (ReplayFast.packedGroup 3 0xa006c009000e000c3578001001a083c01a400d800e000c14c85770046015c1ff400b800e002400084b310761fcc24d800d120610541f9800a801b001c004800d000a12cc00f81a509ce000c35786250aee1b842664005800a000c80a8008800b002400380050aaa000425989c5018e045c1f980090017471400140058012001480a8002800b0024003800109660af41f980030d5e005c003800109660af41ff82990006019402b85768007001c00883cd00260acc00184e7000a0e843688555034a003c14c943b1f4600ec27f802d0031000e00380030b1e005457b80070da20694002855500220f34700801509fe) (q (ReplayFast.packedGroup 1 0xf32005c009000e009c000c0070002002c00787ad0349003e004800700061abc01a8007000600341e686f100160014019400b800e00242bb800b1c3a) (ReplayFast.packedGroup 0 0x5f4004800700021554005801d000e00042aa800509ce000c0d2800d0b16))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h44 h56 h58 h59 h61 h64 h106 h111 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2771,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,(R u71 Z2003 71)⟩,⟨⟨(R u7 Z293 7),(R u120 Z2905 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z959,Z3986,Z959,Z959⟩,Z1571,(R Z2275 u106 106)⟩,⟨⟨Z506,(R u120 Z3308 120),Z506,Z506⟩,⟨(R u70 Z1093 70),(R Z4060 u26 26),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u42 Z1701 42),Z2408⟩,⟨⟨(R u6 Z647 6),Z3559,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4145,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1848,Z2627⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2794 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3929,Z858,Z858⟩,(R Z1502 u26 26),Z2059⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 (R u121 Z2981 121) 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z988,Z4004,Z988,Z988⟩,Z1599,(R (R (R Z2328 u105 105) u111 111) u125 125)⟩,⟨⟨Z541,Z3372,Z541,Z541⟩,⟨(R u7 Z1127 7),Z4078,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2479⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,⟨Z1381,Z4167,Z1381,Z1381⟩,Z1883,Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2836 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,(R Z3948 u26 26),Z898,Z898⟩,Z1528,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z385 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1022,Z4023,Z1022,Z1022⟩,Z1622,(R u42 Z2346 42)⟩,⟨⟨Z574,Z3422,Z574,Z574⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,Z1783,Z2541⟩,⟨⟨(R u71 Z723 71),Z3754,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,(R u6 Z1920 6),Z2689⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2888 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z3968,Z931,Z931⟩,Z1547,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨(R Z473 u106 106),(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R Z1056 u69 69),Z4041,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨Z612,Z3491,Z612,Z612⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1824 u44 44) u164 164),(R u122 Z2585 122)⟩,⟨⟨Z768,Z3895,Z768,Z768⟩,Z1427,Z1958,(R (R Z2726 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2781 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3915,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1477 u89 89) u125 125),Z2022⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2909 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z972 u148 148),Z3990,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1576,Z2280⟩,⟨⟨Z513,Z3318,Z513,Z513⟩,⟨(R u70 Z1100 70),Z4064,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u42 Z1710 42),Z2444⟩,⟨⟨(R u6 Z653 6),Z3586,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4150,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1852,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2818,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3935,Z873,Z873⟩,Z1509,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 Z3090 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z993,Z4010,Z993,Z993⟩,(R (R Z1610 u64 64) u160 160),Z2332⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3378,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R u71 Z1142 71),Z4083,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,(R Z2485 u111 111)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,Z1890,(R u120 Z2674 120)⟩⟩,⟨⟨⟨Z163,(R u120 Z2840 120),Z163,Z163⟩,⟨Z905,Z3953,Z905,Z905⟩,Z1534,Z2181⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3202 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,Z1627,Z2358⟩,⟨⟨Z578,Z3441,Z578,Z578⟩,⟨(R u120 Z1193 120),Z4103,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1794,Z2551⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,Z1412,(R u6 Z1925 6),Z2697⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2892 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z3974,Z939,Z939⟩,Z1553,Z2256⟩,⟨⟨Z480,(R u120 Z3292 120),Z480,Z480⟩,⟨(R u6 Z1065 6),Z4046,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1653 1),Z2389⟩,⟨⟨Z619,Z3501,Z619,Z619⟩,⟨(R u122 Z1310 122),Z4131,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1828,Z2594⟩,⟨⟨Z775,Z3899,Z775,Z775⟩,Z1431,(R u7 Z1968 7),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2785,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z814 u145 145),Z3921,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1481,(R u120 Z2040 120)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2927 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u148 148),Z3996,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1582,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z522,Z3323,Z522,Z522⟩,⟨Z1110,Z4069,Z1110,Z1110⟩,Z1731,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u70 Z667 70),Z3611,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4155,Z1365,Z1365⟩,Z1866,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z88,Z2823,Z88,Z88⟩,⟨Z884,Z3939,Z884,Z884⟩,Z1513,(R u57 Z2081 57)⟩,⟨⟨Z368,Z3096,Z368,Z368⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1614,(R u42 Z2336 42)⟩,⟨⟨Z557,Z3385,Z557,Z557⟩,⟨(R u71 Z1150 71),Z4088,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1769,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3690,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R Z1901 u69 69),(R u120 Z2679 120)⟩⟩,⟨⟨⟨Z189,Z2845,Z189,Z189⟩,⟨Z916,Z3959,Z916,Z916⟩,Z1538,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u42 Z434 42),Z3231,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1039,(R Z4032 u26 26),Z1039,Z1039⟩,Z1631,Z2369⟩,⟨⟨Z596,Z3469,Z596,Z596⟩,⟨Z1200,Z4107,Z1200,Z1200⟩,Z1798,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z751,Z3818,Z751,Z751⟩,Z1418,(R u70 Z1941 70),Z2704⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2897 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z949,Z3978,Z949,Z949⟩,Z1562,Z2266⟩,⟨⟨Z490,(R u120 Z3298 120),Z490,Z490⟩,⟨(R u6 Z1073 6),(R Z4050 u26 26),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2394⟩,⟨⟨(R Z628 u69 69),Z3522,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1316 u89 89),Z4135,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1833,Z2607⟩,⟨⟨Z784,Z3903,Z784,Z784⟩,Z1440,(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2790 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3925,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1490,Z2048⟩,⟨⟨(R u71 Z312 71),(R u122 (R u121 Z2974 121) 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z4000,Z981,Z981⟩,Z1586,(R (R (R Z2323 u105 105) u111 111) u125 125)⟩,⟨⟨Z529,Z3351,Z529,Z529⟩,⟨(R u7 Z1120 7),Z4074,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1744 u106 106),Z2473⟩,⟨⟨(R u70 Z674 70),Z3635,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),Z4160,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1876 u5 5),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2831 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3944,Z894,Z894⟩,Z1519,(R u42 Z2126 42)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1618,(R u42 Z2341 42)⟩,⟨⟨Z563,Z3412,Z563,Z563⟩,⟨(R u71 Z1156 71),Z4093,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,(R u57 Z2502 57)⟩,⟨⟨(R Z709 u143 143),Z3749,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1404,(R u6 Z1912 6),Z2683⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2850,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3964,Z925,Z925⟩,Z1543,(R (R (R Z2217 u105 105) u111 111) u123 123)⟩,⟨⟨Z453,(R (R (R Z3237 u59 59) u61 61) u191 191),Z453,Z453⟩,⟨Z1048,Z4036,Z1048,Z1048⟩,Z1637,(R Z2380 u106 106)⟩,⟨⟨(R Z605 u5 5),Z3473,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1210,Z4112,Z1210,Z1210⟩,Z1812,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z760,Z3825,Z760,Z760⟩,Z1423,(R u70 Z1949 70),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2901 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z953,Z3982,Z953,Z953⟩,Z1566,(R Z2270 u106 106)⟩,⟨⟨Z500,(R u120 Z3304 120),Z500,Z500⟩,⟨(R Z1079 u150 150),(R Z4055 u26 26),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1693,Z2399⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1333,Z4140,Z1333,Z1333⟩,Z1839,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z790,(R Z3907 u26 26),Z790,Z790⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z1991 71),Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2776 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R Z2005 u111 111)⟩,⟨⟨(R u7 Z294 7),(R u120 Z2906 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z963,Z3987,Z963,Z963⟩,Z1572,Z2276⟩,⟨⟨Z507,(R u120 Z3310 120),Z507,Z507⟩,⟨(R u70 Z1095 70),(R Z4061 u26 26),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u42 Z1704 42),Z2435⟩,⟨⟨(R u6 Z648 6),Z3560,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4146,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1849,Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2804,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z866 u26 26),Z3930,(R Z866 u26 26),(R Z866 u26 26)⟩,(R Z1506 u26 26),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 (R Z2998 u106 106) 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z989,Z4005,Z989,Z989⟩,Z1601,Z2329⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3373,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨(R u7 Z1129 7),Z4080,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,(R Z2482 u111 111)⟩,⟨⟨Z686,Z3647,Z686,Z686⟩,Z1382,Z1884,Z2662⟩⟩,⟨⟨⟨Z141,(R u120 Z2837 120),Z141,Z141⟩,⟨Z900,Z3950,Z900,Z900⟩,Z1531,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u65 Z396 65),(R u122 Z3195 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z4024,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,(R u42 Z2348 42)⟩,⟨⟨Z575,Z3424,Z575,Z575⟩,⟨(R Z1186 u56 56),Z4099,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1784,Z2542⟩,⟨⟨(R u71 Z726 71),Z3755,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,(R u6 Z1921 6),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2889 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z3969,Z933,Z933⟩,Z1549,(R (R (R Z2222 u105 105) u111 111) u123 123)⟩,⟨⟨Z474,(R (R Z3261 u111 111) u125 125),Z474,Z474⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,(R u1 Z1647 1),Z2386⟩,⟨⟨Z613,Z3495,Z613,Z613⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1825 u44 44) u164 164),Z2586⟩,⟨⟨Z769,Z3896,Z769,Z769⟩,Z1428,(R u7 Z1962 7),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2782 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z808 1),Z3916,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),(R Z2034 u56 56)⟩,⟨⟨(R u71 Z301 71),(R u120 Z2910 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z973 u148 148),Z3991,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1578,Z2283⟩,⟨⟨Z516,Z3319,Z516,Z516⟩,⟨(R u70 Z1102 70),Z4065,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1716,Z2450⟩,⟨⟨(R Z656 u142 142),Z3598,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1353,Z4151,Z1353,Z1353⟩,Z1857,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2819,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3936,Z875,Z875⟩,Z1510,(R u57 Z2076 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 Z3091 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z994,Z4011,Z994,Z994⟩,(R (R Z1611 u64 64) u160 160),Z2333⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R u71 Z1144 71),Z4084,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,(R Z2486 u111 111)⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,Z1892,Z2676⟩⟩,⟨⟨⟨Z164,(R u120 Z2841 120),Z164,Z164⟩,⟨Z907,Z3954,Z907,Z907⟩,Z1535,Z2185⟩,⟨⟨Z421,(R u122 Z3203 122),Z421,Z421⟩,⟨Z1034,Z4029,Z1034,Z1034⟩,Z1628,Z2359⟩,⟨⟨Z579,Z3443,Z579,Z579⟩,⟨Z1194,Z4104,Z1194,Z1194⟩,Z1795,Z2553⟩,⟨⟨Z745,Z3811,Z745,Z745⟩,Z1413,(R u70 Z1935 70),Z2700⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2893 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z3975,Z942,Z942⟩,Z1555,Z2257⟩,⟨⟨Z481,Z3293,Z481,Z481⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1655 1),Z2390⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,⟨Z1312,Z4132,Z1312,Z1312⟩,Z1830,Z2600⟩,⟨⟨Z777,Z3900,Z777,Z777⟩,Z1433,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,Z2042⟩,⟨⟨(R u71 Z309 71),(R u57 Z2928 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z3997,Z978,Z978⟩,Z1583,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z526,Z3325,Z526,Z526⟩,⟨(R u7 Z1113 7),Z4070,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1741 u106 106),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4156,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1869,Z2647⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3940,Z886,Z886⟩,Z1516,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z370 1),(R Z3103 u123 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1615,Z2337⟩,⟨⟨Z558,Z3386,Z558,Z558⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1772,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3691,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1396 u26 26),(R Z1902 u69 69),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z190,Z2846,Z190,Z190⟩,⟨Z919,Z3960,Z919,Z919⟩,Z1539,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R Z442 u26 26),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1041,Z4033,Z1041,Z1041⟩,Z1634,Z2371⟩,⟨⟨Z599,Z3470,Z599,Z599⟩,⟨(R u120 Z1202 120),Z4108,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1799,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z752,Z3820,Z752,Z752⟩,Z1419,(R u70 Z1944 70),Z2706⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2898 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z3979,Z950,Z950⟩,Z1563,Z2267⟩,⟨⟨Z493,(R u120 Z3299 120),Z493,Z493⟩,⟨(R u6 Z1074 6),(R Z4051 u26 26),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨(R Z630 u69 69),Z3524,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1322,Z4137,Z1322,Z1322⟩,Z1834,Z2610⟩,⟨⟨Z786,Z3904,Z786,Z786⟩,(R Z1449 u157 157),(R u7 Z1977 7),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2791 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z845,Z3926,Z845,Z845⟩,Z1491,(R u120 Z2049 120)⟩,⟨⟨(R u71 Z313 71),(R u122 (R u121 Z2976 121) 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z982,Z4001,Z982,Z982⟩,Z1587,(R (R Z2324 u105 105) u111 111)⟩,⟨⟨Z530,Z3352,Z530,Z530⟩,⟨(R u7 Z1122 7),Z4075,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1745 u106 106),Z2474⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4161,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1879,Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2833 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3945,Z895,Z895⟩,Z1520,(R u42 Z2135 42)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z4019,Z1004,Z1004⟩,Z1619,(R u42 Z2342 42)⟩,⟨⟨Z564,Z3413,Z564,Z564⟩,⟨Z1158,Z4094,Z1158,Z1158⟩,Z1777,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z714 71),Z3750,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,(R u6 Z1914 6),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2858,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z926,Z3965,Z926,Z926⟩,Z1544,(R (R Z2218 u105 105) u111 111)⟩,⟨⟨Z459,Z3246,Z459,Z459⟩,⟨(R Z1051 u69 69),Z4038,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,(R Z2381 u106 106)⟩,⟨⟨Z607,Z3475,Z607,Z607⟩,⟨(R u57 Z1229 57),Z4123,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1820 u44 44) u164 164),(R u122 Z2578 122)⟩,⟨⟨Z761,Z3854,Z761,Z761⟩,Z1424,(R u70 Z1950 70),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2902 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z954,(R Z3983 u26 26),Z954,Z954⟩,Z1567,(R Z2272 u106 106)⟩,⟨⟨Z501,(R u120 Z3305 120),Z501,Z501⟩,⟨(R u70 Z1086 70),(R Z4056 u26 26),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u42 Z1695 42),Z2401⟩,⟨⟨(R u6 Z641 6),Z3553,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1334,Z4141,Z1334,Z1334⟩,Z1842,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z791,(R Z3908 u26 26),Z791,Z791⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1994 71),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2777 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),Z3913,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,Z2011⟩,⟨⟨(R u7 Z295 7),(R u120 Z2907 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z965,Z3988,Z965,Z965⟩,Z1573,Z2277⟩,⟨⟨Z510,Z3313,Z510,Z510⟩,⟨(R u70 Z1097 70),(R Z4062 u26 26),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2437⟩,⟨⟨(R u6 Z650 6),Z3581,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4147,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1850,Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z870 u26 26),Z3933,(R Z870 u26 26),(R Z870 u26 26)⟩,(R Z1507 u26 26),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3052,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z990,Z4006,Z990,Z990⟩,(R Z1608 u160 160),(R u42 Z2330 42)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3375,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u7 Z1130 7),Z4081,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R Z2483 u111 111)⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,Z1886,Z2663⟩⟩,⟨⟨⟨Z161,(R u120 Z2838 120),Z161,Z161⟩,⟨Z902,Z3951,Z902,Z902⟩,Z1532,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u65 Z399 65),Z3198,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z4025,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,Z2353⟩,⟨⟨Z576,Z3425,Z576,Z576⟩,⟨(R Z1187 u56 56),Z4100,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1786,Z2547⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1410,(R u6 Z1923 6),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2890 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3970,Z935,Z935⟩,Z1550,Z2254⟩,⟨⟨Z477,(R (R Z3262 u111 111) u123 123),Z477,Z477⟩,⟨(R u6 Z1060 6),Z4043,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),Z2387⟩,⟨⟨Z616,Z3498,Z616,Z616⟩,⟨(R Z1237 u26 26),Z4129,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1826,(R u122 Z2587 122)⟩,⟨⟨Z771,Z3897,Z771,Z771⟩,Z1429,(R u7 Z1965 7),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2783 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z809 1),Z3919,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1479 u89 89) u125 125),(R Z2035 u56 56)⟩,⟨⟨(R u71 Z302 71),(R u120 Z2911 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u148 148),Z3992,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1579,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z519,Z3320,Z519,Z519⟩,⟨(R u70 Z1103 70),Z4067,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z661 70),Z3602,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4152,Z1354,Z1354⟩,Z1860,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2820,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3937,Z876,Z876⟩,Z1511,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3092 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z995,Z4012,Z995,Z995⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2334 42)⟩,⟨⟨Z555,Z3382,Z555,Z555⟩,⟨(R u71 Z1146 71),Z4085,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,Z2487⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1393,Z1895,Z2677⟩⟩,⟨⟨⟨Z187,Z2843,Z187,Z187⟩,⟨Z909,Z3955,Z909,Z909⟩,Z1536,Z2188⟩,⟨⟨(R u42 Z425 42),(R Z3208 u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1035,Z4030,Z1035,Z1035⟩,Z1629,Z2363⟩,⟨⟨Z580,Z3445,Z580,Z580⟩,⟨(R u120 Z1196 120),Z4105,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1796,Z2554⟩,⟨⟨Z746,Z3816,Z746,Z746⟩,Z1414,(R u70 Z1938 70),Z2701⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2895 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3976,Z945,Z945⟩,Z1558,Z2258⟩,⟨⟨Z484,Z3294,Z484,Z484⟩,⟨(R u6 Z1069 6),(R Z4048 u26 26),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1658 1),Z2392⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨(R u122 Z1314 122),Z4133,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1831,Z2601⟩,⟨⟨Z778,Z3901,Z778,Z778⟩,Z1434,(R u7 Z1973 7),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3923,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R u120 Z2043 120)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z3998,Z979,Z979⟩,Z1584,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨(R u7 Z1116 7),Z4071,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z670 70),Z3632,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4157,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1874 u5 5),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2829 u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3941,Z889,Z889⟩,Z1517,(R u42 Z2122 42)⟩,⟨⟨(R u1 Z373 1),Z3158,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,(R Z4016 u26 26),Z1001,Z1001⟩,Z1616,Z2339⟩,⟨⟨Z559,Z3388,Z559,Z559⟩,⟨(R u71 Z1153 71),Z4090,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,(R Z1903 u69 69),Z2681⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2847,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z921,Z3962,Z921,Z921⟩,Z1540,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z448,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z448,Z448⟩,⟨Z1043,Z4034,Z1043,Z1043⟩,Z1635,(R Z2376 u106 106)⟩,⟨⟨(R Z601 u5 5),Z3471,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u120 Z1204 120),Z4110,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1805,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z755,Z3823,Z755,Z755⟩,Z1420,(R u70 Z1946 70),Z2710⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2899 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1564,Z2268⟩,⟨⟨Z495,Z3300,Z495,Z495⟩,⟨(R u6 Z1076 6),(R Z4053 u26 26),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨Z633,Z3545,Z633,Z633⟩,⟨Z1327,Z4138,Z1327,Z1327⟩,Z1836,Z2613⟩,⟨⟨Z787,Z3905,Z787,Z787⟩,(R (R Z1450 u61 61) u157 157),(R u7 Z1978 7),Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2792 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z846,Z3927,Z846,Z846⟩,Z1496,(R u120 Z2051 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 (R u121 Z2977 121) 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z983,Z4002,Z983,Z983⟩,Z1590,(R (R (R Z2325 u105 105) u111 111) u125 125)⟩,⟨⟨Z532,Z3353,Z532,Z532⟩,⟨(R u7 Z1124 7),Z4076,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2475⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,Z1880,Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2834 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3946,Z896,Z896⟩,Z1522,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1013,Z4020,Z1013,Z1013⟩,Z1620,Z2343⟩,⟨⟨Z566,Z3415,Z566,Z566⟩,⟨Z1163,Z4095,Z1163,Z1163⟩,Z1778,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3752,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,(R u6 Z1915 6),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2886 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z928,Z3966,Z928,Z928⟩,Z1545,(R (R (R Z2219 u105 105) u111 111) u123 123)⟩,⟨⟨(R Z469 u106 106),(R (R (R Z3258 u111 111) u123 123) u125 125),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R Z1053 u69 69),Z4039,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,Z2383⟩,⟨⟨Z609,Z3488,Z609,Z609⟩,⟨(R u57 Z1231 57),Z4124,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1821 u44 44) u164 164),(R u122 Z2581 122)⟩,⟨⟨Z763,Z3866,Z763,Z763⟩,Z1425,(R u70 Z1951 70),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2903 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z957,(R Z3984 u26 26),Z957,Z957⟩,Z1569,(R Z2273 u106 106)⟩,⟨⟨Z503,Z3306,Z503,Z503⟩,⟨(R u70 Z1089 70),(R Z4057 u26 26),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,Z2404⟩,⟨⟨(R u6 Z642 6),Z3555,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1336,Z4142,Z1336,Z1336⟩,Z1846,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z1997 71),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2780 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),Z3914,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1476 u89 89) u125 125),Z2016⟩,⟨⟨(R u7 Z296 7),(R u120 Z2908 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z970,Z3989,Z970,Z970⟩,Z1575,Z2278⟩,⟨⟨Z512,Z3317,Z512,Z512⟩,⟨(R u70 Z1099 70),Z4063,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u42 Z1707 42),Z2439⟩,⟨⟨(R u6 Z651 6),Z3582,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4148,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1851,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,Z3934,Z872,Z872⟩,Z1508,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 Z3089 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z992,Z4009,Z992,Z992⟩,(R (R Z1609 u64 64) u160 160),Z2331⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3376,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u71 Z1139 71),Z4082,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,(R Z2484 u111 111)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,Z1889,Z2667⟩⟩,⟨⟨⟨Z162,(R u120 Z2839 120),Z162,Z162⟩,⟨Z903,Z3952,Z903,Z903⟩,Z1533,Z2170⟩,⟨⟨(R u65 Z405 65),(R u122 Z3201 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1028 u5 5),Z4026,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1625,Z2357⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,⟨Z1191,Z4101,Z1191,Z1191⟩,Z1789,Z2548⟩,⟨⟨(R Z735 u111 111),Z3757,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1411,(R u6 Z1924 6),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2891 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3973,Z937,Z937⟩,Z1552,Z2255⟩,⟨⟨Z478,(R (R (R Z3263 u111 111) u123 123) u125 125),Z478,Z478⟩,⟨(R u6 Z1063 6),Z4045,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1650 1),Z2388⟩,⟨⟨Z618,Z3500,Z618,Z618⟩,⟨(R u122 Z1308 122),Z4130,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1827,(R Z2590 u113 113)⟩,⟨⟨Z772,Z3898,Z772,Z772⟩,Z1430,(R u7 Z1967 7),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z811 1),Z3920,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1480 u89 89) u125 125),Z2038⟩,⟨⟨(R u71 Z303 71),(R u57 Z2926 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u148 148),Z3995,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1581,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z521,Z3321,Z521,Z521⟩,⟨Z1105,Z4068,Z1105,Z1105⟩,Z1722,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u70 Z664 70),Z3610,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,Z4153,Z1356,Z1356⟩,Z1863,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2821,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3938,Z882,Z882⟩,Z1512,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 Z3094 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z998,Z4013,Z998,Z998⟩,(R (R Z1613 u64 64) u160 160),(R u42 Z2335 42)⟩,⟨⟨Z556,Z3384,Z556,Z556⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1394,(R Z1900 u69 69),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z188,Z2844,Z188,Z188⟩,⟨Z913,Z3956,Z913,Z913⟩,Z1537,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u42 Z428 42),Z3211,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1037,Z4031,Z1037,Z1037⟩,Z1630,Z2365⟩,⟨⟨Z590,Z3446,Z590,Z590⟩,⟨(R u120 Z1198 120),Z4106,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1797,Z2560⟩,⟨⟨Z749,Z3817,Z749,Z749⟩,Z1415,(R u70 Z1940 70),Z2703⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2896 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z3977,Z947,Z947⟩,Z1561,Z2259⟩,⟨⟨Z486,(R u120 Z3295 120),Z486,Z486⟩,⟨(R u6 Z1071 6),(R Z4049 u26 26),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1661 u161 161),Z2393⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u122 Z1315 122),Z4134,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1832,Z2606⟩,⟨⟨Z781,Z3902,Z781,Z781⟩,Z1439,(R u7 Z1974 7),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2788,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z830 65),Z3924,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,(R u120 Z2045 120)⟩,⟨⟨(R u71 Z311 71),(R u122 (R u121 Z2973 121) 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z980,Z3999,Z980,Z980⟩,Z1585,Z2311⟩,⟨⟨Z528,Z3328,Z528,Z528⟩,⟨(R u7 Z1118 7),Z4072,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1743 u106 106),Z2472⟩,⟨⟨(R u70 Z673 70),Z3633,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4159,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1875 u5 5),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2830 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3942,Z892,Z892⟩,Z1518,(R u42 Z2124 42)⟩,⟨⟨(R u1 Z376 1),Z3178,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z4017,Z1002,Z1002⟩,Z1617,(R u42 Z2340 42)⟩,⟨⟨Z560,Z3390,Z560,Z560⟩,⟨(R u71 Z1155 71),Z4092,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z706 7),Z3743,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1403,Z1905,Z2682⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2849,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3963,Z924,Z924⟩,Z1541,Z2205⟩,⟨⟨Z450,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z450,Z450⟩,⟨Z1045,Z4035,Z1045,Z1045⟩,Z1636,(R Z2378 u106 106)⟩,⟨⟨(R Z602 u5 5),Z3472,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u120 Z1207 120),Z4111,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1806,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z758,Z3824,Z758,Z758⟩,Z1421,(R u70 Z1947 70),Z2713⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2900 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1565,Z2269⟩,⟨⟨Z496,(R u120 Z3301 120),Z496,Z496⟩,⟨(R u6 Z1077 6),(R Z4054 u26 26),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1687 u105 105) u113 113),Z2398⟩,⟨⟨(R u6 Z635 6),Z3546,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1328,Z4139,Z1328,Z1328⟩,Z1837,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z789,Z3906,Z789,Z789⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1988 71),Z2759⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2793 120),Z35,Z35⟩,⟨Z849,Z3928,Z849,Z849⟩,Z1497,(R u120 Z2054 120)⟩,⟨⟨Z315,(R u122 (R u121 Z2979 121) 122),Z315,Z315⟩,⟨Z986,Z4003,Z986,Z986⟩,Z1595,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z538,Z3359,Z538,Z538⟩,⟨(R u7 Z1126 7),Z4077,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1748,Z2476⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4166,Z1380,Z1380⟩,Z1881,Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2835 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z3947 u26 26),Z897,Z897⟩,Z1523,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z383 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1019,Z4022,Z1019,Z1019⟩,Z1621,Z2345⟩,⟨⟨Z569,Z3417,Z569,Z569⟩,⟨Z1168,Z4096,Z1168,Z1168⟩,Z1780,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3753,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R u6 Z1918 6),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2887 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z3967,Z929,Z929⟩,Z1546,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R Z472 u106 106),(R (R Z3259 u123 123) u125 125),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R Z1054 u69 69),Z4040,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,Z2384⟩,⟨⟨Z610,Z3489,Z610,Z610⟩,⟨(R u57 Z1232 57),Z4125,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1823 u44 44) u164 164),(R u122 Z2582 122)⟩,⟨⟨Z766,Z3868,Z766,Z766⟩,Z1426,Z1952,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2904 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z958,Z3985,Z958,Z958⟩,Z1570,Z2274⟩,⟨⟨Z504,(R u120 Z3307 120),Z504,Z504⟩,⟨(R u70 Z1091 70),(R Z4058 u26 26),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u42 Z1698 42),Z2406⟩,⟨⟨(R u6 Z644 6),Z3557,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1339,Z4144,Z1339,Z1339⟩,Z1847,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R u71 Z2000 71),Z2770⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
